import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm100.flash_fwd_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_kernel` (`sm100_ed948d0176`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled SM100 PTX
of `flash::flash_fwd_kernel<kHeadDim=128, kBlockM=128, kBlockN=32, kNWarps=4, bf16,
Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=false,
Is_softcap=false, Return_softmax=false>` directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

using `fpExecStmtT` + `sgrid_footprint_of_fpExecT_noPairStraddle` (0 loops, 20 global stores:
4 `softmax_lse` `.w32 1` writes and 16 `o` `.w64 2` writes, each 8-byte lane covering 4 adjacent
`bf16` `OutputCell`s).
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
open _ZN5flash16flash_fwd_kernelI23Flash_fwd_kernel_traitsILi128ELi128ELi32ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi128ELi32ELi4ES3_EELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_kernel_spec)

namespace FA_2.flash_fwd_kernel.sm100_ed948d0176.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` (All 20 Global Stores) -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash16flash_fwd_kernelI23Flash_fwd_kernel_traitsILi128ELi128ELi32ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi128ELi32ELi4ES3_EELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE"

private def tUnpadEq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)
private def tUnpadNe0 : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)
private def tSwapEq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 465 .w8))) (.const 0)

private def tCuQEq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
private def tCuQNe0 : SymTerm := .app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
private def tCuKEq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 232 .w64)) (.const 0)
private def tCuKNe0 : SymTerm := .app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 232 .w64)) (.const 0)
private def tLeftpadEq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 240 .w64)) (.const 0)
private def tSequsedEq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 248 .w64)) (.const 0)
private def tKnewEq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 264 .w64)) (.const 0)

private def tSeqQ : SymTerm := .app3 .selp tCuQNe0 .unknown (.var (.param 180 .w32))
private def tSeqK : SymTerm := .app3 .selp tCuKNe0 .unknown (.var (.param 184 .w32))

private def tSeqKGt0 : SymTerm :=
  .app2 (.setp .gt ⟨.s, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) tSeqK (.const 0))
      (.app3 .selp tKnewEq0 (.const 0) (.var (.param 188 .w32))))
    (.const 0)

private def fixedAssumes : List (SymTerm × Bool) :=
  [ (tCuQEq0, true), (tCuKEq0, true), (tLeftpadEq0, true), (tSequsedEq0, true)
  , (tSwapEq0, true), (tSeqKGt0, true) ]

private def tRemQ : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tSeqQ
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7))

-- Shared `softmax_lse` subterms
private def lseRow0 : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 1)) (.const 48))
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 2)) (.const 7))

private def lseDelta : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 64
  | _ => 72

private def lseRow : ℕ → SymTerm
  | 0 => lseRow0
  | 1 => .app2 (.ibin .add ⟨.s, .w32⟩) lseRow0 (.const 8)
  | 2 => .app2 (.ibin .or ⟨.b, .w32⟩) lseRow0 (.const 64)
  | _ => .app2 (.ibin .add ⟨.s, .w32⟩) lseRow0 (.const 72)

private def lseGuard (s : ℕ) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (lseRow s) tRemQ)

private def tLsePred : SymTerm := .app2 (.pbin .and) tUnpadNe0 tSwapEq0

private def tCtaY32 : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32)
    (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY)))

private def tCx128Lse : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) (.const 1)

private def lseBase : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app3 .selp tLsePred
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) tCtaY32))
        (.const 0))
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app3 (.madLo ⟨.s, .w32⟩)
          (.app3 .selp tUnpadEq0 (.var (.param 180 .w32)) (.var (.param 212 .w32)))
          (.var (.sreg .ctaidZ))
          (.app3 .selp tLsePred (.const 0)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
              (.app3 .selp tUnpadEq0
                (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.param 96 .w32)))
                (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.param 96 .w32))))
              tCtaY32)))))
    (.app1 (.cvt true .w32 true .w64 .w64) tCx128Lse)

private def lseAddr (s : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) lseBase
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (lseRow s) (.const 1))))
      (.const 2))

-- Shared `o` subterms
private def tTidDiv8 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 3)

private def tCol0 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) (.const 56)

private def oLocalRow (r : ℕ) : SymTerm :=
  if r = 0 then tTidDiv8 else .app2 (.ibin .add ⟨.s, .w32⟩) tTidDiv8 (.const (16 * (r : ℤ)))

private def oRowGuard (r : ℕ) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (oLocalRow r) tRemQ)

private def oColGuard (c : ℕ) : SymTerm :=
  if c = 0 then
    .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩)
      (.app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt false .w32 false .w64 .w64) tCol0))
      (.var (.param 192 .w32)))
  else
    .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) tCol0 (.const 64))
      (.var (.param 192 .w32)))

private def oNonRowBase : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))))
      (.app1 (.cvt false .w32 false .w64 .w64) tCol0))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64))
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))))

private def oRowBase64 : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w64⟩)
    (.app2 (.shl ⟨.b, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 7))
    (.app1 (.cvt false .w32 false .w64 .w64) tTidDiv8)

private def oGlobalRow (r : ℕ) : SymTerm :=
  if r = 0 then oRowBase64 else .app2 (.ibin .add ⟨.s, .w64⟩) oRowBase64 (.const (16 * (r : ℤ)))

private def oElemIdx (r : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) oNonRowBase
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (oGlobalRow r) (.var (.param 136 .w64)))

private def oAddr0 (r : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 112 .w64))
    (.app2 (.ibin .add ⟨.s, .w64⟩) (oElemIdx r) (oElemIdx r))

private def oAddr (r c : ℕ) : SymTerm :=
  if c = 0 then oAddr0 r else .app2 (.ibin .add ⟨.b, .w64⟩) (oAddr0 r) (.const 128)

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  if k < 4 then
    match op with
    | .memStore _ (g :: _) a .w32 1 => symTermEq g (lseGuard k) && symTermEq a (lseAddr k)
    | _ => false
  else if k < 20 then
    let idx := k - 4
    match op with
    | .memStore _ (g0 :: g1 :: _) a .w64 2 =>
      symTermEq g0 (oColGuard (idx % 2)) && symTermEq g1 (oRowGuard (idx / 2)) && symTermEq a (oAddr (idx / 2) (idx % 2))
    | _ => false
  else false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 20)
  | k, op :: rest => decide (k < 20) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Bool :=
  match fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 16000000 in
private theorem checkFp_eq : checkFp = true := by rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops,
        (∃ s < 4, ∃ site pcRest, op = .memStore site (lseGuard s :: pcRest) (lseAddr s) .w32 1) ∨
        (∃ r < 8, ∃ c < 2, ∃ site pcRest, op = .memStore site (oColGuard c :: oRowGuard r :: pcRest) (oAddr r c) .w64 2) := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hk, hm⟩, hrest_chk⟩ := hchk
    rcases List.mem_cons.mp hop' with rfl | hrest
    · unfold matchOp at hm
      split_ifs at hm with h4
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | nil => cases hm
          | cons g pcRest =>
            cases w <;> try cases hm
            by_cases hc1 : cnt = 1
            · subst hc1
              simp only [Bool.and_eq_true] at hm
              have hg := (symTermEq_iff g (lseGuard k)).mp hm.1
              have ha := (symTermEq_iff addr (lseAddr k)).mp hm.2
              subst hg; subst ha
              exact Or.inl ⟨k, h4, site, pcRest, rfl⟩
            · exfalso; split at hm <;> simp_all
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | nil => cases hm
          | cons g0 pc1 =>
            cases pc1 with
            | nil => cases hm
            | cons g1 pcRest =>
              cases w <;> try cases hm
              by_cases hc2 : cnt = 2
              · subst hc2
                simp only [Bool.and_eq_true] at hm
                have hg0 := (symTermEq_iff g0 (oColGuard ((k - 4) % 2))).mp hm.1.1
                have hg1 := (symTermEq_iff g1 (oRowGuard ((k - 4) / 2))).mp hm.1.2
                have ha  := (symTermEq_iff addr (oAddr ((k - 4) / 2) ((k - 4) % 2))).mp hm.2
                subst hg0; subst hg1; subst ha
                exact Or.inr ⟨(k - 4) / 2, by omega, (k - 4) % 2, by omega, site, pcRest, rfl⟩
              · exfalso; split at hm <;> simp_all
    · exact ih hrest_chk op' hrest

private theorem fpExec_spec :
    ∃ out, fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ s < 4, ∃ site pcRest, op = .memStore site (lseGuard s :: pcRest) (lseAddr s) .w32 1) ∨
        (∃ r < 8, ∃ c < 2, ∃ site pcRest, op = .memStore site (oColGuard c :: oRowGuard r :: pcRest) (oAddr r c) .w64 2) := by
  have h := checkFp_eq
  unfold checkFp at h
  cases hfp : fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | none => rw [hfp] at h; cases h
  | some out =>
    rw [hfp] at h
    simp only [Bool.and_eq_true] at h
    have hloops : out.loops = [] := by
      cases hl : out.loops with
      | nil => rfl
      | cons _ _ => rw [hl] at h; cases h.1
    exact ⟨out, rfl, hloops, mem_of_checkOps h.2⟩

/-! ## 2. Pure-Integer `SymTerm` Evaluation & Arithmetic Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b => !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c => (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c
  | .unknown => false

private inductive PureAt (env : Var → Option ℤ) : SymTerm → Prop where
  | const (z : ℤ) : PureAt env (.const z)
  | var (v : Var) : PureAt env (.var v)
  | app1 {f a} : f.isData = false → PureAt env a → PureAt env (.app1 f a)
  | app2 {f a b} : f.isData = false → (∀ s w, f ≠ .cutValue s w) →
      PureAt env a → PureAt env b → PureAt env (.app2 f a b)
  | selp {c a b} : PureAt env c → PureAt env a → PureAt env b → PureAt env (.app3 .selp c a b)
  | selp_false {c a b} : PureAt env c → c.eval env = some 0 → PureAt env b → PureAt env (.app3 .selp c a b)
  | app3 {f a b c} : (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) = true →
      PureAt env a → PureAt env b → PureAt env c → PureAt env (.app3 f a b c)

private theorem pureAt_of_isPureInt {env : Var → Option ℤ} :
    ∀ {t : SymTerm}, isPureInt t = true → PureAt env t
  | .const z, _ => PureAt.const z
  | .var v, _ => PureAt.var v
  | .unknown, h => by cases h
  | .app1 f a, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact PureAt.app1 h.1 (pureAt_of_isPureInt h.2)
  | .app2 f a b, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hcut : ∀ s w, f ≠ .cutValue s w := by intro s w heq; subst heq; cases h.1.1.2
    exact PureAt.app2 h.1.1.1 hcut (pureAt_of_isPureInt h.1.2) (pureAt_of_isPureInt h.2)
  | .app3 f a b c, h => by
    simp only [isPureInt, Bool.and_eq_true] at h
    cases f with
    | selp => exact PureAt.selp (pureAt_of_isPureInt h.1.1.2) (pureAt_of_isPureInt h.1.2) (pureAt_of_isPureInt h.2)
    | madLo _ | madWide _ | bfe _ | prmt =>
      exact PureAt.app3 rfl (pureAt_of_isPureInt h.1.1.2) (pureAt_of_isPureInt h.1.2) (pureAt_of_isPureInt h.2)
    | _ => cases h.1.1.1

private theorem isPureInt_lseRow (s : ℕ) (hs : s < 4) : isPureInt (lseRow s) = true := by
  rcases show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega with rfl | rfl | rfl | rfl <;> decide

private theorem isPureInt_lseAddr (s : ℕ) (hs : s < 4) : isPureInt (lseAddr s) = true := by
  rcases show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega with rfl | rfl | rfl | rfl <;> decide

private theorem isPureInt_oLocalRow (r : ℕ) (hr : r < 8) : isPureInt (oLocalRow r) = true := by
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem isPureInt_oColGuard (c : ℕ) (hc : c < 2) : isPureInt (oColGuard c) = true := by
  rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> decide

private theorem isPureInt_oAddr (r : ℕ) (hr : r < 8) (c : ℕ) (hc : c < 2) :
    isPureInt (oAddr r c) = true := by
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> decide

private theorem nat_or_mul128 (x y : ℕ) (hy : y < 128) : (x * 128 ||| y) = x * 128 + y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  have hshl : x * 128 = x <<< 7 := by rw [Nat.shiftLeft_eq]
  rw [hshl, Nat.testBit_shiftLeft]
  by_cases hk : k < 7
  · have hk7 : ¬ (7 ≤ k) := by omega
    simp only [hk7, decide_false, Bool.false_and, Bool.false_or]
    rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 7 = 2 ^ k * (2 * 2 ^ (6 - k)) := by
      rw [show 2 * 2 ^ (6 - k) = 2 ^ (7 - k) from by rw [show 7 - k = (6 - k) + 1 by omega, Nat.pow_succ]; ring]
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, show x * (2 ^ k * (2 * 2 ^ (6 - k))) + y = y + (x * (2 * 2 ^ (6 - k))) * 2 ^ k by ring,
      Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)),
      show y / 2 ^ k + x * (2 * 2 ^ (6 - k)) = y / 2 ^ k + 2 * (x * 2 ^ (6 - k)) by ring]
    simp [Nat.and_one_is_mod]
  · have hk7 : 7 ≤ k := by omega
    have hy0 : y.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) hk7))
    simp only [hk7, decide_true, Bool.true_and, hy0, Bool.or_false]
    rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ 7 * 2 ^ (k - 7) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul,
      show (x * 2 ^ 7 + y) / 2 ^ 7 = x from by
        rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 7), Nat.div_eq_of_lt (show y < 2 ^ 7 by omega), Nat.add_zero]]

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_eq_map_int_eval {env : Var → Option ℤ} {M : Mem 𝕜} {t : SymTerm}
    (hp : PureAt env t) :
    t.evalVal (fun v => (env v).map .int) M = (t.eval env).map .int := by
  induction hp with
  | const _ => rfl
  | var _ => rfl
  | app1 hf _ iha =>
    simp only [SymTerm.evalVal, SymTerm.eval, iha, Option.bind_eq_bind]
    cases ha : SymTerm.eval env _ with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData env (by simp [hf]), Fn1.evalVal_int hf]
  | app2 hf hcut _ _ iha ihb =>
    simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, Option.bind_eq_bind]
    cases ha : SymTerm.eval env _ with
    | none => rfl
    | some za =>
      cases hb : SymTerm.eval env _ with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int hf hcut _ M za zb
  | selp _ _ _ ihc iha ihb =>
    simp only [SymTerm.evalVal, SymTerm.eval, ihc, iha, ihb, Option.bind_eq_bind]
    cases hc : SymTerm.eval env _ with
    | none => rfl
    | some zc =>
      simp only [Option.map_some, Option.bind_some, Val.int.injEq]
      split_ifs <;> rfl
  | selp_false _ hc0 _ ihc ihb =>
    simp only [SymTerm.evalVal, SymTerm.eval, ihc, hc0, Option.bind_eq_bind, Option.map_some, Option.bind_some]
    have h01 : ¬ (Val.int (𝕜 := 𝕜) 0 = Val.int 1) := by intro h; cases h
    have h01z : ¬ ((0 : ℤ) = 1) := by decide
    simp only [h01, h01z, ↓reduceIte, ihb]
  | @app3 f a b c hf _ _ _ iha ihb ihc =>
    cases f with
    | madLo _ | madWide _ | bfe _ | prmt =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : SymTerm.eval env a with
      | none => rfl
      | some za =>
        cases hb : SymTerm.eval env b with
        | none => rfl
        | some zb =>
          cases hc : SymTerm.eval env c with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int (𝕜 := 𝕜) rfl za zb zc
    | _ => cases hf

private theorem eval_of_evalInt {env : Var → Option ℤ} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : PureAt env t)
    (he : evalInt (fun v => (env v).map .int) M t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; injection hv with hv; injection hv with hv; subst hv; rfl

private theorem evalInt_var {env : Var → Option ℤ} {M : Mem 𝕜} {v : Var} {z : ℤ}
    (h : env v = some z) :
    evalInt (fun u => (env u).map .int) M (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem evalInt_add32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some (x + y) := by
  rw [evalInt_add32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_sub32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x - y) (hhi : x - y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w32⟩) a b) = some (x - y) := by
  rw [evalInt_sub32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_mulLo32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (hhi : x * y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w32 x * toSigned .w32 y) % 2 ^ 32 = x * y
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_madLo32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (hhi : x * y + z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 (by simp only [Width.bits]; omega)

private theorem evalInt_mulLo64_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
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

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) (c : ℕ) (hc : c < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a (.const (c : ℤ))) = some (x * (c : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : 0 ≤ x * (c : ℤ) := mul_nonneg hx0 (Int.natCast_nonneg c)
  have h2 : x * (c : ℤ) < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt h1 h2

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  cases bas with
  | s =>
    have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
      intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
    show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
    rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]
  | u | b | f => rfl

private theorem evalInt_shl64_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M a = some x) (hk : k < 64) :
    evalInt env M (.app2 (.shl ⟨.b, .w64⟩) a (.const (k : ℤ))) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_shl32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M a = some x) (hk : k < 32) (h0 : 0 ≤ x) (hhi : x * 2 ^ k < 2 ^ 31) :
    evalInt env M (.app2 (.shl ⟨.b, .w32⟩) a (.const (k : ℤ))) = some (x * 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]
  exact Int.emod_eq_of_lt (mul_nonneg h0 (by positivity)) (by omega)

private theorem evalInt_shr_u32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (k : ℕ) (hk : k ≤ 32) {a : SymTerm} {n : ℕ}
    (ha : evalInt env M a = some (n : ℤ)) (hn : n < 2 ^ 32) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((n / 2 ^ k : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, Width.bits, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hdiv : ((n : ℤ) / (2 ^ k : ℤ)) = ((n / 2 ^ k : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv n (2 ^ k)).symm
  rw [hdiv]
  have hle : n / 2 ^ k ≤ n := Nat.div_le_self n (2 ^ k)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_and_b32_small {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    {n : ℕ} (ha : evalInt env M a = some (n : ℤ)) (hn : n < 2 ^ 31) (mask : ℕ) (hmask : mask < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const (mask : ℤ))) = some ((n &&& mask : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf, reduceCtorEq, Width.bits, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hn_mod : ((n : ℤ) % 2 ^ 32).toNat = n := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega), Int.toNat_natCast]
  have hm_mod : ((mask : ℤ) % 2 ^ 32).toNat = mask := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg mask) (by omega), Int.toNat_natCast]
  rw [hn_mod, hm_mod]
  have hle : n &&& mask ≤ n := Nat.and_le_left
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_or_b32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    {x y : ℕ} (ha : evalInt env M a = some (x : ℤ)) (hb : evalInt env M b = some (y : ℤ))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((x ||| y : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf, reduceCtorEq, Width.bits, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hx_mod : ((x : ℤ) % 2 ^ 32).toNat = x := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) (by omega), Int.toNat_natCast]
  have hy_mod : ((y : ℤ) % 2 ^ 32).toNat = y := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg y) (by omega), Int.toNat_natCast]
  rw [hx_mod, hy_mod]
  have hlt : x ||| y < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_b64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    {x y : ℕ} (ha : evalInt env M a = some (x : ℤ)) (hb : evalInt env M b = some (y : ℤ))
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w64⟩) a b) = some ((x ||| y : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf, reduceCtorEq, Width.bits, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hx_mod : ((x : ℤ) % 2 ^ 64).toNat = x := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) (by omega), Int.toNat_natCast]
  have hy_mod : ((y : ℤ) % 2 ^ 64).toNat = y := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg y) (by omega), Int.toNat_natCast]
  rw [hx_mod, hy_mod]
  have hlt : x ||| y < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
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
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {x : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some x) :
    evalInt env M (.app3 .selp c a b) = some x := by
  have hvc := evalVal_of_evalInt hc
  have hva := evalVal_of_evalInt ha
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, hvc, Option.bind_some, ↓reduceIte, hva]

private theorem evalInt_selp_false {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {y : ℤ}
    (hc : evalInt env M c = some 0) (hb : evalInt env M b = some y) :
    evalInt env M (.app3 .selp c a b) = some y := by
  have hvc := evalVal_of_evalInt hc
  have hvb := evalVal_of_evalInt hb
  have h01 : ¬ (Val.int (𝕜 := 𝕜) 0 = Val.int 1) := by intro h; cases h
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, hvc, Option.bind_some, h01, ↓reduceIte, hvb]

private theorem evalInt_setp_s64_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_setp_ne_s64_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .ne ⟨.s, .w64⟩) a (.const 0)) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_setp_gt_s32_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 < x) (hxhi : x < 2 ^ 31) :
    evalInt env M (.app2 (.setp .gt ⟨.s, .w32⟩) a (.const 0)) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Cmp.eval,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have s0 : toSigned .w32 0 = 0 := by decide
  rw [sx, s0]
  simp only [show (0 : ℤ) < x by omega, decide_true, ↓reduceIte]

private theorem evalInt_cvt_u8_u16_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  decide

private theorem evalInt_flag_eq0 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) a) (.const 0)) =
      some 1 := by
  have hvc := evalVal_of_evalInt (evalInt_cvt_u8_u16_zero ha)
  have hfv : Fn2.evalVal (𝕜 := 𝕜) env M (.setp .eq ⟨.s, .w16⟩) (.int 0) (.int 0) = some (.int 1) := by
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, toSigned, Width.bits]
  change (match (SymTerm.evalVal env M (.app1 (.cvt false .w8 false .w16 .w16) a)).bind
      (fun x => Fn2.evalVal env M (.setp .eq ⟨.s, .w16⟩) x (.int 0)) with
    | some (.int z) => some z | _ => none) = some 1
  rw [hvc]; simp only [Option.bind_some, hfv]

private theorem evalInt_flag_ne0_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .ne ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) a) (.const 0)) =
      some 0 := by
  have hvc := evalVal_of_evalInt (evalInt_cvt_u8_u16_zero ha)
  have hfv : Fn2.evalVal (𝕜 := 𝕜) env M (.setp .ne ⟨.s, .w16⟩) (.int 0) (.int 0) = some (.int 0) := by
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, toSigned, Width.bits]
  change (match (SymTerm.evalVal env M (.app1 (.cvt false .w8 false .w16 .w16) a)).bind
      (fun x => Fn2.evalVal env M (.setp .ne ⟨.s, .w16⟩) x (.int 0)) with
    | some (.int z) => some z | _ => none) = some 0
  rw [hvc]; simp only [Option.bind_some, hfv]

private theorem evalInt_pbin_and_01 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M a = some 0) (hb : evalInt env M b = some 1) :
    evalInt env M (.app2 (.pbin .and) a b) = some 0 := by
  have hva := evalVal_of_evalInt ha
  have hvb := evalVal_of_evalInt hb
  have hfv : Fn2.evalVal (𝕜 := 𝕜) env M (.pbin .and) (.int 0) (.int 1) = some (.int 0) := by
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
  change (match (SymTerm.evalVal env M a).bind
      (fun x => (SymTerm.evalVal env M b).bind (fun y => Fn2.evalVal env M (.pbin .and) x y)) with
    | some (.int z) => some z | _ => none) = some 0
  rw [hva, hvb]; simp only [Option.bind_some, hfv]

private theorem evalInt_pnot_ge_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31)
    (hy_eq : toSigned .w32 y = y) :
    evalInt env M (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) a b)) =
      some (if x < y then 1 else 0) := by
  have hge : evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Cmp.eval,
      Option.map_some, Option.some.injEq]
    have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
    rw [sx, hy_eq]
    by_cases hle : y ≤ x
    · simp [hle]
    · simp [hle]
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hge, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  by_cases hlt : x < y
  · have hnot : ¬ (y ≤ x) := by omega
    simp [hlt, hnot]
  · have hle : y ≤ x := by omega
    simp [hlt, hle]

private theorem emod_add_l (a b : ℤ) : (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_add_r (a b : ℤ) : (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_mul_l (a b : ℤ) : (a % 2 ^ 64 * b) % 2 ^ 64 = (a * b) % 2 ^ 64 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-! ## 3. Parameter & Precondition Extraction from `CudaLaunchFits` + `LoweredSpec.pre` -/

private theorem cuda_param_facts {L : Launch 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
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

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 127) / 128
  hgy : L.nctaid.y = sz.B
  hgz : L.nctaid.z = sz.Hk * sz.G
  hB_eq : paramInt L 176 .w32 = (sz.B : ℤ)
  hH_eq : paramInt L 96 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ)
  hD_eq : paramInt L 192 .w32 = (sz.D : ℤ)
  hD_lt : (sz.D : ℤ) < 2 ^ 31
  hD_mod8 : sz.D % 8 = 0
  hLq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hB_lt : (sz.B : ℤ) < 2 ^ 31
  hH_lt : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31
  hlq_pos : 0 < paramInt L 180 .w32
  hlq_lt : paramInt L 180 .w32 < 2 ^ 31
  hlk_pos : 0 < paramInt L 184 .w32
  hlk_lt : paramInt L 184 .w32 < 2 ^ 31
  hknew_0 : paramInt L 264 .w64 = 0
  hunpad_0 : paramInt L 464 .w8 = 0
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hload_188 : MemRead.load L.param 188 .w32 = some (.int (paramInt L 188 .w32))
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hload_264 : MemRead.load L.param 264 .w64 = some (.int 0)
  hload_464 : MemRead.load L.param 464 .w8 = some (.int 0)
  hcuQ_0 : MemRead.load L.param 224 .w64 = some (.int 0)
  hsw_0  : MemRead.load L.param 465 .w8 = some (.int 0)

set_option maxHeartbeats 4000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcuQ0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hsw0  : MemRead.load L.param 465 .w8  = some (.int 0))
    (hxpos : 0 < L.nctaid.x)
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
  have hp184 := cuda_param_facts hC "params.seqlen_k" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp212 := cuda_param_facts hC "params.total_q" 212 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp272 := cuda_param_facts hC "params.vnew_ptr" 272 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp464 := cuda_param_facts hC "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h)

  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, hcuQ0]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, h_lq, _, _, _, _, _, _,
    _, _, _, _, h_B, h_H, _, _, h_D, _,
    _, _, _, _, _, _, _, _, _, _,
    h_lk_pos, _, _, _, _, _, _, _, _, _,
    _, _, _, h_knew, _, _, _, h_unpad, _, _,
    h_d8, _, h_grid, _, _⟩
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := h_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp176.2.1] at this
    omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have := h_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp96.2.1] at this
    omega
  have hD_sb : signedBits .w32 (paramInt L 192 .w32) = (sz.D : ℤ) := by
    have := h_D ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp192.2.1] at this
    omega
  have hD_eq : paramInt L 192 .w32 = (sz.D : ℤ) := by
    have h1 := hp192.2.2.1; have h2 := hp192.2.2.2
    dsimp [signedBits, Width.bits] at hD_sb h2; split_ifs at hD_sb <;> omega
  have hD_lt : (sz.D : ℤ) < 2 ^ 31 := by
    have := hp192.2.2.2; dsimp [signedBits, Width.bits] at hD_sb this; split_ifs at hD_sb <;> omega
  have hD_mod8 : sz.D % 8 = 0 := by
    have := h_d8 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp192.2.1, hD_sb] at this
    omega
  have hB_eq : paramInt L 176 .w32 = (sz.B : ℤ) := by
    have h1 := hp176.2.2.1; have h2 := hp176.2.2.2
    dsimp [signedBits, Width.bits] at hB_sb h2; split_ifs at hB_sb <;> omega
  have hH_eq : paramInt L 96 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have h1 := hp96.2.2.1; have h2 := hp96.2.2.2
    dsimp [signedBits, Width.bits] at hH_sb h2; split_ifs at hH_sb <;> omega
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by
    have := hp176.2.2.2; dsimp [signedBits, Width.bits] at hB_sb this; split_ifs at hB_sb <;> omega
  have hH_lt : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 := by
    have := hp96.2.2.2; dsimp [signedBits, Width.bits] at hH_sb this; split_ifs at hH_sb <;> omega
  have hgrid_raw : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 128 - 1).tdiv 128 ∧
      L.nctaid.y = sz.B ∧ L.nctaid.z = sz.Hk * sz.G := by
    have h0 := h_grid ⟨⟨0, by decide⟩, ()⟩
    have h1 := h_grid ⟨⟨1, by decide⟩, ()⟩
    have h2 := h_grid ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp180.2.1, hp176.2.1, hp96.2.1, hB_sb, hH_sb] at h0 h1 h2
    exact ⟨h0, by omega, by omega⟩
  have hlq_sb_pos : 0 < signedBits .w32 (paramInt L 180 .w32) := by
    by_contra hle
    have h1 : (signedBits .w32 (paramInt L 180 .w32) + 128 - 1).tdiv 128 ≤ 0 := by
      cases hx : signedBits .w32 (paramInt L 180 .w32) + 128 - 1 with
      | ofNat n =>
        have hn : n < 128 := by rw [Int.ofNat_eq_natCast] at hx; omega
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
      | negSucc n =>
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
    omega
  have hlq_bounds : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := by
    have h1 := hp180.2.2.1; have h2 := hp180.2.2.2
    dsimp [signedBits, Width.bits] at hlq_sb_pos h2; split_ifs at hlq_sb_pos <;> omega
  have hlq_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hgx : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 127) / 128 := by
    have h1 := hgrid_raw.1
    rw [hlq_sb] at h1
    have hnn : 0 ≤ paramInt L 180 .w32 + 128 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at h1
    omega
  have hLq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := by
    intro b
    have := h_lq ⟨b, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint224, hp180.2.1, hlq_sb] at this
    omega
  have hlk_sb_pos : 0 < signedBits .w32 (paramInt L 184 .w32) := by
    have := h_lk_pos ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp184.2.1] at this
    exact this
  have hlk_bounds : 0 < paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ 31 := by
    have h1 := hp184.2.2.1; have h2 := hp184.2.2.2
    dsimp [signedBits, Width.bits] at hlk_sb_pos h2; split_ifs at hlk_sb_pos <;> omega
  have hknew_0 : paramInt L 264 .w64 = 0 := by
    have := h_knew ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp264.2.1, hp272.2.1, hp188.2.1] at this
    exact this.1
  have hunpad_0 : paramInt L 464 .w8 = 0 := by
    have := h_unpad ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint224, hp464.2.1] at this
    exact this
  have hload_264 : MemRead.load L.param 264 .w64 = some (.int 0) := by
    rw [← hknew_0]; exact hp264.1
  have hload_464 : MemRead.load L.param 464 .w8 = some (.int 0) := by
    rw [← hunpad_0]; exact hp464.1
  exact {
    hgx := hgx
    hgy := hgrid_raw.2.1
    hgz := hgrid_raw.2.2
    hB_eq := hB_eq
    hH_eq := hH_eq
    hD_eq := hD_eq
    hD_lt := hD_lt
    hD_mod8 := hD_mod8
    hLq_eq := hLq_eq
    hB_lt := hB_lt
    hH_lt := hH_lt
    hlq_pos := hlq_bounds.1
    hlq_lt := hlq_bounds.2
    hlk_pos := hlk_bounds.1
    hlk_lt := hlk_bounds.2
    hknew_0 := hknew_0
    hunpad_0 := hunpad_0
    hload_96 := hp96.1
    hload_112 := hp112.1
    hload_128 := hp128.1
    hload_136 := hp136.1
    hload_144 := hp144.1
    hload_160 := hp160.1
    hload_176 := hp176.1
    hload_180 := hp180.1
    hload_184 := hp184.1
    hload_188 := hp188.1
    hload_212 := hp212.1
    hload_264 := hload_264
    hload_464 := hload_464
    hcuQ_0 := hcuQ0
    hsw_0 := hsw0
  }

/-! ## 4. `OutputCell` Membership for `o` and `softmax_lse` -/

private theorem outputCell_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : row < sz.seqlen_q ⟨b, hb⟩)
    (hh : h < sz.Hk * sz.G) (hd : d < sz.D) :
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
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hcuQ_0]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hrow⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint112, hint128, hint136, hint144, hint224]

private theorem outputCell_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b h row : ℕ) (hb : b < sz.B) (hh : h < sz.Hk * sz.G) (hrow : row < sz.seqlen_q ⟨b, hb⟩) :
    let aZ : ℤ := paramInt L 160 .w64 +
      (((b : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (h : ℤ)) * paramInt L 180 .w32 + (row : ℤ)) * 4
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w32 := by
  intro aZ
  have hint96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32) := by simp [MemRead.intAt?, F.hload_96]
  have hint160 : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64) := by simp [MemRead.intAt?, F.hload_160]
  have hint180 : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32) := by simp [MemRead.intAt?, F.hload_180]
  have hint464 : MemRead.intAt? L.param 464 .w8 = some 0 := by simp [MemRead.intAt?, F.hload_464]
  have hint465 : MemRead.intAt? L.param 465 .w8 = some 0 := by simp [MemRead.intAt?, F.hsw_0]
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have := F.hH_lt; rw [F.hH_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hLq_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    have := F.hlq_pos; have := F.hlq_lt; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hrow⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint96, hint160, hint180, hint464, hint465, hH_sb, hLq_sb]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

/-- Every global write is either a 32-bit `softmax_lse` `OutputCell` or a 64-bit write covering
4 adjacent 16-bit (`bf16`) `o` `OutputCell`s. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  (w = .w32 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32) ∨
  (w = .w64 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ k < 4, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 * k : ℕ) : ℤ) .w16)

/-! ## 5. Exact Per-Op Evaluation (Static Assumptions, 4 `softmax_lse` Ops, 16 `o` Ops) -/

set_option maxHeartbeats 4000000 in
private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (hidx32 : (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * paramInt L 180 .w32 < 2 ^ 31)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y)
    (hcz_lt : cid.z < L.nctaid.z) (ht : t < 128)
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
    (hp184 : env (.param 184 .w32) = some (paramInt L 184 .w32))
    (hp188 : env (.param 188 .w32) = some (paramInt L 188 .w32))
    (hp212 : env (.param 212 .w32) = some (paramInt L 212 .w32))
    (hp192 : env (.param 192 .w32) = some (paramInt L 192 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp232 : env (.param 232 .w64) = some 0)
    (hp240 : env (.param 240 .w64) = some 0)
    (hp248 : env (.param 248 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0)
    (hp464 : env (.param 464 .w8)  = some 0)
    (hp465 : env (.param 465 .w8)  = some 0) :
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    (∀ s < 4,
      let row : ℕ := cid.x * 128 + ((t / 32) * 16 + (t % 32) / 4 + lseDelta s)
      ((lseGuard s).eval env ≠ some 0 → (row : ℤ) < paramInt L 180 .w32) ∧
      (lseAddr s).eval env =
        some ((paramInt L 160 .w64 +
          (((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (row : ℤ)) * 4) % 2 ^ 64)) ∧
    (∀ r < 8, ∀ c < 2,
      let row : ℕ := cid.x * 128 + (t / 8 + 16 * r)
      let col : ℕ := (t % 8) * 8 + 64 * c
      ((oColGuard c).eval env ≠ some 0 → col < sz.D) ∧
      ((oRowGuard r).eval env ≠ some 0 → (row : ℤ) < paramInt L 180 .w32) ∧
      (oAddr r c).eval env =
        some ((paramInt L 112 .w64 +
          ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (row : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (col : ℤ)) * 2) % 2 ^ 64)) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have htx_e  : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := evalInt_var htx
  have hcx_e  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hcx
  have hcy_e  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hcy
  have hcz_e  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hcz
  have hp96_e  : evalInt venv M₀ (.var (.param 96 .w32))  = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    rw [← F.hH_eq]; exact evalInt_var hp96
  have hp112_e : evalInt venv M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := evalInt_var hp112
  have hp128_e : evalInt venv M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := evalInt_var hp128
  have hp136_e : evalInt venv M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := evalInt_var hp136
  have hp144_e : evalInt venv M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := evalInt_var hp144
  have hp160_e : evalInt venv M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := evalInt_var hp160
  have hp180_e : evalInt venv M₀ (.var (.param 180 .w32)) = some (paramInt L 180 .w32) := evalInt_var hp180
  have hp184_e : evalInt venv M₀ (.var (.param 184 .w32)) = some (paramInt L 184 .w32) := evalInt_var hp184
  have hp188_e : evalInt venv M₀ (.var (.param 188 .w32)) = some (paramInt L 188 .w32) := evalInt_var hp188
  have hp212_e : evalInt venv M₀ (.var (.param 212 .w32)) = some (paramInt L 212 .w32) := evalInt_var hp212
  have hp464_e : evalInt venv M₀ (.var (.param 464 .w8))  = some 0 := evalInt_var hp464
  have hp465_e : evalInt venv M₀ (.var (.param 465 .w8))  = some 0 := evalInt_var hp465
  have hcy_b : cid.y < sz.B := F.hgy ▸ hcy_lt
  have hcz_b : cid.z < sz.Hk * sz.G := F.hgz ▸ hcz_lt
  have hcx128_lt_lq : (cid.x : ℤ) * 128 < paramInt L 180 .w32 := by
    have h1 := F.hgx; have h2 := F.hlq_pos
    have hcxZ : (cid.x : ℤ) < (paramInt L 180 .w32 + 127) / 128 := by rw [← h1]; exact_mod_cast hcx_lt
    omega
  have hcx128_lt31 : (cid.x : ℤ) * 128 < 2 ^ 31 := by have := F.hlq_lt; omega
  have hremQ_pos : 0 < paramInt L 180 .w32 - (cid.x : ℤ) * 128 := by omega
  have hremQ_lt31 : paramInt L 180 .w32 - (cid.x : ℤ) * 128 < 2 ^ 31 := by have := F.hlq_lt; omega
  -- 1. Static assumptions & `tRemQ`
  have hp224_e : evalInt venv M₀ (.var (.param 224 .w64)) = some 0 := evalInt_var hp224
  have hp232_e : evalInt venv M₀ (.var (.param 232 .w64)) = some 0 := evalInt_var hp232
  have hp240_e : evalInt venv M₀ (.var (.param 240 .w64)) = some 0 := evalInt_var hp240
  have hp248_e : evalInt venv M₀ (.var (.param 248 .w64)) = some 0 := evalInt_var hp248
  have hp264_e : evalInt venv M₀ (.var (.param 264 .w64)) = some 0 := evalInt_var hp264
  have hCuQ_ev   := evalInt_setp_s64_zero hp224_e
  have hCuQNe_ev := evalInt_setp_ne_s64_zero hp224_e
  have hCuK_ev   := evalInt_setp_s64_zero hp232_e
  have hCuKNe_ev := evalInt_setp_ne_s64_zero hp232_e
  have hLp_ev    := evalInt_setp_s64_zero hp240_e
  have hSuk_ev   := evalInt_setp_s64_zero hp248_e
  have hKnew_ev  := evalInt_setp_s64_zero hp264_e
  have hUnp_ev   := evalInt_flag_eq0 hp464_e
  have hUnpNe_ev := evalInt_flag_ne0_zero hp464_e
  have hSwEq_ev  := evalInt_flag_eq0 hp465_e
  have hCuQNe_pure : tCuQNe0.eval env = some 0 := eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hCuQNe_ev
  have hCuKNe_pure : tCuKNe0.eval env = some 0 := eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hCuKNe_ev
  have hSeqQ_pure : PureAt env tSeqQ :=
    PureAt.selp_false (pureAt_of_isPureInt (by decide)) hCuQNe_pure (PureAt.var _)
  have hSeqK_pure : PureAt env tSeqK :=
    PureAt.selp_false (pureAt_of_isPureInt (by decide)) hCuKNe_pure (PureAt.var _)
  have hSeqQ_ev : evalInt venv M₀ tSeqQ = some (paramInt L 180 .w32) :=
    evalInt_selp_false hCuQNe_ev hp180_e
  have hSeqK_ev : evalInt venv M₀ tSeqK = some (paramInt L 184 .w32) :=
    evalInt_selp_false hCuKNe_ev hp184_e
  have hSeqKGt0_ev : evalInt venv M₀ tSeqKGt0 = some 1 := by
    unfold tSeqKGt0
    have hsub := evalInt_sub32_ex hSeqK_ev (evalInt_const venv M₀ 0) (by have := F.hlk_pos; omega) (by have := F.hlk_lt; omega)
    have hselp : evalInt venv M₀ (.app3 .selp tKnewEq0 (.const 0) (.var (.param 188 .w32))) = some 0 :=
      evalInt_selp_true hKnew_ev (evalInt_const venv M₀ 0)
    have hadd := evalInt_add32_ex hsub hselp (by have := F.hlk_pos; omega) (by have := F.hlk_lt; omega)
    simp only [sub_zero, add_zero] at hadd
    exact evalInt_setp_gt_s32_zero hadd F.hlk_pos F.hlk_lt
  have hSeqKGt0_pure : PureAt env tSeqKGt0 :=
    PureAt.app2 rfl (fun _ _ h => nomatch h)
      (PureAt.app2 rfl (fun _ _ h => nomatch h)
        (PureAt.app2 rfl (fun _ _ h => nomatch h) hSeqK_pure (PureAt.const _))
        (pureAt_of_isPureInt (by decide)))
      (PureAt.const _)
  have hass : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0) := by
    intro p hp
    simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hCuQ_ev
    · exact eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hCuK_ev
    · exact eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hLp_ev
    · exact eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hSuk_ev
    · exact eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (by decide)) hSwEq_ev
    · exact eval_of_evalInt (M := M₀) hSeqKGt0_pure hSeqKGt0_ev
  have hsh_cx7 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) =
      some ((cid.x : ℤ) * 128) :=
    evalInt_shl32_ex hcx_e (k := 7) (by decide) (by positivity) hcx128_lt31
  have hRemQ_ev : evalInt venv M₀ tRemQ = some (paramInt L 180 .w32 - (cid.x : ℤ) * 128) :=
    evalInt_sub32_ex hSeqQ_ev hsh_cx7 (by omega) hremQ_lt31
  have hRemQ_pure : PureAt env tRemQ :=
    PureAt.app2 rfl (fun _ _ h => nomatch h) hSeqQ_pure (pureAt_of_isPureInt (by decide))
  -- 2. Evaluate LSE ops (`s < 4`)
  have hlseRow0_ev : evalInt venv M₀ lseRow0 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) := by
    unfold lseRow0
    have hsh1 := evalInt_shr_u32_ex 1 (by decide) htx_e (by omega)
    have ha1 := evalInt_and_b32_small hsh1 (by omega) 48 (by decide)
    have hsh2 := evalInt_shr_u32_ex 2 (by decide) htx_e (by omega)
    have ha2 := evalInt_and_b32_small hsh2 (by omega) 7 (by decide)
    have hor := evalInt_or_b32 ha1 ha2 (by have := Nat.and_le_right (n := t / 2 ^ 1) (m := 48); omega)
      (by have := Nat.and_le_right (n := t / 2 ^ 2) (m := 7); omega)
    refine hor.trans ?_
    congr 1
    have hbit : ((t / 2 ^ 1 &&& 48) ||| (t / 2 ^ 2 &&& 7)) = (t / 32) * 16 + (t % 32) / 4 := by
      have : ∀ k : Fin 128, ((k.val / 2 ^ 1 &&& 48) ||| (k.val / 2 ^ 2 &&& 7)) = (k.val / 32) * 16 + (k.val % 32) / 4 := by decide
      exact this ⟨t, ht⟩
    exact_mod_cast hbit
  have hLsePred_ev : evalInt venv M₀ tLsePred = some 0 := evalInt_pbin_and_01 hUnpNe_ev hSwEq_ev
  have hcy32_ev : evalInt venv M₀ tCtaY32 = some (cid.y : ℤ) := by
    unfold tCtaY32
    have h64 := evalInt_cvt_u32_u64 hcy_e (Int.natCast_nonneg _) (by have := F.hB_lt; omega)
    exact evalInt_cvt_u64_u32 h64 (Int.natCast_nonneg _) (by have := F.hB_lt; omega)
  have hB_pos : (0 : ℤ) < (sz.B : ℤ) := by omega
  have hH_pos : (0 : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by omega
  have hLq_pos := F.hlq_pos
  have hbh_lt : (cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ) + 1 ≤
      (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have h1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hcy_b
    have h2 : (cid.z : ℤ) + 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by exact_mod_cast hcz_b
    nlinarith
  have hLqH_lt : paramInt L 180 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 := by nlinarith
  have hLqHy_lt : paramInt L 180 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.y : ℤ) < 2 ^ 31 := by nlinarith
  have hbhLq_lt : paramInt L 180 .w32 * (cid.z : ℤ) +
      paramInt L 180 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.y : ℤ) < 2 ^ 31 := by nlinarith
  have hlseBase_ev : evalInt venv M₀ lseBase =
      some ((((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (cid.x : ℤ) * 128) % 2 ^ 64) := by
    unfold lseBase
    have hterm1 : evalInt venv M₀ (.app3 .selp tLsePred
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) tCtaY32))
        (.const 0)) = some 0 :=
      evalInt_selp_false hLsePred_ev (evalInt_const venv M₀ 0)
    have hLseStride_ev : evalInt venv M₀ (.app3 .selp tUnpadEq0 (.var (.param 180 .w32)) (.var (.param 212 .w32))) =
        some (paramInt L 180 .w32) :=
      evalInt_selp_true hUnp_ev hp180_e
    have hmul_sH := evalInt_mulLo32_ex hp180_e hp96_e (by positivity) hLqH_lt
    have hsel_sH : evalInt venv M₀ (.app3 .selp tUnpadEq0
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.param 96 .w32)))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.param 96 .w32)))) =
        some (paramInt L 180 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ)) :=
      evalInt_selp_true hUnp_ev hmul_sH
    have hmul_sHy := evalInt_mulLo32_ex hsel_sH hcy32_ev (by positivity) hLqHy_lt
    have hsel_y : evalInt venv M₀ (.app3 .selp tLsePred (.const 0)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
          (.app3 .selp tUnpadEq0
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.param 96 .w32)))
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.param 96 .w32))))
          tCtaY32)) =
        some (paramInt L 180 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.y : ℤ)) :=
      evalInt_selp_false hLsePred_ev hmul_sHy
    have hmad := evalInt_madLo32_ex hLseStride_ev hcz_e hsel_y (by positivity) hbhLq_lt
    have hterm2 := evalInt_cvt_s32_s64 hmad (by positivity) hbhLq_lt
    have hcx128_32 : evalInt venv M₀ tCx128Lse = some ((cid.x : ℤ) * 128) := by
      unfold tCx128Lse
      rw [evalInt_mulLo32_ex hsh_cx7 (evalInt_const venv M₀ 1) (by positivity) (by omega)]; simp
    have hterm3 := evalInt_cvt_s32_s64 hcx128_32 (by positivity) hcx128_lt31
    have h12 := evalInt_add64 (bas := .s) hterm1 hterm2
    have h123 := evalInt_add64 (bas := .s) h12 hterm3
    rw [emod_add_l] at h123
    exact h123.trans (by congr 1; congr 1; ring)
  have h_lse : ∀ s < 4,
      let row : ℕ := cid.x * 128 + ((t / 32) * 16 + (t % 32) / 4 + lseDelta s)
      ((lseGuard s).eval env ≠ some 0 → (row : ℤ) < paramInt L 180 .w32) ∧
      (lseAddr s).eval env =
        some ((paramInt L 160 .w64 +
          (((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (row : ℤ)) * 4) % 2 ^ 64) := by
    intro s hs
    have hdl : lseDelta s ≤ 72 := by
      rcases show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega with rfl | rfl | rfl | rfl <;> decide
    have hlseRow_ev : evalInt venv M₀ (lseRow s) =
        some (((t / 32) * 16 + (t % 32) / 4 + lseDelta s : ℕ) : ℤ) := by
      rcases show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega with rfl | rfl | rfl | rfl
      · simpa [lseRow, lseDelta] using hlseRow0_ev
      · simp only [lseRow, lseDelta]
        refine (evalInt_add32_ex hlseRow0_ev (evalInt_const venv M₀ 8) (by omega) (by omega)).trans ?_
        congr 1
      · dsimp only [lseRow, lseDelta]
        refine (evalInt_or_b32 hlseRow0_ev (evalInt_const venv M₀ 64) (by omega) (by decide)).trans ?_
        congr 1
        have hor64 : ((t / 32) * 16 + (t % 32) / 4) ||| 64 = (t / 32) * 16 + (t % 32) / 4 + 64 := by
          have : ∀ k : Fin 128, ((k.val / 32) * 16 + (k.val % 32) / 4) ||| 64 = (k.val / 32) * 16 + (k.val % 32) / 4 + 64 := by decide
          exact this ⟨t, ht⟩
        exact_mod_cast hor64
      · simp only [lseRow, lseDelta]
        refine (evalInt_add32_ex hlseRow0_ev (evalInt_const venv M₀ 72) (by omega) (by omega)).trans ?_
        congr 1
    constructor
    · intro hguard
      have hge := evalInt_pnot_ge_s32 hlseRow_ev hRemQ_ev (by omega) (by omega)
        (by dsimp [toSigned, Width.bits]; split_ifs <;> omega)
      have hpu : PureAt env (lseGuard s) :=
        PureAt.app1 rfl (PureAt.app2 rfl (fun _ _ h => nomatch h) (pureAt_of_isPureInt (isPureInt_lseRow s hs)) hRemQ_pure)
      have he := eval_of_evalInt (M := M₀) hpu hge
      by_contra hnot
      have hge_row : ¬ ((((t / 32) * 16 + (t % 32) / 4 + lseDelta s : ℕ) : ℤ) <
          paramInt L 180 .w32 - (cid.x : ℤ) * 128) := by push_cast at hnot ⊢; omega
      simp only [hge_row, ↓reduceIte] at he
      exact hguard he
    · have hmul1 : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (lseRow s) (.const 1)) =
          some (((t / 32) * 16 + (t % 32) / 4 + lseDelta s : ℕ) : ℤ) := by
        rw [evalInt_mulLo32_ex hlseRow_ev (evalInt_const venv M₀ 1) (by omega) (by omega)]; simp
      have hcvt := evalInt_cvt_s32_s64 hmul1 (by omega) (by omega)
      have hsum := evalInt_add64 (bas := .s) hlseBase_ev hcvt
      rw [emod_add_l] at hsum
      have hsh := evalInt_shl64_mod hsum (k := 2) (by decide)
      rw [emod_mul_l] at hsh
      have haddr := evalInt_add64 (bas := .s) hp160_e hsh
      rw [emod_add_r] at haddr
      rw [eval_of_evalInt (M := M₀) (pureAt_of_isPureInt (isPureInt_lseAddr s hs)) haddr]
      congr 1; congr 1; push_cast; ring
  -- 3. Evaluate O ops (`r < 8, c < 2`)
  have hTidDiv8_ev : evalInt venv M₀ tTidDiv8 = some ((t / 8 : ℕ) : ℤ) := by
    unfold tTidDiv8
    exact evalInt_shr_u32_ex 3 (by decide) htx_e (by omega)
  have hCol0_32_ev : evalInt venv M₀ tCol0 = some (((t % 8) * 8 : ℕ) : ℤ) := by
    unfold tCol0
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) = some ((t * 8 : ℕ) : ℤ) := by
      refine (evalInt_shl32_ex htx_e (k := 3) (by decide) (by omega) (by omega)).trans ?_
      congr 1
    refine (evalInt_and_b32_small hsh (by omega) 56 (by decide)).trans ?_
    congr 1
    have hband : (t * 8) &&& 56 = (t % 8) * 8 := by
      have : ∀ k : Fin 128, (k.val * 8) &&& 56 = (k.val % 8) * 8 := by decide
      exact this ⟨t, ht⟩
    exact_mod_cast hband
  have hCol0_64_ev : evalInt venv M₀ (.app1 (.cvt false .w32 false .w64 .w64) tCol0) = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 hCol0_32_ev (Int.natCast_nonneg _) (by omega)
  have hsb_mod : ∀ u : ℤ, u % 2 ^ 64 = signedBits .w64 u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hNonRow_ev : evalInt venv M₀ oNonRowBase =
      some (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 : ℕ) : ℤ)) % 2 ^ 64) := by
    unfold oNonRowBase
    have hcy64 := evalInt_cvt_u32_u64 hcy_e (Int.natCast_nonneg _) (by have := F.hB_lt; omega)
    have hcz64 := evalInt_cvt_u32_u64 hcz_e (Int.natCast_nonneg _) (by have := F.hH_lt; omega)
    have hm1 := evalInt_mulLo64_mod hp128_e hcy64
    have ha1 := evalInt_add64 (bas := .s) hm1 hCol0_64_ev
    rw [emod_add_l] at ha1
    have hm2 := evalInt_mulLo64_mod hp144_e hcz64
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    rw [emod_add_l, emod_add_r] at ha2
    refine ha2.trans ?_
    congr 1
    have hsb_diff : ∀ u : ℤ, ∃ k : ℤ, u = signedBits .w64 u + k * 2 ^ 64 := by
      intro u; dsimp [signedBits, Width.bits]
      split_ifs
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    rcases hsb_diff (paramInt L 128 .w64) with ⟨k128, hk128⟩
    rcases hsb_diff (paramInt L 144 .w64) with ⟨k144, hk144⟩
    have hmul : ((signedBits .w64 (paramInt L 128 .w64) + k128 * 2 ^ 64) * (cid.y : ℤ) +
        (((t % 8) * 8 : ℕ) : ℤ) +
        (signedBits .w64 (paramInt L 144 .w64) + k144 * 2 ^ 64) * (cid.z : ℤ)) =
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 : ℕ) : ℤ)) +
        (k128 * (cid.y : ℤ) + k144 * (cid.z : ℤ)) * 2 ^ 64 := by ring
    conv_lhs => rw [hk128, hk144, hmul, Int.add_mul_emod_self_right]
  have hRowBase64_ev : evalInt venv M₀ oRowBase64 = some ((cid.x * 128 + t / 8 : ℕ) : ℤ) := by
    unfold oRowBase64
    have hcx64 := evalInt_cvt_u32_u64 hcx_e (Int.natCast_nonneg _) (by omega)
    have hsh := evalInt_shl64_mod hcx64 (k := 7) (by decide)
    have hsh_ex : evalInt venv M₀ (.app2 (.shl ⟨.b, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 7)) =
        some ((cid.x * 128 : ℕ) : ℤ) := by
      refine hsh.trans ?_
      congr 1
      have h0 : 0 ≤ (cid.x : ℤ) * 2 ^ 7 := by positivity
      have hlt : (cid.x : ℤ) * 2 ^ 7 < 2 ^ 64 := by omega
      rw [Int.emod_eq_of_lt h0 hlt]
      exact (congrArg ((cid.x : ℤ) * ·) (by decide : (2 : ℤ) ^ 7 = ((128 : ℕ) : ℤ))).trans (Int.natCast_mul cid.x 128).symm
    have ht8_64 := evalInt_cvt_u32_u64 hTidDiv8_ev (Int.natCast_nonneg _) (by omega)
    refine (evalInt_or_b64 hsh_ex ht8_64 (by omega) (by omega)).trans ?_
    congr 1; exact_mod_cast nat_or_mul128 cid.x (t / 8) (by omega)
  have hp192_e : evalInt venv M₀ (.var (.param 192 .w32)) = some (sz.D : ℤ) := by
    rw [← F.hD_eq]; exact evalInt_var hp192
  have hsb136 : paramInt L 136 .w64 % 2 ^ 64 = signedBits .w64 (paramInt L 136 .w64) % 2 ^ 64 :=
    hsb_mod (paramInt L 136 .w64)
  refine ⟨hass, h_lse, fun r hr c hc => ?_⟩
  have hoLocal_ev : evalInt venv M₀ (oLocalRow r) = some ((t / 8 + 16 * r : ℕ) : ℤ) := by
    unfold oLocalRow
    split_ifs with hr0
    · subst hr0; simpa using hTidDiv8_ev
    · rw [evalInt_add32_ex hTidDiv8_ev (evalInt_const venv M₀ (16 * (r : ℤ))) (by omega) (by omega)]
      congr 1
  have hoGlobal_ev : evalInt venv M₀ (oGlobalRow r) = some ((cid.x * 128 + (t / 8 + 16 * r) : ℕ) : ℤ) := by
    unfold oGlobalRow
    split_ifs with hr0
    · subst hr0; simpa using hRowBase64_ev
    · have ha := evalInt_add64 (bas := .s) hRowBase64_ev (evalInt_const venv M₀ (16 * (r : ℤ)))
      rw [Int.emod_eq_of_lt (by positivity) (by omega)] at ha
      refine ha.trans ?_; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hcg
    have hcol_ev : evalInt venv M₀ (if c = 0 then
        .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt false .w32 false .w64 .w64) tCol0)
        else .app2 (.ibin .or ⟨.b, .w32⟩) tCol0 (.const 64)) = some (((t % 8) * 8 + 64 * c : ℕ) : ℤ) := by
      rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
      · simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
        have h64 := evalInt_cvt_u32_u64 hCol0_32_ev (Int.natCast_nonneg _) (by omega)
        exact evalInt_cvt_u64_u32 h64 (Int.natCast_nonneg _) (by omega)
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.mul_one]
        refine (evalInt_or_b32 hCol0_32_ev (evalInt_const venv M₀ 64) (by omega) (by decide)).trans ?_
        congr 1
        have hor : ((t % 8) * 8) ||| 64 = (t % 8) * 8 + 64 := by
          have : ∀ k : Fin 128, ((k.val % 8) * 8) ||| 64 = (k.val % 8) * 8 + 64 := by decide
          exact this ⟨t, ht⟩
        exact_mod_cast hor
    have hge := evalInt_pnot_ge_s32 hcol_ev hp192_e (by omega) (by omega)
      (by have := F.hD_lt; dsimp [toSigned, Width.bits]; split_ifs <;> omega)
    have hge' : evalInt venv M₀ (oColGuard c) =
        some (if (((t % 8) * 8 + 64 * c : ℕ) : ℤ) < (sz.D : ℤ) then 1 else 0) := by
      rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> exact hge
    have hpu : PureAt env (oColGuard c) := pureAt_of_isPureInt (isPureInt_oColGuard c hc)
    have he := eval_of_evalInt (M := M₀) hpu hge'
    by_contra hnot
    have hge_col : ¬ ((((t % 8) * 8 + 64 * c : ℕ) : ℤ) < (sz.D : ℤ)) := by omega
    simp only [hge_col, ↓reduceIte] at he
    exact hcg he
  · intro hguard
    have hge := evalInt_pnot_ge_s32 hoLocal_ev hRemQ_ev (by omega) (by omega)
      (by dsimp [toSigned, Width.bits]; split_ifs <;> omega)
    have hpu : PureAt env (oRowGuard r) :=
      PureAt.app1 rfl (PureAt.app2 rfl (fun _ _ h => nomatch h) (pureAt_of_isPureInt (isPureInt_oLocalRow r hr)) hRemQ_pure)
    have he := eval_of_evalInt (M := M₀) hpu hge
    by_contra hnot
    have hge_row : ¬ (((t / 8 + 16 * r : ℕ) : ℤ) < paramInt L 180 .w32 - (cid.x : ℤ) * 128) := by
      push_cast at hnot ⊢; omega
    simp only [hge_row, ↓reduceIte] at he
    exact hguard he
  · have hmR := evalInt_mulLo64_mod hoGlobal_ev hp136_e
    have hsum := evalInt_add64 (bas := .s) hNonRow_ev hmR
    rw [emod_add_l, emod_add_r] at hsum
    have hsum' : evalInt venv M₀ (oElemIdx r) =
        some (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
          ((cid.x * 128 + (t / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 : ℕ) : ℤ)) % 2 ^ 64) := by
      refine hsum.trans ?_
      congr 1
      conv_lhs =>
        rw [Int.add_emod, Int.mul_emod _ (paramInt L 136 .w64), hsb136, ← Int.mul_emod, ← Int.add_emod]
      congr 1; ring
    have hdbl := evalInt_add64 (bas := .s) hsum' hsum'
    rw [emod_add_l, emod_add_r] at hdbl
    have ha0 := evalInt_add64 (bas := .s) hp112_e hdbl
    rw [emod_add_r] at ha0
    have ha0' : evalInt venv M₀ (oAddr0 r) =
        some ((paramInt L 112 .w64 +
          ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           ((cid.x * 128 + (t / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
      refine ha0.trans ?_; congr 1; congr 1; ring
    rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · have hpu : PureAt env (oAddr r 0) := pureAt_of_isPureInt (isPureInt_oAddr r hr 0 (by decide))
      rw [eval_of_evalInt (M := M₀) hpu ha0']
      rfl
    · have ha1 := evalInt_add64 (bas := .b) ha0' (evalInt_const venv M₀ 128)
      rw [emod_add_l] at ha1
      have hpu : PureAt env (oAddr r 1) := pureAt_of_isPureInt (isPureInt_oAddr r hr 1 (by decide))
      rw [eval_of_evalInt (M := M₀) hpu ha1]
      congr 1; congr 1; push_cast; ring

/-! ## 6. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_fwd_kernel` (`sm100_ed948d0176`, SM100, `kHeadDim=128,
kBlockM=128, kBlockN=32, bf16, Is_even_MN=false, Is_even_K=false`):
For ANY fixed-length, non-swapped launch `L` satisfying `CudaLaunchFits memSpec L` where
`B * (Hk * G) * seqlen_q < 2^31` (preventing signed 32-bit `softmax_lse` offset overflow),
any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair` cell strictly straddling a
non-output address, EVERY multi-CTA `SGridStep*` reachable state `g` from
`SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hcuQ0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hcuK0 : MemRead.load L.param 232 .w64 = some (.int 0))
    (hlp0  : MemRead.load L.param 240 .w64 = some (.int 0))
    (hsuk0 : MemRead.load L.param 248 .w64 = some (.int 0))
    (hsw0  : MemRead.load L.param 465 .w8  = some (.int 0))
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 128)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * paramInt L 180 .w32 < 2 ^ 31)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have ⟨hvim₀, hidx32₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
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
      (assumes := fixedAssumes)
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have hxpos : 0 < L.nctaid.x := Nat.lt_of_le_of_lt (Nat.zero_le _) hcx_lt
        have F₀ := extract_pre_facts hC hcuQ0 hsw0 hxpos hpre₀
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
        have htid_lt : tid.val < 128 := hn ▸ tid.isLt
        have hntid_eq : L.ntid = some ⟨128, 1, 1⟩ := by
          have := hC.1; dsimp only [memSpec, MemSpec.of] at this; exact this
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcta_ntid : (L.cta c.val).ntid = some ⟨128, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgx; have := F₀.hlq_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgy; have := F₀.hB_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgz; have := F₀.hH_lt; omega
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
        have hp96  := mk_p "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp112 := mk_p "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp128 := mk_p "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp136 := mk_p "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp144 := mk_p "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp160 := mk_p "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp184 := mk_p "params.seqlen_k" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp188 := mk_p "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp212 := mk_p "params.total_q" 212 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp192 := mk_p "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 : env (.param 224 .w64) = some 0 := by dsimp only [env]; rw [hcuQ0]; simp [Width.bits]
        have hp232 : env (.param 232 .w64) = some 0 := by dsimp only [env]; rw [hcuK0]; simp [Width.bits]
        have hp240 : env (.param 240 .w64) = some 0 := by dsimp only [env]; rw [hlp0]; simp [Width.bits]
        have hp248 : env (.param 248 .w64) = some 0 := by dsimp only [env]; rw [hsuk0]; simp [Width.bits]
        have hp264 : env (.param 264 .w64) = some 0 := by dsimp only [env]; rw [F₀.hload_264]; simp [Width.bits]
        have hp464 : env (.param 464 .w8) = some 0 := by dsimp only [env]; rw [F₀.hload_464]; simp [Width.bits]
        have hp465 : env (.param 465 .w8) = some 0 := by dsimp only [env]; rw [hsw0]; simp [Width.bits]
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hidx32₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp112 hp128 hp136 hp144 hp160 hp180 hp184 hp188 hp212 hp192 hp224 hp232 hp240 hp248 hp264 hp464 hp465
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with ⟨s, hs, site, pcRest, rfl⟩ | ⟨r, hr, c, hc, site, pcRest, rfl⟩
        · intro hpc
          have hlse_ev₀ := hev₀.2.1 s hs
          refine ⟨by decide, _, hlse_ev₀.2, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine Or.inl ⟨rfl, fun sz s' i hpre => ?_⟩
          have F := extract_pre_facts hC hcuQ0 hsw0 hxpos hpre
          have ⟨hvim, hidx32⟩ := hpre_all sz s' i hpre
          have hev := eval_all_ops (M₀ := M₀) F hidx32 cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl hp96 hp112 hp128 hp136 hp144 hp160 hp180 hp184 hp188 hp212 hp192 hp224 hp232 hp240 hp248 hp264 hp464 hp465
          have hlse_ev := hev.2.1 s hs
          have hrowZ : ((cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) : ℕ) : ℤ) < paramInt L 180 .w32 :=
            hlse_ev.1 (hpc (lseGuard s) List.mem_cons_self)
          have hrow_lt : cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ := by
            have := F.hLq_eq ⟨cid.y, F.hgy ▸ hcy_lt⟩; omega
          have hoc := outputCell_lse (M₀ := M₀) F cid.y cid.z
            (cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s))
            (F.hgy ▸ hcy_lt) (F.hgz ▸ hcz_lt) hrow_lt
          have hmem := outputCell_inMem hvim hoc
          have heq := Option.some.inj (hlse_ev₀.2.symm.trans hlse_ev.2)
          have hmod : (paramInt L 160 .w64 +
              (((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
               ((cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 160 .w64 +
              (((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
               ((cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) : ℕ) : ℤ)) * 4 := by
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have hpZ_eq : ((((paramInt L 160 .w64 +
              (((cid.y : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
               ((cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat +
              0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 160 .w64 +
              (((cid.y : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
               ((cid.x * 128 + ((tid.val / 32) * 16 + (tid.val % 32) / 4 + lseDelta s) : ℕ) : ℤ)) * 4 := by
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [hpZ_eq]
        · intro hpc
          have ho_ev₀ := hev₀.2.2 r hr c hc
          refine ⟨by decide, _, ho_ev₀.2.2, fun j hj => ?_⟩
          refine Or.inr ⟨rfl, fun sz s i hpre k hk => ?_⟩
          have F := extract_pre_facts hC hcuQ0 hsw0 hxpos hpre
          have ⟨hvim, hidx32⟩ := hpre_all sz s i hpre
          have hev := eval_all_ops (M₀ := M₀) F hidx32 cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl hp96 hp112 hp128 hp136 hp144 hp160 hp180 hp184 hp188 hp212 hp192 hp224 hp232 hp240 hp248 hp264 hp464 hp465
          have ho_ev := hev.2.2 r hr c hc
          have hcol0_lt : (tid.val % 8) * 8 + 64 * c < sz.D :=
            ho_ev.1 (hpc (oColGuard c) List.mem_cons_self)
          have hrowZ : ((cid.x * 128 + (tid.val / 8 + 16 * r) : ℕ) : ℤ) < paramInt L 180 .w32 :=
            ho_ev.2.1 (hpc (oRowGuard r) (List.mem_cons_of_mem _ List.mem_cons_self))
          have hrow_lt : cid.x * 128 + (tid.val / 8 + 16 * r) < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ := by
            have := F.hLq_eq ⟨cid.y, F.hgy ▸ hcy_lt⟩; omega
          have hcol_lt : (tid.val % 8) * 8 + 64 * c + 4 * j + k < sz.D := by
            have h8 := F.hD_mod8; omega
          have hoc0 := outputCell_o (M₀ := M₀) F cid.y
            (cid.x * 128 + (tid.val / 8 + 16 * r)) cid.z ((tid.val % 8) * 8 + 64 * c)
            (F.hgy ▸ hcy_lt) hrow_lt (F.hgz ▸ hcz_lt) hcol0_lt
          have hoc := outputCell_o (M₀ := M₀) F cid.y
            (cid.x * 128 + (tid.val / 8 + 16 * r)) cid.z ((tid.val % 8) * 8 + 64 * c + 4 * j + k)
            (F.hgy ▸ hcy_lt) hrow_lt (F.hgz ▸ hcz_lt) hcol_lt
          have hmem0 := outputCell_inMem hvim hoc0
          have heq := Option.some.inj (ho_ev₀.2.2.symm.trans ho_ev.2.2)
          have hmod : (paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 128 + (tid.val / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + 64 * c : ℕ) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 128 + (tid.val / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + 64 * c : ℕ) : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hmem0
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have hpZ_eq : ((((paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 128 + (tid.val / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + 64 * c : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat +
              j * Width.w64.bytes + 2 * k : ℕ) : ℤ) =
              paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 128 + (tid.val / 8 + 16 * r) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + 64 * c + 4 * j + k : ℕ) : ℤ)) * 2 := by
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw64, Nat.cast_add, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
            push_cast; ring
          rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, hoc⟩
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀ 3 (by decide))
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have h2 : (b : ℤ) + 8 ≤ 2 ^ 64 := by have := hm.2; push_cast at this; omega
            have hm2 : b + 8 ≤ 2 ^ 64 := by exact_mod_cast h2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, hoc⟩
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀ 3 (by decide))
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have h2 : (b : ℤ) + 8 ≤ 2 ^ 64 := by have := hm.2; push_cast at this; omega
            have hm2 : b + 8 ≤ 2 ^ 64 := by exact_mod_cast h2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, hoc⟩
    · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hoc sz₀ s₀ i₀ hpre₀))
      have hw : Width.w32.bytes = 4 := rfl
      rw [hw] at hdisj ⊢
      rcases hdisj with h1 | h2
      · right; exact_mod_cast h1
      · left; exact_mod_cast h2
    · have h0 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 0 : ℕ) : ℤ) .w16 (Or.inl (hoc sz₀ s₀ i₀ hpre₀ 0 (by decide)))
      have h3 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 3 : ℕ) : ℤ) .w16 (Or.inl (hoc sz₀ s₀ i₀ hpre₀ 3 (by decide)))
      have hw16 : Width.w16.bytes = 2 := rfl
      have hw64 : Width.w64.bytes = 8 := rfl
      rw [hw16] at h0 h3; rw [hw64]
      by_cases hle : b + 8 ≤ a
      · exact Or.inl hle
      · have hleZ : ¬ ((b : ℤ) + 8 ≤ (a : ℤ)) := fun h => hle (by exact_mod_cast h)
        right
        rcases h3 with h3a | h3b
        · rcases h0 with h0a | h0b
          · exact_mod_cast (show (a : ℤ) + 8 ≤ (b : ℤ) by push_cast at h0a; omega)
          · exfalso; push_cast at h0b h3a; omega
        · exfalso; push_cast at h3b; omega
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_fwd_kernel.sm100_ed948d0176.Concrete
