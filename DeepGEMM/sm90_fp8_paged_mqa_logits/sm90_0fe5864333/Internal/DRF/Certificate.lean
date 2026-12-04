import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.DRF.Summary
import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.DLF.Certificate

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `HB`, zero `DRF`, zero SMT,
zero `sorryAx`, zero `native_decide`) Data-Race-Freedom & DRF-SC certificate for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`).

Proves `summary.TrackedDRFUnderRV memSpec params binding SafePagedMqaDlfRun` over the exact
`RunVal`-evaluated PTX synchronization model `summary.sync.syncModelRV L cid M₀ rv` (with genuine
runtime `Var.ctaTrips 343` / `Var.ctaTrips 183` and faithful 32-lane warp barriers) by:
1. Reusing `DLF.paged_mqa_dlf_plan_match` (since `DRF.summary.sync = DLF.summary := rfl`) so all
   six `SyncModel` conditions and `TrackedSharedDRFWithPlanRV` share the exact same certified
   `SyncPlan P` transported from `mqaPlan T qCh`.
2. Establishing tagged event correspondence on `allEvaluatedThreadsTaggedRV` via `List.Forall₂`
   pattern matching (`TagActPat`) against `allThreadsR T qCh` for math warps, TMA0 leader,
   TMA1..3 leaders, and all spawned TMA copy threads.
3. Proving the lazy-`selp` recurrence of carried register `(343, 3, 1014)` (`curQStage qCh k`) and
   classifying all 136 shared-memory accesses into 10 disjoint `(SmemRegion, stage)` slots,
   discharging cross-slot pairs by `DisjointMod 4294967296` and same-slot pairs by 1-hop / 2-hop
   `SyncModel.Before` witnesses (`syncBeforeWithPlanRV_of_tagged_one_hop` / `two_hops`).
4. Discharging `GlobalOneWriterUnderRV` directly from `WritesPlacedRV` (sole unbuffered fp32 output
   view `logits`, uniform `span = 1, bytes = 4`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.MqaPipe
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
open _ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_
open DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Structural (SafePagedMqaLaunch)
open DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DLF

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DRF

/-- Exact definitional identity between the DRF summary's sync component and the DLF summary. -/
theorem drf_sync_eq :
    DRF.summary.sync = DLF.summary := rfl

/-! ## 1. Pure List, Program-Position, `curQIdx`, and `SmemRegion` Combinatorics -/

private theorem programPosLt_loop2 {a b₁ b₂ k₁ k₂ : Nat}
    (h : k₁ < k₂ ∨ (k₁ = k₂ ∧ b₁ < b₂)) :
    ProgramPosLt [a, b₁] [(0, k₁)] [a, b₂] [(0, k₂)] := by
  unfold ProgramPosLt programPosCmp
  simp only [Nat.lt_irrefl, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
  rcases h with hlt | ⟨rfl, hb⟩
  · simp [hlt]
  · simp [Nat.lt_irrefl, programPosCmp, hb]

private theorem programPosLe_loop2 {a b₁ b₂ k₁ k₂ : Nat}
    (h : k₁ < k₂ ∨ (k₁ = k₂ ∧ b₁ ≤ b₂)) :
    ProgramPosLe [a, b₁] [(0, k₁)] [a, b₂] [(0, k₂)] := by
  unfold ProgramPosLe
  rcases h with hlt | ⟨rfl, hb⟩
  · exact Or.inl (programPosLt_loop2 (Or.inl hlt))
  · rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · right; unfold programPosCmp; simp [programPosCmp]
    · exact Or.inl (programPosLt_loop2 (Or.inr ⟨rfl, hlt⟩))

private theorem flatMap_range_len_eq {α β : Type} (T : Nat) (f : Nat → List α) (g : Nat → List β)
    (hlen : ∀ k < T, (f k).length = (g k).length) :
    ((List.range T).flatMap f).length = ((List.range T).flatMap g).length := by
  induction T with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    rw [ih (fun k hk => hlen k (by omega)), hlen n (by omega)]

private theorem flatMap_range_sum_eq {α β : Type} (k : Nat) (f : Nat → List α) (g : Nat → List β)
    (hlen : ∀ m < k, (f m).length = (g m).length) :
    ((List.range k).map (fun m => (f m).length)).sum =
      ((List.range k).map (fun m => (g m).length)).sum := by
  congr 1
  apply List.map_congr_left
  intro m hm
  exact hlen m (List.mem_range.mp hm)

private theorem flatMap_range_getElem?_at {α : Type} (T : Nat) (f : Nat → List α)
    {k j : Nat} (hk : k < T) (hj : j < (f k).length) :
    ((List.range T).flatMap f)[((List.range k).map (fun m => (f m).length)).sum + j]? = (f k)[j]? := by
  induction T with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hkn : k < n
    · have hlt : ((List.range k).map (fun m => (f m).length)).sum + j < ((List.range n).flatMap f).length := by
        have h1 : ((List.range k).map (fun m => (f m).length)).sum + (f k).length ≤
            ((List.range n).map (fun m => (f m).length)).sum := by
          have hsub : List.range n = List.range (k + 1) ++ (List.range (n - (k + 1))).map (fun d => k + 1 + d) := by
            conv_lhs => rw [show n = (k + 1) + (n - (k + 1)) by omega, List.range_add]
          rw [hsub, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          omega
        rw [List.length_flatMap]; omega
      rw [List.getElem?_append_left hlt]
      exact ih hkn
    · have hkeq : k = n := by omega
      subst hkeq
      have hlen : ((List.range k).flatMap f).length = ((List.range k).map (fun m => (f m).length)).sum :=
        List.length_flatMap
      rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

private theorem flatMap_range_idx_lt {α : Type} (f : Nat → List α)
    {k₁ k₂ j₁ j₂ : Nat} (hk : k₁ < k₂) (hj₁ : j₁ < (f k₁).length) :
    ((List.range k₁).map (fun m => (f m).length)).sum + j₁ <
      ((List.range k₂).map (fun m => (f m).length)).sum + j₂ := by
  have hsub : List.range k₂ = List.range (k₁ + 1) ++ (List.range (k₂ - (k₁ + 1))).map (fun d => k₁ + 1 + d) := by
    conv_lhs => rw [show k₂ = (k₁ + 1) + (k₂ - (k₁ + 1)) by omega, List.range_add]
  rw [hsub, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  omega

private theorem toArray_getElem? {α : Type} (l : List α) (n : Nat) :
    l.toArray[n]? = l[n]? := by
  by_cases h : n < l.length <;> simp [h]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private theorem forall₂_getElem?_of_left {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs)
    {i : Nat} {a : α} (ha : as[i]? = some a) :
    ∃ b, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha; exact ⟨_, rfl, hr⟩
    | succ i => exact ih ha

private theorem forall₂_flatMap_range {α β : Type} {R : α → β → Prop}
    (T : Nat) (f : Nat → List α) (g : Nat → List β)
    (h : ∀ k < T, List.Forall₂ R (f k) (g k)) :
    List.Forall₂ R ((List.range T).flatMap f) ((List.range T).flatMap g) := by
  induction T with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact forall₂_append (ih (fun k hk => h k (by omega))) (h n (by omega))

/-- Current Q-request index consumed at iteration `k`: `qCount qCh k` on Q-change iterations,
and `qCount qCh k - 1` on subsequent KV-split iterations of the same Q-request. -/
def curQIdx (qCh : Nat → Bool) (k : Nat) : Nat :=
  if qCh k then qCount qCh k else qCount qCh k - 1

/-- Current 3-stage Q SMEM ring index (`curQIdx qCh k % 3`). -/
def curQStage (qCh : Nat → Bool) (k : Nat) : Nat :=
  curQIdx qCh k % 3

private theorem curQIdx_lt {qCh : Nat → Bool} {T k : Nat} (hq0 : qCh 0 = true) (hk : k < T) :
    curQIdx qCh k < qCount qCh T := by
  unfold curQIdx
  cases hqk : qCh k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < qCount qCh k := by
      cases k with
      | zero => rw [hq0] at hqk; cases hqk
      | succ k' => exact qCount_lt_of_qCh (Nat.zero_lt_succ k') hq0
    have hmono := qCount_mono qCh (Nat.le_of_lt hk)
    omega
  · simp only [↓reduceIte]
    exact qCount_lt_of_qCh hk hqk

private theorem qIterOf_curQIdx_le {qCh : Nat → Bool} {T k : Nat} (hq0 : qCh 0 = true) (hk : k < T) :
    qIterOf qCh T (curQIdx qCh k) ≤ k := by
  have hm := curQIdx_lt hq0 hk
  set m := curQIdx qCh k
  obtain ⟨_, hq', hc'⟩ := qIterOf_spec hm
  cases hqk : qCh k
  · have hm_eq : m = qCount qCh k - 1 := by simp [m, curQIdx, hqk]
    have hpos : 0 < qCount qCh k := by
      cases k with
      | zero => rw [hq0] at hqk; cases hqk
      | succ k' => exact qCount_lt_of_qCh (Nat.zero_lt_succ k') hq0
    by_contra hgt
    have hle : k ≤ qIterOf qCh T m := by omega
    have hmono := qCount_mono qCh hle
    omega
  · have hm_eq : m = qCount qCh k := by simp [m, curQIdx, hqk]
    have heq := qCount_inj_of_qCh hq' hqk (hc'.trans hm_eq)
    omega

private theorem lt_qIterOf_curQIdx_succ {qCh : Nat → Bool} {T k : Nat} (hq0 : qCh 0 = true)
    (hk : k < T) (hm1 : curQIdx qCh k + 1 < qCount qCh T) :
    k < qIterOf qCh T (curQIdx qCh k + 1) := by
  set m := curQIdx qCh k
  obtain ⟨_, hq', hc'⟩ := qIterOf_spec hm1
  cases hqk : qCh k
  · have hm_eq : m = qCount qCh k - 1 := by simp [m, curQIdx, hqk]
    have hpos : 0 < qCount qCh k := by
      cases k with
      | zero => rw [hq0] at hqk; cases hqk
      | succ k' => exact qCount_lt_of_qCh (Nat.zero_lt_succ k') hq0
    by_contra hle
    have hge : qIterOf qCh T (m + 1) ≤ k := by omega
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hqk] at hq'; cases hq'
    · have := qCount_lt_of_qCh hlt hq'; omega
  · have hm_eq : m = qCount qCh k := by simp [m, curQIdx, hqk]
    by_contra hle
    have hge : qIterOf qCh T (m + 1) ≤ k := by omega
    have := qCount_mono qCh hge
    omega

private theorem curQIdx_succ_of_false {qCh : Nat → Bool} {k : Nat} (hq0 : qCh 0 = true)
    (hqk1 : qCh (k + 1) = false) :
    curQIdx qCh (k + 1) = curQIdx qCh k := by
  unfold curQIdx
  simp only [hqk1, Bool.false_eq_true, ↓reduceIte, qCount]
  cases hqk : qCh k
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · simp only [↓reduceIte]; omega

/-- Disjoint shared-memory region families in `sm90_fp8_paged_mqa_logits`. -/
private inductive SmemRegion where
  | q
  | w
  | kv (g : Nat)
  | kvs (g : Nat)
  deriving DecidableEq

/-- Exact `[lo, hi)` byte interval of `(region, stage)` inside `[0, 143360)`. -/
private def regionBounds : SmemRegion → Nat → Nat × Nat
  | .q, s => (s * 8192, s * 8192 + 8192)
  | .w, s => (24576 + s * 1024, 24576 + s * 1024 + 256)
  | .kv g, s => (28672 * (g + 1) + s * 8192, 28672 * (g + 1) + s * 8192 + 8192)
  | .kvs g, s => (53248 + 28672 * g + s * 1024, 53248 + 28672 * g + s * 1024 + 256)

private def regionValid : SmemRegion → Prop
  | .q | .w => True
  | .kv g | .kvs g => g < 4

private theorem disjointMod_of_bounds {a₁ a₂ : ℤ} {b₁ b₂ lo₁ hi₁ lo₂ hi₂ : Nat}
    (hb1 : 0 < b₁) (hb2 : 0 < b₂)
    (h1lo : (lo₁ : ℤ) ≤ a₁) (h1hi : a₁ + b₁ ≤ hi₁)
    (h2lo : (lo₂ : ℤ) ≤ a₂) (h2hi : a₂ + b₂ ≤ hi₂)
    (hhi1 : hi₁ ≤ 200000) (hhi2 : hi₂ ≤ 200000)
    (hdisj : hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  unfold DisjointMod
  omega

private theorem regionBounds_disjointMod {r₁ r₂ : SmemRegion} {s₁ s₂ b₁ b₂ : Nat} {a₁ a₂ : ℤ}
    (hb1 : 0 < b₁) (hb2 : 0 < b₂)
    (hv₁ : regionValid r₁) (hv₂ : regionValid r₂) (hs₁ : s₁ < 3) (hs₂ : s₂ < 3)
    (hne : (r₁, s₁) ≠ (r₂, s₂))
    (h1lo : ((regionBounds r₁ s₁).1 : ℤ) ≤ a₁) (h1hi : a₁ + b₁ ≤ (regionBounds r₁ s₁).2)
    (h2lo : ((regionBounds r₂ s₂).1 : ℤ) ≤ a₂) (h2hi : a₂ + b₂ ≤ (regionBounds r₂ s₂).2) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  apply disjointMod_of_bounds hb1 hb2 h1lo h1hi h2lo h2hi
  · cases r₁ <;> simp only [regionValid, regionBounds] at hv₁ ⊢ <;> omega
  · cases r₂ <;> simp only [regionValid, regionBounds] at hv₂ ⊢ <;> omega
  · cases r₁ with
    | q =>
      cases r₂ with
      | q =>
        have hns : s₁ ≠ s₂ := fun h => hne (by simp [h])
        simp only [regionBounds]; omega
      | w => simp only [regionBounds]; omega
      | kv g₂ => simp only [regionValid, regionBounds] at hv₂ ⊢; omega
      | kvs g₂ => simp only [regionValid, regionBounds] at hv₂ ⊢; omega
    | w =>
      cases r₂ with
      | q => simp only [regionBounds]; omega
      | w =>
        have hns : s₁ ≠ s₂ := fun h => hne (by simp [h])
        simp only [regionBounds]; omega
      | kv g₂ => simp only [regionValid, regionBounds] at hv₂ ⊢; omega
      | kvs g₂ => simp only [regionValid, regionBounds] at hv₂ ⊢; omega
    | kv g₁ =>
      cases r₂ with
      | q => simp only [regionValid, regionBounds] at hv₁ ⊢; omega
      | w => simp only [regionValid, regionBounds] at hv₁ ⊢; omega
      | kv g₂ =>
        simp only [regionValid, regionBounds] at hv₁ hv₂ ⊢
        by_cases hg : g₁ = g₂
        · subst hg
          have hns : s₁ ≠ s₂ := fun h => hne (by simp [h])
          omega
        · omega
      | kvs g₂ =>
        simp only [regionValid, regionBounds] at hv₁ hv₂ ⊢
        by_cases hg : g₁ ≤ g₂ <;> omega
    | kvs g₁ =>
      cases r₂ with
      | q => simp only [regionValid, regionBounds] at hv₁ ⊢; omega
      | w => simp only [regionValid, regionBounds] at hv₁ ⊢; omega
      | kv g₂ =>
        simp only [regionValid, regionBounds] at hv₁ hv₂ ⊢
        by_cases hg : g₁ < g₂ <;> omega
      | kvs g₂ =>
        simp only [regionValid, regionBounds] at hv₁ hv₂ ⊢
        by_cases hg : g₁ = g₂
        · subst hg
          have hns : s₁ ≠ s₂ := fun h => hne (by simp [h])
          omega
        · omega

/-! ## 2. Exact `SymTerm` Abbreviations from `DRF/Summary.lean` -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8))
private def t1 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t0) (SymTerm.const 8)
private def t3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t0) (SymTerm.const 4))) (SymTerm.const 2)
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t2) (SymTerm.const 4))) (SymTerm.const 2)
private def t6 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t1) (t3)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t4) (t5))
private def t7 : SymTerm := SymTerm.app1 (Fn1.pnot) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w64) (Width.w64)) (SymTerm.var (Var.ctaTrips 343))) (SymTerm.const 1))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t8) (SymTerm.const 1)
private def t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (t8) (SymTerm.const 18446744073709551614)
private def t11 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1011) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1010) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (t11)
private def t13 : SymTerm := SymTerm.app1 (Fn1.pnot) (t12)
private def t14 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 0)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 4294967295)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t16) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t18 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t16) (t17)) (SymTerm.const 3)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 0))
private def t20 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1010) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))) (SymTerm.app2 (Fn2.carried 343 3 1011) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))))
private def t21 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t21) (SymTerm.const 0)))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t21) (SymTerm.const 4294967295)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t25 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t23) (t24)) (SymTerm.const 3)
private def t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 0))
private def t27 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 8))
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 8))
private def t30 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t29)
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 16))
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 16))
private def t33 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t32)
private def t34 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 2863311531)) (SymTerm.const 33)
private def t35 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (t34)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.const 3))
private def t37 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 3)
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 0))
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t35) (SymTerm.const 1)
private def t40 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t41 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t42 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t41) (SymTerm.const 1)) (SymTerm.const 1))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t21) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t44 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t21) (t43)) (SymTerm.const 3)
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 0))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t46 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t45) (SymTerm.const 0)
private def t47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 8))
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 8))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t49 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t48) (SymTerm.const 0)
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 16))
private def t51 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 16))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t52 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t51) (SymTerm.const 0)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t54 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t53) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 3))
private def t56 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 3)
private def t57 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 0)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t54) (SymTerm.const 1)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t61 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t62 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t60) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t61)) (SymTerm.const 1) (SymTerm.const 0)))
private def t63 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t62) (SymTerm.const 0)
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 8)
private def t65 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t60) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t61)) (SymTerm.const 1) (SymTerm.const 0)))
private def t66 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t65) (SymTerm.const 0)
private def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 16)
private def t68 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (t60)
private def t69 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (t68) (SymTerm.const 0)
private def t70 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.app3 (Fn3.selp) (t40) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 1)
private def t72 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.const 1) (SymTerm.const 0))
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w64) (Width.w64)) (SymTerm.var (Var.ctaTrips 183))) (SymTerm.const 1))
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t73) (SymTerm.const 1)
private def t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (t73) (SymTerm.const 18446744073709551614)
private def t76 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (t76)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t76) (SymTerm.const 1)
private def t79 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 0)
private def t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t78) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t78) (t3)) (t79))
private def t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t77)) (SymTerm.app1 (Fn1.pnot) (t80))
private def t82 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t83 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t82) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t83) (SymTerm.const 3))
private def t85 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t84) (SymTerm.const 3)
private def t86 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t81) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t85) (SymTerm.const 0))
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t83)) (SymTerm.const 1)
private def t88 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t89 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t88)) (SymTerm.const 1)) (SymTerm.const 1))
private def t90 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t90) (SymTerm.const 1)
private def t92 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))) (t90))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t91) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t91) (t3)) (t79))))
private def t93 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t93) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t95 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t93) (t94)) (SymTerm.const 3)
private def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t92) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.const 0))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t89) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t96) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t81) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t85) (SymTerm.const 8))
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t92) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.const 8))
private def t100 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t89) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t99) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t101 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t81) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t85) (SymTerm.const 16))
private def t102 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t92) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.const 16))
private def t103 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t89) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t102) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t104 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 67108864) (SymTerm.var (Var.iter 0))
private def t105 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 237568) (SymTerm.var (Var.tid))) (t104)
private def t106 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t72) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t96))
private def t107 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t99)
private def t108 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t102)
private def t109 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 241664) (SymTerm.var (Var.tid))) (t104)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t54)) (SymTerm.const 1)
private def t111 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t62) (SymTerm.const 1)) (SymTerm.const 0)
private def t112 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t65) (SymTerm.const 1)) (SymTerm.const 0)
private def t113 : SymTerm := SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t68) (SymTerm.const 1)) (SymTerm.const 0)
private def t114 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 291840) (SymTerm.var (Var.tid))) (t104)
private def t115 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 295936) (SymTerm.var (Var.tid))) (t104)
private def t116 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t74) (SymTerm.const 0)
private def t117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t74) (SymTerm.const 3)
private def t118 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t74) (SymTerm.const 3)
private def t119 : SymTerm := SymTerm.app3 (Fn3.selp) (t72) (SymTerm.app3 (Fn3.selp) (t116) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t117) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t118)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t120 : SymTerm := SymTerm.app3 (Fn3.selp) (t72) (SymTerm.app3 (Fn3.selp) (t116) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t117) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t118)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t121 : SymTerm := SymTerm.app3 (Fn3.selp) (t72) (SymTerm.app3 (Fn3.selp) (t116) (SymTerm.const 0) (t117)) (SymTerm.const 0)
private def t122 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t9) (SymTerm.const 0)
private def t123 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t9) (SymTerm.const 3)
private def t124 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t9) (SymTerm.const 3)
private def t125 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t122) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t123) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t124)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t126 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t122) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t123) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t124)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t127 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t122) (SymTerm.const 0) (t123)) (SymTerm.const 0)
private def t128 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t129 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t128) (SymTerm.const 16)
private def t130 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 16)
private def t131 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t129) (t130)
private def t132 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (t13)) (t131)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 10)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t133) (SymTerm.const 1)) (SymTerm.const 6)) (SymTerm.const 2))
private def t135 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24576)))
private def t136 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24580)))
private def t137 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24608)))
private def t138 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24612)))
private def t139 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24640)))
private def t140 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24644)))
private def t141 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24672)))
private def t142 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24676)))
private def t143 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24704)))
private def t144 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24708)))
private def t145 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24736)))
private def t146 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24740)))
private def t147 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24768)))
private def t148 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24772)))
private def t149 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24800)))
private def t150 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t134) (SymTerm.const 24804)))
private def t151 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (t131)
private def t152 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 13)
private def t153 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 5)
private def t154 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t153) (SymTerm.const 4294966784)) (SymTerm.const 5)
private def t155 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t153) (SymTerm.const 511)) (t154) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 2))
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t155) (SymTerm.const 28672)
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t156) (SymTerm.const 28672)
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t152) (t157)
private def t159 : SymTerm := SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t158) (SymTerm.const 4)) (SymTerm.const 16383))) (SymTerm.const 4611686293305294848))
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t159) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t161 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1014) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t162 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t12) (t161) (t36)) (SymTerm.const 13)
private def t163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t162) (SymTerm.const 4)) (SymTerm.const 16320))) (SymTerm.const 4611686293305294848)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (t163)) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t165 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t158) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 16383))) (SymTerm.const 4611686293305294848)
private def t166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (t165)) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t167 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t162) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 16382))
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t167) (SymTerm.const 4611686293305294848))) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t158) (SymTerm.const 64)) (SymTerm.const 4)) (SymTerm.const 16383))) (SymTerm.const 4611686293305294848)
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (t169)) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t171 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t162) (SymTerm.const 64)) (SymTerm.const 4)) (SymTerm.const 16380))
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t171) (SymTerm.const 4611686293305294848))) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t158) (SymTerm.const 96)) (SymTerm.const 4)) (SymTerm.const 16383))) (SymTerm.const 4611686293305294848)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (t173)) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t175 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t162) (SymTerm.const 96)) (SymTerm.const 4)) (SymTerm.const 16382))
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t175) (SymTerm.const 4611686293305294848))) (SymTerm.const 16383)) (SymTerm.const 4)) (SymTerm.const 4294967168)
private def t177 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 10)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t156) (t177)) (SymTerm.const 53248)
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t128) (SymTerm.const 4)) (SymTerm.const 48)
private def t180 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t133) (SymTerm.const 2)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t179) (t180)
private def t182 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t178) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t181) (SymTerm.const 2))))
private def t183 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t178) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t181) (SymTerm.const 8)) (SymTerm.const 2))))
private def t184 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)) (SymTerm.const 0))
private def t185 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t129)) (t184)
private def t186 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (t185)
private def t187 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (t81)) (t185)
private def t188 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t187) (t86)
private def t189 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t84) (SymTerm.const 13)
private def t190 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t187) (t98)
private def t191 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t187) (t101)
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t84) (SymTerm.const 10)) (SymTerm.const 24576)
private def t193 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t186) (t57)
private def t194 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t154) (SymTerm.const 28672)
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t152) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t194) (SymTerm.const 28672))
private def t196 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t186) (t64)
private def t197 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t186) (t67)
private def t198 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t194) (SymTerm.const 53248)) (t177)
private def t199 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t129) (SymTerm.app1 (Fn1.pnot) (t130))) (t184)
private def t200 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t157)) (SymTerm.const 27648))
private def t201 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t199) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 84992)))
private def t202 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t201) (t57)
private def t203 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t201) (t64)
private def t204 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t201) (t67)
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t156) (SymTerm.const 53248)) (t177)
private def t206 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t199) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 113664)))
private def t207 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t206) (t57)
private def t208 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t206) (t64)
private def t209 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t206) (t67)
private def t210 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t199) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 142336)))
private def t211 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t210) (t57)
private def t212 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t210) (t64)
private def t213 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t210) (t67)

/-! ## 3. Arithmetic Evaluators & Carried Fold `(343, 3, 1014)` Recurrence -/

section DRFCert
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evW_rem_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy0 : 0 < y) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) =
      some (.int (x % y : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, false_and, or_false]
  have h1 : (x : ℤ) % 2 ^ 32 = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (y : ℤ) % 2 ^ 32 = y := Int.emod_eq_of_lt (by omega) (by omega)
  have hne : ¬((y : ℤ) = 0) := by omega
  have htmod : Int.tmod (x : ℤ) (y : ℤ) = (x % y : ℕ) := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.natCast_emod]
  have hlt : ((x % y : ℕ) : ℤ) < 2 ^ 32 := by have := Nat.mod_lt x hy0; omega
  simp only [h1, h2, hne, ↓reduceIte, reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq, htmod]
  exact Int.emod_eq_of_lt (by omega) hlt

private theorem bitsOf_ityRead_nat (bas : Basic) (w : Width) (x : ℕ) (hx : x < 2 ^ w.bits) :
    bitsOf w (ITy.read ⟨bas, w⟩ (x : ℤ)) = x := by
  unfold bitsOf ITy.read
  have hmod : (x : ℤ) % 2 ^ w.bits = x := Int.emod_eq_of_lt (Int.natCast_nonneg x) (by exact_mod_cast hx)
  split_ifs
  · unfold toSigned
    dsimp only
    split_ifs with hs
    · have hsub : ((x : ℤ) - 2 ^ w.bits) % 2 ^ w.bits = x := by
        rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, hmod]
      rw [hsub]; exact Int.toNat_natCast x
    · rw [hmod]; exact Int.toNat_natCast x
  · rw [hmod]; exact Int.toNat_natCast x

private theorem evW_and_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .and ⟨bas, .w32⟩) a b) =
      some (.int (x &&& y : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [bitsOf_ityRead_nat bas .w32 x (by simpa [Width.bits] using hx),
      bitsOf_ityRead_nat bas .w32 y (by simpa [Width.bits] using hy)]
  have hlt : x &&& y < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hx
  simp only [Width.bits]; omega

private theorem evW_or_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .or ⟨bas, .w32⟩) a b) =
      some (.int (x ||| y : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [bitsOf_ityRead_nat bas .w32 x (by simpa [Width.bits] using hx),
      bitsOf_ityRead_nat bas .w32 y (by simpa [Width.bits] using hy)]
  have hlt : x ||| y < 2 ^ 32 := Nat.or_lt_two_pow hx hy
  simp only [Width.bits]; omega

private theorem evW_or_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .or ⟨bas, .w64⟩) a b) =
      some (.int (x ||| y : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [bitsOf_ityRead_nat bas .w64 x (by simpa [Width.bits] using hx),
      bitsOf_ityRead_nat bas .w64 y (by simpa [Width.bits] using hy)]
  have hlt : x ||| y < 2 ^ 64 := Nat.or_lt_two_pow hx hy
  simp only [Width.bits]; omega

private theorem evW_lo_b64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.lo .b64) a) =
      some (.int (x % 2 ^ 32 : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  change (x : ℤ) % 2 ^ 32 = ((x % 2 ^ 32 : ℕ) : ℤ)
  omega

private theorem evW_cvt_u32_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, Bool.false_and, false_and, ↓reduceIte, Fn1.eval,
    Width.bits, toSigned, Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

private theorem evW_cvtData_u32_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w64) (.int false .w32) .w64 .w32) a) = some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some]
  have hrun : Fn1.evalVal M₀ (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w64) (.int false .w32) .w64 .w32) (.int x) =
      Scratch.run (.cvt none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w64) (.int false .w32) .w64 .w32 ⟨0⟩ (Scratch.r 1))
        (.bits .w64) 0 [.int x] := rfl
  rw [hrun]
  have hchop : Val.chop (𝕜 := 𝕜) .w32 .w32 (.int x) = some (.int x) := by
    simp [Val.chop, Width.halves, Width.bits]
  have hwiden : ITy.widen ⟨.u, .w64⟩ .w64 (Val.int (𝕜 := 𝕜) ((x : ℤ) % 2 ^ 64)) =
      some (.int ((x : ℤ) % 2 ^ 64)) := by
    simp [ITy.widen, Width.bits]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, withSome, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, hchop, Val.bits?, CTy.width, CTy.ity,
    Width.bits, Bool.false_eq_true, hwiden, upd, Option.bind_some, Option.some.injEq, Val.int.injEq]
  omega

private theorem evW_setp_gt_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) a b) =
      some (.int (if y < x then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : y < x <;> simp [h] <;> omega

private theorem evW_setp_eq_b64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.b, .w64⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x = y <;> simp [h]

private theorem evW_shl_u32_u {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hs : s < 32) (hlt : x * 2 ^ s < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shl ⟨.u, .w32⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x * 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  have hclamp : min (OfNat.ofNat s : ℤ).toNat 32 = s := by
    change min (s : ℤ).toNat 32 = s; omega
  rw [hclamp, show (x : ℤ) * (2 : ℤ) ^ s = ((x * 2 ^ s : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_setp_eq_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.u, .w32⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x = y <;> simp [h]

private theorem evW_mod3_raw {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 31) :
    let q3 := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64))
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) a (SymTerm.const 2863311531))
        (SymTerm.const 33))
    let rem3 := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) a
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) q3 (SymTerm.const 3))
    DlfSummary.evalValWith onC allowR env M₀ q3 = some (.int (x / 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ rem3 = some (.int (x % 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) rem3 (SymTerm.const 3)) =
      some (.int ((x % 3) * 8 : ℕ)) := by
  have h := evW_mod3_shl3 ha hx
  have hmul3 := evW_mulLo_u32 (bas := .s) h.1 (evW_const 3) (by omega)
  have hsub := evW_sub_u32 (bas := .s) ha hmul3 (by omega) (by omega)
  have hrem : x - x / 3 * 3 = x % 3 := by omega
  rw [hrem] at hsub
  exact ⟨h.1, hsub, h.2⟩

private theorem evW_mod3_raw_cvt {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 31) :
    let q3 := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32))
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) a (SymTerm.const 2863311531))
        (SymTerm.const 33))
    let rem3 := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) a
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) q3 (SymTerm.const 3))
    DlfSummary.evalValWith onC allowR env M₀ q3 = some (.int (x / 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ rem3 = some (.int (x % 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) rem3 (SymTerm.const 3)) =
      some (.int ((x % 3) * 8 : ℕ)) := by
  have h := evW_mod3_shl3_cvt ha hx
  have hmul3 := evW_mulLo_u32 (bas := .s) h.1 (evW_const 3) (by omega)
  have hsub := evW_sub_u32 (bas := .s) ha hmul3 (by omega) (by omega)
  have hrem : x - x / 3 * 3 = x % 3 := by omega
  rw [hrem] at hsub
  exact ⟨h.1, hsub, h.2⟩

private theorem evW_sched_drf_base {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    DlfSummary.evalValWith onC allowR env M₀ t1 = some (.int sq) ∧
    DlfSummary.evalValWith onC allowR env M₀ t3 = some (.int eq) ∧
    DlfSummary.evalValWith onC allowR env M₀ t4 = some (.int (ssp * 4 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t5 = some (.int (esp * 4 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t7 = some (.int (if 0 < T then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t72 = some (.int (if 0 < T then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t79 = some (.int (if esp = 0 then 1 else 0)) := by
  have hb := dlf_sched_bounds F hSafe s
  dsimp only at hb
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hS_lt : sz.S < 2 ^ 30 := hSafe.2.2.2.2.1
  have hs_lt : s.val < 2 ^ 30 := Nat.lt_trans s.isLt hS_lt
  have hsq_lt : toNat0 (i.schedule_meta s.castSucc 0) < 2 ^ 31 := by omega
  have heq_lt : toNat0 (i.schedule_meta s.succ 0) < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
  have hssp_lt : toNat0 (i.schedule_meta s.castSucc 1) * 4 < 2 ^ 31 := by omega
  have hesp_lt : toNat0 (i.schedule_meta s.succ 1) * 4 < 2 ^ 31 := by omega
  obtain ⟨hc00, hb00, _⟩ := F.hSchedCell s.castSucc 0
  obtain ⟨hc01, hb01, _⟩ := F.hSchedCell s.castSucc 1
  obtain ⟨hc10, hb10, _⟩ := F.hSchedCell s.succ 0
  obtain ⟨hc11, hb11, _⟩ := F.hSchedCell s.succ 1
  simp only [Fin.val_castSucc, Fin.val_succ] at hc00 hb00 hc01 hb01 hc10 hb10 hc11 hb11
  have hmul : DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 8)) = some (.int (s.val * 8 : ℕ)) :=
    evW_mulWide_u32 (by simp [DlfSummary.evalValWith, hcx]) (evW_const 8) (by omega) (by decide)
  have hp48e : DlfSummary.evalValWith onC allowR env M₀ (.var (.param 48 .w64)) = some (.int (pBase L 48 : ℕ)) := by
    simp [DlfSummary.evalValWith, hp48]
  have ht0 : DlfSummary.evalValWith onC allowR env M₀ t0 = some (.int (pBase L 48 + (s.val * 2 + 0) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .s) hp48e hmul (by omega)
    rw [show pBase L 48 + s.val * 8 = pBase L 48 + (s.val * 2 + 0) * 4 by omega] at ha
    exact ha
  have ht1 : DlfSummary.evalValWith onC allowR env M₀ t1 = some (.int (toNat0 (i.schedule_meta s.castSucc 0) : ℕ)) :=
    evW_initCell32 ht0 hc00
  have ht2 : DlfSummary.evalValWith onC allowR env M₀ t2 = some (.int (pBase L 48 + ((s.val + 1) * 2 + 0) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .b) ht0 (evW_const 8) (by omega)
    rw [show pBase L 48 + (s.val * 2 + 0) * 4 + 8 = pBase L 48 + ((s.val + 1) * 2 + 0) * 4 by omega] at ha
    exact ha
  have ht3 : DlfSummary.evalValWith onC allowR env M₀ t3 = some (.int (toNat0 (i.schedule_meta s.succ 0) : ℕ)) :=
    evW_initCell32 ht2 hc10
  have ht0_4 : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t0 (.const 4)) =
      some (.int (pBase L 48 + (s.val * 2 + 1) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .b) ht0 (evW_const 4) (by omega)
    rw [show pBase L 48 + (s.val * 2 + 0) * 4 + 4 = pBase L 48 + (s.val * 2 + 1) * 4 by omega] at ha
    exact ha
  have ht4 : DlfSummary.evalValWith onC allowR env M₀ t4 = some (.int (toNat0 (i.schedule_meta s.castSucc 1) * 4 : ℕ)) := by
    unfold t4
    exact evW_shl_u32 (evW_initCell32 ht0_4 hc01) (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
  have ht2_4 : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t2 (.const 4)) =
      some (.int (pBase L 48 + ((s.val + 1) * 2 + 1) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .b) ht2 (evW_const 4) (by omega)
    rw [show pBase L 48 + ((s.val + 1) * 2 + 0) * 4 + 4 = pBase L 48 + ((s.val + 1) * 2 + 1) * 4 by omega] at ha
    exact ha
  have ht5 : DlfSummary.evalValWith onC allowR env M₀ t5 = some (.int (toNat0 (i.schedule_meta s.succ 1) * 4 : ℕ)) := by
    unfold t5
    exact evW_shl_u32 (evW_initCell32 ht2_4 hc11) (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
  have heq1 := evW_setp_eq (w := .w32) ht1 ht3 hsq_lt heq_lt
  have heq2 := evW_setp_eq (w := .w32) ht4 ht5 hssp_lt hesp_lt
  have ht6 : DlfSummary.evalValWith onC allowR env M₀ t6 =
      some (.int (if toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                     toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) then 1 else 0)) := by
    have h := evW_pand (p := decide (toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0)))
      (q := decide (toNat0 (i.schedule_meta s.castSucc 1) * 4 = toNat0 (i.schedule_meta s.succ 1) * 4))
      (by simpa using heq1) (by simpa using heq2)
    rw [t6, h]; congr 2; by_cases h1 : toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) <;>
      by_cases h2 : toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) <;>
      simp [h1, h2] <;> omega
  have hT0_iff : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) = 0 ↔
      (toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
       toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1)) :=
    schedTrips_zero_iff hb.2.2.2.2.2.2 (fun _ => hb.2.1)
  set T := schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))
  have ht6_T : DlfSummary.evalValWith onC allowR env M₀ t6 =
      some (.int (if T = 0 then 1 else 0)) := by
    rw [ht6]; congr 2; by_cases h0 : T = 0
    · simp [h0, hT0_iff.mp h0]
    · simp [h0, mt hT0_iff.mpr h0]
  have ht7 : DlfSummary.evalValWith onC allowR env M₀ t7 =
      some (.int (if 0 < T then 1 else 0)) := by
    have h := evW_pnot (p := decide (T = 0)) (by simpa using ht6_T)
    rw [t7, h]; congr 2
    by_cases h0 : T = 0 <;> simp [h0, show (0 < T) ↔ (T ≠ 0) by omega]
  have ht72 : DlfSummary.evalValWith onC allowR env M₀ t72 =
      some (.int (if 0 < T then 1 else 0)) := by
    unfold t72
    by_cases h0 : 0 < T
    · have hne0 : T ≠ 0 := by omega
      have h60 : DlfSummary.evalValWith onC allowR env M₀ t6 = some (.int 0) := by
        rw [ht6_T]; simp [hne0]
      have hsel : DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp t6 (.const 1) (.const 0)) =
          some (.int (if false then 1 else 0)) := by
        rw [evW_selp_false h60]; rfl
      rw [evW_pnot hsel]; simp [h0]
    · have heq0 : T = 0 := by omega
      have h61 : DlfSummary.evalValWith onC allowR env M₀ t6 = some (.int 1) := by
        rw [ht6_T]; simp [heq0]
      have hsel : DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp t6 (.const 1) (.const 0)) =
          some (.int (if true then 1 else 0)) := by
        rw [evW_selp_true h61]; rfl
      rw [evW_pnot hsel]; simp [h0]
  have ht79 : DlfSummary.evalValWith onC allowR env M₀ t79 =
      some (.int (if toNat0 (i.schedule_meta s.succ 1) = 0 then 1 else 0)) := by
    have h := evW_setp_eq (w := .w32) ht5 (evW_const 0) hesp_lt (by decide)
    rw [t79, h]; congr 2; by_cases h0 : toNat0 (i.schedule_meta s.succ 1) = 0 <;> simp [h0]
  exact ⟨ht1, ht3, ht4, ht5, ht7, ht72, ht79⟩

/-- Exact recurrence for carried register `(343, 3, 1014)` (`curQStage qCh (k - 1)` for `k > 0`). -/
private theorem stepSiteFolds_343_1014 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {tidZ : ℤ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∀ k, k < T → 0 < k →
      ((DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == 343)) env M₀ 343 tidZ k).lookup (3, 1014)).join =
        some (.int (curQStage qCh (k - 1) : ℕ)) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  have hb := dlf_sched_bounds F hSafe s
  dsimp only at hb
  change sq < sz.B ∧ ssp < splits sq ∧ ssp * 256 < sz.L ∧ (eq < sz.B ∨ eq = sz.B ∧ esp = 0) ∧
    (eq < sz.B → esp < splits eq) ∧ esp * 256 ≤ sz.L ∧ (sq < eq ∨ sq = eq ∧ ssp ≤ esp) at hb
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hpos_sp : ∀ q, 1 ≤ splits q := fun q => by unfold splits schedSplitsOf; omega
  have hstAll := stepSiteFolds_343_pub (env := env) (tidZ := tidZ) F hSafe hp0 hp16 hp48 hcx
  dsimp only at hstAll ⊢
  intro k
  induction k with
  | zero => intro _ h0; omega
  | succ k ih =>
    intro hk1 _
    have hk : k < T := by omega
    obtain ⟨h1010, h1011, h1015, _, _⟩ := hstAll k hk
    have hpos_k := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
    have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
      cases k with
      | zero => exact Nat.le_refl _
      | succ k' =>
        exact Nat.le_of_lt ((schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (by omega)).2.2.2.2.1 (by omega)).1
    have hqc_le : qCount qCh k ≤ sz.B := by
      have h := (schedQCount_eq splits sq ssp k).2
      change qCount qCh k = (if qCh k then _ else _) at h
      have h1 := hpos_k.1
      have h2 := hb.1
      cases hq : qCh k <;> simp only [hq, ↓reduceIte, Bool.false_eq_true] at h <;> omega
    have hprev_iff : (prevQOf splits sz.B sq ssp k = (schedPos splits sq ssp k).1) ↔ qCh k = false := by
      cases k with
      | zero =>
        simp only [prevQOf, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]
        exact Nat.ne_of_gt hb.1
      | succ k' =>
        simp only [prevQOf, qCh, schedQCh, decide_eq_false_iff_not, ne_eq, not_not]
    set prev := DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == 343)) env M₀ 343 tidZ k
    set env0 : Var → Option (Val 𝕜) := fun v => if v == .tid then some (.int tidZ) else env v
    set envF : Var → Option (Val 𝕜) := fun v => if v == .iter 0 then some (.int (k : ℤ)) else env0 v
    set onPrev : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜) :=
      fun s' c idx _ zb => if s' == 343 && zb == (k : ℤ) then (prev.lookup (c, idx)).join else none
    have hupd_eq : ((DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == 343)) env M₀ 343 tidZ (k + 1)).lookup (3, 1014)).join =
        DlfSummary.evalValWith onPrev false envF M₀
          (SymTerm.app3 (Fn3.selp) t12 (SymTerm.app2 (Fn2.carried 343 3 1014) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))
            (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) t14
              (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 })
                (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) t34) (SymTerm.const 3)))) := by
      change (((DLF.summary.carriedFolds.filter (·.site == 343)).map fun f =>
        ((f.regClass, f.regIdx), DlfSummary.evalValWith onPrev false
          (fun v => if v == .iter f.depth then some (.int (k : ℤ)) else env0 v) M₀ f.update)).lookup (3, 1014)).join = _
      rfl
    rw [hupd_eq]
    have hc1010 : DlfSummary.evalValWith onPrev false envF M₀
        (.app2 (.carried 343 3 1010) (.const 0) (.var (.iter 0))) = some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := by
      simpa [DlfSummary.evalValWith, envF, env0, onPrev] using h1010
    have hc1011 : DlfSummary.evalValWith onPrev false envF M₀ t11 = some (.int (schedPos splits sq ssp k).1) := by
      simpa [t11, DlfSummary.evalValWith, envF, env0, onPrev] using h1011
    have hc1015 : DlfSummary.evalValWith onPrev false envF M₀ t14 = some (.int (qCount qCh k : ℕ)) := by
      simpa [t14, DlfSummary.evalValWith, envF, env0, onPrev] using h1015
    have ht12 : DlfSummary.evalValWith onPrev false envF M₀ t12 = some (.int (if qCh k then 0 else 1)) := by
      have h := evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by have := hpos_k.1; omega)
      rw [t12, h]; congr 2
      cases hq : qCh k
      · simp [hprev_iff.mpr hq]
      · simp [show prevQOf splits sz.B sq ssp k ≠ (schedPos splits sq ssp k).1 by intro he; rw [hprev_iff.mp he] at hq; cases hq]
    simp only [Nat.add_sub_cancel]
    cases hqk : qCh k
    · have hkpos : 0 < k := by
        cases k with
        | zero => simp [qCh, schedQCh] at hqk
        | succ _ => omega
      have h1014 : (prev.lookup (3, 1014)).join = some (.int (curQStage qCh (k - 1) : ℕ)) := ih hk hkpos
      have ht12_1 : DlfSummary.evalValWith onPrev false envF M₀ t12 = some (.int 1) := by simpa [hqk] using ht12
      rw [evW_selp_true ht12_1]
      have hc1014 : DlfSummary.evalValWith onPrev false envF M₀
          (SymTerm.app2 (Fn2.carried 343 3 1014) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) =
          some (.int (curQStage qCh (k - 1) : ℕ)) := by
        simpa [DlfSummary.evalValWith, envF, env0, onPrev] using h1014
      rw [hc1014]
      have hcur_eq : curQStage qCh (k - 1) = curQStage qCh k := by
        unfold curQStage
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq] at hqk ⊢
        exact (curQIdx_succ_of_false (by rfl : qCh 0 = true) hqk).symm ▸ rfl
      rw [hcur_eq]
    · have ht12_0 : DlfSummary.evalValWith onPrev false envF M₀ t12 = some (.int 0) := by simpa [hqk] using ht12
      rw [evW_selp_false ht12_0]
      have hmod := (evW_mod3_raw_cvt hc1015 (by omega)).2.1
      have hcs : curQStage (schedQCh splits sq ssp) k = qCount qCh k % 3 := by
        simp [curQStage, curQIdx, qCh, hqk]
      rw [hcs]
      simpa [t34] using hmod

/-! ## 4. Tagged Sync-Event Pattern Matching (`allEvaluatedThreadsTaggedRV` ↔ `allThreadsR`) -/

private inductive TagActPat where
  | contrib (tag : SyncActTag) (o : Nat)
  | waitParity (tag : SyncActTag) (o : Nat)
  | other

private def matchesPat : TagActPat → SyncActTag × SyncAct × ℤ → Prop
  | .contrib tg o, (tg', .contrib o' _, _) => tg' = tg ∧ o' = o
  | .waitParity tg o, (tg', .waitParity o' _, _) => tg' = tg ∧ o' = o
  | .other, _ => True
  | _, _ => False

private def matchesRawPat : (TagActPat × Bool) → (SyncActTag × SyncAct × ℤ × Bool) → Prop
  | (p, isSym), (tg, act, n, isSym') =>
    isSym' = isSym ∧ matchesPat p (tg, act, n) ∧ (isSym = true → ∃ o a, act = .contrib o a)

private def expandRawPat : TagActPat × Bool → List TagActPat
  | (p, false) => [p]
  | (_, true) => [.other, .other]

private theorem numberRawActsTagged_foldl_forall₂
    (rpats : List (TagActPat × Bool)) (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (h : List.Forall₂ matchesRawPat rpats raw)
    (apats : List TagActPat) (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat))
    (hacc : List.Forall₂ matchesPat apats acc) :
    List.Forall₂ matchesPat (apats ++ rpats.flatMap expandRawPat)
      ((raw.foldl (init := (acc, cnts)) fun (acc, cnts) (tag, act, fixedNum, isSym) =>
        if !isSym then
          (acc ++ [(tag, act, fixedNum)], cnts)
        else
          match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).1) := by
  induction h generalizing apats acc cnts with
  | nil => simpa using hacc
  | @cons rp r rpats raw hr _ ih =>
    rcases rp with ⟨p, b⟩
    rcases r with ⟨tg, act, n, b'⟩
    obtain ⟨hsy, hmp, hsym⟩ := hr
    subst hsy
    cases b'
    · simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, List.flatMap_cons, expandRawPat, List.append_assoc]
      have h1 : List.Forall₂ matchesPat (apats ++ [p]) (acc ++ [(tg, act, n)]) :=
        forall₂_append hacc (List.Forall₂.cons hmp List.Forall₂.nil)
      simpa [List.append_assoc] using ih (apats ++ [p]) (acc ++ [(tg, act, n)]) cnts h1
    · obtain ⟨o, a, rfl⟩ := hsym rfl
      simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, expandRawPat]
      have h1 : List.Forall₂ matchesPat (apats ++ [.other, .other])
          (acc ++ [(tg, .contrib o a, ((cnts.lookup o).getD 0 : ℤ)), (tg, .waitRound o, ((cnts.lookup o).getD 0 : ℤ))]) :=
        forall₂_append hacc (List.Forall₂.cons trivial (List.Forall₂.cons trivial List.Forall₂.nil))
      have h2 := ih (apats ++ [.other, .other])
        (acc ++ [(tg, .contrib o a, ((cnts.lookup o).getD 0 : ℤ)), (tg, .waitRound o, ((cnts.lookup o).getD 0 : ℤ))])
        ((o, (cnts.lookup o).getD 0 + 1) :: cnts.filter (·.1 != o)) h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

private theorem list_foldl_congr {α β : Type} {f g : β → α → β} (l : List α) (init : β)
    (h : ∀ b a, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih => simp only [List.foldl_cons, h, ih]

private theorem flatMap_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private theorem numberRawActsTagged_forall₂
    {rpats : List (TagActPat × Bool)} {raw : List (SyncActTag × SyncAct × ℤ × Bool)}
    (h : List.Forall₂ matchesRawPat rpats raw) :
    List.Forall₂ matchesPat (rpats.flatMap expandRawPat) (DlfSummary.numberRawActsTagged raw).1 := by
  have h1 := numberRawActsTagged_foldl_forall₂ rpats raw h [] [] ([] : List (Nat × Nat)) List.Forall₂.nil
  rw [List.nil_append] at h1
  have hfold : (DlfSummary.numberRawActsTagged raw).1 =
      (raw.foldl (init := (([], ([] : List (Nat × Nat))) : List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat)))
        fun (acc, cnts) (tag, act, fixedNum, isSym) =>
        if !isSym then
          (acc ++ [(tag, act, fixedNum)], cnts)
        else
          match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).1 := by
    unfold DlfSummary.numberRawActsTagged
    congr 1
  rw [hfold]
  exact h1

private def mathRawIterPats (qCh : Nat → Bool) (t k : Nat) : List (TagActPat × Bool) :=
  let g := t / 128
  let m := qCount qCh k
  (if qCh k && decide (0 < m) then
    [(.contrib ⟨t, [4, (m - 1) % 3], [(0, k)], false⟩ (oQEmpty ((m - 1) % 3)), false)] else []) ++
  (if qCh k then
    [(.waitParity ⟨t, [4, 3 + m % 3], [(0, k)], false⟩ (oQFull (m % 3)), false)] else []) ++
  [ (.waitParity ⟨t, [4, 6 + k % 3], [(0, k)], false⟩ (oKVFull g (k % 3)), false),
    (.other, false), (.other, false),
    (.contrib ⟨t, [4, 21 + k % 3], [(0, k)], false⟩ (oKVEmpty g (k % 3)), false),
    (.other, true), (.other, true), (.other, true), (.other, true) ]

private def mathTagIter (qCh : Nat → Bool) (t k : Nat) : List TagActPat :=
  let g := t / 128
  let m := qCount qCh k
  (if qCh k && decide (0 < m) then
    [.contrib ⟨t, [4, (m - 1) % 3], [(0, k)], false⟩ (oQEmpty ((m - 1) % 3))] else []) ++
  (if qCh k then
    [.waitParity ⟨t, [4, 3 + m % 3], [(0, k)], false⟩ (oQFull (m % 3))] else []) ++
  [ .waitParity ⟨t, [4, 6 + k % 3], [(0, k)], false⟩ (oKVFull g (k % 3)),
    .other, .other,
    .contrib ⟨t, [4, 21 + k % 3], [(0, k)], false⟩ (oKVEmpty g (k % 3)),
    .other, .other, .other, .other, .other, .other, .other, .other ]

private theorem mathRawIterPats_expand (qCh : Nat → Bool) (t k : Nat) :
    (mathRawIterPats qCh t k).flatMap expandRawPat = mathTagIter qCh t k := by
  unfold mathRawIterPats mathTagIter
  cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [expandRawPat, hq, hm]

private theorem mathTagIter_len (qCh : Nat → Bool) (t k : Nat) :
    (mathTagIter qCh t k).length = (mathIter qCh (t / 128) (t / 32) k).length := by
  unfold mathTagIter mathIter mkWarpSync
  cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]

private def mathTagProg (T : Nat) (qCh : Nat → Bool) (t : Nat) : List TagActPat :=
  List.replicate 8 .other ++ (List.range T).flatMap (mathTagIter qCh t)

private def tma0RawIterPats (T : Nat) (qCh : Nat → Bool) (k : Nat) : List (TagActPat × Bool) :=
  let m' := qCount qCh k + 1
  (if prefQ qCh T k then
    [(.waitParity ⟨512, [22, m' % 3], [(0, k)], false⟩ (oQEmpty (m' % 3)), false),
     (.other, true), (.other, false), (.other, false), (.other, false)] else []) ++
  [ (.other, true),
    (.waitParity ⟨512, [22, 14 + k % 3], [(0, k)], false⟩ (oKVEmpty 0 (k % 3)), false),
    (.other, true), (.other, false), (.other, false), (.other, false) ]

private def tma0TagIter (T : Nat) (qCh : Nat → Bool) (k : Nat) : List TagActPat :=
  let m' := qCount qCh k + 1
  (if prefQ qCh T k then
    [.waitParity ⟨512, [22, m' % 3], [(0, k)], false⟩ (oQEmpty (m' % 3)),
     .other, .other, .other, .other, .other] else []) ++
  [ .other, .other,
    .waitParity ⟨512, [22, 14 + k % 3], [(0, k)], false⟩ (oKVEmpty 0 (k % 3)),
    .other, .other, .other, .other, .other ]

private theorem tma0RawIterPats_expand (T : Nat) (qCh : Nat → Bool) (k : Nat) :
    (tma0RawIterPats T qCh k).flatMap expandRawPat = tma0TagIter T qCh k := by
  unfold tma0RawIterPats tma0TagIter
  cases prefQ qCh T k <;> simp [expandRawPat]

private theorem tma0TagIter_len (T : Nat) (qCh : Nat → Bool) (k : Nat) :
    (tma0TagIter T qCh k).length = (tma0Iter T qCh true k).length := by
  unfold tma0TagIter tma0Iter mkWarpSync
  cases prefQ qCh T k <;> simp

private def tma0TagProg (T : Nat) (qCh : Nat → Bool) : List TagActPat :=
  List.replicate 12 .other ++
    (if 0 < T then List.replicate 5 .other ++ (List.range T).flatMap (tma0TagIter T qCh) else [])

private def tmaGRawIterPats (T : Nat) (qCh : Nat → Bool) (g k : Nat) : List (TagActPat × Bool) :=
  let tid := 512 + 32 * g
  (if prefQ qCh T k then [(.other, false)] else []) ++
  [ (.other, true),
    (.waitParity ⟨tid, [11, 4 + k % 3], [(0, k)], false⟩ (oKVEmpty g (k % 3)), false),
    (.other, true), (.other, false), (.other, false), (.other, false) ]

private def tmaGTagIter (T : Nat) (qCh : Nat → Bool) (g k : Nat) : List TagActPat :=
  let tid := 512 + 32 * g
  (if prefQ qCh T k then [.other] else []) ++
  [ .other, .other,
    .waitParity ⟨tid, [11, 4 + k % 3], [(0, k)], false⟩ (oKVEmpty g (k % 3)),
    .other, .other, .other, .other, .other ]

private theorem tmaGRawIterPats_expand (T : Nat) (qCh : Nat → Bool) (g k : Nat) :
    (tmaGRawIterPats T qCh g k).flatMap expandRawPat = tmaGTagIter T qCh g k := by
  unfold tmaGRawIterPats tmaGTagIter
  cases prefQ qCh T k <;> simp [expandRawPat]

private theorem tmaGTagIter_len (T : Nat) (qCh : Nat → Bool) (g k : Nat) :
    (tmaGTagIter T qCh g k).length = (tmaGIter T qCh g true k).length := by
  unfold tmaGTagIter tmaGIter mkWarpSync
  cases prefQ qCh T k <;> simp

private def tmaGTagProg (T : Nat) (qCh : Nat → Bool) (g : Nat) : List TagActPat :=
  List.replicate 10 .other ++
    (if 0 < T then (List.range T).flatMap (tmaGTagIter T qCh g) else [])

private def tma0TagCopiesIter (T : Nat) (qCh : Nat → Bool) (k : Nat) : List (List TagActPat) :=
  let m' := qCount qCh k + 1
  (if prefQ qCh T k then
    [ [.other, .contrib ⟨512, [22, 4 + m' % 3], [(0, k)], true⟩ (oQFull (m' % 3))],
      [.other, .contrib ⟨512, [22, 7 + m' % 3], [(0, k)], true⟩ (oQFull (m' % 3))] ] else []) ++
  [ [.other, .contrib ⟨512, [22, 18 + k % 3], [(0, k)], true⟩ (oKVFull 0 (k % 3))],
    [.other, .contrib ⟨512, [22, 21 + k % 3], [(0, k)], true⟩ (oKVFull 0 (k % 3))] ]

private def tma0TagCopies (T : Nat) (qCh : Nat → Bool) : List (List TagActPat) :=
  if 0 < T then
    [ [.other, .contrib ⟨512, [19], [], true⟩ (oQFull 0)],
      [.other, .contrib ⟨512, [20], [], true⟩ (oQFull 0)] ] ++
    (List.range T).flatMap (tma0TagCopiesIter T qCh)
  else []

private def tmaGTagCopiesIter (g k : Nat) : List (List TagActPat) :=
  let tid := 512 + 32 * g
  [ [.other, .contrib ⟨tid, [11, 8 + k % 3], [(0, k)], true⟩ (oKVFull g (k % 3))],
    [.other, .contrib ⟨tid, [11, 11 + k % 3], [(0, k)], true⟩ (oKVFull g (k % 3))] ]

private def tmaGTagCopies (T g : Nat) : List (List TagActPat) :=
  if 0 < T then (List.range T).flatMap (tmaGTagCopiesIter g) else []

private theorem tma0TagCopiesIter_len (T : Nat) (qCh : Nat → Bool) (k : Nat) :
    (tma0TagCopiesIter T qCh k).length =
      (((if prefQ qCh T k then
          let m' := qCount qCh k + 1
          let rFull : ℤ := ((m' / 3 : Nat) : ℤ)
          let B := iterRank k
          [ [(SyncAct.waitParity (oCopyQ k) 0, (0 : ℤ), B + 21), (SyncAct.contrib (oQFull (m' % 3)) 8192, rFull, B + 22)],
            [(SyncAct.waitParity (oCopyW k) 0, (0 : ℤ), B + 24), (SyncAct.contrib (oQFull (m' % 3)) 256, rFull, B + 25)] ]
        else []) ++
       (let B := iterRank k
        let rKVFull : ℤ := ((k / 3 : Nat) : ℤ)
        [ [(SyncAct.waitParity (oCopyKV 0 k) 0, (0 : ℤ), B + 46), (SyncAct.contrib (oKVFull 0 (k % 3)) 8192, rKVFull, B + 47)],
          [(SyncAct.waitParity (oCopyKVS 0 k) 0, (0 : ℤ), B + 49), (SyncAct.contrib (oKVFull 0 (k % 3)) 256, rKVFull, B + 50)] ])) : List (List RAct)).length := by
  unfold tma0TagCopiesIter
  cases prefQ qCh T k <;> simp

private theorem tma0TagCopies_len (T : Nat) (qCh : Nat → Bool) :
    (tma0TagCopies T qCh).length = (tma0Copies T qCh).length := by
  unfold tma0TagCopies tma0Copies
  by_cases hT : 0 < T
  · simp only [hT, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    congr 1
    exact flatMap_range_len_eq T _ _ (fun k _ => tma0TagCopiesIter_len T qCh k)
  · simp [hT]

private theorem tmaGTagCopies_len (T g : Nat) :
    (tmaGTagCopies T g).length = (tmaGCopies T g).length := by
  unfold tmaGTagCopies tmaGCopies
  by_cases hT : 0 < T
  · simp only [hT, ↓reduceIte]
    exact flatMap_range_len_eq T _ _ (fun _ _ => rfl)
  · simp [hT]

/-! ### Guard Evaluation Helpers for Math & TMA Tagged Loops -/

private theorem eval_math_loop_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {k : ℕ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val))
    (hiter : env (.iter 0) = some (.int k))
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (hTlt : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) < 2 ^ 31) :
    let qCh := schedQCh (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
    let m := qCount qCh k
    let ev := DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce env M₀
    ev t12 = some (if qCh k then 0 else 1) ∧
    ev t13 = some (if qCh k then 1 else 0) ∧
    ev t36 = some (m % 3 : ℕ) ∧
    ev t19 = some (if qCh k && decide (0 < m) && decide ((m - 1) % 3 = 0) then 1 else 0) ∧
    ev t28 = some (if qCh k && decide (0 < m) && decide ((m - 1) % 3 = 1) then 1 else 0) ∧
    ev t31 = some (if qCh k && decide (0 < m) && decide ((m - 1) % 3 = 2) then 1 else 0) ∧
    ev t38 = some (if qCh k && decide (m % 3 = 0) then 1 else 0) ∧
    ev t47 = some (if qCh k && decide (m % 3 = 1) then 1 else 0) ∧
    ev t50 = some (if qCh k && decide (m % 3 = 2) then 1 else 0) ∧
    ev t55 = some (k % 3 : ℕ) ∧
    ev t57 = some (if k % 3 = 0 then 1 else 0) ∧
    ev t64 = some (if k % 3 = 1 then 1 else 0) ∧
    ev t67 = some (if k % 3 = 2 then 1 else 0) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  change k < T at hk
  change T < 2 ^ 31 at hTlt
  have hb := dlf_sched_bounds F hSafe s
  dsimp only at hb
  change sq < sz.B ∧ ssp < splits sq ∧ ssp * 256 < sz.L ∧ (eq < sz.B ∨ eq = sz.B ∧ esp = 0) ∧
    (eq < sz.B → esp < splits eq) ∧ esp * 256 ≤ sz.L ∧ (sq < eq ∨ sq = eq ∧ ssp ≤ esp) at hb
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hpos_sp : ∀ q, 1 ≤ splits q := fun q => by unfold splits schedSplitsOf; omega
  have hpos_k := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
  have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      exact Nat.le_of_lt ((schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (by omega)).2.2.2.2.1 (by omega)).1
  have hqc_le : qCount qCh k ≤ sz.B := by
    have h := (schedQCount_eq splits sq ssp k).2
    change qCount qCh k = (if qCh k then _ else _) at h
    have h1 := hpos_k.1
    have h2 := hb.1
    cases hq : qCh k <;> simp only [hq, ↓reduceIte, Bool.false_eq_true] at h <;> omega
  have hprev_iff : (prevQOf splits sz.B sq ssp k = (schedPos splits sq ssp k).1) ↔ qCh k = false := by
    cases k with
    | zero =>
      simp only [prevQOf, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]
      exact Nat.ne_of_gt hb.1
    | succ k' =>
      simp only [prevQOf, qCh, schedQCh, decide_eq_false_iff_not, ne_eq, not_not]
  have hst := stepSiteFolds_343_pub (env := env) (tidZ := 0) F hSafe hp0 hp16 hp48 hcx k hk
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have hcarried : ∀ c idx,
      DlfSummary.evalValWith onC true env M₀ (.app2 (.carried 343 c idx) (.const 0) (.var (.iter 0))) =
      ((DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == 343)) env M₀ 343 0 k).lookup (c, idx)).join := by
    intro c idx
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hiter, Option.bind_some, onC, DlfSummary.evalCarried,
      show ¬((k : ℤ) < 0) by omega, show (DLF.summary.carriedFolds.filter (·.site == 343)).isEmpty = false by decide,
      ↓reduceIte, Bool.false_eq_true, Int.toNat_natCast]
  have hc1010 : DlfSummary.evalValWith onC true env M₀ (.app2 (.carried 343 3 1010) (.const 0) (.var (.iter 0))) =
      some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := (hcarried 3 1010).trans hst.1
  have hc1011 : DlfSummary.evalValWith onC true env M₀ t11 = some (.int (schedPos splits sq ssp k).1) :=
    (hcarried 3 1011).trans hst.2.1
  have hc1015 : DlfSummary.evalValWith onC true env M₀ t14 = some (.int (qCount qCh k : ℕ)) :=
    (hcarried 3 1015).trans hst.2.2.1
  have ht12 : DlfSummary.evalValWith onC true env M₀ t12 = some (.int (if qCh k then 0 else 1)) := by
    have h := evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by have := hpos_k.1; omega)
    rw [t12, h]; congr 2
    cases hq : qCh k
    · simp [hprev_iff.mpr hq]
    · simp [show prevQOf splits sz.B sq ssp k ≠ (schedPos splits sq ssp k).1 by intro he; rw [hprev_iff.mp he] at hq; cases hq]
  have ht13 : DlfSummary.evalValWith onC true env M₀ t13 = some (.int (if qCh k then 1 else 0)) := by
    have h := evW_pnot (p := !qCh k) (by cases hq : qCh k <;> simpa [hq] using ht12)
    rw [t13, h]; cases qCh k <;> rfl
  have hm3 := evW_mod3_raw hc1015 (by omega)
  have ht36 : DlfSummary.evalValWith onC true env M₀ t36 = some (.int (qCount qCh k % 3 : ℕ)) := hm3.2.1
  have ht37 : DlfSummary.evalValWith onC true env M₀ t37 = some (.int ((qCount qCh k % 3) * 8 : ℕ)) := hm3.2.2
  have hmk_qwait : ∀ (sVal : ℕ), sVal < 3 →
      DlfSummary.evalValWith onC true env M₀ (.app2 (.pbin .and) t13 (.app2 (.setp .eq ⟨.s, .w64⟩) t37 (.const (OfNat.ofNat (sVal * 8))))) =
      some (.int (if qCh k && decide (qCount qCh k % 3 = sVal) then 1 else 0)) := by
    intro sVal hsVal
    have heq := evW_setp_eq (w := .w64) ht37 (evW_const (sVal * 8)) (by omega) (by omega)
    have heq' : DlfSummary.evalValWith onC true env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t37 (.const (OfNat.ofNat (sVal * 8)))) =
        some (.int (if decide (qCount qCh k % 3 = sVal) then 1 else 0)) := by
      rw [heq]; congr 2; by_cases h : qCount qCh k % 3 = sVal <;> simp [h] <;> omega
    exact evW_pand (by simpa using ht13) heq'
  have ht38 := hmk_qwait 0 (by decide)
  have ht47 := hmk_qwait 1 (by decide)
  have ht50 := hmk_qwait 2 (by decide)
  have hmk_qrel : ∀ (sVal : ℕ), sVal < 3 →
      DlfSummary.evalValWith onC true env M₀ (.app2 (.pbin .and) t15 (.app2 (.setp .eq ⟨.s, .w64⟩) t18 (.const (OfNat.ofNat (sVal * 8))))) =
      some (.int (if qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = sVal) then 1 else 0)) := by
    intro sVal hsVal
    have hne0 : DlfSummary.evalValWith onC true env M₀ (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) t14 (.const 0))) =
        some (.int (if decide (0 < qCount qCh k) then 1 else 0)) := by
      have heq0 := evW_setp_eq (w := .w32) hc1015 (evW_const 0) (by omega) (by decide)
      have hnot := evW_pnot (p := decide (qCount qCh k = 0)) (by simpa using heq0)
      rw [hnot]; congr 2
      by_cases h : 0 < qCount qCh k
      · simp [h, show qCount qCh k ≠ 0 by omega]
      · simp [h, show qCount qCh k = 0 by omega]
    have ht15 : DlfSummary.evalValWith onC true env M₀ t15 =
        some (.int (if qCh k && decide (0 < qCount qCh k) then 1 else 0)) :=
      evW_pand (by simpa using ht13) hne0
    by_cases hmpos : 0 < qCount qCh k
    · have ht16 : DlfSummary.evalValWith onC true env M₀ t16 = some (.int (qCount qCh k - 1 : ℕ)) :=
        evW_sub1_u32 hc1015 hmpos (by omega)
      have ht18 : DlfSummary.evalValWith onC true env M₀ t18 = some (.int (((qCount qCh k - 1) % 3) * 8 : ℕ)) :=
        (evW_mod3_raw ht16 (by omega)).2.2
      have heq := evW_setp_eq (w := .w64) ht18 (evW_const (sVal * 8)) (by omega) (by omega)
      have heq' : DlfSummary.evalValWith onC true env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t18 (.const (OfNat.ofNat (sVal * 8)))) =
          some (.int (if decide ((qCount qCh k - 1) % 3 = sVal) then 1 else 0)) := by
        rw [heq]; congr 2; by_cases h : (qCount qCh k - 1) % 3 = sVal <;> simp [h] <;> omega
      exact evW_pand ht15 heq'
    · have hm0 : qCount qCh k = 0 := by omega
      have hc0 : DlfSummary.evalValWith onC true env M₀ t14 = some (.int (0 : ℕ)) := by
        simpa [hm0] using hc1015
      have ht16 : DlfSummary.evalValWith onC true env M₀ t16 = some (.int (4294967295 : ℕ)) := by
        simpa [t16] using evW_add_u32 (bas := .s) hc0 (evW_const 4294967295) (by decide)
      have hmw := evW_mulWide_u32 ht16 (evW_const 2863311531) (by decide) (by decide)
      have hshr := evW_shr_u64 hmw (by decide : 33 < 64) (by decide)
      have hcvt := evW_cvtData_u64_u32 hshr (by decide)
      have hmul3 := evW_mulLo_u32 (bas := .s) hcvt (evW_const 3) (by decide)
      have hsub := evW_sub_u32 (bas := .s) ht16 hmul3 (by decide) (by decide)
      have ht18 : DlfSummary.evalValWith onC true env M₀ t18 = some (.int (0 : ℕ)) := by
        simpa [t18, t17] using evW_shl_u32 hsub (by decide : 3 < 32) (by decide)
      have heq := evW_setp_eq (w := .w64) ht18 (evW_const (sVal * 8)) (by decide) (by omega)
      have hand := evW_pand ht15 (p := qCh k && decide (0 < qCount qCh k)) (q := decide (0 = sVal * 8)) (by simpa using heq)
      rw [hand]; simp [hm0]
  have ht19 := hmk_qrel 0 (by decide)
  have ht28 := hmk_qrel 1 (by decide)
  have ht31 := hmk_qrel 2 (by decide)
  have ht53 : DlfSummary.evalValWith onC true env M₀ t53 = some (.int k) := by
    have hiter' : DlfSummary.evalValWith onC true env M₀ (.var (.iter 0)) = some (.int k) := by
      simp [DlfSummary.evalValWith, hiter]
    have h := evW_mulLo_u32 (bas := .s) hiter' (evW_const 1) (by omega)
    simpa [t53, Nat.mul_one] using h
  have hk3 := evW_mod3_raw_cvt ht53 (by omega)
  have ht55 : DlfSummary.evalValWith onC true env M₀ t55 = some (.int (k % 3 : ℕ)) := hk3.2.1
  have ht56 : DlfSummary.evalValWith onC true env M₀ t56 = some (.int ((k % 3) * 8 : ℕ)) := hk3.2.2
  have hmk_kv : ∀ (sVal : ℕ), sVal < 3 →
      DlfSummary.evalValWith onC true env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t56 (.const (OfNat.ofNat (sVal * 8)))) =
      some (.int (if k % 3 = sVal then 1 else 0)) := by
    intro sVal hsVal
    have h := evW_setp_eq (w := .w64) ht56 (evW_const (sVal * 8)) (by omega) (by omega)
    rw [h]; congr 2; by_cases h' : k % 3 = sVal <;> simp [h'] <;> omega
  have ht57 := hmk_kv 0 (by decide)
  have ht64 := hmk_kv 1 (by decide)
  have ht67 := hmk_kv 2 (by decide)
  exact ⟨evalIntExt_of_evW ht12, evalIntExt_of_evW ht13, evalIntExt_of_evW ht36,
    evalIntExt_of_evW ht19, evalIntExt_of_evW ht28, evalIntExt_of_evW ht31,
    evalIntExt_of_evW ht38, evalIntExt_of_evW ht47, evalIntExt_of_evW ht50,
    evalIntExt_of_evW ht55, evalIntExt_of_evW ht57, evalIntExt_of_evW ht64, evalIntExt_of_evW ht67⟩

private theorem eval_tma_loop_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {k : ℕ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val))
    (hiter : env (.iter 0) = some (.int k))
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let m' := qCount qCh k + 1
    let ev := DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce env M₀
    ev t81 = some (if prefQ qCh T k then 1 else 0) ∧
    ev t84 = some ((1 + prefQCount qCh T k) % 3 : ℕ) ∧
    ev t86 = some (if prefQ qCh T k && decide (m' % 3 = 0) then 1 else 0) ∧
    ev t98 = some (if prefQ qCh T k && decide (m' % 3 = 1) then 1 else 0) ∧
    ev t101 = some (if prefQ qCh T k && decide (m' % 3 = 2) then 1 else 0) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  change k < T at hk
  have hb := dlf_sched_bounds F hSafe s
  dsimp only at hb
  change sq < sz.B ∧ ssp < splits sq ∧ ssp * 256 < sz.L ∧ (eq < sz.B ∨ eq = sz.B ∧ esp = 0) ∧
    (eq < sz.B → esp < splits eq) ∧ esp * 256 ≤ sz.L ∧ (sq < eq ∨ sq = eq ∧ ssp ≤ esp) at hb
  have hB_lt : sz.B < 2 ^ 30 := by have := hSafe.2.1; omega
  have heq_lt : eq < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
  have hpos_sp : ∀ q, 1 ≤ splits q := fun q => by unfold splits schedSplitsOf; omega
  have hpos_k := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
  have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      exact Nat.le_of_lt ((schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (by omega)).2.2.2.2.1 (by omega)).1
  have hprev_iff : (prevQOf splits sz.B sq ssp k = (schedPos splits sq ssp k).1) ↔ qCh k = false := by
    cases k with
    | zero =>
      simp only [prevQOf, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]
      exact Nat.ne_of_gt hb.1
    | succ k' =>
      simp only [prevQOf, qCh, schedQCh, decide_eq_false_iff_not, ne_eq, not_not]
  have hbase := evW_sched_drf_base (onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀)
    (allowR := true) (env := env) F hSafe hp48 hcx
  have hst := stepSiteFolds_183_pub (env := env) (tidZ := 0) F hSafe hp0 hp16 hp48 hcx k hk
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have hcarried : ∀ c idx,
      DlfSummary.evalValWith onC true env M₀ (.app2 (.carried 183 c idx) (.const 0) (.var (.iter 0))) =
      ((DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == 183)) env M₀ 183 0 k).lookup (c, idx)).join := by
    intro c idx
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hiter, Option.bind_some, onC, DlfSummary.evalCarried,
      show ¬((k : ℤ) < 0) by omega, show (DLF.summary.carriedFolds.filter (·.site == 183)).isEmpty = false by decide,
      ↓reduceIte, Bool.false_eq_true, Int.toNat_natCast]
  have hc1010 : DlfSummary.evalValWith onC true env M₀ (.app2 (.carried 183 3 1010) (.const 0) (.var (.iter 0))) =
      some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := (hcarried 3 1010).trans hst.1
  have hc1011 : DlfSummary.evalValWith onC true env M₀ t76 = some (.int (schedPos splits sq ssp k).1) :=
    (hcarried 3 1011).trans hst.2.1
  have hc1031 : DlfSummary.evalValWith onC true env M₀ t82 = some (.int (1 + prefQCount qCh T k : ℕ)) :=
    (hcarried 3 1031).trans hst.2.2.1
  have ht77 : DlfSummary.evalValWith onC true env M₀ t77 = some (.int (if qCh k then 0 else 1)) := by
    have h := evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by have := hpos_k.1; omega)
    rw [t77, h]; congr 2
    cases hq : qCh k
    · simp [hprev_iff.mpr hq]
    · simp [show prevQOf splits sz.B sq ssp k ≠ (schedPos splits sq ssp k).1 by intro he; rw [hprev_iff.mp he] at hq; cases hq]
  have ht78 : DlfSummary.evalValWith onC true env M₀ t78 = some (.int ((schedPos splits sq ssp k).1 + 1 : ℕ)) :=
    evW_add_u32 (bas := .s) hc1011 (evW_const 1) (by have := hpos_k.1; omega)
  have ht80 : DlfSummary.evalValWith onC true env M₀ t80 =
      some (.int (if schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1) then 1 else 0)) := by
    have hge := evW_setp_ge_u32 ht78 hbase.2.1 (by have := hpos_k.1; omega) (by omega)
    have hne := evW_setp_ne (w := .w32) ht78 hbase.2.1 (by have := hpos_k.1; omega) heq_lt
    have hor := evW_por (p := decide ((schedPos splits sq ssp k).1 + 1 ≠ eq)) (q := decide (esp = 0))
      (by simpa using hne) (by simpa using hbase.2.2.2.2.2.2)
    have hand := evW_pand (p := decide (eq ≤ (schedPos splits sq ssp k).1 + 1))
      (q := decide ((schedPos splits sq ssp k).1 + 1 ≠ eq) || decide (esp = 0)) (by simpa using hge) hor
    simpa [t80, schedAtEnd] using hand
  have hpref_iff : (qCh k && !schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1)) = prefQ qCh T k := by
    cases hq : qCh k
    · simp [prefQ, hq]
    · simp only [Bool.true_and]
      exact (schedPrefQ_iff hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp hk hq).symm
  have ht81 : DlfSummary.evalValWith onC true env M₀ t81 = some (.int (if prefQ qCh T k then 1 else 0)) := by
    have h1 := evW_pnot (p := !qCh k) (by cases hq : qCh k <;> simpa [hq] using ht77)
    have h2 := evW_pnot (p := schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1)) (by simpa using ht80)
    have h3 := evW_pand h1 h2
    rw [t81, h3]; simp [hpref_iff]
  have hqc_le : qCount qCh k ≤ sz.B := by
    have h := (schedQCount_eq splits sq ssp k).2
    change qCount qCh k = (if qCh k then _ else _) at h
    have h1 := hpos_k.1
    have h2 := hb.1
    cases hq : qCh k <;> simp only [hq, ↓reduceIte, Bool.false_eq_true] at h <;> omega
  have hpc_le : prefQCount qCh T k ≤ qCount qCh k := by
    rw [prefQCount_eq_min k (Nat.le_of_lt hk)]; omega
  have hm3 := evW_mod3_raw hc1031 (by omega)
  have ht84 : DlfSummary.evalValWith onC true env M₀ t84 = some (.int ((1 + prefQCount qCh T k) % 3 : ℕ)) := hm3.2.1
  have ht85 : DlfSummary.evalValWith onC true env M₀ t85 = some (.int (((1 + prefQCount qCh T k) % 3) * 8 : ℕ)) := hm3.2.2
  have hmk : ∀ (sVal : ℕ), sVal < 3 →
      DlfSummary.evalValWith onC true env M₀ (.app2 (.pbin .and) t81 (.app2 (.setp .eq ⟨.s, .w64⟩) t85 (.const (OfNat.ofNat (sVal * 8))))) =
      some (.int (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = sVal) then 1 else 0)) := by
    intro sVal hsVal
    have heq := evW_setp_eq (w := .w64) ht85 (evW_const (sVal * 8)) (by omega) (by omega)
    have heq' : DlfSummary.evalValWith onC true env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t85 (.const (OfNat.ofNat (sVal * 8)))) =
        some (.int (if decide ((1 + prefQCount qCh T k) % 3 = sVal) then 1 else 0)) := by
      rw [heq]; congr 2; by_cases h : (1 + prefQCount qCh T k) % 3 = sVal <;> simp [h] <;> omega
    have hand := evW_pand (by simpa using ht81) heq'
    rw [hand]; congr 2
    cases hp : prefQ qCh T k
    · simp
    · simp only [Bool.true_and]
      have hlt : qCount qCh k + 1 < qCount qCh T := by unfold prefQ at hp; simp at hp; exact hp.2
      have heq_pc : prefQCount qCh T k = qCount qCh k := by
        rw [prefQCount_eq_min k (Nat.le_of_lt hk)]; omega
      rw [heq_pc, Nat.add_comm]
  exact ⟨evalIntExt_of_evW ht81, evalIntExt_of_evW ht84,
    evalIntExt_of_evW (hmk 0 (by decide)), evalIntExt_of_evW (hmk 1 (by decide)), evalIntExt_of_evW (hmk 2 (by decide))⟩

/-! ### Exact `evalItemsTaggedExtRV` Matching for Math, TMA0, and TMA1..3 -/

private def mathBodyItemsDrf (kvFull0 wg : Nat) : List SyncItemSummary := [
  .op 376 0 t19 (.mbarArrive 27672 (.const 1) (.const 0)) t27,
  .op 376 1 t28 (.mbarArrive 27680 (.const 1) (.const 0)) t30,
  .op 376 2 t31 (.mbarArrive 27688 (.const 1) (.const 0)) t33,
  .op 388 3 t38 (.mbarWaitParity 27648 t39) t46,
  .op 388 4 t47 (.mbarWaitParity 27656 t39) t49,
  .op 388 5 t50 (.mbarWaitParity 27664 t39) t52,
  .op 462 6 t57 (.mbarWaitParity kvFull0 t58) t63,
  .op 462 7 t64 (.mbarWaitParity (kvFull0 + 8) t58) t66,
  .op 462 8 t67 (.mbarWaitParity (kvFull0 + 16) t58) t69,
  .op 481 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 481 10 (.const 1) (.wgCommit wg) (.const 0),
  .op 493 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 493 12 (.const 1) (.wgCommit wg) (.const 0),
  .op 505 13 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 505 14 (.const 1) (.wgCommit wg) (.const 0),
  .op 517 15 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 517 16 (.const 1) (.wgIssue wg) t70,
  .op 518 17 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 518 18 (.const 1) (.wgCommit wg) (.const 0),
  .op 531 19 (.const 1) (.wgWait wg 0) t71,
  .op 531 20 (.const 1) (.warpCollective 11 4294967295) (.const 0),
  .op 533 21 t57 (.mbarArrive (kvFull0 + 24) (.const 1) (.const 0)) t62,
  .op 533 22 t64 (.mbarArrive (kvFull0 + 32) (.const 1) (.const 0)) t65,
  .op 533 23 t67 (.mbarArrive (kvFull0 + 40) (.const 1) (.const 0)) t68,
  .op 607 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
  .op 611 25 (.const 1) (.warpCollective 1 4294967295) (.const 0),
  .op 615 26 (.const 1) (.warpCollective 1 4294967295) (.const 0),
  .op 619 27 (.const 1) (.warpCollective 1 4294967295) (.const 0)
]

private def mathGroupItemsDrf (g : Nat) : List SyncItemSummary := [
  .op 17 0 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 36 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 42 2 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 94 3 (.const 1) (.barSyncAt 0 640) (.const 0),
  .loop 0 343 4 t7 t9 t10 (mathBodyItemsDrf (56320 + 28672 * g) g)
]

private def tma0LeaderBodyItemsDrf : List SyncItemSummary := [
  .op 212 0 t86 (.mbarWaitParity 27672 t87) t97,
  .op 212 1 t98 (.mbarWaitParity 27680 t87) t100,
  .op 212 2 t101 (.mbarWaitParity 27688 t87) t103,
  .op 221 3 t81 (.warpCollective 9 4294967295) (.const 0),
  .op 232 4 t86 (.tmaLoadAt 27648 t105 (.var (.tmapBytes 64))) t106,
  .op 232 5 t98 (.tmaLoadAt 27656 t105 (.var (.tmapBytes 64))) t107,
  .op 232 6 t101 (.tmaLoadAt 27664 t105 (.var (.tmapBytes 64))) t108,
  .op 236 7 t86 (.tmaLoadAt 27648 t109 (.var (.tmapBytes 448))) t106,
  .op 236 8 t98 (.tmaLoadAt 27656 t109 (.var (.tmapBytes 448))) t107,
  .op 236 9 t101 (.tmaLoadAt 27664 t109 (.var (.tmapBytes 448))) t108,
  .op 238 10 t86 (.mbarArrive 27648 (.const 1) (.const 8448)) t106,
  .op 238 11 t98 (.mbarArrive 27656 (.const 1) (.const 8448)) t107,
  .op 238 12 t101 (.mbarArrive 27664 (.const 1) (.const 8448)) t108,
  .op 258 13 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 271 14 t57 (.mbarWaitParity 56344 t110) t111,
  .op 271 15 t64 (.mbarWaitParity 56352 t110) t112,
  .op 271 16 t67 (.mbarWaitParity 56360 t110) t113,
  .op 276 17 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 285 18 t57 (.tmaLoadAt 56320 t114 (.var (.tmapBytes 192))) t62,
  .op 285 19 t64 (.tmaLoadAt 56328 t114 (.var (.tmapBytes 192))) t65,
  .op 285 20 t67 (.tmaLoadAt 56336 t114 (.var (.tmapBytes 192))) t68,
  .op 289 21 t57 (.tmaLoadAt 56320 t115 (.var (.tmapBytes 320))) t62,
  .op 289 22 t64 (.tmaLoadAt 56328 t115 (.var (.tmapBytes 320))) t65,
  .op 289 23 t67 (.tmaLoadAt 56336 t115 (.var (.tmapBytes 320))) t68,
  .op 291 24 t57 (.mbarArrive 56320 (.const 1) (.const 8448)) t62,
  .op 291 25 t64 (.mbarArrive 56328 (.const 1) (.const 8448)) t65,
  .op 291 26 t67 (.mbarArrive 56336 (.const 1) (.const 8448)) t68
]

private def tma0LeaderItemsDrf : List SyncItemSummary := [
  .op 17 0 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 23 1 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 36 2 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 42 3 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 52 4 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 94 17 (.const 1) (.barSyncAt 0 640) (.const 0),
  .op 152 18 t72 (.warpCollective 9 4294967295) (.const 0),
  .op 162 19 t72 (.tmaLoadAt 27648 (.app2 (.zbin .add .int) (.const 165888) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
  .op 165 20 t72 (.tmaLoadAt 27648 (.app2 (.zbin .add .int) (.const 168960) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
  .op 167 21 t72 (.mbarArrive 27648 (.const 1) (.const 8448)) (.const 0),
  .loop 0 183 22 t72 t74 t75 tma0LeaderBodyItemsDrf
]

private def tmaGLeaderBodyItemsDrf (g : Nat) : List SyncItemSummary :=
  let kvFull0 := 56320 + 28672 * g
  [
    .op 212 0 t86 (.mbarWaitParity 27672 t87) t97,
    .op 212 1 t98 (.mbarWaitParity 27680 t87) t100,
    .op 212 2 t101 (.mbarWaitParity 27688 t87) t103,
    .op 258 3 (.const 1) (.warpCollective 0 4294967295) (.const 0),
    .op 271 4 t57 (.mbarWaitParity (kvFull0 + 24) t110) t111,
    .op 271 5 t64 (.mbarWaitParity (kvFull0 + 32) t110) t112,
    .op 271 6 t67 (.mbarWaitParity (kvFull0 + 40) t110) t113,
    .op 276 7 (.const 1) (.warpCollective 9 4294967295) (.const 0),
    .op 285 8 t57 (.tmaLoadAt kvFull0 t114 (.var (.tmapBytes 192))) t62,
    .op 285 9 t64 (.tmaLoadAt (kvFull0 + 8) t114 (.var (.tmapBytes 192))) t65,
    .op 285 10 t67 (.tmaLoadAt (kvFull0 + 16) t114 (.var (.tmapBytes 192))) t68,
    .op 289 11 t57 (.tmaLoadAt kvFull0 t115 (.var (.tmapBytes 320))) t62,
    .op 289 12 t64 (.tmaLoadAt (kvFull0 + 8) t115 (.var (.tmapBytes 320))) t65,
    .op 289 13 t67 (.tmaLoadAt (kvFull0 + 16) t115 (.var (.tmapBytes 320))) t68,
    .op 291 14 t57 (.mbarArrive kvFull0 (.const 1) (.const 8448)) t62,
    .op 291 15 t64 (.mbarArrive (kvFull0 + 8) (.const 1) (.const 8448)) t65,
    .op 291 16 t67 (.mbarArrive (kvFull0 + 16) (.const 1) (.const 8448)) t68
  ]

private def tmaGLeaderItemsDrf (g : Nat) : List SyncItemSummary := [
  .op 17 0 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 36 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 42 2 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .op 52 3 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 94 10 (.const 1) (.barSyncAt 0 640) (.const 0),
  .loop 0 183 11 t72 t74 t75 (tmaGLeaderBodyItemsDrf g)
]

private def drfGroupThreads : List (List Nat) :=
  [List.range' 0 128, List.range' 128 128, List.range' 256 128, List.range' 384 128,
   [512], List.range' 513 31, [544], List.range' 545 31,
   [576], List.range' 577 31, [608], List.range' 609 31]

private theorem drf_group_threads_eq :
    DRF.summary.sync.groups.map (·.threads) = drfGroupThreads := by
  decide

private theorem range'_contains_iff (a b t : Nat) :
    (List.range' a b).contains t = decide (a ≤ t ∧ t < a + b) := by
  by_cases h : a ≤ t ∧ t < a + b
  · rw [decide_eq_true h, List.contains_iff_mem, List.mem_range']
    exact ⟨t - a, by omega, by omega⟩
  · rw [decide_eq_false h]
    cases hc : (List.range' a b).contains t with
    | false => rfl
    | true =>
      obtain ⟨i, hi, heq⟩ := List.mem_range'.mp (List.contains_iff_mem.mp hc)
      omega

private theorem drf_find_group_idx {t : Nat} (ht : t < 640) :
    (DRF.summary.sync.groups.map (·.threads)).findIdx (·.contains t) =
      (if t < 128 then 0
       else if t < 256 then 1
       else if t < 384 then 2
       else if t < 512 then 3
       else if t == 512 then 4
       else if t < 544 then 5
       else if t == 544 then 6
       else if t < 576 then 7
       else if t == 576 then 8
       else if t < 608 then 9
       else if t == 608 then 10
       else 11) := by
  rw [drf_group_threads_eq]
  unfold drfGroupThreads
  simp only [List.findIdx_cons, range'_contains_iff, List.contains_cons, List.contains_nil,
    Bool.or_false]
  by_cases h0 : t < 128
  · simp [show 0 ≤ t ∧ t < 0 + 128 by omega, h0]
  · by_cases h1 : t < 256
    · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show 128 ≤ t ∧ t < 128 + 128 by omega, h0, h1]
    · by_cases h2 : t < 384
      · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
          show 256 ≤ t ∧ t < 256 + 128 by omega, h0, h1, h2]
      · by_cases h3 : t < 512
        · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
            show ¬(256 ≤ t ∧ t < 256 + 128) by omega, show 384 ≤ t ∧ t < 384 + 128 by omega, h0, h1, h2, h3]
        · by_cases h4 : t = 512
          · subst h4; decide
          · by_cases h5 : t < 544
            · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
                show ¬(256 ≤ t ∧ t < 256 + 128) by omega, show ¬(384 ≤ t ∧ t < 384 + 128) by omega,
                show (t == 512) = false by simp [h4], show (512 == t) = false by simp [Ne.symm h4],
                show 513 ≤ t ∧ t < 513 + 31 by omega, h0, h1, h2, h3, h5]
            · by_cases h6 : t = 544
              · subst h6; decide
              · by_cases h7 : t < 576
                · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
                    show ¬(256 ≤ t ∧ t < 256 + 128) by omega, show ¬(384 ≤ t ∧ t < 384 + 128) by omega,
                    show (t == 512) = false by simp [h4], show (512 == t) = false by simp [Ne.symm h4],
                    show ¬(513 ≤ t ∧ t < 513 + 31) by omega,
                    show (t == 544) = false by simp [h6], show (544 == t) = false by simp [Ne.symm h6],
                    show 545 ≤ t ∧ t < 545 + 31 by omega, h0, h1, h2, h3, h5, h7]
                · by_cases h8 : t = 576
                  · subst h8; decide
                  · by_cases h9 : t < 608
                    · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
                        show ¬(256 ≤ t ∧ t < 256 + 128) by omega, show ¬(384 ≤ t ∧ t < 384 + 128) by omega,
                        show (t == 512) = false by simp [h4], show (512 == t) = false by simp [Ne.symm h4],
                        show ¬(513 ≤ t ∧ t < 513 + 31) by omega,
                        show (t == 544) = false by simp [h6], show (544 == t) = false by simp [Ne.symm h6],
                        show ¬(545 ≤ t ∧ t < 545 + 31) by omega,
                        show (t == 576) = false by simp [h8], show (576 == t) = false by simp [Ne.symm h8],
                        show 577 ≤ t ∧ t < 577 + 31 by omega, h0, h1, h2, h3, h5, h7, h9]
                    · by_cases h10 : t = 608
                      · subst h10; decide
                      · simp [show ¬(0 ≤ t ∧ t < 0 + 128) by omega, show ¬(128 ≤ t ∧ t < 128 + 128) by omega,
                          show ¬(256 ≤ t ∧ t < 256 + 128) by omega, show ¬(384 ≤ t ∧ t < 384 + 128) by omega,
                          show (t == 512) = false by simp [h4], show (512 == t) = false by simp [Ne.symm h4],
                          show ¬(513 ≤ t ∧ t < 513 + 31) by omega,
                          show (t == 544) = false by simp [h6], show (544 == t) = false by simp [Ne.symm h6],
                          show ¬(545 ≤ t ∧ t < 545 + 31) by omega,
                          show (t == 576) = false by simp [h8], show (576 == t) = false by simp [Ne.symm h8],
                          show ¬(577 ≤ t ∧ t < 577 + 31) by omega,
                          show (t == 608) = false by simp [h10], show (608 == t) = false by simp [Ne.symm h10],
                          show 609 ≤ t ∧ t < 609 + 31 by omega, h0, h1, h2, h3, h5, h7, h9]

private theorem drf_find_eq_getElem {t : Nat} :
    DRF.summary.sync.groups.find? (fun g => g.threads.contains t) =
      DRF.summary.sync.groups[(DRF.summary.sync.groups.map (·.threads)).findIdx (·.contains t)]? := by
  have hidx_eq : DRF.summary.sync.groups.findIdx (fun g => g.threads.contains t) =
      (DRF.summary.sync.groups.map (·.threads)).findIdx (·.contains t) := by
    rw [List.findIdx_map]; rfl
  rw [← hidx_eq, List.find?_eq_getElem?_findIdx]

private theorem drf_find_math_items {t : Nat} (ht : t < 512) :
    (DRF.summary.sync.groups.find? (fun g => g.threads.contains t)).map (·.items) =
      some (mathGroupItemsDrf (t / 128)) := by
  rw [drf_find_eq_getElem, drf_find_group_idx (by omega)]
  by_cases h0 : t < 128
  · simp only [h0, ↓reduceIte, show t / 128 = 0 by omega]; rfl
  · by_cases h1 : t < 256
    · simp only [h0, h1, ↓reduceIte, show t / 128 = 1 by omega]; rfl
    · by_cases h2 : t < 384
      · simp only [h0, h1, h2, ↓reduceIte, show t / 128 = 2 by omega]; rfl
      · simp only [h0, h1, h2, ht, ↓reduceIte, show t / 128 = 3 by omega]; rfl

private theorem drf_find_tma0_items :
    (DRF.summary.sync.groups.find? (fun g => g.threads.contains 512)).map (·.items) =
      some tma0LeaderItemsDrf := by
  rw [drf_find_eq_getElem, drf_find_group_idx (by omega)]
  rfl

private theorem drf_find_tmaG_items {g : Nat} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) :
    (DRF.summary.sync.groups.find? (fun grp => grp.threads.contains (512 + 32 * g))).map (·.items) =
      some (tmaGLeaderItemsDrf g) := by
  interval_cases g <;> (rw [drf_find_eq_getElem, drf_find_group_idx (by omega)]; rfl)

private theorem eval_math_body_tagged {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {t k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hcidX : cid.x = s.val) (ht : t < 512)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (hTlt : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) < 2 ^ 31) :
    let qCh := schedQCh (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
    List.Forall₂ matchesRawPat (mathRawIterPats qCh t k)
      (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
        (rvThreadEnv rv L cid t) M₀ [4] [(0, k)] (mathBodyItemsDrf (56320 + 28672 * (t / 128)) (t / 128))).1 := by
  set envI := iterListEnv (rvThreadEnv rv L cid t) [(0, k)]
  have hp0 : envI (.param 0 .w32) = some (.int sz.B) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp16 : envI (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp48 : envI (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
  have hcx : envI (.sreg .ctaidX) = some (.int s.val) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
  have hiter : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
  obtain ⟨_, _, _, ht19, ht28, ht31, ht38, ht47, ht50, _, ht57, ht64, ht67⟩ :=
    eval_math_loop_guards (env := envI) F hSafe hp0 hp16 hp48 hcx hiter hk hTlt
  set qCh := schedQCh (schedSplitsOf (ctxLenOf i))
    (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
  set m := qCount qCh k
  have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
  simp only [mathBodyItemsDrf, evalItemsTaggedExtRV,
    show iterListEnv (rvThreadEnv rv L cid t) [(0, k)] = envI from rfl,
    ht19, ht28, ht31, ht38, ht47, ht50, ht57, ht64, ht67, hconst1,
    ifwb_11, ifwb_1, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    List.nil_append, List.cons_append, List.append_nil, apply_ite Prod.fst]
  unfold mathRawIterPats
  have hm3 : qCount qCh k % 3 = 0 ∨ qCount qCh k % 3 = 1 ∨ qCount qCh k % 3 = 2 := by omega
  have hm13 : (qCount qCh k - 1) % 3 = 0 ∨ (qCount qCh k - 1) % 3 = 1 ∨ (qCount qCh k - 1) % 3 = 2 := by omega
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hreassoc : ∀ {α : Type} (a b c d e f g : List α),
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) = (a ++ b ++ c) ++ ((d ++ e ++ f) ++ g) := by
    intro α a b c d e f g; simp [List.append_assoc]
  simp only [List.append_assoc, m]
  rw [hreassoc]
  apply forall₂_append
  · cases hq : qCh k
    · simp [hq]
    · by_cases hmp : 0 < qCount qCh k
      · rcases hm13 with h | h | h <;>
          simp [hq, hmp, h, oQEmpty, matchesRawPat, matchesPat]
      · simp [hq, hmp]
  · apply forall₂_append
    · cases hq : qCh k
      · simp [hq]
      · rcases hm3 with h | h | h <;>
          simp [hq, h, oQFull, matchesRawPat, matchesPat]
    · rcases hk3 with h | h | h <;>
        simp [h, oKVFull, oKVEmpty, matchesRawPat, matchesPat, Nat.add_assoc] <;>
        repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, ⟨rfl, by congr 1; omega⟩, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩) | (congr 1; omega))

private theorem eval_math_tagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {t : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) (ht : t < 512) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? = some xs ∧
      List.Forall₂ matchesPat (mathTagProg T qCh t) xs := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  obtain ⟨h343, _, hTlt⟩ := hSafe.2.2 s
  change T < 2 ^ 31 at hTlt
  have hfind := drf_find_math_items ht
  cases hf : DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
  | none => rw [hf] at hfind; cases hfind
  | some grp =>
    rw [hf, Option.map_some, Option.some.injEq] at hfind
    have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? =
        some (DlfSummary.numberRawActsTagged
          (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
            (rvThreadEnv rv L cid t) M₀ [] [] grp.items).1).1 := by
      unfold DlfSummary.allEvaluatedThreadsTaggedRV
      have hntid : DRF.summary.sync.ntid = 640 := rfl
      rw [hntid, toArray_getElem?, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem?_map, List.getElem?_range (show t < 640 by omega), Option.map_some, hf]
    refine ⟨_, hget, ?_⟩
    rw [hfind]
    have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (iterListEnv (rvThreadEnv rv L cid t) []) M₀ (.const 1) = some 1 := rfl
    have hconst0 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (iterListEnv (rvThreadEnv rv L cid t) []) M₀ (.const 0) = some 0 := rfl
    have hbase := evW_sched_drf_base (onC := DlfSummary.evalCarried DLF.summary.carriedFolds (rvThreadEnv rv L cid t) M₀)
      (allowR := true) (env := rvThreadEnv rv L cid t) (s := s) F hSafe.2.1
      (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48])
      (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX])
    have ht7 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (iterListEnv (rvThreadEnv rv L cid t) []) M₀ t7 = some (if 0 < T then 1 else 0) := by
      rw [iterListEnv_nil]; exact evalIntExt_of_evW hbase.2.2.2.2.1
    set rpats : List (TagActPat × Bool) :=
      [(.other, true), (.other, true), (.other, true), (.other, false), (.other, false)] ++
      (List.range T).flatMap (mathRawIterPats qCh t)
    have hexp : rpats.flatMap expandRawPat = mathTagProg T qCh t := by
      simp only [rpats, mathTagProg, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        expandRawPat, List.append_nil, flatMap_flatMap_eq]
      congr 1
      apply List.flatMap_congr; intro k _; exact mathRawIterPats_expand qCh t k
    rw [← hexp]
    apply numberRawActsTagged_forall₂
    simp only [mathGroupItemsDrf, evalItemsTaggedExtRV, hconst1, hconst0, ht7, Option.getD_some,
      ifwb_0, ifwb_10, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.append_nil, rpats]
    have hpfx : List.Forall₂ matchesRawPat
        [(.other, true), (.other, true), (.other, true), (.other, false), (.other, false)]
        [(⟨t, [0], [], false⟩, .contrib (warpObjId (t / 32) 0) 1, 0, true),
         (⟨t, [1], [], false⟩, .contrib (warpObjId (t / 32) 0) 1, 0, true),
         (⟨t, [2], [], false⟩, .contrib (warpObjId (t / 32) 0) 1, 0, true),
         (⟨t, [3], [], false⟩, .contrib (barObjId 0) 1, 0, false),
         (⟨t, [3], [], false⟩, .waitRound (barObjId 0), 0, false)] := by
      refine List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
        (List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
        (List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
        (List.Forall₂.cons ⟨rfl, trivial, fun h => by cases h⟩
        (List.Forall₂.cons ⟨rfl, trivial, fun h => by cases h⟩ List.Forall₂.nil))))
    by_cases hT : 0 < T
    · have ht9 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (iterListEnv (rvThreadEnv rv L cid t) []) M₀ t9 = some (T : ℤ) := by
        rw [iterListEnv_nil]
        exact evalIntExt_of_evW (evW_trips_term
          (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX, h343]; rfl) hT hTlt)
      simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ht9, Option.getD_some, Int.toNat_natCast]
      rw [foldl_pair_append_eq_flatMap]
      simp only [List.nil_append]
      exact forall₂_append hpfx (forall₂_flatMap_range T _ _ fun k hk => eval_math_body_tagged F hSafe.2.1 hcidX ht hk hTlt)
    · have hT0 : T = 0 := by omega
      simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
        show ((some (0 : ℤ) != some 1) = true) by decide, List.append_nil]
      rw [hT0]
      simpa using hpfx

private theorem eval_tma0_body_tagged {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hcidX : cid.x = s.val)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (hTlt : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) < 2 ^ 31) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let res := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce 512
      (rvThreadEnv rv L cid 512) M₀ [22] [(0, k)] tma0LeaderBodyItemsDrf
    List.Forall₂ matchesRawPat (tma0RawIterPats T qCh k) res.1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tma0TagCopiesIter T qCh k) res.2 := by
  set envI := iterListEnv (rvThreadEnv rv L cid 512) [(0, k)]
  have hp0 : envI (.param 0 .w32) = some (.int sz.B) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp16 : envI (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp48 : envI (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
  have hcx : envI (.sreg .ctaidX) = some (.int s.val) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
  have hiter : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
  obtain ⟨ht81, _, ht86, ht98, ht101⟩ := eval_tma_loop_guards (env := envI) F hSafe hp0 hp16 hp48 hcx hiter hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht57, ht64, ht67⟩ :=
    eval_math_loop_guards (env := envI) F hSafe hp0 hp16 hp48 hcx hiter hk hTlt
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  set m' := qCount qCh k + 1
  have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
  have hm3 : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  dsimp only
  simp only [tma0LeaderBodyItemsDrf, evalItemsTaggedExtRV,
    show iterListEnv (rvThreadEnv rv L cid 512) [(0, k)] = envI from rfl,
    ht81, ht86, ht98, ht101, ht57, ht64, ht67, hconst1,
    ifwb_0, ifwb_9, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ite_self,
    List.nil_append, List.cons_append, List.append_nil, apply_ite Prod.fst, apply_ite Prod.snd]
  constructor
  · unfold tma0RawIterPats
    have hreassoc : ∀ {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 rest : List α),
        a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ (a9 ++ (a10 ++ (a11 ++ (a12 ++ rest)))))))))))) =
        (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12) ++ rest := by
      intro α a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 rest; simp [List.append_assoc]
    simp only [List.append_assoc]
    rw [hreassoc]
    apply forall₂_append
    · cases hp : prefQ qCh T k
      · simp [hp, qCh, T]
      · rcases hm3 with hm | hm | hm <;>
          simp [hp, hm, m', qCh, T, oQEmpty, matchesRawPat, matchesPat] <;>
          repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, ⟨rfl, rfl⟩, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩))
    · rcases hk3 with h | h | h <;>
        simp [h, oKVEmpty, matchesRawPat, matchesPat] <;>
        repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, ⟨rfl, rfl⟩, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩))
  · unfold tma0TagCopiesIter
    have hreassoc6 : ∀ {α : Type} (a0 a1 a2 a3 a4 a5 rest : List α),
        a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ rest))))) =
        (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5) ++ rest := by
      intro α a0 a1 a2 a3 a4 a5 rest; simp [List.append_assoc]
    simp only [List.append_assoc]
    rw [hreassoc6]
    apply forall₂_append
    · cases hp : prefQ qCh T k
      · simp [hp, qCh, T]
      · rcases hm3 with hm | hm | hm <;>
          simp [hp, hm, m', qCh, T, oQFull, matchesPat]
    · rcases hk3 with h | h | h <;>
        simp [h, oKVFull, matchesPat]

private theorem eval_tmaG_body_tagged {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {g k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hcidX : cid.x = s.val) (hg1 : 1 ≤ g) (hg3 : g ≤ 3)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (hTlt : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) < 2 ^ 31) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let tid := 512 + 32 * g
    let res := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce tid
      (rvThreadEnv rv L cid tid) M₀ [11] [(0, k)] (tmaGLeaderBodyItemsDrf g)
    List.Forall₂ matchesRawPat (tmaGRawIterPats T qCh g k) res.1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tmaGTagCopiesIter g k) res.2 := by
  set tid := 512 + 32 * g
  set envI := iterListEnv (rvThreadEnv rv L cid tid) [(0, k)]
  have hp0 : envI (.param 0 .w32) = some (.int sz.B) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp16 : envI (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp48 : envI (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
  have hcx : envI (.sreg .ctaidX) = some (.int s.val) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
  have hiter : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
  obtain ⟨_, _, ht86, ht98, ht101⟩ := eval_tma_loop_guards (env := envI) F hSafe hp0 hp16 hp48 hcx hiter hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht57, ht64, ht67⟩ :=
    eval_math_loop_guards (env := envI) F hSafe hp0 hp16 hp48 hcx hiter hk hTlt
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  set m' := qCount qCh k + 1
  have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
  have hm3 : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  dsimp only
  simp only [tmaGLeaderBodyItemsDrf, evalItemsTaggedExtRV,
    show iterListEnv (rvThreadEnv rv L cid tid) [(0, k)] = envI from rfl,
    ht86, ht98, ht101, ht57, ht64, ht67, hconst1,
    ifwb_0, ifwb_9, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ite_self,
    List.nil_append, List.cons_append, List.append_nil, apply_ite Prod.fst, apply_ite Prod.snd]
  constructor
  · unfold tmaGRawIterPats
    have hreassoc3 : ∀ {α : Type} (a0 a1 a2 rest : List α),
        a0 ++ (a1 ++ (a2 ++ rest)) = (a0 ++ a1 ++ a2) ++ rest := by
      intro α a0 a1 a2 rest; simp [List.append_assoc]
    simp only [List.append_assoc]
    rw [hreassoc3]
    apply forall₂_append
    · cases hp : prefQ qCh T k
      · simp [hp, qCh, T]
      · rcases hm3 with hm | hm | hm <;>
          simp [hp, hm, m', qCh, T, matchesRawPat, matchesPat]
    · rcases hk3 with h | h | h <;>
        simp [h, tid, oKVEmpty, matchesRawPat, matchesPat, Nat.add_assoc] <;>
        repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, ⟨rfl, by congr 1; omega⟩, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun hh => by cases hh⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩) | (congr 1; omega))
  · unfold tmaGTagCopiesIter
    rcases hk3 with h | h | h <;>
      simp [h, tid, oKVFull, matchesPat, Nat.add_assoc] <;>
      repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, by congr 1; omega⟩) | (apply List.Forall₂.cons; exact trivial) | (congr 1; omega))

private theorem eval_tma0_tagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let res := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce 512
      (rvThreadEnv rv L cid 512) M₀ [] [] tma0LeaderItemsDrf
    List.Forall₂ matchesPat (tma0TagProg T qCh) (DlfSummary.numberRawActsTagged res.1).1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tma0TagCopies T qCh) res.2 := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  obtain ⟨_, h183, hTlt⟩ := hSafe.2.2 s
  change T < 2 ^ 31 at hTlt
  have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid 512) []) M₀ (.const 1) = some 1 := rfl
  have hbase := evW_sched_drf_base (onC := DlfSummary.evalCarried DLF.summary.carriedFolds (rvThreadEnv rv L cid 512) M₀)
    (allowR := true) (env := rvThreadEnv rv L cid 512) (s := s) F hSafe.2.1
    (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48])
    (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX])
  have ht72 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid 512) []) M₀ t72 = some (if 0 < T then 1 else 0) := by
    rw [iterListEnv_nil]; exact evalIntExt_of_evW hbase.2.2.2.2.2.1
  dsimp only
  simp only [tma0LeaderItemsDrf, evalItemsTaggedExtRV, hconst1, ht72,
    ifwb_0, ifwb_9, ifwb_10, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    List.nil_append, List.cons_append, List.append_nil]
  have hpfx : List.Forall₂ matchesRawPat
      [(.other, true), (.other, true), (.other, true), (.other, true), (.other, true), (.other, false), (.other, false)]
      [(⟨512, [0], [], false⟩, .contrib (warpObjId 16 0) 1, 0, true),
       (⟨512, [1], [], false⟩, .contrib (warpObjId 16 0) 1, 0, true),
       (⟨512, [2], [], false⟩, .contrib (warpObjId 16 0) 1, 0, true),
       (⟨512, [3], [], false⟩, .contrib (warpObjId 16 0) 1, 0, true),
       (⟨512, [4], [], false⟩, .contrib (warpObjId 16 0) 1, 0, true),
       (⟨512, [17], [], false⟩, .contrib (barObjId 0) 1, 0, false),
       (⟨512, [17], [], false⟩, .waitRound (barObjId 0), 0, false)] := by
    repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun h => by cases h⟩))
  by_cases hT : 0 < T
  · have ht74 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (iterListEnv (rvThreadEnv rv L cid 512) []) M₀ t74 = some (T : ℤ) := by
      rw [iterListEnv_nil]
      exact evalIntExt_of_evW (evW_trips_term
        (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX, h183]; rfl) hT hTlt)
    simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ht74, Option.getD_some, Int.toNat_natCast]
    rw [foldl_pair_append_eq_flatMap]
    simp only [List.nil_append]
    constructor
    · set rpats : List (TagActPat × Bool) :=
        [(.other, true), (.other, true), (.other, true), (.other, true), (.other, true), (.other, false), (.other, false),
         (.other, true), (.other, false), (.other, false), (.other, false)] ++
        (List.range T).flatMap (tma0RawIterPats T qCh)
      have hexp : rpats.flatMap expandRawPat = tma0TagProg T qCh := by
        simp only [rpats, tma0TagProg, hT, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          expandRawPat, List.append_nil, flatMap_flatMap_eq, List.replicate, List.cons_append, List.nil_append]
        have hfl : (List.range T).flatMap (fun k => (tma0RawIterPats T qCh k).flatMap expandRawPat) =
            (List.range T).flatMap (tma0TagIter T qCh) :=
          List.flatMap_congr (fun k _ => tma0RawIterPats_expand T qCh k)
        rw [hfl]
      rw [← hexp]
      apply numberRawActsTagged_forall₂
      simp only [rpats, List.cons_append, List.nil_append, List.append_assoc]
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun hh => by cases hh⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun hh => by cases hh⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun hh => by cases hh⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun hh => by cases hh⟩
      apply List.Forall₂.cons ⟨rfl, trivial, fun hh => by cases hh⟩
      exact forall₂_flatMap_range T _ _ fun k hk => (eval_tma0_body_tagged F hSafe.2.1 hcidX hk hTlt).1
    · unfold tma0TagCopies
      change List.Forall₂ (List.Forall₂ matchesPat)
        (if 0 < T then
          [[.other, .contrib ⟨512, [19], [], true⟩ (oQFull 0)],
           [.other, .contrib ⟨512, [20], [], true⟩ (oQFull 0)]] ++
          (List.range T).flatMap (tma0TagCopiesIter T qCh) else []) _
      simp only [hT, ↓reduceIte, List.cons_append, List.nil_append]
      apply List.Forall₂.cons (by simp [oQFull, matchesPat])
      apply List.Forall₂.cons (by simp [oQFull, matchesPat])
      exact forall₂_flatMap_range T _ _ fun k hk => (eval_tma0_body_tagged F hSafe.2.1 hcidX hk hTlt).2
  · simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      show ((some (0 : ℤ) != some 1) = true) by decide, List.append_nil, tma0TagCopies]
    constructor
    · have hexp : ([(.other, true), (.other, true), (.other, true), (.other, true), (.other, true),
          (.other, false), (.other, false)] : List (TagActPat × Bool)).flatMap expandRawPat = tma0TagProg T qCh := by
        simp [tma0TagProg, hT, expandRawPat]
      rw [← hexp]
      exact numberRawActsTagged_forall₂ hpfx
    · simp only [show ¬(0 < schedTrips splits sq ssp eq esp) from hT, ↓reduceIte]
      exact List.Forall₂.nil

private theorem eval_tmaG_tagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {g : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let tid := 512 + 32 * g
    let res := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce tid
      (rvThreadEnv rv L cid tid) M₀ [] [] (tmaGLeaderItemsDrf g)
    List.Forall₂ matchesPat (tmaGTagProg T qCh g) (DlfSummary.numberRawActsTagged res.1).1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tmaGTagCopies T g) res.2 := by
  set tid := 512 + 32 * g
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  obtain ⟨_, h183, hTlt⟩ := hSafe.2.2 s
  change T < 2 ^ 31 at hTlt
  have hconst1 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid tid) []) M₀ (.const 1) = some 1 := rfl
  have hconst0 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid tid) []) M₀ (.const 0) = some 0 := rfl
  have hbase := evW_sched_drf_base (onC := DlfSummary.evalCarried DLF.summary.carriedFolds (rvThreadEnv rv L cid tid) M₀)
    (allowR := true) (env := rvThreadEnv rv L cid tid) (s := s) F hSafe.2.1
    (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48])
    (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX])
  have ht72 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid tid) []) M₀ t72 = some (if 0 < T then 1 else 0) := by
    rw [iterListEnv_nil]; exact evalIntExt_of_evW hbase.2.2.2.2.2.1
  dsimp only
  simp only [tmaGLeaderItemsDrf, evalItemsTaggedExtRV, hconst1, hconst0, ht72, Option.getD_some,
    ifwb_0, ifwb_9, ifwb_10, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    List.nil_append, List.cons_append, List.append_nil]
  have hpfx : List.Forall₂ matchesRawPat
      [(.other, true), (.other, true), (.other, true), (.other, true), (.other, false), (.other, false)]
      [(⟨tid, [0], [], false⟩, .contrib (warpObjId (tid / 32) 0) 1, 0, true),
       (⟨tid, [1], [], false⟩, .contrib (warpObjId (tid / 32) 0) 1, 0, true),
       (⟨tid, [2], [], false⟩, .contrib (warpObjId (tid / 32) 0) 1, 0, true),
       (⟨tid, [3], [], false⟩, .contrib (warpObjId (tid / 32) 0) 1, 0, true),
       (⟨tid, [10], [], false⟩, .contrib (barObjId 0) 1, 0, false),
       (⟨tid, [10], [], false⟩, .waitRound (barObjId 0), 0, false)] := by
    repeat (first | exact List.Forall₂.nil | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩) | (apply List.Forall₂.cons; exact ⟨rfl, trivial, fun h => by cases h⟩))
  by_cases hT : 0 < T
  · have ht74 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (iterListEnv (rvThreadEnv rv L cid tid) []) M₀ t74 = some (T : ℤ) := by
      rw [iterListEnv_nil]
      exact evalIntExt_of_evW (evW_trips_term
        (by simp [rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX, h183]; rfl) hT hTlt)
    simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, ht74, Option.getD_some, Int.toNat_natCast]
    rw [foldl_pair_append_eq_flatMap]
    simp only [List.nil_append]
    constructor
    · set rpats : List (TagActPat × Bool) :=
        [(.other, true), (.other, true), (.other, true), (.other, true), (.other, false), (.other, false)] ++
        (List.range T).flatMap (tmaGRawIterPats T qCh g)
      have hexp : rpats.flatMap expandRawPat = tmaGTagProg T qCh g := by
        simp only [rpats, tmaGTagProg, hT, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          expandRawPat, List.append_nil, flatMap_flatMap_eq, List.replicate]
        congr 1
        apply List.flatMap_congr; intro k _; exact tmaGRawIterPats_expand T qCh g k
      rw [← hexp]
      apply numberRawActsTagged_forall₂
      simpa only [rpats, tid, List.cons_append, List.nil_append, List.append_assoc] using
        forall₂_append hpfx (forall₂_flatMap_range T _ _ fun k hk => (eval_tmaG_body_tagged F hSafe.2.1 hcidX hg1 hg3 hk hTlt).1)
    · unfold tmaGTagCopies
      simp only [show 0 < schedTrips splits sq ssp eq esp from hT, ↓reduceIte]
      exact forall₂_flatMap_range T _ _ fun k hk => (eval_tmaG_body_tagged F hSafe.2.1 hcidX hg1 hg3 hk hTlt).2
  · simp only [hT, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      show ((some (0 : ℤ) != some 1) = true) by decide, List.append_nil, tmaGTagCopies]
    constructor
    · have hexp : ([(.other, true), (.other, true), (.other, true), (.other, true),
          (.other, false), (.other, false)] : List (TagActPat × Bool)).flatMap expandRawPat = tmaGTagProg T qCh g := by
        simp [tmaGTagProg, hT, expandRawPat]
      rw [← hexp]
      exact numberRawActsTagged_forall₂ hpfx
    · simp only [show ¬(0 < schedTrips splits sq ssp eq esp) from hT, ↓reduceIte]
      exact List.Forall₂.nil

private theorem eval_all_tagged_copies_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let allCps := ((List.range 640).map fun t =>
      match DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
      | none => (([], []), [])
      | some g =>
        let (raw, copies) := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
          (rvThreadEnv rv L cid t) M₀ [] [] g.items
        (DlfSummary.numberRawActsTagged raw, copies)).flatMap (·.2)
    List.Forall₂ (List.Forall₂ matchesPat)
      (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3) allCps := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  have hmatch := evalCtaThreadRV_match (s := s) F hSafe hcidX
  set cpOf : Nat → List (List (SyncActTag × SyncAct × ℤ)) := fun t =>
    match DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
    | none => []
    | some g => (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
        (rvThreadEnv rv L cid t) M₀ [] [] g.items).2
  have hflat : (((List.range 640).map fun t =>
      match DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
      | none => (([], []), [])
      | some g =>
        let (raw, copies) := evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
          (rvThreadEnv rv L cid t) M₀ [] [] g.items
        (DlfSummary.numberRawActsTagged raw, copies)).flatMap (·.2)) =
      (List.range 640).flatMap (fun t =>
        if t = 512 then cpOf 512 else if t = 544 then cpOf 544 else if t = 576 then cpOf 576 else if t = 608 then cpOf 608 else []) := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro t ht
    have ht640 : t < 640 := List.mem_range.mp ht
    by_cases h512 : t = 512
    · subst h512; dsimp only [cpOf]; generalize DRF.summary.sync.groups.find? (fun g => g.threads.contains 512) = x; cases x <;> rfl
    · by_cases h544 : t = 544
      · subst h544; dsimp only [cpOf]; generalize DRF.summary.sync.groups.find? (fun g => g.threads.contains 544) = x; cases x <;> rfl
      · by_cases h576 : t = 576
        · subst h576; dsimp only [cpOf]; generalize DRF.summary.sync.groups.find? (fun g => g.threads.contains 576) = x; cases x <;> rfl
        · by_cases h608 : t = 608
          · subst h608; dsimp only [cpOf]; generalize DRF.summary.sync.groups.find? (fun g => g.threads.contains 608) = x; cases x <;> rfl
          · simp only [h512, h544, h576, h608, ↓reduceIte]
            have hm := (hmatch t ht640).2.1
            simp only [h512, h544, h576, h608, ↓reduceIte, List.map_nil] at hm
            have hcp_nil : (DLF.summary.evalCtaThreadRV L cid M₀ rv t).2 = [] := by
              cases hc : (DLF.summary.evalCtaThreadRV L cid M₀ rv t).2 with
              | nil => rfl
              | cons _ _ => rw [hc] at hm; simp at hm
            unfold DlfSummary.evalCtaThreadRV at hcp_nil
            rw [← drf_sync_eq] at hcp_nil
            cases hf : DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
            | none => rfl
            | some grp =>
              rw [hf] at hcp_nil
              have hst := (evalItemsTaggedExtRV_strip DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
                (rvThreadEnv rv L cid t) M₀ [] [] grp.items).2
              rw [hcp_nil] at hst
              cases hc : (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
                (rvThreadEnv rv L cid t) M₀ [] [] grp.items).2 with
              | nil => rfl
              | cons _ _ => rw [hc] at hst; simp at hst
  dsimp only
  rw [hflat, flatMap_range640_copies]
  have h512 : List.Forall₂ (List.Forall₂ matchesPat) (tma0TagCopies T qCh) (cpOf 512) := by
    have hf := drf_find_tma0_items
    cases h : DRF.summary.sync.groups.find? (fun g => g.threads.contains 512) with
    | none => rw [h] at hf; cases hf
    | some grp =>
      rw [h, Option.map_some, Option.some.injEq] at hf
      simp only [cpOf, h, hf]
      exact (eval_tma0_tagged_match F hSafe hcidX).2
  have hG : ∀ g, 1 ≤ g → g ≤ 3 → List.Forall₂ (List.Forall₂ matchesPat) (tmaGTagCopies T g) (cpOf (512 + 32 * g)) := by
    intro g hg1 hg3
    have hf := drf_find_tmaG_items hg1 hg3
    cases h : DRF.summary.sync.groups.find? (fun grp => grp.threads.contains (512 + 32 * g)) with
    | none => rw [h] at hf; cases hf
    | some grp =>
      rw [h, Option.map_some, Option.some.injEq] at hf
      simp only [cpOf, h, hf]
      exact (eval_tmaG_tagged_match F hSafe hcidX hg1 hg3).2
  have h544 := hG 1 (by decide) (by decide)
  have h576 := hG 2 (by decide) (by decide)
  have h608 := hG 3 (by decide) (by decide)
  simpa only [List.append_assoc] using forall₂_append (forall₂_append (forall₂_append h512 h544) h576) h608

/-! ### Clean Event Lookup Corollaries under the Transported `mqaPlan` -/

private theorem lookup_math_events {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {t k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) (ht : t < 512)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    let baseIdx := 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum
    let m := qCount qCh k
    let qRelLen := if qCh k && decide (0 < m) then 1 else 0
    let qWaitLen := if qCh k then 1 else 0
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? = some xs ∧
      (qCh k = true → 0 < m →
        ∃ a n, xs[baseIdx]? = some (⟨t, [4, (m - 1) % 3], [(0, k)], false⟩, .contrib (oQEmpty ((m - 1) % 3)) a, n) ∧
          ∀ h : t < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨t, h⟩, baseIdx) = (((m - 1) / 3 : Nat) : ℤ)) ∧
      (qCh k = true →
        ∃ p n, xs[baseIdx + qRelLen]? = some (⟨t, [4, 3 + m % 3], [(0, k)], false⟩, .waitParity (oQFull (m % 3)) p, n) ∧
          ∀ h : t < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨t, h⟩, baseIdx + qRelLen) = ((m / 3 : Nat) : ℤ)) ∧
      (∃ p n, xs[baseIdx + qRelLen + qWaitLen]? =
          some (⟨t, [4, 6 + k % 3], [(0, k)], false⟩, .waitParity (oKVFull (t / 128) (k % 3)) p, n) ∧
        ∀ h : t < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv,
          P.num (⟨t, h⟩, baseIdx + qRelLen + qWaitLen) = ((k / 3 : Nat) : ℤ)) ∧
      (∃ a n, xs[baseIdx + qRelLen + qWaitLen + 3]? =
          some (⟨t, [4, 21 + k % 3], [(0, k)], false⟩, .contrib (oKVEmpty (t / 128) (k % 3)) a, n) ∧
        ∀ h : t < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv,
          P.num (⟨t, h⟩, baseIdx + qRelLen + qWaitLen + 3) = ((k / 3 : Nat) : ℤ)) := by
  intro splits sq ssp eq esp T qCh P
  dsimp only
  change k < T at hk
  obtain ⟨xs, hxs, hf2⟩ := eval_math_tagged_match F hSafe hcidX ht
  refine ⟨xs, hxs, ?_, ?_, ?_, ?_⟩
  all_goals (
    have hsum_eq : ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum =
        ((List.range k).map (fun m => (mathIter qCh (t / 128) (t / 32) m).length)).sum :=
      flatMap_range_sum_eq k _ _ (fun m _ => mathTagIter_len qCh t m)
    have hcta : ∀ h' : t < (allThreadsR T qCh).size, (allThreadsR T qCh)[t]'h' =
        mathProg T qCh (t / 128) (t / 32) := by
      intro h'; rw [allThreadsR_cta (show t < 640 by omega)]; simp [ctaProgR, ht]
    have hpfx_len : (mkWarpSync (t / 32) 0 10 ++ mkWarpSync (t / 32) 1 20 ++ mkWarpSync (t / 32) 2 30 ++ mkBar0).length = 8 := rfl
    have hprog_eq : mathProg T qCh (t / 128) (t / 32) =
        (mkWarpSync (t / 32) 0 10 ++ mkWarpSync (t / 32) 1 20 ++ mkWarpSync (t / 32) 2 30 ++ mkBar0) ++
        (List.range T).flatMap (mathIter qCh (t / 128) (t / 32)) := by
      simp [mathProg, List.append_assoc])
  · intro hqk hmpos
    have hj : 0 < (mathTagIter qCh t k).length := by unfold mathTagIter; simp [hqk, hmpos]
    have hpat : (mathTagProg T qCh t)[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum]? =
        some (.contrib ⟨t, [4, (qCount qCh k - 1) % 3], [(0, k)], false⟩ (oQEmpty ((qCount qCh k - 1) % 3))) := by
      unfold mathTagProg
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
      have h1 := flatMap_range_getElem?_at T (mathTagIter qCh t) hk hj
      rw [Nat.add_zero] at h1; rw [h1]; unfold mathTagIter; simp [hqk, hmpos]
    obtain ⟨⟨tg, act, n⟩, hget, hm⟩ := forall₂_getElem?_of_left hf2 hpat
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨a, n, hget, fun h => ?_⟩
      dsimp only [P, mqaPlan]
      have hgetR : ((allThreadsR T qCh)[t]'(hT_size ▸ h))[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum]? =
          (mathIter qCh (t / 128) (t / 32) k)[0]? := by
        rw [hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfx_len, Nat.add_sub_cancel_left, hsum_eq]
        have h2 := flatMap_range_getElem?_at T (mathIter qCh (t / 128) (t / 32)) hk (by rw [← mathTagIter_len]; exact hj)
        simpa using h2
      rw [hgetR]; unfold mathIter; simp [hqk, hmpos]
    | _ => exact absurd hm (by simp [matchesPat])
  · intro hqk
    let off := if qCh k && decide (0 < qCount qCh k) then 1 else 0
    have hj : off < (mathTagIter qCh t k).length := by
      dsimp only [off]; unfold mathTagIter; by_cases hm : 0 < qCount qCh k <;> simp [hqk, hm]
    have hpat : (mathTagProg T qCh t)[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off]? =
        some (.waitParity ⟨t, [4, 3 + qCount qCh k % 3], [(0, k)], false⟩ (oQFull (qCount qCh k % 3))) := by
      unfold mathTagProg
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        show 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off - 8 =
          ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off by omega,
        flatMap_range_getElem?_at T (mathTagIter qCh t) hk hj]
      dsimp only [off]; unfold mathTagIter; by_cases hm : 0 < qCount qCh k <;> simp [hqk, hm]
    obtain ⟨⟨tg, act, n⟩, hget, hm⟩ := forall₂_getElem?_of_left hf2 hpat
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨p, n, hget, fun h => ?_⟩
      dsimp only [P, mqaPlan]
      have hgetR : ((allThreadsR T qCh)[t]'(hT_size ▸ h))[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off]? =
          (mathIter qCh (t / 128) (t / 32) k)[off]? := by
        rw [hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfx_len,
          show 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off - 8 =
            ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off by omega, hsum_eq]
        exact flatMap_range_getElem?_at T (mathIter qCh (t / 128) (t / 32)) hk (by rw [← mathTagIter_len]; exact hj)
      rw [hgetR]; dsimp only [off]; unfold mathIter; by_cases hm : 0 < qCount qCh k <;> simp [hqk, hm]
    | _ => exact absurd hm (by simp [matchesPat])
  · let off := (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0)
    have hj : off < (mathTagIter qCh t k).length := by
      dsimp only [off]; unfold mathTagIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    have hpat : (mathTagProg T qCh t)[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
        (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0)]? =
        some (.waitParity ⟨t, [4, 6 + k % 3], [(0, k)], false⟩ (oKVFull (t / 128) (k % 3))) := by
      have hidx : 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
          (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) =
          8 + (((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off) := by omega
      rw [hidx]; unfold mathTagProg
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at T (mathTagIter qCh t) hk hj]
      dsimp only [off]; unfold mathTagIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    obtain ⟨⟨tg, act, n⟩, hget, hm⟩ := forall₂_getElem?_of_left hf2 hpat
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨p, n, hget, fun h => ?_⟩
      dsimp only [P, mqaPlan]
      have hidx : 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
          (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) =
          8 + (((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off) := by omega
      rw [hidx, hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfx_len, Nat.add_sub_cancel_left, hsum_eq,
        flatMap_range_getElem?_at T (mathIter qCh (t / 128) (t / 32)) hk (by rw [← mathTagIter_len]; exact hj)]
      dsimp only [off]; unfold mathIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    | _ => exact absurd hm (by simp [matchesPat])
  · let off := (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) + 3
    have hj : off < (mathTagIter qCh t k).length := by
      dsimp only [off]; unfold mathTagIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    have hpat : (mathTagProg T qCh t)[8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
        (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) + 3]? =
        some (.contrib ⟨t, [4, 21 + k % 3], [(0, k)], false⟩ (oKVEmpty (t / 128) (k % 3))) := by
      have hidx : 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
          (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) + 3 =
          8 + (((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off) := by omega
      rw [hidx]; unfold mathTagProg
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at T (mathTagIter qCh t) hk hj]
      dsimp only [off]; unfold mathTagIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    obtain ⟨⟨tg, act, n⟩, hget, hm⟩ := forall₂_getElem?_of_left hf2 hpat
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨a, n, hget, fun h => ?_⟩
      dsimp only [P, mqaPlan]
      have hidx : 8 + ((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum +
          (if qCh k && decide (0 < qCount qCh k) then 1 else 0) + (if qCh k then 1 else 0) + 3 =
          8 + (((List.range k).map (fun m => (mathTagIter qCh t m).length)).sum + off) := by omega
      rw [hidx, hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfx_len, Nat.add_sub_cancel_left, hsum_eq,
        flatMap_range_getElem?_at T (mathIter qCh (t / 128) (t / 32)) hk (by rw [← mathTagIter_len]; exact hj)]
      dsimp only [off]; unfold mathIter; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k <;> simp [hq, hm]
    | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_tma0_waits {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    let m' := qCount qCh k + 1
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512]? = some xs ∧
      (prefQ qCh T k = true →
        ∃ idx p n, xs[idx]? = some (⟨512, [22, m' % 3], [(0, k)], false⟩, .waitParity (oQEmpty (m' % 3)) p, n) ∧
          ∀ h : 512 < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨512, h⟩, idx) = ((m' / 3 : Nat) : ℤ) - 1) ∧
      (∃ idx p n, xs[idx]? = some (⟨512, [22, 14 + k % 3], [(0, k)], false⟩, .waitParity (oKVEmpty 0 (k % 3)) p, n) ∧
        ∀ h : 512 < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨512, h⟩, idx) = ((k / 3 : Nat) : ℤ) - 1) := by
  intro splits sq ssp eq esp T qCh P m'
  dsimp only [m']
  change k < T at hk
  have hT : 0 < T := by omega
  have hfind := drf_find_tma0_items
  cases hf : DRF.summary.sync.groups.find? (fun g => g.threads.contains 512) with
  | none => rw [hf] at hfind; cases hfind
  | some grp =>
    rw [hf, Option.map_some, Option.some.injEq] at hfind
    have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512]? =
        some (DlfSummary.numberRawActsTagged
          (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce 512
            (rvThreadEnv rv L cid 512) M₀ [] [] tma0LeaderItemsDrf).1).1 := by
      unfold DlfSummary.allEvaluatedThreadsTaggedRV
      have hntid : DRF.summary.sync.ntid = 640 := rfl
      rw [hntid, toArray_getElem?, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem?_map, List.getElem?_range (by decide : 512 < 640), Option.map_some, hf, hfind]
    have hf2 := (eval_tma0_tagged_match F hSafe hcidX).1
    have hsum_eq : ((List.range k).map (fun m => (tma0TagIter T qCh m).length)).sum =
        ((List.range k).map (fun m => (tma0Iter T qCh true m).length)).sum :=
      flatMap_range_sum_eq k _ _ (fun m _ => tma0TagIter_len T qCh m)
    have hcta : ∀ h' : 512 < (allThreadsR T qCh).size, (allThreadsR T qCh)[512]'h' = tma0Prog T qCh true := by
      intro h'
      have h1 := allThreadsR_cta (T := T) (qCh := qCh) (by decide : 512 < 640)
      simpa [ctaProgR] using h1
    let pfxR : List RAct := mkWarpSync 16 0 10 ++ mkWarpSync 16 1 20 ++ mkWarpSync 16 2 30 ++
      mkWarpSync 16 3 40 ++ mkWarpSync 16 4 50 ++ mkBar0 ++ mkWarpSync 16 5 110 ++
      [(SyncAct.contrib oCopyQ0 1, 0, 120), (SyncAct.contrib oCopyW0 1, 0, 125), (SyncAct.contrib (oQFull 0) 1, 0, 130)]
    have hpfxR_len : pfxR.length = 17 := rfl
    have hprog_eq : tma0Prog T qCh true = pfxR ++ (List.range T).flatMap (tma0Iter T qCh true) := by
      simp [tma0Prog, pfxR, hT, List.append_assoc]
    have htag_eq : tma0TagProg T qCh = List.replicate 17 .other ++ (List.range T).flatMap (tma0TagIter T qCh) := by
      simp [tma0TagProg, hT, List.replicate_add]
    refine ⟨_, hget, ?_, ?_⟩
    · intro hpref
      let idx := 17 + ((List.range k).map (fun m => (tma0TagIter T qCh m).length)).sum
      have hj : 0 < (tma0TagIter T qCh k).length := by unfold tma0TagIter; simp [hpref]
      have hpat : (tma0TagProg T qCh)[idx]? =
          some (.waitParity ⟨512, [22, (qCount qCh k + 1) % 3], [(0, k)], false⟩ (oQEmpty ((qCount qCh k + 1) % 3))) := by
        rw [htag_eq, List.getElem?_append_right (by simp only [List.length_replicate, idx]; omega), List.length_replicate]
        simp only [idx, Nat.add_sub_cancel_left]
        have h1 := flatMap_range_getElem?_at T (tma0TagIter T qCh) hk hj
        rw [Nat.add_zero] at h1; rw [h1]; unfold tma0TagIter; simp [hpref]
      obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat
      cases act with
      | waitParity o p =>
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨idx, p, n, hgi, fun h => ?_⟩
        dsimp only [P, mqaPlan]
        rw [hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfxR_len]
        simp only [idx, Nat.add_sub_cancel_left, hsum_eq]
        have h2 := flatMap_range_getElem?_at T (tma0Iter T qCh true) hk (by rw [← tma0TagIter_len]; exact hj)
        rw [Nat.add_zero] at h2; rw [h2]; unfold tma0Iter; simp [hpref]
      | _ => exact absurd hm (by simp [matchesPat])
    · let off := (if prefQ qCh T k then 6 else 0) + 2
      let idx := 17 + (((List.range k).map (fun m => (tma0TagIter T qCh m).length)).sum + off)
      have hj : off < (tma0TagIter T qCh k).length := by dsimp only [off]; unfold tma0TagIter; cases prefQ qCh T k <;> simp
      have hpat : (tma0TagProg T qCh)[idx]? =
          some (.waitParity ⟨512, [22, 14 + k % 3], [(0, k)], false⟩ (oKVEmpty 0 (k % 3))) := by
        rw [htag_eq, List.getElem?_append_right (by simp only [List.length_replicate, idx]; omega), List.length_replicate]
        simp only [idx, Nat.add_sub_cancel_left, flatMap_range_getElem?_at T (tma0TagIter T qCh) hk hj]
        dsimp only [off]; unfold tma0TagIter; cases prefQ qCh T k <;> simp
      obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat
      cases act with
      | waitParity o p =>
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨idx, p, n, hgi, fun h => ?_⟩
        dsimp only [P, mqaPlan]
        rw [hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfxR_len]
        simp only [idx, Nat.add_sub_cancel_left, hsum_eq,
          flatMap_range_getElem?_at T (tma0Iter T qCh true) hk (by rw [← tma0TagIter_len]; exact hj)]
        dsimp only [off]; unfold tma0Iter mkWarpSync; cases prefQ qCh T k <;> simp
      | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_tmaG_wait {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {g k : Nat}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val) (hg1 : 1 ≤ g) (hg3 : g ≤ 3)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    let tid := 512 + 32 * g
    ∃ xs idx p n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
      xs[idx]? = some (⟨tid, [11, 4 + k % 3], [(0, k)], false⟩, .waitParity (oKVEmpty g (k % 3)) p, n) ∧
      ∀ h : tid < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid, h⟩, idx) = ((k / 3 : Nat) : ℤ) - 1 := by
  intro splits sq ssp eq esp T qCh P tid
  change k < T at hk
  have hT : 0 < T := by omega
  have hfind := drf_find_tmaG_items hg1 hg3
  cases hf : DRF.summary.sync.groups.find? (fun grp => grp.threads.contains tid) with
  | none => rw [hf] at hfind; cases hfind
  | some grp =>
    rw [hf, Option.map_some, Option.some.injEq] at hfind
    have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? =
        some (DlfSummary.numberRawActsTagged
          (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce tid
            (rvThreadEnv rv L cid tid) M₀ [] [] (tmaGLeaderItemsDrf g)).1).1 := by
      unfold DlfSummary.allEvaluatedThreadsTaggedRV
      have hntid : DRF.summary.sync.ntid = 640 := rfl
      rw [hntid, toArray_getElem?, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem?_map, List.getElem?_range (show tid < 640 by omega), Option.map_some, hf, hfind]
    have hf2 := (eval_tmaG_tagged_match F hSafe hcidX hg1 hg3).1
    have hsum_eq : ((List.range k).map (fun m => (tmaGTagIter T qCh g m).length)).sum =
        ((List.range k).map (fun m => (tmaGIter T qCh g true m).length)).sum :=
      flatMap_range_sum_eq k _ _ (fun m _ => tmaGTagIter_len T qCh g m)
    have hcta : ∀ h' : tid < (allThreadsR T qCh).size, (allThreadsR T qCh)[tid]'h' = tmaGProg T qCh g true := by
      intro h'
      have h1 := allThreadsR_cta (T := T) (qCh := qCh) (show tid < 640 by omega)
      rw [h1]
      simp only [ctaProgR, show ¬(tid < 512) by omega, show ¬(tid < 544) by omega, ↓reduceIte,
        show (tid - 512) / 32 = g by omega, show (tid % 32 == 0) = true by simp [tid]]
    let pfxR : List RAct := mkWarpSync (16 + g) 0 10 ++ mkWarpSync (16 + g) 1 20 ++
      mkWarpSync (16 + g) 2 30 ++ mkWarpSync (16 + g) 3 40 ++ mkBar0
    have hpfxR_len : pfxR.length = 10 := rfl
    have hprog_eq : tmaGProg T qCh g true = pfxR ++ (List.range T).flatMap (tmaGIter T qCh g true) := by
      simp [tmaGProg, pfxR, hT, List.append_assoc]
    let off := (if prefQ qCh T k then 1 else 0) + 2
    let idx := 10 + (((List.range k).map (fun m => (tmaGTagIter T qCh g m).length)).sum + off)
    have hj : off < (tmaGTagIter T qCh g k).length := by dsimp only [off]; unfold tmaGTagIter; cases prefQ qCh T k <;> simp
    have hpat : (tmaGTagProg T qCh g)[idx]? =
        some (.waitParity ⟨tid, [11, 4 + k % 3], [(0, k)], false⟩ (oKVEmpty g (k % 3))) := by
      unfold tmaGTagProg
      simp only [hT, ↓reduceIte, idx]
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at T (tmaGTagIter T qCh g) hk hj]
      dsimp only [off]; unfold tmaGTagIter; cases prefQ qCh T k <;> simp [tid]
    obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨_, idx, p, n, hget, hgi, fun h => ?_⟩
      dsimp only [P, mqaPlan]
      rw [hcta (hT_size ▸ h), hprog_eq, List.getElem?_append_right (by omega), hpfxR_len]
      simp only [idx, Nat.add_sub_cancel_left, hsum_eq,
        flatMap_range_getElem?_at T (tmaGIter T qCh g true) hk (by rw [← tmaGTagIter_len]; exact hj)]
      dsimp only [off]; unfold tmaGIter mkWarpSync; cases prefQ qCh T k <;> simp
    | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_copy_at {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    {cidx : Nat} {tg : SyncActTag} {o : Nat} {numZ : ℤ}
    (hpat : (tma0TagCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))) ++
      tmaGTagCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 1 ++
      tmaGTagCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 2 ++
      tmaGTagCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 3)[cidx]? =
      some [.other, .contrib tg o])
    (hnum : ∃ r0 r1, (tma0Copies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))) ++
      tmaGCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 1 ++
      tmaGCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 2 ++
      tmaGCopies (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) 3)[cidx]? =
      some [r0, r1] ∧ r1.2.1 = numZ) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    ∃ xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[640 + cidx]? = some xs ∧
      xs[1]? = some (tg, .contrib o a, n) ∧
      ∀ h : 640 + cidx < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨640 + cidx, h⟩, 1) = numZ := by
  intro splits sq ssp eq esp T qCh P
  have hf2 := eval_all_tagged_copies_match F hSafe hcidX
  obtain ⟨xs, hxs_cp, hcp_f2⟩ := forall₂_getElem?_of_left hf2 hpat
  obtain ⟨⟨tg', act, n⟩, hxs1, hm⟩ := forall₂_getElem?_of_left hcp_f2 (show ([.other, .contrib tg o] : List TagActPat)[1]? = some (.contrib tg o) from rfl)
  cases act with
  | contrib o' a =>
    obtain ⟨rfl, rfl⟩ := hm
    have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[640 + cidx]? = some xs := by
      unfold DlfSummary.allEvaluatedThreadsTaggedRV
      have hntid : DRF.summary.sync.ntid = 640 := rfl
      rw [toArray_getElem?, List.getElem?_append_right (by simp only [List.length_map, List.length_range, hntid]; omega)]
      simp only [List.length_map, List.length_range, hntid, Nat.add_sub_cancel_left]
      exact hxs_cp
    refine ⟨xs, a, n, hget, hxs1, fun h => ?_⟩
    obtain ⟨r0, r1, hr, hr1⟩ := hnum
    dsimp only [P, mqaPlan]
    have hgetR : ((allThreadsR T qCh)[640 + cidx]'(hT_size ▸ h)) = [r0, r1] := by
      have hq : (allThreadsR T qCh)[640 + cidx]? = some [r0, r1] := by
        unfold allThreadsR
        rw [toArray_getElem?, List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
        simpa using hr
      have := Array.getElem?_eq_getElem (hT_size ▸ h)
      rw [hq] at this
      exact Option.some.inj this.symm
    rw [hgetR]; simpa using hr1
  | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_tma0_q_copy {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    (hT : 0 < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (isW : Bool) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    (∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
      xs[1]? = some (⟨512, [if isW then 20 else 19], [], true⟩, .contrib (oQFull 0) a, n) ∧
      ∀ h : tid < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid, h⟩, 1) = 0) ∧
    (∀ k < T, prefQ qCh T k = true →
      let m' := qCount qCh k + 1
      ∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
        xs[1]? = some (⟨512, [22, (if isW then 7 else 4) + m' % 3], [(0, k)], true⟩, .contrib (oQFull (m' % 3)) a, n) ∧
        ∀ h : tid < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid, h⟩, 1) = ((m' / 3 : Nat) : ℤ)) := by
  intro splits sq ssp eq esp T qCh P
  change 0 < T at hT
  constructor
  · let cidx := if isW then 1 else 0
    have hlt0 : cidx < (tma0TagCopies T qCh).length := by dsimp only [cidx]; unfold tma0TagCopies; cases isW <;> simp [hT]
    have hltR : cidx < (tma0Copies T qCh).length := by rw [← tma0TagCopies_len]; exact hlt0
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨512, [if isW then 20 else 19], [], true⟩ (oQFull 0)] := by
      simp only [List.append_assoc, List.getElem?_append_left hlt0]
      dsimp only [cidx]; unfold tma0TagCopies; cases isW <;> simp [hT]
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = 0 := by
      simp only [List.append_assoc, List.getElem?_append_left hltR]
      dsimp only [cidx]; unfold tma0Copies; cases isW <;> simp [hT]
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩
  · intro k hk hpref
    let j := if isW then 1 else 0
    let cidx := 2 + (((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j)
    have hj : j < (tma0TagCopiesIter T qCh k).length := by dsimp only [j]; unfold tma0TagCopiesIter; cases isW <;> simp [hpref]
    have hc_lt : ((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j <
        ((List.range T).flatMap (tma0TagCopiesIter T qCh)).length := by
      have hg := flatMap_range_getElem?_at T (tma0TagCopiesIter T qCh) hk hj
      have hne : ((List.range T).flatMap (tma0TagCopiesIter T qCh))[((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j]? ≠ none := by
        rw [hg]; exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem hj⟩
      exact List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp hne).choose_spec |>.1
    have hlt0 : cidx < (tma0TagCopies T qCh).length := by
      dsimp only [cidx]; unfold tma0TagCopies; simp only [hT, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]; omega
    have hltR : cidx < (tma0Copies T qCh).length := by rw [← tma0TagCopies_len]; exact hlt0
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨512, [22, (if isW then 7 else 4) + (qCount qCh k + 1) % 3], [(0, k)], true⟩ (oQFull ((qCount qCh k + 1) % 3))] := by
      simp only [List.append_assoc, List.getElem?_append_left hlt0]
      unfold tma0TagCopies
      simp only [hT, ↓reduceIte, cidx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at T (tma0TagCopiesIter T qCh) hk hj]
      dsimp only [j]; unfold tma0TagCopiesIter; cases isW <;> simp [hpref]
    have hsum_eq : ((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum =
        ((List.range k).map fun m =>
          (((if prefQ qCh T m then
              let m' := qCount qCh m + 1
              let rFull : ℤ := ((m' / 3 : Nat) : ℤ)
              let B := iterRank m
              [ [(SyncAct.waitParity (oCopyQ m) 0, (0 : ℤ), B + 21), (SyncAct.contrib (oQFull (m' % 3)) 8192, rFull, B + 22)],
                [(SyncAct.waitParity (oCopyW m) 0, (0 : ℤ), B + 24), (SyncAct.contrib (oQFull (m' % 3)) 256, rFull, B + 25)] ]
            else []) ++
           (let B := iterRank m
            let rKVFull : ℤ := ((m / 3 : Nat) : ℤ)
            [ [(SyncAct.waitParity (oCopyKV 0 m) 0, (0 : ℤ), B + 46), (SyncAct.contrib (oKVFull 0 (m % 3)) 8192, rKVFull, B + 47)],
              [(SyncAct.waitParity (oCopyKVS 0 m) 0, (0 : ℤ), B + 49), (SyncAct.contrib (oKVFull 0 (m % 3)) 256, rKVFull, B + 50)] ])) : List (List RAct)).length).sum :=
      flatMap_range_sum_eq k _ _ (fun m _ => tma0TagCopiesIter_len T qCh m)
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = (((qCount qCh k + 1) / 3 : Nat) : ℤ) := by
      simp only [List.append_assoc, List.getElem?_append_left hltR]
      unfold tma0Copies
      simp only [hT, ↓reduceIte, cidx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left, hsum_eq]
      rw [flatMap_range_getElem?_at T _ hk (by rw [← tma0TagCopiesIter_len T qCh k]; exact hj)]
      dsimp only [j]; cases isW <;> simp [hpref]
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩

private theorem lookup_tma_kv_copy {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hcidX : cid.x = s.val)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1)))).size)
    {g k : Nat} (hg : g < 4) (isScale : Bool)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    let sp := if g = 0 then [22, (if isScale then 21 else 18) + k % 3] else [11, (if isScale then 11 else 8) + k % 3]
    ∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
      xs[1]? = some (⟨512 + 32 * g, sp, [(0, k)], true⟩, .contrib (oKVFull g (k % 3)) a, n) ∧
      ∀ h : tid < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid, h⟩, 1) = ((k / 3 : Nat) : ℤ) := by
  intro splits sq ssp eq esp T qCh P sp
  dsimp only [sp]
  change k < T at hk
  have hT : 0 < T := by omega
  interval_cases g
  · let j := (if prefQ qCh T k then 2 else 0) + (if isScale then 1 else 0)
    let cidx := 2 + (((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j)
    have hj : j < (tma0TagCopiesIter T qCh k).length := by dsimp only [j]; unfold tma0TagCopiesIter; cases prefQ qCh T k <;> cases isScale <;> simp
    have hc_lt : ((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j <
        ((List.range T).flatMap (tma0TagCopiesIter T qCh)).length := by
      have hg := flatMap_range_getElem?_at T (tma0TagCopiesIter T qCh) hk hj
      have hne : ((List.range T).flatMap (tma0TagCopiesIter T qCh))[((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum + j]? ≠ none := by
        rw [hg]; exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem hj⟩
      exact List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp hne).choose_spec |>.1
    have hlt0 : cidx < (tma0TagCopies T qCh).length := by
      dsimp only [cidx]; unfold tma0TagCopies; simp only [hT, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]; omega
    have hltR : cidx < (tma0Copies T qCh).length := by rw [← tma0TagCopies_len]; exact hlt0
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨512, [22, (if isScale then 21 else 18) + k % 3], [(0, k)], true⟩ (oKVFull 0 (k % 3))] := by
      simp only [List.append_assoc, List.getElem?_append_left hlt0]
      unfold tma0TagCopies; simp only [hT, ↓reduceIte, cidx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at T (tma0TagCopiesIter T qCh) hk hj]
      dsimp only [j]; unfold tma0TagCopiesIter; cases prefQ qCh T k <;> cases isScale <;> simp
    have hsum_eq : ((List.range k).map (fun m => (tma0TagCopiesIter T qCh m).length)).sum =
        ((List.range k).map fun m =>
          (((if prefQ qCh T m then
              let m' := qCount qCh m + 1
              let rFull : ℤ := ((m' / 3 : Nat) : ℤ)
              let B := iterRank m
              [ [(SyncAct.waitParity (oCopyQ m) 0, (0 : ℤ), B + 21), (SyncAct.contrib (oQFull (m' % 3)) 8192, rFull, B + 22)],
                [(SyncAct.waitParity (oCopyW m) 0, (0 : ℤ), B + 24), (SyncAct.contrib (oQFull (m' % 3)) 256, rFull, B + 25)] ]
            else []) ++
           (let B := iterRank m
            let rKVFull : ℤ := ((m / 3 : Nat) : ℤ)
            [ [(SyncAct.waitParity (oCopyKV 0 m) 0, (0 : ℤ), B + 46), (SyncAct.contrib (oKVFull 0 (m % 3)) 8192, rKVFull, B + 47)],
              [(SyncAct.waitParity (oCopyKVS 0 m) 0, (0 : ℤ), B + 49), (SyncAct.contrib (oKVFull 0 (m % 3)) 256, rKVFull, B + 50)] ])) : List (List RAct)).length).sum :=
      flatMap_range_sum_eq k _ _ (fun m _ => tma0TagCopiesIter_len T qCh m)
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = ((k / 3 : Nat) : ℤ) := by
      simp only [List.append_assoc, List.getElem?_append_left hltR]
      unfold tma0Copies; simp only [hT, ↓reduceIte, cidx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left, hsum_eq]
      rw [flatMap_range_getElem?_at T _ hk (by rw [← tma0TagCopiesIter_len T qCh k]; exact hj)]
      dsimp only [j]; cases prefQ qCh T k <;> cases isScale <;> simp
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩
  all_goals (
    have hlenG : ∀ g', (tmaGTagCopies T g').length = 2 * T := by
      intro g'; unfold tmaGTagCopies; simp only [hT, ↓reduceIte, List.length_flatMap]
      have : (List.range T).map (fun x => (tmaGTagCopiesIter g' x).length) = List.replicate T 2 := by
        apply List.ext_getElem <;> simp [tmaGTagCopiesIter]
      rw [this, List.sum_replicate]; simp; omega
    have hlenGR : ∀ g', (tmaGCopies T g').length = 2 * T := fun g' => (tmaGTagCopies_len T g').symm.trans (hlenG g')
    let j := if isScale then 1 else 0
    have hj_le : j ≤ 1 := by dsimp only [j]; cases isScale <;> decide
    have hsumG : ∀ g', ((List.range k).map (fun m => (tmaGTagCopiesIter g' m).length)).sum = 2 * k := by
      intro g'
      have : (List.range k).map (fun m => (tmaGTagCopiesIter g' m).length) = List.replicate k 2 := by
        apply List.ext_getElem <;> simp [tmaGTagCopiesIter]
      rw [this, List.sum_replicate]; simp; omega
    have hgetG : ∀ g', (tmaGTagCopies T g')[2 * k + j]? =
        some [.other, .contrib ⟨512 + 32 * g', [11, (if isScale then 11 else 8) + k % 3], [(0, k)], true⟩ (oKVFull g' (k % 3))] := by
      intro g'; unfold tmaGTagCopies; simp only [hT, ↓reduceIte]
      rw [← hsumG g', flatMap_range_getElem?_at T (tmaGTagCopiesIter g') hk (by dsimp only [j]; unfold tmaGTagCopiesIter; cases isScale <;> simp)]
      dsimp only [j]; unfold tmaGTagCopiesIter; cases isScale <;> simp
    have hgetGR : ∀ g', ∃ r0 r1, (tmaGCopies T g')[2 * k + j]? = some [r0, r1] ∧ r1.2.1 = ((k / 3 : Nat) : ℤ) := by
      intro g'; unfold tmaGCopies; simp only [hT, ↓reduceIte]
      have hsumR : ((List.range k).map fun m =>
          ([ [(SyncAct.waitParity (oCopyKV g' m) 0, (0 : ℤ), iterRank m + 46), (SyncAct.contrib (oKVFull g' (m % 3)) 8192, ((m / 3 : Nat) : ℤ), iterRank m + 47)],
             [(SyncAct.waitParity (oCopyKVS g' m) 0, (0 : ℤ), iterRank m + 49), (SyncAct.contrib (oKVFull g' (m % 3)) 256, ((m / 3 : Nat) : ℤ), iterRank m + 50)] ] : List (List RAct)).length).sum = 2 * k := by
        have : (List.range k).map (fun _ => 2) = List.replicate k 2 := by apply List.ext_getElem <;> simp
        simpa [List.sum_replicate, Nat.mul_comm] using congrArg List.sum this
      rw [← hsumR, flatMap_range_getElem?_at T _ hk (by dsimp only [j]; cases isScale <;> simp)]
      dsimp only [j]; cases isScale <;> simp)
  · let cidx := (tma0TagCopies T qCh).length + (2 * k + j)
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨544, [11, (if isScale then 11 else 8) + k % 3], [(0, k)], true⟩ (oKVFull 1 (k % 3))] := by
      simp only [List.append_assoc, cidx]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hlenG 1]; omega)]
      exact hgetG 1
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = ((k / 3 : Nat) : ℤ) := by
      simp only [List.append_assoc, cidx, tma0TagCopies_len]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hlenGR 1]; omega)]
      exact hgetGR 1
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩
  · let cidx := (tma0TagCopies T qCh).length + 2 * T + (2 * k + j)
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨576, [11, (if isScale then 11 else 8) + k % 3], [(0, k)], true⟩ (oKVFull 2 (k % 3))] := by
      simp only [List.append_assoc, cidx]
      rw [List.getElem?_append_right (by omega), show (tma0TagCopies T qCh).length + 2 * T + (2 * k + j) - (tma0TagCopies T qCh).length = 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenG 1]; omega), hlenG 1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hlenG 2]; omega)]
      exact hgetG 2
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = ((k / 3 : Nat) : ℤ) := by
      simp only [List.append_assoc, cidx, tma0TagCopies_len]
      rw [List.getElem?_append_right (by omega), show (tma0Copies T qCh).length + 2 * T + (2 * k + j) - (tma0Copies T qCh).length = 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenGR 1]; omega), hlenGR 1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hlenGR 2]; omega)]
      exact hgetGR 2
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩
  · let cidx := (tma0TagCopies T qCh).length + 2 * T + 2 * T + (2 * k + j)
    have hpat : (tma0TagCopies T qCh ++ tmaGTagCopies T 1 ++ tmaGTagCopies T 2 ++ tmaGTagCopies T 3)[cidx]? =
        some [.other, .contrib ⟨608, [11, (if isScale then 11 else 8) + k % 3], [(0, k)], true⟩ (oKVFull 3 (k % 3))] := by
      simp only [List.append_assoc, cidx]
      rw [List.getElem?_append_right (by omega), show (tma0TagCopies T qCh).length + 2 * T + 2 * T + (2 * k + j) - (tma0TagCopies T qCh).length = 2 * T + 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenG 1]; omega), hlenG 1, show 2 * T + 2 * T + (2 * k + j) - 2 * T = 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenG 2]; omega), hlenG 2, Nat.add_sub_cancel_left]
      exact hgetG 3
    have hnum : ∃ r0 r1, (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3)[cidx]? =
        some [r0, r1] ∧ r1.2.1 = ((k / 3 : Nat) : ℤ) := by
      simp only [List.append_assoc, cidx, tma0TagCopies_len]
      rw [List.getElem?_append_right (by omega), show (tma0Copies T qCh).length + 2 * T + 2 * T + (2 * k + j) - (tma0Copies T qCh).length = 2 * T + 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenGR 1]; omega), hlenGR 1, show 2 * T + 2 * T + (2 * k + j) - 2 * T = 2 * T + (2 * k + j) by omega,
        List.getElem?_append_right (by rw [hlenGR 2]; omega), hlenGR 2, Nat.add_sub_cancel_left]
      exact hgetGR 3
    obtain ⟨xs, a, n, h1, h2, h3⟩ := lookup_copy_at F hSafe hcidX hT_size hpat hnum
    exact ⟨640 + cidx, xs, a, n, h1, h2, h3⟩

/-! ## 5. Shared-Memory Access Classification (`id = 0..135`) -/

private theorem wgmma_kv_desc_arith (g s : Nat) (hg : g < 4) (hs : s < 3) :
    let base := s * 8192 + (g * 28672 + 28672)
    (((((((base + 0) / 16) &&& 16383) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 32) / 16) &&& 16383) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 64) / 16) &&& 16383) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 96) / 16) &&& 16383) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base := by
  interval_cases g <;> interval_cases s <;> decide

private theorem wgmma_q_desc_arith (s : Nat) (hs : s < 3) :
    let base := s * 8192
    (((((((base + 0) / 16) &&& 16320) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 32) / 16) &&& 16382) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 64) / 16) &&& 16380) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base ∧
    (((((((base + 96) / 16) &&& 16382) ||| 4611686293305294848) % 2 ^ 32 &&& 16383) * 16) &&& 4294967168) = base := by
  interval_cases s <;> decide

private theorem kvs_or_arith (g s : Nat) (hg : g < 4) (hs : s < 3) :
    (g * 28672) ||| (s * 1024) = g * 28672 + s * 1024 := by
  interval_cases g <;> interval_cases s <;> decide

private theorem tma_tid_sub512_shr5 (g : Nat) (hg : g < 4) :
    (((512 + 32 * g) + 4294966784) % 2 ^ 32) / 32 = g := by
  interval_cases g <;> decide

private theorem evW_t154_tma {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : Nat}
    (ht153 : DlfSummary.evalValWith onC allowR env M₀ t153 = some (.int (512 + 32 * g : ℕ))) (hg : g < 4) :
    DlfSummary.evalValWith onC allowR env M₀ t154 = some (.int g) := by
  unfold t154
  have hadd : DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.ibin .add ⟨.s, .w32⟩) t153 (.const 4294966784)) =
      some (.int (((512 + 32 * g) + 4294966784) % 2 ^ 32 : ℕ)) := by
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ht153, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
    interval_cases g <;> decide
  have hshr := evW_shr_u32 hadd (by decide : 5 < 32) (Nat.mod_lt _ (by decide))
  rw [show (2 ^ 5 : Nat) = 32 by decide, tma_tid_sub512_shr5 g hg] at hshr
  exact hshr

private theorem math_tid_evals {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 640) :
    DlfSummary.evalValWith onC allowR env M₀ t128 = some (.int (t / 32 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t131 = some (.int (if t < 512 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t133 = some (.int (t % 32 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t153 = some (.int ((t / 32) * 32 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t184 = some (.int (if t % 32 = 0 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t185 = some (.int (if t = 512 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t199 = some (.int (if t = 544 ∨ t = 576 ∨ t = 608 then 1 else 0)) := by
  have htv : DlfSummary.evalValWith onC allowR env M₀ (.var .tid) = some (.int t) := by simp [DlfSummary.evalValWith, htid]
  have ht128 : DlfSummary.evalValWith onC allowR env M₀ t128 = some (.int (t / 32 : ℕ)) := by
    have h := evW_shr_u32 htv (by decide : 5 < 32) (by omega)
    simpa [t128] using h
  have ht129 : DlfSummary.evalValWith onC allowR env M₀ t129 = some (.int (if t / 32 ≠ 16 then 1 else 0)) := by
    have h := evW_setp_ne (w := .w32) ht128 (evW_const 16) (by omega) (by decide)
    simpa [t129] using h
  have ht130 : DlfSummary.evalValWith onC allowR env M₀ t130 = some (.int (if t / 32 < 16 then 1 else 0)) := by
    have h := evW_setp_lt_u32 ht128 (evW_const 16) (by omega) (by decide)
    simpa [t130] using h
  have ht131 : DlfSummary.evalValWith onC allowR env M₀ t131 = some (.int (if t < 512 then 1 else 0)) := by
    have h := evW_pand (p := decide (t / 32 ≠ 16)) (q := decide (t / 32 < 16)) (by simpa using ht129) (by simpa using ht130)
    have hiff : (decide (t / 32 ≠ 16) && decide (t / 32 < 16)) = decide (t < 512) := by
      by_cases hlt : t < 512 <;> simp [hlt] <;> omega
    rw [t131, h, hiff]; by_cases hlt : t < 512 <;> simp [hlt]
  have ht133 : DlfSummary.evalValWith onC allowR env M₀ t133 = some (.int (t % 32 : ℕ)) :=
    evW_rem_u32 htv (evW_const 32) (by omega) (by decide) (by decide)
  have ht153 : DlfSummary.evalValWith onC allowR env M₀ t153 = some (.int ((t / 32) * 32 : ℕ)) := by
    have h := evW_shl_u32_u ht128 (by decide : 5 < 32) (by omega)
    simpa [t153] using h
  have ht184 : DlfSummary.evalValWith onC allowR env M₀ t184 = some (.int (if t % 32 = 0 then 1 else 0)) := by
    have hand := evW_and_u32 (bas := .b) htv (evW_const 31) (by omega) (by decide)
    have hmod : t &&& 31 = t % 32 := by simpa using Nat.and_two_pow_sub_one_eq_mod t 5
    rw [hmod] at hand
    have heq := evW_setp_eq_u32 hand (evW_const 0) (by omega) (by decide)
    unfold t184
    by_cases h0 : t % 32 = 0
    · have h1 : DlfSummary.evalValWith onC allowR env M₀
          (.app2 (.setp .eq ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) (.const 0)) = some (.int 1) := by
        simpa [h0] using heq
      have hsel := (evW_selp_true (a := .const 1) (b := .const 0) h1).trans (evW_const 1)
      have heq0 := evW_setp_eq (w := .w32) hsel (evW_const 0) (by decide) (by decide)
      rw [evW_pnot (p := false) (by simpa using heq0)]; simp [h0]
    · have h1 : DlfSummary.evalValWith onC allowR env M₀
          (.app2 (.setp .eq ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) (.const 0)) = some (.int 0) := by
        simpa [h0] using heq
      have hsel := (evW_selp_false (a := .const 1) (b := .const 0) h1).trans (evW_const 0)
      have heq0 := evW_setp_eq (w := .w32) hsel (evW_const 0) (by decide) (by decide)
      rw [evW_pnot (p := true) (by simpa using heq0)]; simp [h0]
  have ht185 : DlfSummary.evalValWith onC allowR env M₀ t185 = some (.int (if t = 512 then 1 else 0)) := by
    have hnot := evW_pnot (p := decide (t / 32 ≠ 16)) (by simpa using ht129)
    have hand := evW_pand (q := decide (t % 32 = 0)) hnot (by simpa using ht184)
    rw [t185, hand]; congr 2; by_cases h : t = 512 <;> simp [h] <;> omega
  have ht199 : DlfSummary.evalValWith onC allowR env M₀ t199 = some (.int (if t = 544 ∨ t = 576 ∨ t = 608 then 1 else 0)) := by
    have hnot := evW_pnot (p := decide (t / 32 < 16)) (by simpa using ht130)
    have ha1 := evW_pand (p := decide (t / 32 ≠ 16)) (by simpa using ht129) hnot
    have ha2 := evW_pand (q := decide (t % 32 = 0)) ha1 (by simpa using ht184)
    rw [t199, ha2]; congr 2
    by_cases h : t = 544 ∨ t = 576 ∨ t = 608
    · rcases h with rfl | rfl | rfl <;> decide
    · have : ¬(t / 32 ≠ 16 ∧ ¬(t / 32 < 16) ∧ t % 32 = 0) := by omega
      simp [h]; omega
  exact ⟨ht128, ht131, ht133, ht153, ht184, ht185, ht199⟩

private theorem evW_math_t155_t158 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t sVal : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 512)
    (ht55 : DlfSummary.evalValWith onC allowR env M₀ t55 = some (.int sVal)) (hs : sVal < 3) :
    let g := t / 128
    DlfSummary.evalValWith onC allowR env M₀ t155 = some (.int g) ∧
    DlfSummary.evalValWith onC allowR env M₀ t156 = some (.int (g * 28672 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t157 = some (.int ((g + 1) * 28672 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t158 = some (.int (sVal * 8192 + (g * 28672 + 28672) : ℕ)) := by
  obtain ⟨ht128, _, _, ht153, _, _, _⟩ := math_tid_evals (onC := onC) (allowR := allowR) (M₀ := M₀) htid (by omega)
  have hgt : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t153 (.const 511)) = some (.int 0) := by
    have h := evW_setp_gt_u32 ht153 (evW_const 511) (by omega) (by decide)
    rw [h]; simp [show ¬(511 < t / 32 * 32) by omega]
  have hshr2 : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w32⟩) t128 (.const 2)) = some (.int (t / 128 : ℕ)) := by
    have h := evW_shr_u32 ht128 (by decide : 2 < 32) (by omega)
    rw [h]; congr 2; omega
  have ht155 : DlfSummary.evalValWith onC allowR env M₀ t155 = some (.int (t / 128 : ℕ)) := by
    unfold t155; rw [evW_selp_false hgt, hshr2]
  have ht156 : DlfSummary.evalValWith onC allowR env M₀ t156 = some (.int ((t / 128) * 28672 : ℕ)) :=
    evW_mulLo_u32 (bas := .s) ht155 (evW_const 28672) (by omega)
  have ht157 : DlfSummary.evalValWith onC allowR env M₀ t157 = some (.int (((t / 128) + 1) * 28672 : ℕ)) := by
    have h := evW_add_u32 (bas := .s) ht156 (evW_const 28672) (by omega)
    rw [t157, h]; congr 2; omega
  have ht152 : DlfSummary.evalValWith onC allowR env M₀ t152 = some (.int (sVal * 8192 : ℕ)) := by
    have h := evW_shl_u32 ht55 (by decide : 13 < 32) (by omega)
    simpa [t152, Nat.mul_comm] using h
  have ht158 : DlfSummary.evalValWith onC allowR env M₀ t158 = some (.int (sVal * 8192 + ((t / 128) * 28672 + 28672) : ℕ)) := by
    have h := evW_add_u32 (bas := .s) ht152 ht157 (by omega)
    rw [t158, h]; congr 2; omega
  exact ⟨ht155, ht156, ht157, ht158⟩

private theorem evW_wgmma_desc_kv_core {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {baseTerm : SymTerm} {g sVal off : Nat}
    (hb : DlfSummary.evalValWith onC allowR env M₀ baseTerm = some (.int (sVal * 8192 + (g * 28672 + 28672) + off : ℕ)))
    (hg : g < 4) (hs : sVal < 3) (hoff : off = 0 ∨ off = 32 ∨ off = 64 ∨ off = 96) :
    let base := sVal * 8192 + (g * 28672 + 28672)
    let desc := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 })
      (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64))
        (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) baseTerm (SymTerm.const 4))
          (SymTerm.const 16383)))
      (SymTerm.const 4611686293305294848)
    DlfSummary.evalValWith onC allowR env M₀
      (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 })
            (SymTerm.app1 (Fn1.lo (PackTy.b64)) desc) (SymTerm.const 16383))
          (SymTerm.const 4))
        (SymTerm.const 4294967168)) = some (.int base) := by
  have h1 := evW_shr_u32 hb (by decide : 4 < 32) (by rcases hoff with rfl | rfl | rfl | rfl <;> omega)
  have h2 := evW_and_u32 (bas := .b) h1 (evW_const 16383) (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) (by decide)
  have h3 := evW_cvt_u32_u64 h2 (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have h4 := evW_or_u64 (bas := .b) h3 (evW_const 4611686293305294848)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  have h5 := evW_lo_b64 h4
  have h6 := evW_and_u32 (bas := .u) h5 (evW_const 16383) (Nat.mod_lt _ (by decide)) (by decide)
  have h7 := evW_shl_u32_u h6 (by decide : 4 < 32) (by simp only [Nat.reducePow]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 Nat.and_le_right) (by decide))
  have h8 := evW_and_u32 (bas := .u) h7 (evW_const 4294967168)
    (by simp only [Nat.reducePow]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 Nat.and_le_right) (by decide)) (by decide)
  refine h8.trans ?_
  congr 3
  simp only [Nat.reducePow]
  have ha := wgmma_kv_desc_arith g sVal hg hs
  rcases hoff with rfl | rfl | rfl | rfl
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2.1
  · exact ha.2.2.2

private theorem evW_wgmma_desc_q_core {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {baseTerm : SymTerm} {sVal off mask : Nat}
    (hb : DlfSummary.evalValWith onC allowR env M₀ baseTerm = some (.int (sVal * 8192 + off : ℕ)))
    (hs : sVal < 3)
    (hcase : (off = 0 ∧ mask = 16320) ∨ (off = 32 ∧ mask = 16382) ∨ (off = 64 ∧ mask = 16380) ∨ (off = 96 ∧ mask = 16382)) :
    let desc := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 })
      (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32))
        (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) baseTerm (SymTerm.const 4))
          (SymTerm.const mask)))
      (SymTerm.const 4611686293305294848)
    DlfSummary.evalValWith onC allowR env M₀
      (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 })
            (SymTerm.app1 (Fn1.lo (PackTy.b64)) desc) (SymTerm.const 16383))
          (SymTerm.const 4))
        (SymTerm.const 4294967168)) = some (.int (sVal * 8192 : ℕ)) := by
  have h1 := evW_shr_u32 hb (by decide : 4 < 32) (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  have h2 := evW_and_u32 (bas := .b) h1 (evW_const mask)
    (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have h3 := evW_cvtData_u32_u64 h2 (Nat.lt_of_le_of_lt Nat.and_le_right (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
  have h4 := evW_or_u64 (bas := .b) h3 (evW_const 4611686293305294848)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)) (by decide)
  have h5 := evW_lo_b64 h4
  have h6 := evW_and_u32 (bas := .u) h5 (evW_const 16383) (Nat.mod_lt _ (by decide)) (by decide)
  have h7 := evW_shl_u32_u h6 (by decide : 4 < 32) (by simp only [Nat.reducePow]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 Nat.and_le_right) (by decide))
  have h8 := evW_and_u32 (bas := .u) h7 (evW_const 4294967168)
    (by simp only [Nat.reducePow]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 Nat.and_le_right) (by decide)) (by decide)
  refine h8.trans ?_
  congr 3
  simp only [Nat.reducePow]
  have ha := wgmma_q_desc_arith sVal hs
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2.1
  · exact ha.2.2.2

private theorem evW_weights_addr {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t sVal c : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 512)
    (ht36 : DlfSummary.evalValWith onC allowR env M₀ t36 = some (.int sVal)) (hs : sVal < 3)
    (hc1 : 24576 ≤ c) (hc2 : c ≤ 24804) :
    ∃ v : Nat, DlfSummary.evalValWith onC allowR env M₀
      (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32))
        (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
          (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32))
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) t134 (SymTerm.const c)))) =
      some (.int v) ∧
      24576 + sVal * 1024 ≤ v ∧ v + 4 ≤ 24576 + sVal * 1024 + 256 := by
  obtain ⟨_, _, ht133, _, _, _, _⟩ := math_tid_evals (onC := onC) (allowR := allowR) (M₀ := M₀) htid (by omega)
  have h1 := evW_shl_u32 ht36 (by decide : 10 < 32) (by simp only [Nat.reducePow]; omega)
  have h2 := evW_shl_u32 ht133 (by decide : 1 < 32) (by simp only [Nat.reducePow]; omega)
  have h3 := evW_and_u32 (bas := .b) h2 (evW_const 6) (by simp only [Nat.reducePow]; omega) (by decide)
  have h3le : ((t % 32) * 2 ^ 1 &&& 6) ≤ 6 := Nat.and_le_right
  have h4 := evW_shl_u32 h3 (by decide : 2 < 32) (by simp only [Nat.reducePow] at h3le ⊢; omega)
  have h3le' : ((t % 32) * 2 &&& 6) ≤ 6 := Nat.and_le_right
  have ht134 : DlfSummary.evalValWith onC allowR env M₀ t134 = some (.int (sVal * 1024 + ((t % 32) * 2 &&& 6) * 4 : ℕ)) :=
    evW_add_u32 (bas := .s) (by simpa only [Nat.reducePow] using h1) (by simpa only [Nat.reducePow] using h4) (by omega)
  have hadd := evW_add_u32 (bas := .s) ht134 (evW_const c) (by omega)
  have hcvt1 := evW_cvtData_u32_u64 hadd (by omega)
  have hcvt2 := evW_cvt_u64_u32 hcvt1 (by omega)
  refine ⟨_, hcvt2, by omega, by omega⟩

private theorem evW_kvs_addr {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t sVal : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 512)
    (ht55 : DlfSummary.evalValWith onC allowR env M₀ t55 = some (.int sVal)) (hs : sVal < 3) :
    let g := t / 128
    (∃ v : Nat, DlfSummary.evalValWith onC allowR env M₀ t182 = some (.int v) ∧
      53248 + 28672 * g + sVal * 1024 ≤ v ∧ v + 4 ≤ 53248 + 28672 * g + sVal * 1024 + 256) ∧
    (∃ v : Nat, DlfSummary.evalValWith onC allowR env M₀ t183 = some (.int v) ∧
      53248 + 28672 * g + sVal * 1024 ≤ v ∧ v + 4 ≤ 53248 + 28672 * g + sVal * 1024 + 256) := by
  obtain ⟨ht128, _, ht133, _, _, _, _⟩ := math_tid_evals (onC := onC) (allowR := allowR) (M₀ := M₀) htid (by omega)
  obtain ⟨_, ht156, _, _⟩ := evW_math_t155_t158 htid ht ht55 hs
  have ht177 : DlfSummary.evalValWith onC allowR env M₀ t177 = some (.int (sVal * 1024 : ℕ)) := by
    have h := evW_shl_u32 ht55 (by decide : 10 < 32) (by simp only [Nat.reducePow]; omega)
    simpa [t177] using h
  have hor := evW_or_u32 (bas := .b) ht156 ht177 (by omega) (by omega)
  rw [kvs_or_arith (t / 128) sVal (by omega) hs] at hor
  have ht178 : DlfSummary.evalValWith onC allowR env M₀ t178 = some (.int ((t / 128) * 28672 + sVal * 1024 + 53248 : ℕ)) :=
    evW_add_u32 (bas := .s) hor (evW_const 53248) (by omega)
  have hsh4 := evW_shl_u32 ht128 (by decide : 4 < 32) (by simp only [Nat.reducePow]; omega)
  have ht179 := evW_and_u32 (bas := .b) hsh4 (evW_const 48) (by simp only [Nat.reducePow]; omega) (by decide)
  have h179_le : ((t / 32) * 16 &&& 48) ≤ 48 := Nat.and_le_right
  have ht179' : DlfSummary.evalValWith onC allowR env M₀ t179 = some (.int ((t / 32) * 16 &&& 48 : ℕ)) := by
    simpa only [t179, Nat.reducePow] using ht179
  have ht180 : DlfSummary.evalValWith onC allowR env M₀ t180 = some (.int ((t % 32) / 4 : ℕ)) := by
    simpa only [t180, Nat.reducePow] using evW_shr_u32 ht133 (by decide : 2 < 32) (by omega)
  have ht181 : DlfSummary.evalValWith onC allowR env M₀ t181 = some (.int (((t / 32) * 16 &&& 48) + (t % 32) / 4 : ℕ)) :=
    evW_add_u32 (bas := .s) ht179' ht180 (by omega)
  have h181_le : ((t / 32) * 16 &&& 48) + (t % 32) / 4 ≤ 55 := by omega
  constructor
  · have hsh2 := evW_shl_u32 ht181 (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
    have hadd := evW_add_u32 (bas := .s) ht178 (by simpa only [Nat.reducePow] using hsh2) (by omega)
    have hc1 := evW_cvt_u32_u64 hadd (by omega)
    have hc2 := evW_cvt_u64_u32 hc1 (by omega)
    exact ⟨_, hc2, by omega, by omega⟩
  · have ha8 := evW_add_u32 (bas := .s) ht181 (evW_const 8) (by omega)
    have hsh2 := evW_shl_u32 ha8 (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
    have hadd := evW_add_u32 (bas := .s) ht178 (by simpa only [Nat.reducePow] using hsh2) (by omega)
    have hc1 := evW_cvt_u32_u64 hadd (by omega)
    have hc2 := evW_cvt_u64_u32 hc1 (by omega)
    exact ⟨_, hc2, by omega, by omega⟩

private theorem math_hasCopyOpAt_false (g0 : Nat) (hg0 : g0 < 4)
    (sp : List Nat) (hsp : sp = [4, 9] ∨ sp = [4, 11] ∨ sp = [4, 13] ∨ sp = [4, 15]) :
    DRF.summary.sync.hasCopyOpAt g0 sp = false := by
  interval_cases g0 <;> rcases hsp with rfl | rfl | rfl | rfl <;> rfl

/-- Classification of an active shared-memory occurrence `(i, a, t, p, iters)`. -/
private inductive ActiveRole (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (rv : RunVal 𝕜)
    (T : Nat) (qCh : Nat → Bool) (i : Nat) (a : SharedAccessSummary)
    (t p : Nat) (iters : List (Nat × Nat)) : Prop where
  | mathQW (r : SmemRegion) (k : Nat)
      (hwr : a.write = false) (ht : t < 512) (hp : p = 0) (hit : iters = [(0, k)]) (hk : k < T)
      (hr : r = .q ∨ r = .w) (hvalid : regionValid r)
      (hm : curQIdx qCh k < qCount qCh T)
      (hsp : a.syncPath = [4, 6] ∨ a.syncPath = [4, 9] ∨ a.syncPath = [4, 11] ∨ a.syncPath = [4, 13] ∨ a.syncPath = [4, 15])
      (heng : a.engine = true → a.donePath = [4, 19] ∧ a.doneDelta = 0 ∧ DRF.summary.sync.hasCopyOpAt a.group a.syncPath = false)
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
          ((regionBounds r (curQIdx qCh k % 3)).1 : ℤ) ≤ addr ∧ addr + a.bytes ≤ (regionBounds r (curQIdx qCh k % 3)).2)
  | mathKV (r : SmemRegion) (g k : Nat)
      (hwr : a.write = false) (ht : t < 512) (hg : g = t / 128) (hg4 : g < 4) (hp : p = 0)
      (hit : iters = [(0, k)]) (hk : k < T)
      (hr : r = .kv g ∨ r = .kvs g) (hvalid : regionValid r)
      (hsp : a.syncPath = [4, 9] ∨ a.syncPath = [4, 11] ∨ a.syncPath = [4, 13] ∨ a.syncPath = [4, 15] ∨ a.syncPath = [4, 19])
      (heng : a.engine = true → a.donePath = [4, 19] ∧ a.doneDelta = 0 ∧ DRF.summary.sync.hasCopyOpAt a.group a.syncPath = false)
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
          ((regionBounds r (k % 3)).1 : ℤ) ≤ addr ∧ addr + a.bytes ≤ (regionBounds r (k % 3)).2)
  | tmaQW (r : SmemRegion) (isW : Bool) (m : Nat)
      (hwr : a.write = true) (heng : a.engine = true) (ht : t = 512) (hp : p = 0)
      (hr : r = if isW then .w else .q) (hvalid : regionValid r)
      (hTpos : 0 < T) (hm : m < qCount qCh T)
      (hshape : (m = 0 ∧ iters = [] ∧ a.syncPath = [if isW then 20 else 19] ∧ i = if isW then 105 else 104) ∨
        (0 < m ∧ ∃ k < T, iters = [(0, k)] ∧ prefQ qCh T k = true ∧ qCount qCh k + 1 = m ∧
          a.syncPath = [22, (if isW then 7 else 4) + m % 3] ∧ i = (if isW then 109 else 106) + m % 3))
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
          ((regionBounds r (m % 3)).1 : ℤ) ≤ addr ∧ addr + a.bytes ≤ (regionBounds r (m % 3)).2)
  | tmaKV (r : SmemRegion) (isScale : Bool) (g k : Nat)
      (hwr : a.write = true) (heng : a.engine = true) (hg4 : g < 4) (ht : t = 512 + 32 * g) (hp : p = 0)
      (hit : iters = [(0, k)]) (hk : k < T)
      (hr : r = if isScale then .kvs g else .kv g) (hvalid : regionValid r)
      (hsp : a.syncPath = if g = 0 then [22, (if isScale then 21 else 18) + k % 3] else [11, (if isScale then 11 else 8) + k % 3])
      (hid : i = 112 + 6 * g + (if isScale then 3 else 0) + k % 3)
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
          ((regionBounds r (k % 3)).1 : ℤ) ≤ addr ∧ addr + a.bytes ≤ (regionBounds r (k % 3)).2)

private theorem validIters_single_loop {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {site T t : Nat} {iters : List (Nat × Nat)}
    (hval : DRF.summary.ValidItersRV (rvThreadEnv rv L cid t) M₀ [(0, SymTerm.var (Var.ctaTrips site))] iters)
    (htrips : rv.ctaTrips site cid.x = some (T : ℤ)) :
    ∃ k < T, iters = [(0, k)] := by
  obtain ⟨hmap, hbd⟩ := hval
  cases iters with
  | nil => simp at hmap
  | cons hd tl =>
    cases tl with
    | cons _ _ => simp at hmap
    | nil =>
      rcases hd with ⟨d, k⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      subst hmap
      obtain ⟨n, hn, hkn⟩ := hbd 0 (SymTerm.var (Var.ctaTrips site)) k (by simp) (by simp)
      have hev : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
          (iterListEnv (rvThreadEnv rv L cid t) [(0, k)]) M₀ (SymTerm.var (Var.ctaTrips site)) = some (T : ℤ) := by
        have hred : DRF.summary.sync.hasIntReduce = true := rfl
        simp [DlfSummary.evalIntExt, DlfSummary.evalValExt, DlfSummary.evalValWith, hred,
          iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, htrips]
      rw [hev, Option.some.injEq] at hn
      subst hn
      exact ⟨k, by omega, rfl⟩

private theorem evalIntExtDrf_of_evW {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tm : SymTerm} {z : ℤ}
    (h : DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) true env M₀ tm = some (.int z)) :
    DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce env M₀ tm = some z :=
  evalIntExt_of_evW h

private theorem liftEvalIntExt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tm : SymTerm} {z : ℤ}
    (h : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce env M₀ tm = some z) :
    DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) true env M₀ tm = some (.int z) := by
  change (match DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) true env M₀ tm with
    | some (.int z) => some z | _ => none) = some z at h
  cases hv : DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) true env M₀ tm with
  | none => rw [hv] at h; cases h
  | some v => cases v <;> simp [hv] at h; subst h; rfl

private theorem validIters_empty {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {t : Nat} {iters : List (Nat × Nat)}
    (hval : DRF.summary.ValidItersRV (rvThreadEnv rv L cid t) M₀ [] iters) :
    iters = [] := by
  obtain ⟨hmap, _⟩ := hval
  cases iters with
  | nil => rfl
  | cons _ _ => simp at hmap

private theorem sharedAccess_math_eq {i : Nat} (hi : i < 104) :
    ∃ a, DRF.summary.sharedAccesses[i]? = some a ∧
      a.group = i / 26 ∧ a.write = false ∧ a.parts = 1 ∧ a.doneDelta = 0 ∧
      a.iters = [(0, SymTerm.var (Var.ctaTrips 343))] ∧
      let j := i % 26
      (j < 16 → a.engine = false ∧ a.guard = t132 ∧ a.bytes = 4 ∧ a.syncPath = [4, 6] ∧
        a.addr = SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32))
          (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
            (CTy.int false (Width.w64)) (CTy.int false (Width.w32)) (Width.w64) (Width.w32))
            (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) t134
              (SymTerm.const ((24576 + (j / 2) * 32 + (j % 2) * 4 : ℕ) : ℤ))))) ∧
      (j = 16 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 9] ∧ a.donePath = [4, 19] ∧ a.addr = t160) ∧
      (j = 17 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 9] ∧ a.donePath = [4, 19] ∧ a.addr = t164) ∧
      (j = 18 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 11] ∧ a.donePath = [4, 19] ∧ a.addr = t166) ∧
      (j = 19 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 11] ∧ a.donePath = [4, 19] ∧ a.addr = t168) ∧
      (j = 20 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 13] ∧ a.donePath = [4, 19] ∧ a.addr = t170) ∧
      (j = 21 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 13] ∧ a.donePath = [4, 19] ∧ a.addr = t172) ∧
      (j = 22 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 15] ∧ a.donePath = [4, 19] ∧ a.addr = t174) ∧
      (j = 23 → a.engine = true ∧ a.guard = t151 ∧ a.bytes = 8192 ∧ a.syncPath = [4, 15] ∧ a.donePath = [4, 19] ∧ a.addr = t176) ∧
      (j = 24 → a.engine = false ∧ a.guard = t151 ∧ a.bytes = 4 ∧ a.syncPath = [4, 19] ∧ a.addr = t182) ∧
      (j = 25 → a.engine = false ∧ a.guard = t151 ∧ a.bytes = 4 ∧ a.syncPath = [4, 19] ∧ a.addr = t183) := by
  interval_cases i <;>
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro h; omega)
    | (intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem classify_active_shared {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i_in : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i_in) (hSafe : SafePagedMqaDlfRun L M₀ sz i_in rv)
    (hcidX : cid.x = s.val)
    {idx : Nat} {a : SharedAccessSummary} {t p : Nat} {iters : List (Nat × Nat)}
    (ha : DRF.summary.sharedAccesses[idx]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    let splits := schedSplitsOf (ctxLenOf i_in)
    let sq := toNat0 (i_in.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i_in.schedule_meta s.castSucc 1)
    let eq := toNat0 (i_in.schedule_meta s.succ 0)
    let esp := toNat0 (i_in.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ActiveRole L cid M₀ rv T qCh idx a t p iters := by
  intro splits sq ssp eq esp T qCh
  obtain ⟨h343, h183, hTlt⟩ := hSafe.2.2 s
  change T < 2 ^ 31 at hTlt
  obtain ⟨ht640, hp_lt, hval, hgd⟩ := hocc
  change t < 640 at ht640
  have hlen : DRF.summary.sharedAccesses.length = 136 := rfl
  have hidx_lt : idx < 136 := by
    have := (List.getElem?_eq_some_iff.mp ha).1; omega
  have hq0 : qCh 0 = true := rfl
  by_cases hmath : idx < 104
  · obtain ⟨a', ha', hgrp, hwr, hparts, hdd, hiters, hj16, hj16e, hj17e, hj18e, hj19e, hj20e, hj21e, hj22e, hj23e, hj24e, hj25e⟩ :=
      sharedAccess_math_eq hmath
    obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
    have hp0_eq : p = 0 := by rw [hparts] at hp_lt; omega
    subst hp0_eq
    rw [hiters] at hval
    obtain ⟨k, hk, rfl⟩ := validIters_single_loop hval (hcidX ▸ h343)
    change k < T at hk
    let envA := rvAccessValEnv rv L cid t 0 [(0, k)]
    have hp0 : envA (.param 0 .w32) = some (.int sz.B) := by
      simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
    have hp16 : envA (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
      simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hp48 : envA (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
      simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
    have hcx : envA (.sreg .ctaidX) = some (.int s.val) := by
      simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
    have htid : envA .tid = some (.int t) := by
      simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
    have hiter : envA (.iter 0) = some (.int k) := by simp [envA, rvAccessValEnv]
    let onC := DlfSummary.evalCarried DLF.summary.carriedFolds envA M₀
    have hbase := evW_sched_drf_base (onC := onC) (allowR := true) (env := envA) (s := s) F hSafe.2.1 hp48 hcx
    have htidE := math_tid_evals (onC := onC) (allowR := true) (M₀ := M₀) htid ht640
    have hmg := eval_math_loop_guards (env := envA) F hSafe.2.1 hp0 hp16 hp48 hcx hiter hk hTlt
    have hTpos : 0 < T := by omega
    have ht7_1 : DlfSummary.evalValWith onC true envA M₀ t7 = some (.int 1) := by
      have hT' := hTpos; dsimp only [T, splits, sq, ssp, eq, esp] at hT'
      simpa [hT'] using hbase.2.2.2.2.1
    have ht151 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t151 =
        some (if t < 512 then 1 else 0) := by
      have h := evW_pand (p := true) (q := decide (t < 512)) (by simpa using ht7_1) (by simpa using htidE.2.1)
      simpa [t151] using evalIntExtDrf_of_evW h
    have ht13_ev : DlfSummary.evalValWith onC true envA M₀ t13 = some (.int (if qCh k then 1 else 0)) :=
      liftEvalIntExt hmg.2.1
    have ht132 : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t132 =
        some (if qCh k && decide (t < 512) then 1 else 0) := by
      have h1 := evW_pand (p := true) (q := qCh k) (by simpa using ht7_1) (by simpa using ht13_ev)
      have h2 := evW_pand (q := decide (t < 512)) h1 (by simpa using htidE.2.1)
      simpa [t132] using evalIntExtDrf_of_evW h2
    have h36_ev : DlfSummary.evalValWith onC true envA M₀ t36 = some (.int (qCount qCh k % 3 : ℕ)) :=
      liftEvalIntExt (by simpa using hmg.2.2.1)
    have h55_ev : DlfSummary.evalValWith onC true envA M₀ t55 = some (.int (k % 3 : ℕ)) :=
      liftEvalIntExt (by simpa using hmg.2.2.2.2.2.2.2.2.2.1)
    have h12_ev : DlfSummary.evalValWith onC true envA M₀ t12 = some (.int (if qCh k then 0 else 1)) :=
      liftEvalIntExt hmg.1
    have hselQ : DlfSummary.evalValWith onC true envA M₀ (SymTerm.app3 Fn3.selp t12 t161 t36) =
        some (.int (curQStage qCh k : ℕ)) := by
      cases hqk : qCh k
      · have hkpos : 0 < k := by
          cases k with
          | zero => simp [qCh, schedQCh] at hqk
          | succ _ => omega
        have ht12_1 : DlfSummary.evalValWith onC true envA M₀ t12 = some (.int 1) := by simpa [hqk] using h12_ev
        rw [evW_selp_true ht12_1]
        have h1014 := stepSiteFolds_343_1014 (env := envA) (tidZ := t) F hSafe.2.1 hp0 hp16 hp48 hcx k hk hkpos
        have hc161 : DlfSummary.evalValWith onC true envA M₀ t161 = some (.int (curQStage qCh (k - 1) : ℕ)) := by
          simp only [t161, DlfSummary.evalValWith, htid, hiter, Option.bind_some, onC, DlfSummary.evalCarried,
            show ¬((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
          exact h1014
        rw [hc161]
        have heq : curQStage qCh (k - 1) = curQStage qCh k := by
          unfold curQStage
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq] at hqk ⊢; rw [curQIdx_succ_of_false rfl hqk]; simp
        rw [heq]
      · have ht12_0 : DlfSummary.evalValWith onC true envA M₀ t12 = some (.int 0) := by simpa [hqk] using h12_ev
        rw [evW_selp_false ht12_0, h36_ev]
        simp [curQStage, curQIdx, hqk]
    have ht162 : DlfSummary.evalValWith onC true envA M₀ t162 = some (.int (curQStage qCh k * 8192 : ℕ)) := by
      have h := evW_shl_u32 hselQ (by decide : 13 < 32) (by unfold curQStage; simp only [Nat.reducePow]; omega)
      simpa [t162] using h
    by_cases hlt16 : idx % 26 < 16
    · obtain ⟨heng, hgd_eq, hbytes, hsp, haddr_eq⟩ := hj16 hlt16
      let c : Nat := 24576 + (idx % 26 / 2) * 32 + (idx % 26 % 2) * 4
      have hc1 : 24576 ≤ c := by omega
      have hc2 : c ≤ 24804 := by omega
      rw [hgd_eq, ht132] at hgd
      have hqkt : qCh k = true ∧ t < 512 := by
        cases hq : qCh k <;> by_cases ht' : t < 512 <;> simp [hq, ht'] at hgd; exact ⟨rfl, ht'⟩
      refine .mathQW .w k hwr hqkt.2 rfl rfl hk (Or.inr rfl) trivial (curQIdx_lt hq0 hk) (Or.inl hsp)
        (fun h => by rw [heng] at h; cases h) ?_
      intro addr haddr
      rw [haddr_eq] at haddr
      obtain ⟨v, hv, hlo, hhi⟩ := evW_weights_addr (onC := onC) (allowR := true) (M₀ := M₀) (c := c) htid hqkt.2 h36_ev (Nat.mod_lt _ (by decide)) hc1 hc2
      have hv' := evalIntExtDrf_of_evW hv
      rw [hv', Option.some.injEq] at haddr; subst haddr
      simp only [regionBounds, curQIdx, hqkt.1, ↓reduceIte, hbytes]; omega
    · have hj_ge : 16 ≤ idx % 26 ∧ idx % 26 < 26 := ⟨by omega, Nat.mod_lt _ (by decide)⟩
      have hguard151 : a'.guard = t151 → t < 512 := by
        intro hg; rw [hg, ht151] at hgd; by_cases ht' : t < 512
        · exact ht'
        · simp [ht'] at hgd
      have hj_cases : idx % 26 = 16 ∨ idx % 26 = 17 ∨ idx % 26 = 18 ∨ idx % 26 = 19 ∨
          idx % 26 = 20 ∨ idx % 26 = 21 ∨ idx % 26 = 22 ∨ idx % 26 = 23 ∨ idx % 26 = 24 ∨ idx % 26 = 25 := by omega
      rcases hj_cases with h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25
      · -- j = 16 (wgmma KV off 0)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj16e h16
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kv (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inl rfl) (by unfold regionValid; omega)
          (Or.inl hsp) (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inl rfl)⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨_, _, _, ht158⟩ := evW_math_t155_t158 htid ht512 h55_ev (Nat.mod_lt _ (by decide))
        have hd := evW_wgmma_desc_kv_core (off := 0) (by rw [Nat.add_zero]; exact ht158) (by omega) (Nat.mod_lt _ (by decide)) (Or.inl rfl)
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t160 =
            some (((k % 3) * 8192 + ((t / 128) * 28672 + 28672) : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
      · -- j = 17 (wgmma Q off 0)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj17e h17
        have ht512 := hguard151 hgd_eq
        refine .mathQW .q k hwr ht512 rfl rfl hk (Or.inl rfl) trivial (curQIdx_lt hq0 hk) (Or.inr (Or.inl hsp))
          (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inl rfl)⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        have hd := evW_wgmma_desc_q_core (off := 0) (mask := 16320) (by rw [Nat.add_zero]; exact ht162) (by unfold curQStage; omega) (Or.inl ⟨rfl, rfl⟩)
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t164 =
            some ((curQStage qCh k * 8192 : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, curQStage, hbytes]; omega
      · -- j = 18 (wgmma KV off 32)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj18e h18
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kv (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inl rfl) (by unfold regionValid; omega)
          (Or.inr (Or.inl hsp)) (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inl rfl))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨_, _, _, ht158⟩ := evW_math_t155_t158 htid ht512 h55_ev (Nat.mod_lt _ (by decide))
        have h32 := evW_add_u32 (bas := .s) ht158 (evW_const 32) (by omega)
        have hd := evW_wgmma_desc_kv_core (off := 32) h32 (by omega) (Nat.mod_lt _ (by decide)) (Or.inr (Or.inl rfl))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t166 =
            some (((k % 3) * 8192 + ((t / 128) * 28672 + 28672) : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
      · -- j = 19 (wgmma Q off 32)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj19e h19
        have ht512 := hguard151 hgd_eq
        refine .mathQW .q k hwr ht512 rfl rfl hk (Or.inl rfl) trivial (curQIdx_lt hq0 hk) (Or.inr (Or.inr (Or.inl hsp)))
          (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inl rfl))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        have h32 := evW_add_u32 (bas := .s) ht162 (evW_const 32) (by unfold curQStage; omega)
        have hd := evW_wgmma_desc_q_core (off := 32) (mask := 16382) h32 (by unfold curQStage; omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t168 =
            some ((curQStage qCh k * 8192 : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, curQStage, hbytes]; omega
      · -- j = 20 (wgmma KV off 64)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj20e h20
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kv (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inl rfl) (by unfold regionValid; omega)
          (Or.inr (Or.inr (Or.inl hsp))) (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inr (Or.inl rfl)))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨_, _, _, ht158⟩ := evW_math_t155_t158 htid ht512 h55_ev (Nat.mod_lt _ (by decide))
        have h64 := evW_add_u32 (bas := .s) ht158 (evW_const 64) (by omega)
        have hd := evW_wgmma_desc_kv_core (off := 64) h64 (by omega) (Nat.mod_lt _ (by decide)) (Or.inr (Or.inr (Or.inl rfl)))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t170 =
            some (((k % 3) * 8192 + ((t / 128) * 28672 + 28672) : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
      · -- j = 21 (wgmma Q off 64)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj21e h21
        have ht512 := hguard151 hgd_eq
        refine .mathQW .q k hwr ht512 rfl rfl hk (Or.inl rfl) trivial (curQIdx_lt hq0 hk) (Or.inr (Or.inr (Or.inr (Or.inl hsp))))
          (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inr (Or.inl rfl)))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        have h64 := evW_add_u32 (bas := .s) ht162 (evW_const 64) (by unfold curQStage; omega)
        have hd := evW_wgmma_desc_q_core (off := 64) (mask := 16380) h64 (by unfold curQStage; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t172 =
            some ((curQStage qCh k * 8192 : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, curQStage, hbytes]; omega
      · -- j = 22 (wgmma KV off 96)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj22e h22
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kv (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inl rfl) (by unfold regionValid; omega)
          (Or.inr (Or.inr (Or.inr (Or.inl hsp)))) (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inr (Or.inr rfl)))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨_, _, _, ht158⟩ := evW_math_t155_t158 htid ht512 h55_ev (Nat.mod_lt _ (by decide))
        have h96 := evW_add_u32 (bas := .s) ht158 (evW_const 96) (by omega)
        have hd := evW_wgmma_desc_kv_core (off := 96) h96 (by omega) (Nat.mod_lt _ (by decide)) (Or.inr (Or.inr (Or.inr rfl)))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t174 =
            some (((k % 3) * 8192 + ((t / 128) * 28672 + 28672) : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
      · -- j = 23 (wgmma Q off 96)
        obtain ⟨heng, hgd_eq, hbytes, hsp, hdp, haddr_eq⟩ := hj23e h23
        have ht512 := hguard151 hgd_eq
        refine .mathQW .q k hwr ht512 rfl rfl hk (Or.inl rfl) trivial (curQIdx_lt hq0 hk) (Or.inr (Or.inr (Or.inr (Or.inr hsp))))
          (fun _ => ⟨hdp, hdd, by rw [hgrp, hsp]; exact math_hasCopyOpAt_false _ (by omega) _ (Or.inr (Or.inr (Or.inr rfl)))⟩) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        have h96 := evW_add_u32 (bas := .s) ht162 (evW_const 96) (by unfold curQStage; omega)
        have hd := evW_wgmma_desc_q_core (off := 96) (mask := 16382) h96 (by unfold curQStage; omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        have hd' : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀ t176 =
            some ((curQStage qCh k * 8192 : ℕ) : ℤ) := evalIntExt_of_evW hd
        rw [hd', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, curQStage, hbytes]; omega
      · -- j = 24 (KVS read t182)
        obtain ⟨heng, hgd_eq, hbytes, hsp, haddr_eq⟩ := hj24e h24
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kvs (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inr rfl) (by unfold regionValid; omega)
          (Or.inr (Or.inr (Or.inr (Or.inr hsp)))) (fun h => by rw [heng] at h; cases h) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨v, hv, hlo, hhi⟩ := (evW_kvs_addr (onC := onC) (allowR := true) (M₀ := M₀) htid ht512 h55_ev (Nat.mod_lt _ (by decide))).1
        have hv' := evalIntExtDrf_of_evW hv
        rw [hv', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
      · -- j = 25 (KVS read t183)
        obtain ⟨heng, hgd_eq, hbytes, hsp, haddr_eq⟩ := hj25e h25
        have ht512 := hguard151 hgd_eq
        refine .mathKV (.kvs (t / 128)) (t / 128) k hwr ht512 rfl (by omega) rfl rfl hk (Or.inr rfl) (by unfold regionValid; omega)
          (Or.inr (Or.inr (Or.inr (Or.inr hsp)))) (fun h => by rw [heng] at h; cases h) ?_
        intro addr haddr; rw [haddr_eq] at haddr
        obtain ⟨v, hv, hlo, hhi⟩ := (evW_kvs_addr (onC := onC) (allowR := true) (M₀ := M₀) htid ht512 h55_ev (Nat.mod_lt _ (by decide))).2
        have hv' := evalIntExtDrf_of_evW hv
        rw [hv', Option.some.injEq] at haddr; subst haddr; simp only [regionBounds, hbytes]; omega
  · -- TMA writes: 104 ≤ idx < 136
    have hidx_rng : 104 ≤ idx ∧ idx < 136 := ⟨by omega, hidx_lt⟩
    have hpeel : ∀ (isW : Bool),
        (idx = if isW then 105 else 104) → ActiveRole L cid M₀ rv T qCh idx a t p iters := by
      intro isW hidx_eq
      subst hidx_eq
      have ha_eq : ∃ a', DRF.summary.sharedAccesses[if isW then 105 else 104]? = some a' ∧
          a'.write = true ∧ a'.engine = true ∧ a'.parts = 1 ∧ a'.iters = [] ∧ a'.guard = t186 ∧
          a'.syncPath = [if isW then 20 else 19] ∧
          a'.bytes = (if isW then 256 else 8192) ∧ a'.addr = SymTerm.const (if isW then 24576 else 0) := by
        cases isW <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a', ha', hwr, heng, hparts, hiters, hgd_eq, hsp, hbytes, haddr_eq⟩ := ha_eq
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      have hp0_eq : p = 0 := by rw [hparts] at hp_lt; omega
      subst hp0_eq
      rw [hiters] at hval
      have hit_nil := validIters_empty hval; subst hit_nil
      let envA := rvAccessValEnv rv L cid t 0 []
      let onC := DlfSummary.evalCarried DLF.summary.carriedFolds envA M₀
      have hbase := evW_sched_drf_base (onC := onC) (allowR := true) (env := envA) (s := s) F hSafe.2.1
        (by simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48])
        (by simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX])
      have htidE := math_tid_evals (onC := onC) (allowR := true) (env := envA) (M₀ := M₀)
        (by simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]) ht640
      have ht186 := evalIntExtDrf_of_evW (evW_pand (p := decide (0 < T)) (q := decide (t = 512))
        (by simpa using hbase.2.2.2.2.2.1) (by simpa using htidE.2.2.2.2.2.1))
      rw [hgd_eq] at hgd
      have hgd' := ht186.symm.trans hgd
      have hT512 : 0 < T ∧ t = 512 := by
        by_cases hT : 0 < T <;> by_cases ht5 : t = 512 <;> simp [hT, ht5] at hgd'; exact ⟨hT, ht5⟩
      refine .tmaQW (if isW then .w else .q) isW 0 hwr heng hT512.2 rfl rfl (by cases isW <;> trivial)
        hT512.1 (qCount_pos_of_pos hT512.1 hq0) (Or.inl ⟨rfl, rfl, hsp, rfl⟩) ?_
      intro addr haddr; rw [haddr_eq] at haddr
      have hc : DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀
          (.const (if isW then 24576 else 0)) = some (if isW then 24576 else 0) := rfl
      rw [hc, Option.some.injEq] at haddr; subst haddr
      cases isW <;> simp [regionBounds, hbytes]
    have hloopQW : ∀ (isW : Bool) (sv : Nat), sv < 3 →
        idx = (if isW then 109 else 106) + sv → ActiveRole L cid M₀ rv T qCh idx a t p iters := by
      intro isW sv hsv hidx_eq
      subst hidx_eq
      have ha_eq : ∃ a', DRF.summary.sharedAccesses[(if isW then 109 else 106) + sv]? = some a' ∧
          a'.write = true ∧ a'.engine = true ∧ a'.parts = 1 ∧
          a'.iters = [(0, SymTerm.var (Var.ctaTrips 183))] ∧
          a'.guard = (if sv = 0 then t188 else if sv = 1 then t190 else t191) ∧
          a'.syncPath = [22, (if isW then 7 else 4) + sv] ∧
          a'.bytes = (if isW then 256 else 8192) ∧ a'.addr = (if isW then t192 else t189) := by
        cases isW <;> interval_cases sv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a', ha', hwr, heng, hparts, hiters, hgd_eq, hsp, hbytes, haddr_eq⟩ := ha_eq
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      have hp0_eq : p = 0 := by rw [hparts] at hp_lt; omega
      subst hp0_eq
      rw [hiters] at hval
      obtain ⟨k, hk, rfl⟩ := validIters_single_loop hval (hcidX ▸ h183)
      change k < T at hk
      have hTpos : 0 < T := by omega
      let envA := rvAccessValEnv rv L cid t 0 [(0, k)]
      have hp0 : envA (.param 0 .w32) = some (.int sz.B) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
      have hp16 : envA (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
      have hp48 : envA (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
      have hcx : envA (.sreg .ctaidX) = some (.int s.val) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
      have htid : envA .tid = some (.int t) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
      have hiter : envA (.iter 0) = some (.int k) := by simp [envA, rvAccessValEnv]
      let onC := DlfSummary.evalCarried DLF.summary.carriedFolds envA M₀
      have hbase := evW_sched_drf_base (onC := onC) (allowR := true) (env := envA) (s := s) F hSafe.2.1 hp48 hcx
      have htidE := math_tid_evals (onC := onC) (allowR := true) (M₀ := M₀) htid ht640
      obtain ⟨ht81_i, ht84_i, ht86_i, ht98_i, ht101_i⟩ := eval_tma_loop_guards (env := envA) F hSafe.2.1 hp0 hp16 hp48 hcx hiter hk
      have ht72_1 : DlfSummary.evalValWith onC true envA M₀ t72 = some (.int 1) := by
        have hT' := hTpos; dsimp only [T, splits, sq, ssp, eq, esp] at hT'
        simpa [hT'] using hbase.2.2.2.2.2.1
      have ht187 : DlfSummary.evalValWith onC true envA M₀ t187 = some (.int (if prefQ qCh T k && decide (t = 512) then 1 else 0)) := by
        have h1 := evW_pand (p := true) (q := prefQ qCh T k) (by simpa using ht72_1) (by simpa using liftEvalIntExt ht81_i)
        have h2 := evW_pand (q := decide (t = 512)) h1 (by simpa using htidE.2.2.2.2.2.1)
        simpa [t187] using h2
      have hcond : prefQ qCh T k = true ∧ t = 512 ∧ (qCount qCh k + 1) % 3 = sv := by
        interval_cases sv
        · have hg0 := evalIntExtDrf_of_evW (evW_pand (q := prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0)) ht187 (liftEvalIntExt ht86_i))
          rw [hgd_eq] at hgd; simp only [↓reduceIte] at hgd
          have hgd' := hg0.symm.trans hgd
          cases hp : prefQ qCh T k <;> by_cases ht5 : t = 512 <;> by_cases hm : (qCount qCh k + 1) % 3 = 0 <;>
            simp [hp, ht5, hm] at hgd'; exact ⟨rfl, ht5, hm⟩
        · have hg1 := evalIntExtDrf_of_evW (evW_pand (q := prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1)) ht187 (liftEvalIntExt ht98_i))
          rw [hgd_eq] at hgd; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hgd
          have hgd' := hg1.symm.trans hgd
          cases hp : prefQ qCh T k <;> by_cases ht5 : t = 512 <;> by_cases hm : (qCount qCh k + 1) % 3 = 1 <;>
            simp [hp, ht5, hm] at hgd'; exact ⟨rfl, ht5, hm⟩
        · have hg2 := evalIntExtDrf_of_evW (evW_pand (q := prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2)) ht187 (liftEvalIntExt ht101_i))
          rw [hgd_eq] at hgd; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hgd
          have hgd' := hg2.symm.trans hgd
          cases hp : prefQ qCh T k <;> by_cases ht5 : t = 512 <;> by_cases hm : (qCount qCh k + 1) % 3 = 2 <;>
            simp [hp, ht5, hm] at hgd'; exact ⟨rfl, ht5, hm⟩
      obtain ⟨hpref, ht512, hmod⟩ := hcond
      have hm_lt : qCount qCh k + 1 < qCount qCh T := by unfold prefQ at hpref; simp at hpref; exact hpref.2
      have hpc_eq : prefQCount qCh T k = qCount qCh k := by rw [prefQCount_eq_min k (Nat.le_of_lt hk)]; omega
      have ht84_sv : DlfSummary.evalValWith onC true envA M₀ t84 = some (.int sv) := by
        have h := liftEvalIntExt ht84_i
        change DlfSummary.evalValWith onC true envA M₀ t84 = some (.int (((1 + prefQCount qCh T k) % 3 : ℕ) : ℤ)) at h
        rw [hpc_eq, show (1 + qCount qCh k) % 3 = sv by omega] at h; exact h
      refine .tmaQW (if isW then .w else .q) isW (qCount qCh k + 1) hwr heng ht512 rfl rfl (by cases isW <;> trivial)
        hTpos hm_lt (Or.inr ⟨by omega, k, hk, rfl, hpref, rfl, by rw [hmod]; exact hsp, by rw [hmod]⟩) ?_
      intro addr haddr; rw [haddr_eq] at haddr
      cases isW
      · simp only [Bool.false_eq_true, ↓reduceIte] at haddr hbytes ⊢
        have hsh := evalIntExtDrf_of_evW (evW_shl_u32 ht84_sv (by decide : 13 < 32) (by simp only [Nat.reducePow]; omega))
        have hEq := Option.some.inj (hsh.symm.trans haddr); subst hEq
        simp only [regionBounds, hmod, hbytes, Nat.reducePow]; omega
      · simp only [↓reduceIte] at haddr hbytes ⊢
        have hsh := evW_shl_u32 ht84_sv (by decide : 10 < 32) (by simp only [Nat.reducePow]; omega)
        have hadd := evalIntExtDrf_of_evW (evW_add_u32 (bas := .s) hsh (evW_const 24576) (by simp only [Nat.reducePow]; omega))
        have hEq := Option.some.inj (hadd.symm.trans haddr); subst hEq
        simp only [regionBounds, hmod, hbytes, Nat.reducePow]; omega
    have hloopKV : ∀ (g : Nat) (isScale : Bool) (sv : Nat), g < 4 → sv < 3 →
        idx = 112 + 6 * g + (if isScale then 3 else 0) + sv → ActiveRole L cid M₀ rv T qCh idx a t p iters := by
      intro g isScale sv hg4 hsv hidx_eq
      subst hidx_eq
      have ha_eq : ∃ a', DRF.summary.sharedAccesses[112 + 6 * g + (if isScale then 3 else 0) + sv]? = some a' ∧
          a'.write = true ∧ a'.engine = true ∧ a'.parts = 1 ∧
          a'.iters = [(0, SymTerm.var (Var.ctaTrips 183))] ∧
          a'.guard = (if g = 0 then (if sv = 0 then t193 else if sv = 1 then t196 else t197)
                     else if g = 1 then (if sv = 0 then t202 else if sv = 1 then t203 else t204)
                     else if g = 2 then (if sv = 0 then t207 else if sv = 1 then t208 else t209)
                     else (if sv = 0 then t211 else if sv = 1 then t212 else t213)) ∧
          a'.syncPath = (if g = 0 then [22, (if isScale then 21 else 18) + sv] else [11, (if isScale then 11 else 8) + sv]) ∧
          a'.bytes = (if isScale then 256 else 8192) ∧
          a'.addr = (if g = 0 then (if isScale then t198 else t195) else (if isScale then t205 else t158)) := by
        interval_cases g <;> cases isScale <;> interval_cases sv <;>
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a', ha', hwr, heng, hparts, hiters, hgd_eq, hsp, hbytes, haddr_eq⟩ := ha_eq
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      have hp0_eq : p = 0 := by rw [hparts] at hp_lt; omega
      subst hp0_eq
      rw [hiters] at hval
      obtain ⟨k, hk, rfl⟩ := validIters_single_loop hval (hcidX ▸ h183)
      change k < T at hk
      have hTpos : 0 < T := by omega
      let envA := rvAccessValEnv rv L cid t 0 [(0, k)]
      have hp0 : envA (.param 0 .w32) = some (.int sz.B) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
      have hp16 : envA (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
      have hp48 : envA (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
      have hcx : envA (.sreg .ctaidX) = some (.int s.val) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
      have htid : envA .tid = some (.int t) := by
        simp [envA, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
      have hiter : envA (.iter 0) = some (.int k) := by simp [envA, rvAccessValEnv]
      let onC := DlfSummary.evalCarried DLF.summary.carriedFolds envA M₀
      have hbase := evW_sched_drf_base (onC := onC) (allowR := true) (env := envA) (s := s) F hSafe.2.1 hp48 hcx
      have htidE := math_tid_evals (onC := onC) (allowR := true) (M₀ := M₀) htid ht640
      have hmg := eval_math_loop_guards (env := envA) F hSafe.2.1 hp0 hp16 hp48 hcx hiter hk hTlt
      have ht72_1 : DlfSummary.evalValWith onC true envA M₀ t72 = some (.int 1) := by
        have hT' := hTpos; dsimp only [T, splits, sq, ssp, eq, esp] at hT'
        simpa [hT'] using hbase.2.2.2.2.2.1
      have ht55_ev : DlfSummary.evalValWith onC true envA M₀ t55 = some (.int (k % 3 : ℕ)) :=
        liftEvalIntExt (by simpa using hmg.2.2.2.2.2.2.2.2.2.1)
      have ht57_ev := liftEvalIntExt hmg.2.2.2.2.2.2.2.2.2.2.1
      have ht64_ev := liftEvalIntExt hmg.2.2.2.2.2.2.2.2.2.2.2.1
      have ht67_ev := liftEvalIntExt hmg.2.2.2.2.2.2.2.2.2.2.2.2
      have htid_mod : t = 512 + 32 * g ∧ k % 3 = sv := by
        by_cases hg0 : g = 0
        · subst hg0
          have ht186 := evW_pand (p := true) (q := decide (t = 512)) (by simpa using ht72_1) (by simpa using htidE.2.2.2.2.2.1)
          interval_cases sv
          · have h := evalIntExtDrf_of_evW (evW_pand (q := decide (k % 3 = 0)) ht186 (by simpa using ht57_ev))
            rw [hgd_eq] at hgd; simp only [↓reduceIte] at hgd; have hgd' := h.symm.trans hgd
            by_cases ht5 : t = 512 <;> by_cases hm : k % 3 = 0 <;> simp [ht5, hm] at hgd'; exact ⟨ht5, hm⟩
          · have h := evalIntExtDrf_of_evW (evW_pand (q := decide (k % 3 = 1)) ht186 (by simpa using ht64_ev))
            rw [hgd_eq] at hgd; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hgd; have hgd' := h.symm.trans hgd
            by_cases ht5 : t = 512 <;> by_cases hm : k % 3 = 1 <;> simp [ht5, hm] at hgd'; exact ⟨ht5, hm⟩
          · have h := evalIntExtDrf_of_evW (evW_pand (q := decide (k % 3 = 2)) ht186 (by simpa using ht67_ev))
            rw [hgd_eq] at hgd; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hgd; have hgd' := h.symm.trans hgd
            by_cases ht5 : t = 512 <;> by_cases hm : k % 3 = 2 <;> simp [ht5, hm] at hgd'; exact ⟨ht5, hm⟩
        · have ht199_1 : t = 544 ∨ t = 576 ∨ t = 608 := by
            by_contra hnot
            have h199_0 : DlfSummary.evalValWith onC true envA M₀ t199 = some (.int 0) := by
              simpa [hnot] using htidE.2.2.2.2.2.2
            have heval_zero : ∀ tgt : Nat, DlfSummary.evalValWith onC true envA M₀
                (.app2 (.pbin .and) t72 (.app2 (.pbin .and) t199 (.app2 (.setp .eq ⟨.b, .w64⟩) t200 (.const tgt)))) = some (.int 0) →
                ∀ {tm}, DlfSummary.evalValWith onC true envA M₀ tm = some (.int 0) ∨ DlfSummary.evalValWith onC true envA M₀ tm = some (.int 1) →
                DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce envA M₀
                  (.app2 (.pbin .and) (.app2 (.pbin .and) t72 (.app2 (.pbin .and) t199 (.app2 (.setp .eq ⟨.b, .w64⟩) t200 (.const tgt)))) tm) = some 0 := by
              intro tgt h0 tm htm
              rcases htm with htm | htm
              · exact evalIntExtDrf_of_evW (evW_pand (p := false) (q := false) (by simpa using h0) (by simpa using htm))
              · exact evalIntExtDrf_of_evW (evW_pand (p := false) (q := true) (by simpa using h0) (by simpa using htm))
            have ht200_some : ∃ v : ℤ, DlfSummary.evalValWith onC true envA M₀ t200 = some (.int v) := by
              have ht154_ex : ∃ v : ℤ, DlfSummary.evalValWith onC true envA M₀ t154 = some (.int v) := by
                simp only [t154, DlfSummary.evalValWith, Option.bind_eq_bind, htidE.2.2.2.1, Option.bind_some,
                  Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some]
                exact ⟨_, rfl⟩
              obtain ⟨v4, hv4⟩ := ht154_ex
              have hgt_ex : ∃ b : Bool, DlfSummary.evalValWith onC true envA M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t153 (.const 511)) = some (.int (if b then 1 else 0)) := by
                have h := evW_setp_gt_u32 htidE.2.2.2.1 (evW_const 511) (by omega) (by decide)
                refine ⟨decide (511 < t / 32 * 32), h.trans ?_⟩
                by_cases hlt : 511 < t / 32 * 32 <;> simp [hlt]
              obtain ⟨bg, hbg⟩ := hgt_ex
              have ht155_ex : ∃ v : ℤ, DlfSummary.evalValWith onC true envA M₀ t155 = some (.int v) := by
                unfold t155; cases bg
                · rw [evW_selp_false (by simpa using hbg)]
                  have hshr := evW_shr_u32 htidE.1 (by decide : 2 < 32) (by omega)
                  exact ⟨_, hshr⟩
                · rw [evW_selp_true (by simpa using hbg), hv4]; exact ⟨_, rfl⟩
              obtain ⟨v5, hv5⟩ := ht155_ex
              simp only [t200, t157, t156, DlfSummary.evalValWith, Option.bind_eq_bind, hv5, Option.bind_some,
                Fn2.evalVal, Fn2.isData, Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte,
                Fn2.eval, Fn1.eval, IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some]
              exact ⟨_, rfl⟩
            obtain ⟨v200, hv200⟩ := ht200_some
            have h0_of : ∀ tgt : Nat, DlfSummary.evalValWith onC true envA M₀
                (.app2 (.pbin .and) t72 (.app2 (.pbin .and) t199 (.app2 (.setp .eq ⟨.b, .w64⟩) t200 (.const tgt)))) = some (.int 0) := by
              intro tgt
              have heq_ex : ∃ b : Bool, DlfSummary.evalValWith onC true envA M₀ (.app2 (.setp .eq ⟨.b, .w64⟩) t200 (.const tgt)) = some (.int (if b then 1 else 0)) := by
                refine ⟨Cmp.eval Cmp.eq v200 (tgt : ℤ), ?_⟩
                simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hv200, Option.bind_some,
                  Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  reduceCtorEq, Option.map_some]
              obtain ⟨be, hbe⟩ := heq_ex
              have ha1 := evW_pand (p := false) (q := be) (by simpa using h199_0) hbe
              exact evW_pand (p := true) (q := false) (by simpa using ht72_1) (by simpa using ha1)
            have h57b : DlfSummary.evalValWith onC true envA M₀ t57 = some (.int 0) ∨ DlfSummary.evalValWith onC true envA M₀ t57 = some (.int 1) := by
              rw [ht57_ev]; split_ifs <;> simp
            have h64b : DlfSummary.evalValWith onC true envA M₀ t64 = some (.int 0) ∨ DlfSummary.evalValWith onC true envA M₀ t64 = some (.int 1) := by
              rw [ht64_ev]; split_ifs <;> simp
            have h67b : DlfSummary.evalValWith onC true envA M₀ t67 = some (.int 0) ∨ DlfSummary.evalValWith onC true envA M₀ t67 = some (.int 1) := by
              rw [ht67_ev]; split_ifs <;> simp
            interval_cases g <;> try exact absurd rfl hg0
            all_goals (interval_cases sv <;> (rw [hgd_eq] at hgd; simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] at hgd))
            · have h := (heval_zero 84992 (h0_of 84992) h57b).symm.trans hgd; cases h
            · have h := (heval_zero 84992 (h0_of 84992) h64b).symm.trans hgd; cases h
            · have h := (heval_zero 84992 (h0_of 84992) h67b).symm.trans hgd; cases h
            · have h := (heval_zero 113664 (h0_of 113664) h57b).symm.trans hgd; cases h
            · have h := (heval_zero 113664 (h0_of 113664) h64b).symm.trans hgd; cases h
            · have h := (heval_zero 113664 (h0_of 113664) h67b).symm.trans hgd; cases h
            · have h := (heval_zero 142336 (h0_of 142336) h57b).symm.trans hgd; cases h
            · have h := (heval_zero 142336 (h0_of 142336) h64b).symm.trans hgd; cases h
            · have h := (heval_zero 142336 (h0_of 142336) h67b).symm.trans hgd; cases h
          -- Now t ∈ {544, 576, 608}, so compute t200 explicitly!
          have ht_gt : ∃ g' : Nat, 1 ≤ g' ∧ g' ≤ 3 ∧ t = 512 + 32 * g' := by
            rcases ht199_1 with rfl | rfl | rfl
            · exact ⟨1, by decide, by decide, rfl⟩
            · exact ⟨2, by decide, by decide, rfl⟩
            · exact ⟨3, by decide, by decide, rfl⟩
          obtain ⟨g', hg'1, hg'3, rfl⟩ := ht_gt
          have ht153_g : DlfSummary.evalValWith onC true envA M₀ t153 = some (.int (512 + 32 * g' : ℕ)) := by
            have h := htidE.2.2.2.1; rw [show (512 + 32 * g') / 32 * 32 = 512 + 32 * g' by omega] at h; exact h
          have ht154_g := evW_t154_tma ht153_g (by omega)
          have hgt511 : DlfSummary.evalValWith onC true envA M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t153 (.const 511)) = some (.int 1) := by
            have h := evW_setp_gt_u32 ht153_g (evW_const 511) (by omega) (by decide)
            rw [h]; simp [show 511 < 512 + 32 * g' by omega]
          have ht155_g : DlfSummary.evalValWith onC true envA M₀ t155 = some (.int g') := by
            unfold t155; rw [evW_selp_true hgt511, ht154_g]
          have ht156_g := evW_mulLo_u32 (bas := .s) ht155_g (evW_const 28672) (by omega)
          have ht157_g := evW_add_u32 (bas := .s) ht156_g (evW_const 28672) (by omega)
          have ht200_g : DlfSummary.evalValWith onC true envA M₀ t200 = some (.int (g' * 28672 + 56320 : ℕ)) := by
            have h1 := evW_cvt_u32_u64 ht157_g (by omega)
            have h2 := evW_add_u64 (bas := .s) h1 (evW_const 27648) (by omega)
            have h3 := evW_cvt_u64_u32 h2 (by omega)
            exact h3.trans (by congr 3)
          have h199_t : DlfSummary.evalValWith onC true envA M₀ t199 = some (.int 1) := by
            have h := htidE.2.2.2.2.2.2; interval_cases g' <;> simpa using h
          have hguard_g : ∀ tgt : Nat, tgt < 2 ^ 64 →
              DlfSummary.evalValWith onC true envA M₀
                (.app2 (.pbin .and) t72 (.app2 (.pbin .and) t199 (.app2 (.setp .eq ⟨.b, .w64⟩) t200 (.const (tgt : ℤ))))) =
                some (.int (if g' * 28672 + 56320 = tgt then 1 else 0)) := by
            intro tgt htgt
            have hconst : DlfSummary.evalValWith onC true envA M₀ (.const (tgt : ℤ)) = some (.int (tgt : ℤ)) := rfl
            have heq := evW_setp_eq_b64 ht200_g hconst (by omega) htgt
            have ha1 := evW_pand (p := true) (q := decide (g' * 28672 + 56320 = tgt)) (by simpa using h199_t) (by simpa using heq)
            simpa using evW_pand (p := true) (q := decide (g' * 28672 + 56320 = tgt)) (by simpa using ht72_1) (by simpa using ha1)
          interval_cases g <;> try exact absurd rfl hg0
          all_goals (interval_cases sv <;> (rw [hgd_eq] at hgd; simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] at hgd))
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 84992)) (q := decide (k % 3 = 0)) (by simpa using hguard_g 84992 (by decide)) (by simpa using ht57_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 1 <;> by_cases h2 : k % 3 = 0 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 84992)) (q := decide (k % 3 = 1)) (by simpa using hguard_g 84992 (by decide)) (by simpa using ht64_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 1 <;> by_cases h2 : k % 3 = 1 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 84992)) (q := decide (k % 3 = 2)) (by simpa using hguard_g 84992 (by decide)) (by simpa using ht67_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 1 <;> by_cases h2 : k % 3 = 2 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 113664)) (q := decide (k % 3 = 0)) (by simpa using hguard_g 113664 (by decide)) (by simpa using ht57_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 2 <;> by_cases h2 : k % 3 = 0 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 113664)) (q := decide (k % 3 = 1)) (by simpa using hguard_g 113664 (by decide)) (by simpa using ht64_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 2 <;> by_cases h2 : k % 3 = 1 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 113664)) (q := decide (k % 3 = 2)) (by simpa using hguard_g 113664 (by decide)) (by simpa using ht67_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 2 <;> by_cases h2 : k % 3 = 2 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 142336)) (q := decide (k % 3 = 0)) (by simpa using hguard_g 142336 (by decide)) (by simpa using ht57_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 3 <;> by_cases h2 : k % 3 = 0 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 142336)) (q := decide (k % 3 = 1)) (by simpa using hguard_g 142336 (by decide)) (by simpa using ht64_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 3 <;> by_cases h2 : k % 3 = 1 <;> simp [h1, h2] at hgd' <;> omega
          · have h := evalIntExtDrf_of_evW (evW_pand (p := decide (g' * 28672 + 56320 = 142336)) (q := decide (k % 3 = 2)) (by simpa using hguard_g 142336 (by decide)) (by simpa using ht67_ev))
            have hgd' := h.symm.trans hgd; by_cases h1 : g' = 3 <;> by_cases h2 : k % 3 = 2 <;> simp [h1, h2] at hgd' <;> omega
      obtain ⟨ht_eq, hmod⟩ := htid_mod
      have ht153_g : DlfSummary.evalValWith onC true envA M₀ t153 = some (.int (512 + 32 * g : ℕ)) := by
        have h := htidE.2.2.2.1; rw [ht_eq, show (512 + 32 * g) / 32 * 32 = 512 + 32 * g by omega] at h; exact h
      have ht154_g := evW_t154_tma ht153_g hg4
      have ht152_ev : DlfSummary.evalValWith onC true envA M₀ t152 = some (.int ((k % 3) * 8192 : ℕ)) := by
        have h := evW_shl_u32 ht55_ev (by decide : 13 < 32) (by simp only [Nat.reducePow]; omega)
        simpa [t152] using h
      have ht177_ev : DlfSummary.evalValWith onC true envA M₀ t177 = some (.int ((k % 3) * 1024 : ℕ)) := by
        have h := evW_shl_u32 ht55_ev (by decide : 10 < 32) (by simp only [Nat.reducePow]; omega)
        simpa [t177] using h
      refine .tmaKV (if isScale then .kvs g else .kv g) isScale g k hwr heng hg4 ht_eq rfl rfl hk rfl
        (by cases isScale <;> exact hg4) (by rw [hmod]; exact hsp) (by rw [hmod]) ?_
      intro addr haddr; rw [haddr_eq] at haddr
      by_cases hg0 : g = 0
      · subst hg0
        have ht194 := evW_mulLo_u32 (bas := .s) ht154_g (evW_const 28672) (by omega)
        cases isScale
        · simp only [↓reduceIte, Bool.false_eq_true] at haddr hbytes ⊢
          have h1 := evW_add_u32 (bas := .s) ht194 (evW_const 28672) (by omega)
          have h2 := evalIntExtDrf_of_evW (evW_add_u32 (bas := .s) ht152_ev h1 (by omega))
          have hEq := Option.some.inj (h2.symm.trans haddr); subst hEq
          simp only [regionBounds, hbytes]; omega
        · simp only [↓reduceIte] at haddr hbytes ⊢
          have h1 := evW_add_u32 (bas := .s) ht194 (evW_const 53248) (by omega)
          have h2 := evalIntExtDrf_of_evW (evW_add_u32 (bas := .s) h1 ht177_ev (by omega))
          have hEq := Option.some.inj (h2.symm.trans haddr); subst hEq
          simp only [regionBounds, hbytes]; omega
      · have hgt511 : DlfSummary.evalValWith onC true envA M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t153 (.const 511)) = some (.int 1) := by
          have h := evW_setp_gt_u32 ht153_g (evW_const 511) (by omega) (by decide)
          rw [h]; simp [show 511 < 512 + 32 * g by omega]
        have ht155_g : DlfSummary.evalValWith onC true envA M₀ t155 = some (.int g) := by
          unfold t155; rw [evW_selp_true hgt511, ht154_g]
        have ht156_g := evW_mulLo_u32 (bas := .s) ht155_g (evW_const 28672) (by omega)
        have ht157_g := evW_add_u32 (bas := .s) ht156_g (evW_const 28672) (by omega)
        cases isScale
        · simp only [hg0, ↓reduceIte, Bool.false_eq_true] at haddr hbytes ⊢
          have h2 := evalIntExtDrf_of_evW (evW_add_u32 (bas := .s) ht152_ev ht157_g (by omega))
          have hEq := Option.some.inj (h2.symm.trans haddr); subst hEq
          simp only [regionBounds, hbytes]; omega
        · simp only [hg0, ↓reduceIte] at haddr hbytes ⊢
          have h1 := evW_add_u32 (bas := .s) ht156_g (evW_const 53248) (by omega)
          have h2 := evalIntExtDrf_of_evW (evW_add_u32 (bas := .s) h1 ht177_ev (by omega))
          have hEq := Option.some.inj (h2.symm.trans haddr); subst hEq
          simp only [regionBounds, hbytes]; omega
    -- Dispatch idx ∈ [104, 136)
    by_cases h104 : idx = 104
    · exact hpeel false h104
    · by_cases h105 : idx = 105
      · exact hpeel true h105
      · by_cases h109 : idx < 109
        · exact hloopQW false (idx - 106) (by omega) (by simp; omega)
        · by_cases h112 : idx < 112
          · exact hloopQW true (idx - 109) (by omega) (by simp; omega)
          · let rel := idx - 112
            exact hloopKV (rel / 6) (decide (3 ≤ rel % 6)) ((rel % 6) % 3) (by dsimp only [rel]; omega) (by dsimp only [rel]; omega)
              (by dsimp only [rel]; by_cases h3 : 3 ≤ (idx - 112) % 6 <;> simp [h3] <;> omega)

/-! ## 6. Pairwise Shared-Memory DRF (`TrackedSharedDRFWithPlanRV`) -/

private def sharedAccessBytesDrf : List Nat :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192,
   4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192,
   4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192,
   4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192,
   4, 4, 8192, 256, 8192, 8192, 8192, 256, 256, 256, 8192, 8192, 8192, 256, 256, 256,
   8192, 8192, 8192, 256, 256, 256, 8192, 8192, 8192, 256, 256, 256, 8192, 8192, 8192, 256, 256, 256]

private theorem sharedAccess_bytes_pos {idx : Nat} {a : SharedAccessSummary}
    (ha : DRF.summary.sharedAccesses[idx]? = some a) : 0 < a.bytes := by
  have hmap : DRF.summary.sharedAccesses.map (·.bytes) = sharedAccessBytesDrf := rfl
  have hall : sharedAccessBytesDrf.all (fun b => decide (0 < b)) = true := by decide
  have hmem : a.bytes ∈ sharedAccessBytesDrf := by
    rw [← hmap, List.mem_map]
    exact ⟨a, List.mem_of_getElem? ha, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hall a.bytes hmem)

private theorem tracked_shared_drf_with_plan {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i_in : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i_in) (hSafe : SafePagedMqaDlfRun L M₀ sz i_in rv)
    (hcidX : cid.x = s.val)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (schedTrips (schedSplitsOf (ctxLenOf i_in))
        (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1))
        (toNat0 (i_in.schedule_meta s.succ 0)) (toNat0 (i_in.schedule_meta s.succ 1)))
        (schedQCh (schedSplitsOf (ctxLenOf i_in))
        (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1)))).size)
    (hcond :
      let T := schedTrips (schedSplitsOf (ctxLenOf i_in))
        (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1))
        (toNat0 (i_in.schedule_meta s.succ 0)) (toNat0 (i_in.schedule_meta s.succ 1))
      let qCh := schedQCh (schedSplitsOf (ctxLenOf i_in))
        (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1))
      let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
        { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
          phases := (mqaPlan T qCh).phases }
      let M := DRF.summary.sync.syncModelRV L cid M₀ rv
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P) :
    let T := schedTrips (schedSplitsOf (ctxLenOf i_in))
      (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1))
      (toNat0 (i_in.schedule_meta s.succ 0)) (toNat0 (i_in.schedule_meta s.succ 1))
    let qCh := schedQCh (schedSplitsOf (ctxLenOf i_in))
      (toNat0 (i_in.schedule_meta s.castSucc 0)) (toNat0 (i_in.schedule_meta s.castSucc 1))
    let P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv) :=
      { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqaPlan T qCh).phases }
    DRF.summary.TrackedSharedDRFWithPlanRV L cid M₀ rv P := by
  intro T qCh P
  obtain ⟨hE, hN, hG1⟩ := hcond
  have hq0 : qCh 0 = true := rfl
  -- Helper 1: Q/W write (m₁) strictly before Q/W write (m₂), same stage s (2-hop through math thread 0)
  have hQW_ww : ∀ {a₁ a₂ : SharedAccessSummary} {isW₁ isW₂ : Bool} {m₁ m₂ t₁ t₂ : Nat} {it₁ it₂ : List (Nat × Nat)},
      a₁.engine = true → t₁ = 512 → t₂ = 512 → 0 < T → m₁ < m₂ → m₂ < qCount qCh T → m₁ % 3 = m₂ % 3 →
      ((m₁ = 0 ∧ it₁ = [] ∧ a₁.syncPath = [if isW₁ then 20 else 19]) ∨
       (0 < m₁ ∧ ∃ k₁ < T, it₁ = [(0, k₁)] ∧ prefQ qCh T k₁ = true ∧ qCount qCh k₁ + 1 = m₁ ∧
         a₁.syncPath = [22, (if isW₁ then 7 else 4) + m₁ % 3])) →
      (∃ k₂ < T, it₂ = [(0, k₂)] ∧ prefQ qCh T k₂ = true ∧ qCount qCh k₂ + 1 = m₂ ∧
        a₂.syncPath = [22, (if isW₂ then 7 else 4) + m₂ % 3]) →
      DRF.summary.SyncBeforeWithPlanRV L cid M₀ rv P a₁ t₁ it₁ a₂ t₂ it₂ := by
    intro a₁ a₂ isW₁ isW₂ m₁ m₂ t₁ t₂ it₁ it₂ heng₁ ht₁ ht₂ hTpos hlt hm₂ hmod hsh₁ hsh₂
    subst ht₁ ht₂
    obtain ⟨k₂, hk₂, rfl, hpref₂, hqm₂, hsp₂⟩ := hsh₂
    -- Copy for m₁
    have hcopy₁ : ∃ tid₁ xs₁ a n₁,
        (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₁]? = some xs₁ ∧
        xs₁[1]? = some (⟨512, a₁.syncPath, it₁, true⟩, .contrib (oQFull (m₁ % 3)) a, n₁) ∧
        ∀ h : tid₁ < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid₁, h⟩, 1) = ((m₁ / 3 : Nat) : ℤ) := by
      have hcp := lookup_tma0_q_copy F hSafe hcidX hT_size hTpos isW₁
      rcases hsh₁ with ⟨rfl, rfl, hsp₁⟩ | ⟨_, k₁, hk₁, rfl, hpref₁, hqm₁, hsp₁⟩
      · obtain ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩ := hcp.1
        rw [← hsp₁] at h2; exact ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩
      · obtain ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩ := hcp.2 k₁ hk₁ hpref₁
        rw [hqm₁, ← hsp₁] at h2; rw [hqm₁] at h3
        exact ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩
    obtain ⟨tid₁, xs₁, amt₁, n₁, ht1, hi1, hnum1⟩ := hcopy₁
    -- Intermediate math thread 0: wait oQFull at k_a = qIterOf m₁, arrive oQEmpty at k_b = qIterOf (m₁ + 1)
    let k_a := qIterOf qCh T m₁
    let k_b := qIterOf qCh T (m₁ + 1)
    obtain ⟨hka_lt, hka_q, hka_c⟩ := qIterOf_spec (Nat.lt_trans hlt hm₂)
    obtain ⟨hkb_lt, hkb_q, hkb_c⟩ := qIterOf_spec (show m₁ + 1 < qCount qCh T by omega)
    have hkab : k_a < k_b := qIterOf_strictMono (by omega) (by omega)
    obtain ⟨xsM, hxsM, _, hM_wait, _, _⟩ := lookup_math_events (t := 0) (k := k_a) F hSafe hcidX (by decide) hT_size hka_lt
    obtain ⟨pM, nM₁, hiM₁, hnumM₁⟩ := hM_wait hka_q
    obtain ⟨xsM', hxsM', hM_rel, _, _, _⟩ := lookup_math_events (t := 0) (k := k_b) F hSafe hcidX (by decide) hT_size hkb_lt
    rw [hxsM, Option.some.injEq] at hxsM'; subst hxsM'
    obtain ⟨amt₂, nM₂, hiM₂, hnumM₂⟩ := hM_rel hkb_q (by rw [hkb_c]; omega)
    rw [hka_c] at hiM₁ hnumM₁
    rw [hkb_c, Nat.add_sub_cancel] at hiM₂ hnumM₂
    have hmidLe : 8 + ((List.range k_a).map (fun m => (mathTagIter qCh 0 m).length)).sum +
        (if qCh k_a && decide (0 < m₁) then 1 else 0) ≤
        8 + ((List.range k_b).map (fun m => (mathTagIter qCh 0 m).length)).sum := by
      have hj : (if qCh k_a && decide (0 < m₁) then 1 else 0) < (mathTagIter qCh 0 k_a).length := by
        unfold mathTagIter; rw [hka_c]; cases hq : qCh k_a <;> by_cases hm : 0 < m₁ <;> simp [hq, hm]
      have hlt_idx := flatMap_range_idx_lt (mathTagIter qCh 0) (j₂ := 0) hkab hj
      omega
    -- TMA0 wait on oQEmpty at k₂
    obtain ⟨xs₂, hxs₂, hW_q, _⟩ := lookup_tma0_waits (k := k₂) F hSafe hcidX hT_size hk₂
    obtain ⟨idx₂, p₂, n₂, hi₂, hnum₂⟩ := hW_q hpref₂
    rw [hqm₂, ← hmod] at hi₂
    rw [hqm₂] at hnum₂
    apply DRF.summary.syncBeforeWithPlanRV_of_tagged_two_hops ht1 hi1
      ⟨rfl, by rw [heng₁]; exact Or.inl ⟨rfl, rfl, rfl⟩⟩
      hxsM hiM₁ (Or.inl ⟨pM, rfl⟩) hiM₂ hmidLe
      hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩)
      ⟨rfl, rfl, by rw [hsp₂]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isW₂ <;> simp <;> omega⟩
      (fun h1 hM => by rw [hnum1 h1, hnumM₁ hM])
      (fun hM h2 => by rw [hnumM₂ hM, hnum₂ h2]; omega)
      hE hN hG1
  -- Helper 2: Q/W write (m₁) vs Math Q/W read (k₂, m₂ = curQIdx k₂), same stage s (1-hop)
  have hQW_wr : ∀ {a₁ a₂ : SharedAccessSummary} {isW₁ : Bool} {m₁ t₁ t₂ k₂ : Nat} {it₁ : List (Nat × Nat)},
      a₁.engine = true → t₁ = 512 → t₂ < 512 → 0 < T → m₁ < qCount qCh T → k₂ < T →
      m₁ % 3 = curQIdx qCh k₂ % 3 →
      ((m₁ = 0 ∧ it₁ = [] ∧ a₁.syncPath = [if isW₁ then 20 else 19]) ∨
       (0 < m₁ ∧ ∃ k₁ < T, it₁ = [(0, k₁)] ∧ prefQ qCh T k₁ = true ∧ qCount qCh k₁ + 1 = m₁ ∧
         a₁.syncPath = [22, (if isW₁ then 7 else 4) + m₁ % 3])) →
      (a₂.syncPath = [4, 6] ∨ a₂.syncPath = [4, 9] ∨ a₂.syncPath = [4, 11] ∨ a₂.syncPath = [4, 13] ∨ a₂.syncPath = [4, 15]) →
      (a₂.engine = true → a₂.donePath = [4, 19] ∧ a₂.doneDelta = 0 ∧ DRF.summary.sync.hasCopyOpAt a₂.group a₂.syncPath = false) →
      DRF.summary.SyncHbOrderedWithPlanRV L cid M₀ rv P a₁ t₁ it₁ a₂ t₂ [(0, k₂)] := by
    intro a₁ a₂ isW₁ m₁ t₁ t₂ k₂ it₁ heng₁ ht₁ ht₂ hTpos hm₁ hk₂ hmod hsh₁ hsp₂ heng₂
    subst ht₁
    let m₂ := curQIdx qCh k₂
    by_cases hle : m₁ ≤ m₂
    · -- 1-hop: TMA copy m₁ → Math t₂ wait oQFull at k_start = qIterOf m₂ ≤ k₂
      left
      have hcopy₁ : ∃ tid₁ xs₁ a n₁,
          (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid₁]? = some xs₁ ∧
          xs₁[1]? = some (⟨512, a₁.syncPath, it₁, true⟩, .contrib (oQFull (m₁ % 3)) a, n₁) ∧
          ∀ h : tid₁ < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨tid₁, h⟩, 1) = ((m₁ / 3 : Nat) : ℤ) := by
        have hcp := lookup_tma0_q_copy F hSafe hcidX hT_size hTpos isW₁
        rcases hsh₁ with ⟨rfl, rfl, hsp₁⟩ | ⟨_, k₁, hk₁, rfl, hpref₁, hqm₁, hsp₁⟩
        · obtain ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩ := hcp.1
          rw [← hsp₁] at h2; exact ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩
        · obtain ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩ := hcp.2 k₁ hk₁ hpref₁
          rw [hqm₁, ← hsp₁] at h2; rw [hqm₁] at h3
          exact ⟨tid₁, xs₁, a, n₁, h1, h2, h3⟩
      obtain ⟨tid₁, xs₁, amt₁, n₁, ht1, hi1, hnum1⟩ := hcopy₁
      let ks := qIterOf qCh T m₂
      obtain ⟨hks_lt, hks_q, hks_c⟩ := qIterOf_spec (curQIdx_lt hq0 hk₂)
      have hks_le : ks ≤ k₂ := qIterOf_curQIdx_le hq0 hk₂
      obtain ⟨xs₂, hxs₂, _, hW₂, _, _⟩ := lookup_math_events (t := t₂) (k := ks) F hSafe hcidX ht₂ hT_size hks_lt
      obtain ⟨p₂, n₂, hi₂, hnum₂⟩ := hW₂ hks_q
      rw [hks_c, ← hmod] at hi₂; rw [hks_c] at hnum₂
      apply DRF.summary.syncBeforeWithPlanRV_of_tagged_one_hop ht1 hi1
        ⟨rfl, by rw [heng₁]; exact Or.inl ⟨rfl, rfl, rfl⟩⟩
        hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩)
        ⟨rfl, rfl, by
          rcases hsp₂ with h | h | h | h | h <;> rw [h] <;>
            exact programPosLt_loop2 (hks_le.eq_or_lt.elim (fun he => Or.inr ⟨he, by omega⟩) Or.inl)⟩
        (fun h1 h2 => by rw [hnum1 h1, hnum₂ h2]; omega)
        hE hN hG1
    · -- m₂ < m₁, same mod 3 ⇒ m₁ ≥ 3 > 0 and m₂ + 1 < m₁ < qCount qCh T; 1-hop Math arrive at k_rel > k₂ → TMA0 wait at k₁
      right
      have hlt : m₂ < m₁ := by omega
      rcases hsh₁ with ⟨rfl, _, _⟩ | ⟨_, k₁, hk₁, rfl, hpref₁, hqm₁, hsp₁⟩
      · omega
      let kr := qIterOf qCh T (m₂ + 1)
      obtain ⟨hkr_lt, hkr_q, hkr_c⟩ := qIterOf_spec (show m₂ + 1 < qCount qCh T by omega)
      have hlt_kr : k₂ < kr := lt_qIterOf_curQIdx_succ hq0 hk₂ (by omega)
      obtain ⟨xs₁, hxs₁, hR₁, _, _, _⟩ := lookup_math_events (t := t₂) (k := kr) F hSafe hcidX ht₂ hT_size hkr_lt
      obtain ⟨amt₁, n₁, hi₁, hnum₁⟩ := hR₁ hkr_q (by rw [hkr_c]; omega)
      rw [hkr_c, Nat.add_sub_cancel] at hi₁ hnum₁
      obtain ⟨xs₂, hxs₂, hW₂, _⟩ := lookup_tma0_waits (k := k₁) F hSafe hcidX hT_size hk₁
      obtain ⟨idx₂, p₂, n₂, hi₂, hnum₂⟩ := hW₂ hpref₁
      rw [hqm₁, hmod] at hi₂; rw [hqm₁] at hnum₂
      apply DRF.summary.syncBeforeWithPlanRV_of_tagged_one_hop hxs₁ hi₁
        ⟨rfl, by
          cases he : a₂.engine
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, ?_⟩
            rcases hsp₂ with h | h | h | h | h <;> rw [h] <;> exact programPosLe_loop2 (Or.inl hlt_kr)
          · obtain ⟨hdp, hdd, hnc⟩ := heng₂ he
            simp only [↓reduceIte]; right
            refine ⟨by rw [hdp]; decide, hnc, trivial, ?_⟩
            rw [hdp, hdd]; exact programPosLe_loop2 (Or.inl hlt_kr)⟩
        hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩)
        ⟨rfl, rfl, by rw [hsp₁, hmod]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isW₁ <;> simp <;> omega⟩
        (fun h1 h2 => by rw [hnum₁ h1, hnum₂ h2]; omega)
        hE hN hG1
  -- Helper 3: KV/KVS write (g, k₁) strictly before KV/KVS write (g, k₂), same stage s (2-hop through math thread 128*g)
  have hKV_ww : ∀ {a₁ a₂ : SharedAccessSummary} {isS₁ isS₂ : Bool} {g k₁ k₂ t₁ t₂ : Nat},
      a₁.engine = true → g < 4 → t₁ = 512 + 32 * g → t₂ = 512 + 32 * g → k₁ < k₂ → k₂ < T → k₁ % 3 = k₂ % 3 →
      a₁.syncPath = (if g = 0 then [22, (if isS₁ then 21 else 18) + k₁ % 3] else [11, (if isS₁ then 11 else 8) + k₁ % 3]) →
      a₂.syncPath = (if g = 0 then [22, (if isS₂ then 21 else 18) + k₂ % 3] else [11, (if isS₂ then 11 else 8) + k₂ % 3]) →
      DRF.summary.SyncBeforeWithPlanRV L cid M₀ rv P a₁ t₁ [(0, k₁)] a₂ t₂ [(0, k₂)] := by
    intro a₁ a₂ isS₁ isS₂ g k₁ k₂ t₁ t₂ heng₁ hg4 ht₁ ht₂ hlt hk₂ hmod hsp₁ hsp₂
    subst ht₁ ht₂
    obtain ⟨tid₁, xs₁, amt₁, n₁, ht1, hi1, hnum1⟩ :=
      lookup_tma_kv_copy F hSafe hcidX hT_size hg4 isS₁ (Nat.lt_trans hlt hk₂)
    rw [← hsp₁] at hi1
    obtain ⟨xsM, hxsM, _, _, hM_wait, hM_arr⟩ :=
      lookup_math_events (t := 128 * g) (k := k₁) F hSafe hcidX (by omega) hT_size (Nat.lt_trans hlt hk₂)
    obtain ⟨pM, nM₁, hiM₁, hnumM₁⟩ := hM_wait
    obtain ⟨amt₂, nM₂, hiM₂, hnumM₂⟩ := hM_arr
    rw [show 128 * g / 128 = g by omega] at hiM₁ hiM₂
    have hwait₂ : ∃ xs₂ idx₂ p₂ n₂ tg₂,
        (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512 + 32 * g]? = some xs₂ ∧
        xs₂[idx₂]? = some (tg₂, .waitParity (oKVEmpty g (k₁ % 3)) p₂, n₂) ∧
        tg₂.issuerTid = 512 + 32 * g ∧ tg₂.isCopy = false ∧
        ProgramPosLt tg₂.path tg₂.iters a₂.syncPath [(0, k₂)] ∧
        ∀ h : 512 + 32 * g < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨512 + 32 * g, h⟩, idx₂) = ((k₂ / 3 : Nat) : ℤ) - 1 := by
      by_cases hg0 : g = 0
      · subst hg0
        obtain ⟨xs₂, hxs₂, _, hW₂⟩ := lookup_tma0_waits (k := k₂) F hSafe hcidX hT_size hk₂
        obtain ⟨idx₂, p₂, n₂, hi₂, hnum₂⟩ := hW₂
        rw [← hmod] at hi₂
        exact ⟨xs₂, idx₂, p₂, n₂, _, hxs₂, hi₂, rfl, rfl,
          by rw [hsp₂]; simp only [↓reduceIte]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isS₂ <;> simp <;> omega, hnum₂⟩
      · obtain ⟨xs₂, idx₂, p₂, n₂, hxs₂, hi₂, hnum₂⟩ :=
          lookup_tmaG_wait (g := g) (k := k₂) F hSafe hcidX (by omega) (by omega) hT_size hk₂
        rw [← hmod] at hi₂
        exact ⟨xs₂, idx₂, p₂, n₂, _, hxs₂, hi₂, rfl, rfl,
          by rw [hsp₂]; simp only [hg0, ↓reduceIte]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isS₂ <;> simp <;> omega, hnum₂⟩
    obtain ⟨xs₂, idx₂, p₂, n₂, tg₂, hxs₂, hi₂, htg2_id, htg2_cp, htg2_lt, hnum₂⟩ := hwait₂
    apply DRF.summary.syncBeforeWithPlanRV_of_tagged_two_hops ht1 hi1
      ⟨rfl, by rw [heng₁]; exact Or.inl ⟨rfl, rfl, rfl⟩⟩
      hxsM hiM₁ (Or.inl ⟨pM, rfl⟩) hiM₂ (by omega)
      hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩) ⟨htg2_id, htg2_cp, htg2_lt⟩
      (fun h1 hM => by rw [hnum1 h1, hnumM₁ hM])
      (fun hM h2 => by rw [hnumM₂ hM, hnum₂ h2]; omega)
      hE hN hG1
  -- Helper 4: KV/KVS write (g, k₁) vs Math KV/KVS read (t₂, g = t₂/128, k₂), same stage s (1-hop)
  have hKV_wr : ∀ {a₁ a₂ : SharedAccessSummary} {isS₁ : Bool} {g k₁ k₂ t₁ t₂ : Nat},
      a₁.engine = true → g < 4 → t₁ = 512 + 32 * g → t₂ < 512 → g = t₂ / 128 →
      k₁ < T → k₂ < T → k₁ % 3 = k₂ % 3 →
      a₁.syncPath = (if g = 0 then [22, (if isS₁ then 21 else 18) + k₁ % 3] else [11, (if isS₁ then 11 else 8) + k₁ % 3]) →
      (a₂.syncPath = [4, 9] ∨ a₂.syncPath = [4, 11] ∨ a₂.syncPath = [4, 13] ∨ a₂.syncPath = [4, 15] ∨ a₂.syncPath = [4, 19]) →
      (a₂.engine = true → a₂.donePath = [4, 19] ∧ a₂.doneDelta = 0 ∧ DRF.summary.sync.hasCopyOpAt a₂.group a₂.syncPath = false) →
      DRF.summary.SyncHbOrderedWithPlanRV L cid M₀ rv P a₁ t₁ [(0, k₁)] a₂ t₂ [(0, k₂)] := by
    intro a₁ a₂ isS₁ g k₁ k₂ t₁ t₂ heng₁ hg4 ht₁ ht₂ hg_eq hk₁ hk₂ hmod hsp₁ hsp₂ heng₂
    subst ht₁
    by_cases hle : k₁ ≤ k₂
    · -- 1-hop: TMAg copy k₁ → Math t₂ wait oKVFull at k₂
      left
      obtain ⟨tid₁, xs₁, amt₁, n₁, ht1, hi1, hnum1⟩ := lookup_tma_kv_copy F hSafe hcidX hT_size hg4 isS₁ hk₁
      rw [← hsp₁] at hi1
      obtain ⟨xs₂, hxs₂, _, _, hW₂, _⟩ := lookup_math_events (t := t₂) (k := k₂) F hSafe hcidX ht₂ hT_size hk₂
      obtain ⟨p₂, n₂, hi₂, hnum₂⟩ := hW₂
      rw [← hg_eq, ← hmod] at hi₂
      apply DRF.summary.syncBeforeWithPlanRV_of_tagged_one_hop ht1 hi1
        ⟨rfl, by rw [heng₁]; exact Or.inl ⟨rfl, rfl, rfl⟩⟩
        hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩)
        ⟨rfl, rfl, by rcases hsp₂ with h | h | h | h | h <;> rw [h] <;> exact programPosLt_loop2 (Or.inr ⟨rfl, by omega⟩)⟩
        (fun h1 h2 => by rw [hnum1 h1, hnum₂ h2]; omega)
        hE hN hG1
    · -- k₂ < k₁, same mod 3 ⇒ 1-hop: Math t₂ arrive oKVEmpty at k₂ → TMAg wait at k₁
      right
      obtain ⟨xs₁, hxs₁, _, _, _, hA₁⟩ := lookup_math_events (t := t₂) (k := k₂) F hSafe hcidX ht₂ hT_size hk₂
      obtain ⟨amt₁, n₁, hi₁, hnum₁⟩ := hA₁
      rw [← hg_eq] at hi₁
      have hwait₂ : ∃ xs₂ idx₂ p₂ n₂ tg₂,
          (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512 + 32 * g]? = some xs₂ ∧
          xs₂[idx₂]? = some (tg₂, .waitParity (oKVEmpty g (k₂ % 3)) p₂, n₂) ∧
          tg₂.issuerTid = 512 + 32 * g ∧ tg₂.isCopy = false ∧
          ProgramPosLt tg₂.path tg₂.iters a₁.syncPath [(0, k₁)] ∧
          ∀ h : 512 + 32 * g < DRF.summary.sync.numSyncThreadsRV L cid M₀ rv, P.num (⟨512 + 32 * g, h⟩, idx₂) = ((k₁ / 3 : Nat) : ℤ) - 1 := by
        by_cases hg0 : g = 0
        · subst hg0
          obtain ⟨xs₂, hxs₂, _, hW₂⟩ := lookup_tma0_waits (k := k₁) F hSafe hcidX hT_size hk₁
          obtain ⟨idx₂, p₂, n₂, hi₂, hnum₂⟩ := hW₂
          rw [hmod] at hi₂
          exact ⟨xs₂, idx₂, p₂, n₂, _, hxs₂, hi₂, rfl, rfl,
            by rw [hsp₁]; simp only [↓reduceIte]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isS₁ <;> simp <;> omega, hnum₂⟩
        · obtain ⟨xs₂, idx₂, p₂, n₂, hxs₂, hi₂, hnum₂⟩ :=
            lookup_tmaG_wait (g := g) (k := k₁) F hSafe hcidX (by omega) (by omega) hT_size hk₁
          rw [hmod] at hi₂
          exact ⟨xs₂, idx₂, p₂, n₂, _, hxs₂, hi₂, rfl, rfl,
            by rw [hsp₁]; simp only [hg0, ↓reduceIte]; apply programPosLt_loop2; right; refine ⟨rfl, ?_⟩; cases isS₁ <;> simp <;> omega, hnum₂⟩
      obtain ⟨xs₂, idx₂, p₂, n₂, tg₂, hxs₂, hi₂, htg2_id, htg2_cp, htg2_lt, hnum₂⟩ := hwait₂
      apply DRF.summary.syncBeforeWithPlanRV_of_tagged_one_hop hxs₁ hi₁
        ⟨rfl, by
          cases he : a₂.engine
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, ?_⟩
            rcases hsp₂ with h | h | h | h | h <;> rw [h] <;> exact programPosLe_loop2 (Or.inr ⟨rfl, by omega⟩)
          · obtain ⟨hdp, hdd, hnc⟩ := heng₂ he
            simp only [↓reduceIte]; right
            refine ⟨by rw [hdp]; decide, hnc, trivial, ?_⟩
            rw [hdp, hdd]; exact programPosLe_loop2 (Or.inr ⟨rfl, by omega⟩)⟩
        hxs₂ hi₂ (Or.inl ⟨p₂, rfl⟩) ⟨htg2_id, htg2_cp, htg2_lt⟩
        (fun h1 h2 => by rw [hnum₁ h1, hnum₂ h2]; omega)
        hE hN hG1
  -- Main pairwise dispatch over all 136 × 136 pairs
  intro i hi j hj
  unfold DrfSummary.TrackedPairSafeWithPlanRV
  cases ha₁ : DRF.summary.sharedAccesses[i]? with
  | none => trivial
  | some a₁ =>
    cases ha₂ : DRF.summary.sharedAccesses[j]? with
    | none => trivial
    | some a₂ =>
      intro hwr t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
      have hb₁ : 0 < a₁.bytes := sharedAccess_bytes_pos ha₁
      have hb₂ : 0 < a₂.bytes := sharedAccess_bytes_pos ha₂
      have R₁ := classify_active_shared F hSafe hcidX ha₁ hocc₁
      have R₂ := classify_active_shared F hSafe hcidX ha₂ hocc₂
      cases R₁ with
      | mathQW r₁ k₁ hwr₁ ht₁ hp₁ hit₁ hk₁ hr₁ hv₁ hm₁ hsp₁ heng₁ haddr₁ =>
        cases R₂ with
        | mathQW _ _ hwr₂ _ _ _ _ _ _ _ _ _ _ => rw [hwr₁, hwr₂] at hwr; rcases hwr with h | h <;> cases h
        | mathKV _ _ _ hwr₂ _ _ _ _ _ _ _ _ _ _ _ => rw [hwr₁, hwr₂] at hwr; rcases hwr with h | h <;> cases h
        | tmaQW r₂ isW₂ m₂ hwr₂ heng₂ ht₂ hp₂ hr₂ hv₂ hTpos₂ hm₂ hsh₂ haddr₂ =>
          by_cases hsame : (r₁, curQIdx qCh k₁ % 3) = (r₂, m₂ % 3)
          · have hmod : m₂ % 3 = curQIdx qCh k₁ % 3 := (Prod.mk.inj hsame).2.symm
            subst hit₁
            left; exact (hQW_wr heng₂ ht₂ ht₁ hTpos₂ hm₂ hk₁ hmod
              (hsh₂.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, let ⟨k, hk, h1, h2, h3, h4, _⟩ := h.2; ⟨k, hk, h1, h2, h3, h4⟩⟩))
              hsp₁ heng₁).symm
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ g₂ k₂ _ _ _ _ _ _ _ hr₂ hv₂ _ _ haddr₂ =>
          have hne_rg : (r₁, curQIdx qCh k₁ % 3) ≠ (r₂, k₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₂] at hr_eq
            rcases hr₁ with rfl | rfl <;> cases isS₂ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
      | mathKV r₁ g₁ k₁ hwr₁ ht₁ hg₁ hg1_4 hp₁ hit₁ hk₁ hr₁ hv₁ hsp₁ heng₁ haddr₁ =>
        cases R₂ with
        | mathQW _ _ hwr₂ _ _ _ _ _ _ _ _ _ _ => rw [hwr₁, hwr₂] at hwr; rcases hwr with h | h <;> cases h
        | mathKV _ _ _ hwr₂ _ _ _ _ _ _ _ _ _ _ _ => rw [hwr₁, hwr₂] at hwr; rcases hwr with h | h <;> cases h
        | tmaQW r₂ isW₂ m₂ _ _ _ _ hr₂ hv₂ _ _ _ haddr₂ =>
          have hne_rg : (r₁, k₁ % 3) ≠ (r₂, m₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₂] at hr_eq
            rcases hr₁ with rfl | rfl <;> cases isW₂ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ g₂ k₂ hwr₂ heng₂ hg2_4 ht₂ hp₂ hit₂ hk₂ hr₂ hv₂ hsp₂ hid₂ haddr₂ =>
          by_cases hsame : (r₁, k₁ % 3) = (r₂, k₂ % 3)
          · have hmod : k₂ % 3 = k₁ % 3 := (Prod.mk.inj hsame).2.symm
            have hgeq : g₂ = g₁ := by
              have hr_eq := (Prod.mk.inj hsame).1; rw [hr₂] at hr_eq
              rcases hr₁ with rfl | rfl <;> cases isS₂ <;> cases hr_eq; rfl; rfl
            subst hgeq hit₁ hit₂
            left; exact (hKV_wr heng₂ hg1_4 ht₂ ht₁ hg₁ hk₂ hk₁ hmod hsp₂ hsp₁ heng₁).symm
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
      | tmaQW r₁ isW₁ m₁ hwr₁ heng₁ ht₁ hp₁ hr₁ hv₁ hTpos₁ hm₁ hsh₁ haddr₁ =>
        cases R₂ with
        | mathQW r₂ k₂ hwr₂ ht₂ hp₂ hit₂ hk₂ hr₂ hv₂ hm₂ hsp₂ heng₂ haddr₂ =>
          by_cases hsame : (r₁, m₁ % 3) = (r₂, curQIdx qCh k₂ % 3)
          · have hmod : m₁ % 3 = curQIdx qCh k₂ % 3 := (Prod.mk.inj hsame).2
            subst hit₂
            left; exact hQW_wr heng₁ ht₁ ht₂ hTpos₁ hm₁ hk₂ hmod
              (hsh₁.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, let ⟨k, hk, h1, h2, h3, h4, _⟩ := h.2; ⟨k, hk, h1, h2, h3, h4⟩⟩))
              hsp₂ heng₂
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | mathKV r₂ g₂ k₂ _ _ _ _ _ _ _ hr₂ hv₂ _ _ haddr₂ =>
          have hne_rg : (r₁, m₁ % 3) ≠ (r₂, k₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₁] at hr_eq
            rcases hr₂ with rfl | rfl <;> cases isW₁ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaQW r₂ isW₂ m₂ hwr₂ heng₂ ht₂ hp₂ hr₂ hv₂ hTpos₂ hm₂ hsh₂ haddr₂ =>
          by_cases hsame : (r₁, m₁ % 3) = (r₂, m₂ % 3)
          · have hmod : m₁ % 3 = m₂ % 3 := (Prod.mk.inj hsame).2
            have hisW : isW₁ = isW₂ := by
              have hr_eq := (Prod.mk.inj hsame).1; rw [hr₁, hr₂] at hr_eq
              cases isW₁ <;> cases isW₂ <;> simp at hr_eq <;> rfl
            subst hisW
            rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
            · left; left
              have hsh₂' : ∃ k₂ < T, it₂ = [(0, k₂)] ∧ prefQ qCh T k₂ = true ∧ qCount qCh k₂ + 1 = m₂ ∧
                  a₂.syncPath = [22, (if isW₁ then 7 else 4) + m₂ % 3] := by
                rcases hsh₂ with ⟨rfl, _⟩ | ⟨_, k₂, hk₂, h1, h2, h3, h4, _⟩
                · omega
                · exact ⟨k₂, hk₂, h1, h2, h3, h4⟩
              exact hQW_ww heng₁ ht₁ ht₂ hTpos₁ hlt hm₂ hmod
                (hsh₁.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, let ⟨k, hk, h1, h2, h3, h4, _⟩ := h.2; ⟨k, hk, h1, h2, h3, h4⟩⟩))
                hsh₂'
            · -- m₁ = m₂ contradicts hne!
              subst heq ht₁ ht₂ hp₁ hp₂
              exfalso; apply hne
              rcases hsh₁ with ⟨rfl, rfl, _, rfl⟩ | ⟨hpos, k₁, _, rfl, hpref₁, hqm₁, _, rfl⟩
              · rcases hsh₂ with ⟨_, rfl, _, rfl⟩ | ⟨hpos, _⟩
                · rfl
                · omega
              · rcases hsh₂ with ⟨rfl, _⟩ | ⟨_, k₂, _, rfl, hpref₂, hqm₂, _, rfl⟩
                · omega
                · have hq1 : qCh k₁ = true := by unfold prefQ at hpref₁; simp at hpref₁; exact hpref₁.1
                  have hq2 : qCh k₂ = true := by unfold prefQ at hpref₂; simp at hpref₂; exact hpref₂.1
                  have hk_eq : k₁ = k₂ := qCount_inj_of_qCh hq1 hq2 (Nat.add_right_cancel (hqm₁.trans hqm₂.symm))
                  subst hk_eq; rfl
            · left; right
              have hsh₁' : ∃ k₁ < T, it₁ = [(0, k₁)] ∧ prefQ qCh T k₁ = true ∧ qCount qCh k₁ + 1 = m₁ ∧
                  a₁.syncPath = [22, (if isW₁ then 7 else 4) + m₁ % 3] := by
                rcases hsh₁ with ⟨rfl, _⟩ | ⟨_, k₁, hk₁, h1, h2, h3, h4, _⟩
                · omega
                · exact ⟨k₁, hk₁, h1, h2, h3, h4⟩
              exact hQW_ww heng₂ ht₂ ht₁ hTpos₂ hgt hm₁ hmod.symm
                (hsh₂.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, let ⟨k, hk, h1, h2, h3, h4, _⟩ := h.2; ⟨k, hk, h1, h2, h3, h4⟩⟩))
                hsh₁'
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ g₂ k₂ _ _ _ _ _ _ _ hr₂ hv₂ _ _ haddr₂ =>
          have hne_rg : (r₁, m₁ % 3) ≠ (r₂, k₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₁, hr₂] at hr_eq
            cases isW₁ <;> cases isS₂ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
      | tmaKV r₁ isS₁ g₁ k₁ hwr₁ heng₁ hg1_4 ht₁ hp₁ hit₁ hk₁ hr₁ hv₁ hsp₁ hid₁ haddr₁ =>
        cases R₂ with
        | mathQW r₂ k₂ _ _ _ _ _ hr₂ hv₂ _ _ _ haddr₂ =>
          have hne_rg : (r₁, k₁ % 3) ≠ (r₂, curQIdx qCh k₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₁] at hr_eq
            rcases hr₂ with rfl | rfl <;> cases isS₁ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | mathKV r₂ g₂ k₂ hwr₂ ht₂ hg₂ hg2_4 hp₂ hit₂ hk₂ hr₂ hv₂ hsp₂ heng₂ haddr₂ =>
          by_cases hsame : (r₁, k₁ % 3) = (r₂, k₂ % 3)
          · have hmod : k₁ % 3 = k₂ % 3 := (Prod.mk.inj hsame).2
            have hgeq : g₁ = g₂ := by
              have hr_eq := (Prod.mk.inj hsame).1; rw [hr₁] at hr_eq
              rcases hr₂ with rfl | rfl <;> cases isS₁ <;> cases hr_eq; rfl; rfl
            subst hgeq hit₁ hit₂
            left; exact hKV_wr heng₁ hg1_4 ht₁ ht₂ hg₂ hk₁ hk₂ hmod hsp₁ hsp₂ heng₂
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaQW r₂ isW₂ m₂ _ _ _ _ hr₂ hv₂ _ _ _ haddr₂ =>
          have hne_rg : (r₁, k₁ % 3) ≠ (r₂, m₂ % 3) := by
            intro heq; have hr_eq := (Prod.mk.inj heq).1; rw [hr₁, hr₂] at hr_eq
            cases isS₁ <;> cases isW₂ <;> cases hr_eq
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ g₂ k₂ hwr₂ heng₂ hg2_4 ht₂ hp₂ hit₂ hk₂ hr₂ hv₂ hsp₂ hid₂ haddr₂ =>
          by_cases hsame : (r₁, k₁ % 3) = (r₂, k₂ % 3)
          · have hmod : k₁ % 3 = k₂ % 3 := (Prod.mk.inj hsame).2
            have hgs : g₁ = g₂ ∧ isS₁ = isS₂ := by
              have hr_eq := (Prod.mk.inj hsame).1; rw [hr₁, hr₂] at hr_eq
              cases isS₁ <;> cases isS₂ <;> cases hr_eq; exact ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := hgs
            subst hit₁ hit₂
            rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
            · left; left; exact hKV_ww heng₁ hg1_4 ht₁ ht₂ hlt hk₂ hmod hsp₁ hsp₂
            · subst heq ht₁ ht₂ hp₁ hp₂ hid₁ hid₂; exact absurd rfl hne
            · left; right; exact hKV_ww heng₂ hg1_4 ht₂ ht₁ hgt hk₁ hmod.symm hsp₂ hsp₁
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ hv₁ hv₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi

/-! ## 7. Global `OneWriter` & Master DRF / DRF-SC Certificate -/

private theorem bumpLast_zero_drf : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [_] => by simp [bumpLast]
  | _ :: y :: rest => by simp [bumpLast, bumpLast_zero_drf (y :: rest)]

private theorem paged_mqa_output0_allocated_none (sz : Sizes)
    (lay : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    (o : TensorLayout (Spec.Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)))
    (ho : lay.outputs[0]? = some o) : o.allocated = none := by
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  cases hlay
  simp only [List.getElem?_cons_zero] at ho
  cases ho; rfl

/-- Global `OneWriter` freedom for all 8 global writes of `sm90_fp8_paged_mqa_logits`
(`0fe5864333`): all writes have uniform `span = 1, bytes = 4, elem.view = 0` into the sole
output tensor `logits` (with `allocated = none`), so any byte overlap forces identical element
indices (or identical padding buffer cells) and identical start addresses via `OutputsApart` and
`OutputBuffersPlaced`. -/
theorem paged_mqa_global_one_writer :
    DRF.summary.GlobalOneWriterUnderRV (memSpec (𝕜 := 𝕜)) SafePagedMqaDlfRun := by
  intro L M₀ sz s i rv _hSafe _hL _hM _hSpec _hpre _hcuts hplaced w₁ hw₁ w₂ hw₂
    cid cid' t t' iter₁ iter₂ a₁ a₂ hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  have hwf : ∀ w ∈ DRF.summary.globalWrites, w.elem.view = 0 ∧ w.span = 1 ∧ w.bytes = 4 := by
    intro w hw
    simp only [DRF.summary, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hv₁, hsp₁, hby₁⟩ := hwf w₁ hw₁
  obtain ⟨hv₂, hsp₂, hby₂⟩ := hwf w₂ hw₂
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  have hlay_ex : ∃ layout, ((memSpec (𝕜 := 𝕜)).spec { B, Nn, H, D, NP, BS, MB, L := L_s, S := S_s, SPLIT }).Layout = some layout :=
    ⟨_, rfl⟩
  obtain ⟨layout, hl⟩ := hlay_ex
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, -, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, -, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  have ho_eq : o₂ = o₁ := by
    rw [hv₁] at ho₁; rw [hv₂] at ho₂; rw [ho₁, Option.some.injEq] at ho₂; exact ho₂.symm
  subst o₂
  rw [hf₁, Option.some.injEq] at hf₂; subst f₂
  have halloc_none : o₁.allocated = none :=
    paged_mqa_output0_allocated_none _ layout hl o₁ (by rwa [hv₁] at ho₁)
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩
  · obtain ⟨hsh₁, hcell₁⟩ := hrun₁ 0 (by omega)
    obtain ⟨e₁, he₁⟩ := hsh₁.exists_toInts
    obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hmul₁, hst₁, -⟩ := hcell₁ e₁ he₁
    have hmem_o := (hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)
    obtain ⟨hp1_0, hp1_64⟩ := hmem_o f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
    have hwt1_4 : wt₁.bytes = 4 := by rw [hsp₁, hby₁] at hmul₁; omega
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₁
    have ha1_eq : a₁ = p₁ := by rw [hst₁]; exact Int.emod_eq_of_lt hp1_0 (by omega)
    rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
    · obtain ⟨hsh₂, hcell₂⟩ := hrun₂ 0 (by omega)
      obtain ⟨e₂, he₂⟩ := hsh₂.exists_toInts
      obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hmul₂, hst₂, -⟩ := hcell₂ e₂ he₂
      obtain ⟨hp2_0, hp2_64⟩ := hmem_o f₁ hf₁ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
      have hwt2_4 : wt₂.bytes = 4 := by rw [hsp₂, hby₂] at hmul₂; omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₂
      have ha2_eq : a₂ = p₂ := by rw [hst₂]; exact Int.emod_eq_of_lt hp2_0 (by omega)
      have he_eq : e₁ = e₂ := by
        by_contra hne
        have hdisj := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩).2.1
          w₂.elem.view o₁ ho₂ e₂ p₂ wt₂ ⟨f₁, hf₁, tg₂, hev₂, hwt₂⟩ (fun _ hh => hne (eq_of_heq hh))
        rw [hwt1_4, hwt2_4] at hdisj
        rw [ha1_eq, ha2_eq, hby₁, hby₂] at hmeet
        omega
      subst he_eq
      rw [hev₁, Option.some.injEq] at hev₂
      injection hev₂ with hp_eq _
      have ha_eq : a₂ = a₁ := by rw [ha1_eq, ha2_eq, hp_eq]
      have hidx_eq : idx₂ = idx₁ := by
        have h1 := bumpLast_zero_drf idx₁
        have h2 := bumpLast_zero_drf idx₂
        rw [← h1, ← h2, ← he₁, ← he₂]
      refine ⟨congrArg Int.toNat ha_eq, by rw [hby₁, hby₂], Or.inl ⟨by rw [hsp₁, hsp₂], by rw [hv₁, hv₂], ?_⟩⟩
      rw [hidx₁, hidx₂, hidx_eq]
    · obtain ⟨-, p₂, wt₂, hbc₂, hmul₂, hst₂, -, hdisj₂⟩ := hpad₂ 0 (by omega)
      obtain ⟨⟨hp2_0, hp2_64⟩, -⟩ := (hobuf layout hl w₂.elem.view o₁ ho₂).1 p₂ wt₂ hbc₂
      have hwt2_4 : wt₂.bytes = 4 := by rw [hsp₂, hby₂] at hmul₂; omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₂
      have ha2_eq : a₂ = p₂ := by rw [hst₂]; exact Int.emod_eq_of_lt hp2_0 (by omega)
      have hdisj := hdisj₂ w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩
      rw [hwt1_4, hwt2_4] at hdisj
      rw [ha1_eq, ha2_eq, hby₁, hby₂] at hmeet
      omega
  · obtain ⟨-, p₁, wt₁, hbc₁, hmul₁, hst₁, -, hdisj₁⟩ := hpad₁ 0 (by omega)
    obtain ⟨⟨hp1_0, hp1_64⟩, -⟩ := (hobuf layout hl w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁
    have hwt1_4 : wt₁.bytes = 4 := by rw [hsp₁, hby₁] at hmul₁; omega
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₁
    have ha1_eq : a₁ = p₁ := by rw [hst₁]; exact Int.emod_eq_of_lt hp1_0 (by omega)
    rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
    · obtain ⟨hsh₂, hcell₂⟩ := hrun₂ 0 (by omega)
      obtain ⟨e₂, he₂⟩ := hsh₂.exists_toInts
      obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hmul₂, hst₂, -⟩ := hcell₂ e₂ he₂
      have hmem_o := (hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁)
      obtain ⟨hp2_0, hp2_64⟩ := hmem_o f₁ hf₁ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
      have hwt2_4 : wt₂.bytes = 4 := by rw [hsp₂, hby₂] at hmul₂; omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₂
      have ha2_eq : a₂ = p₂ := by rw [hst₂]; exact Int.emod_eq_of_lt hp2_0 (by omega)
      have hdisj := hdisj₁ w₂.elem.view o₁ ho₂ e₂ p₂ wt₂ ⟨f₁, hf₁, tg₂, hev₂, hwt₂⟩
      rw [hwt1_4, hwt2_4] at hdisj
      rw [ha1_eq, ha2_eq, hby₁, hby₂] at hmeet
      omega
    · obtain ⟨-, p₂, wt₂, hbc₂, hmul₂, hst₂, -, -⟩ := hpad₂ 0 (by omega)
      obtain ⟨⟨hp2_0, hp2_64⟩, -⟩ := (hobuf layout hl w₂.elem.view o₁ ho₂).1 p₂ wt₂ hbc₂
      have hwt2_4 : wt₂.bytes = 4 := by rw [hsp₂, hby₂] at hmul₂; omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hst₂
      have ha2_eq : a₂ = p₂ := by rw [hst₂]; exact Int.emod_eq_of_lt hp2_0 (by omega)
      have hbc1_at : ∃ c₁, o₁.BufferCellAt (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L c₁ p₁ wt₁ := by
        rcases hbc₁ with ⟨nm, hb, base, tg, hsrc, htw, dims, hd, c, hfa, hp⟩ | ⟨base, tg, n, ha, -⟩
        · exact ⟨c, Or.inl ⟨nm, hb, base, tg, hsrc, htw, dims, hd, hfa, hp⟩⟩
        · simp [Spec.TensorLayout.allocation, halloc_none] at ha
      have hbc2_at : ∃ c₂, o₁.BufferCellAt (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L c₂ p₂ wt₂ := by
        rcases hbc₂ with ⟨nm, hb, base, tg, hsrc, htw, dims, hd, c, hfa, hp⟩ | ⟨base, tg, n, ha, -⟩
        · exact ⟨c, Or.inl ⟨nm, hb, base, tg, hsrc, htw, dims, hd, hfa, hp⟩⟩
        · simp [Spec.TensorLayout.allocation, halloc_none] at ha
      obtain ⟨c₁, hba₁⟩ := hbc1_at
      obtain ⟨c₂, hba₂⟩ := hbc2_at
      have hdet : wt₁ = wt₂ ∧ (c₁ = c₂ → p₁ = p₂) := by
        rcases hba₁ with ⟨nm1, hb1, b1, t1, hs1, hw1, d1, hd1, _, hp1⟩ | ⟨_, _, _, ha, _⟩
        · rcases hba₂ with ⟨nm2, hb2, b2, t2, hs2, hw2, d2, hd2, _, hp2⟩ | ⟨_, _, _, ha, _⟩
          · rw [hb1, Option.some.injEq] at hb2; subst hb2
            rw [hs1, Option.some.injEq] at hs2; injection hs2 with hbb htt; subst hbb htt
            rw [hw1, Option.some.injEq] at hw2; subst hw2
            rw [hd1, Option.some.injEq] at hd2; subst hd2
            exact ⟨rfl, fun hc => by subst hc; exact hp1.trans hp2.symm⟩
          · simp [Spec.TensorLayout.allocation, halloc_none] at ha
        · simp [Spec.TensorLayout.allocation, halloc_none] at ha
      obtain ⟨hw_eq, hp_of_c⟩ := hdet
      subst hw_eq
      have hc_eq : c₁ = c₂ := by
        by_contra hnc
        have hdisj := (hobuf layout hl w₁.elem.view o₁ ho₁).2 c₁ c₂ p₁ p₂ wt₁ hba₁ hba₂ hnc
        rw [hwt1_4] at hdisj
        rw [ha1_eq, ha2_eq, hby₁, hby₂] at hmeet
        omega
      have ha_eq : a₂ = a₁ := by rw [ha1_eq, ha2_eq, hp_of_c hc_eq]
      refine ⟨congrArg Int.toNat ha_eq, by rw [hby₁, hby₂], Or.inr ⟨?_, ?_⟩⟩
      · intro lay hlay o ho idx hidx k hk
        rw [hl, Option.some.injEq] at hlay; subst hlay
        rw [ho₁, Option.some.injEq] at ho; subst ho
        rw [hidx₁, Option.some.injEq] at hidx; subst hidx
        exact (hpad₁ k hk).1
      · intro lay hlay o ho idx hidx k hk
        rw [hl, Option.some.injEq] at hlay; subst hlay
        rw [ho₂, Option.some.injEq] at ho; subst ho
        rw [hidx₂, Option.some.injEq] at hidx; subst hidx
        exact (hpad₂ k hk).1

/-- Master standalone, release-clean Data-Race-Freedom & DRF-SC certificate for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`) over the exact `RunVal`-evaluated PTX synchronization
model `summary.sync.syncModelRV` (with genuine runtime `Var.ctaTrips` and 32-lane warp barriers). -/
theorem paged_mqa_drf_cert :
    DRF.summary.TrackedDRFUnderRV (memSpec (𝕜 := 𝕜)) params binding SafePagedMqaDlfRun := by
  apply DrfSummary.trackedDRFUnderRV_of_parts
  · intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre _hcuts hcid
    have F := extract_dlf_pre_facts hL hM hSafe.1 hpre
    have hcidX_lt : cid.x < sz.S := F.hgx ▸ hcid.1
    let sm : Fin sz.S := ⟨cid.x, hcidX_lt⟩
    obtain ⟨hT_size, hE, hN, hG1, hG2, hO, hW⟩ :=
      paged_mqa_dlf_plan_match hSafe hL hM hSpec hpre hcid
    refine ⟨_, hE, hN, hG1, hG2, hO, hW, ?_⟩
    exact tracked_shared_drf_with_plan (s := sm) F hSafe rfl hT_size ⟨hE, hN, hG1⟩
  · exact paged_mqa_global_one_writer

end DRFCert

#print axioms paged_mqa_drf_cert

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DRF
