import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.DRF.Summary
import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.DLF.Certificate

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `HB`, zero `DRF`, zero SMT,
zero `sorryAx`, zero `native_decide`) Data-Race-Freedom & DRF-SC certificate for DeepGEMM
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`).

Proves `DRF.summary.TrackedDRFUnderRV memSpec params binding SafeMqaDlfRun` over the exact
`RunVal`-evaluated PTX synchronization model `DRF.summary.sync.syncModelRV L cid M₀ rv` (with
faithful 32-lane full-warp collective barriers and all 32 `wgmma` shared-memory reads across
sites `612, 624, 636, 648` × 4 warpgroups) by:
1. Reusing `DLF.mqa_dlf_plan_match` (since `DRF.summary.sync = DLF.summary := rfl`) so all six
   `SyncModel` conditions and `TrackedSharedDRFWithPlanRV` share the exact same certified
   `SyncPlan P` transported from `Mqa2Loop.mqa2Plan N K slots`.
2. Establishing tagged event correspondence on `allEvaluatedThreadsTaggedRV` via `List.Forall₂`
   pattern matching (`TagActPat`) against `Mqa2Loop.allThreadsR N K slots` for math warps
   (`0..511`), TMA leader (`512`, unifying the 4× unrolled KV loop + 0..3 remainder via
   `Mqa2Loop.flatMap_range_div4_mod4`), and all spawned TMA copy threads (`tid ≥ 640`).
3. Classifying all 218 shared-memory accesses into 12 disjoint `(SmemRegion, stage)` slots
   (`Q`, `KV`, `QWeights`, `KVScales` × 3 stages inside `[0, 152064)`), discharging cross-slot
   pairs by `DisjointMod 4294967296` and same-slot pairs by 1-hop / 2-hop `SyncModel.Before`
   witnesses (`syncBeforeWithPlanRV_of_tagged_one_hop` / `two_hops`).
4. Discharging `GlobalOneWriterUnderRV` for all 16 global writes directly from `WritesPlacedRV`
   (sole allocated fp32 output view `logits`, `o.buffer = none`, uniform `span = 1, bytes = 4`). -/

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
open PtxSem.Symbolic.Reconstruct.DlfDrf.Mqa2Loop
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
open _ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_
open DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Structural (SafeMqaLaunch)
open DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.DLF

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.DRF

/-- Exact definitional identity between the DRF summary's sync component and the DLF summary. -/
theorem drf_sync_eq :
    DRF.summary.sync = DLF.summary := rfl

/-! ## 1. Pure List, Program-Position, and `SmemRegion` Combinatorics -/

private theorem programPosLt_2_2 {a b₁ b₂ i : Nat} (hb : b₁ < b₂) :
    ProgramPosLt [a, b₁] [(0, i)] [a, b₂] [(0, i)] := by
  unfold ProgramPosLt programPosCmp
  simp [hb, programPosCmp]

private theorem programPosLe_2_2 {a b₁ b₂ i : Nat} (hb : b₁ ≤ b₂) :
    ProgramPosLe [a, b₁] [(0, i)] [a, b₂] [(0, i)] := by
  unfold ProgramPosLe
  rcases Nat.eq_or_lt_of_le hb with rfl | hlt
  · right; unfold programPosCmp; simp [programPosCmp]
  · exact Or.inl (programPosLt_2_2 hlt)

private theorem programPosLt_2_3 {a b₁ b₂ c₂ i k : Nat} (hb : b₁ < b₂) :
    ProgramPosLt [a, b₁] [(0, i)] [a, b₂, c₂] [(1, k), (0, i)] := by
  unfold ProgramPosLt programPosCmp
  simp [hb, programPosCmp, List.lookup]

private theorem programPosLe_3_2 {a b₁ c₁ b₂ i k : Nat} (hb : b₁ < b₂) :
    ProgramPosLe [a, b₁, c₁] [(1, k), (0, i)] [a, b₂] [(0, i)] := by
  left
  unfold programPosCmp
  simp [hb, programPosCmp, List.lookup]

private theorem programPosLt_3_3 {a b c₁ c₂ i k : Nat} (hc : c₁ < c₂) :
    ProgramPosLt [a, b, c₁] [(1, k), (0, i)] [a, b, c₂] [(1, k), (0, i)] := by
  unfold ProgramPosLt programPosCmp
  simp [hc, programPosCmp]

private theorem programPosLe_3_3 {a b c₁ c₂ i k : Nat} (hc : c₁ ≤ c₂) :
    ProgramPosLe [a, b, c₁] [(1, k), (0, i)] [a, b, c₂] [(1, k), (0, i)] := by
  unfold ProgramPosLe
  rcases Nat.eq_or_lt_of_le hc with rfl | hlt
  · right; unfold programPosCmp; simp [programPosCmp]
  · exact Or.inl (programPosLt_3_3 hlt)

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

private theorem flatMap_range_const_sum {α : Type} (n c : Nat) (f : Nat → List α)
    (h : ∀ m < n, (f m).length = c) :
    ((List.range n).map (fun m => (f m).length)).sum = c * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (fun m hm => h m (by omega)), h n (by omega)]
    ring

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

private theorem flatMap_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

/-- Disjoint shared-memory region families in `sm90_fp8_mqa_logits` (`eaf9e9d8fe`). -/
private inductive SmemRegion where
  | q
  | kv
  | qw
  | kvs
  deriving DecidableEq

/-- Exact `[lo, hi)` byte interval of `(region, stage)` inside `[0, 152064)`. -/
private def regionBounds : SmemRegion → Nat → Nat × Nat
  | .q, s => (s * 16384, s * 16384 + 16384)
  | .kv, s => (49152 + s * 32768, 49152 + s * 32768 + 32768)
  | .qw, s => (147456 + s * 512, 147456 + s * 512 + 512)
  | .kvs, s => (148992 + s * 1024, 148992 + s * 1024 + 1024)

private theorem disjointMod_of_bounds {a₁ a₂ : ℤ} {b₁ b₂ lo₁ hi₁ lo₂ hi₂ : Nat}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1lo : (lo₁ : ℤ) ≤ a₁) (h1hi : a₁ + (b₁ : ℤ) ≤ (hi₁ : ℤ))
    (h2lo : (lo₂ : ℤ) ≤ a₂) (h2hi : a₂ + (b₂ : ℤ) ≤ (hi₂ : ℤ))
    (h1M : hi₁ < 4294967296) (h2M : hi₂ < 4294967296)
    (hdisj : hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  unfold DisjointMod
  omega

private theorem regionBounds_disjointMod {r₁ r₂ : SmemRegion} {s₁ s₂ : Nat}
    {a₁ a₂ : ℤ} {b₁ b₂ : Nat}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hs₁ : s₁ < 3) (hs₂ : s₂ < 3)
    (hne : (r₁, s₁) ≠ (r₂, s₂))
    (h1lo : ((regionBounds r₁ s₁).1 : ℤ) ≤ a₁) (h1hi : a₁ + (b₁ : ℤ) ≤ ((regionBounds r₁ s₁).2 : ℤ))
    (h2lo : ((regionBounds r₂ s₂).1 : ℤ) ≤ a₂) (h2hi : a₂ + (b₂ : ℤ) ≤ ((regionBounds r₂ s₂).2 : ℤ)) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  apply disjointMod_of_bounds hb₁ hb₂ h1lo h1hi h2lo h2hi
  · cases r₁ <;> simp only [regionBounds] <;> omega
  · cases r₂ <;> simp only [regionBounds] <;> omega
  · cases r₁ <;> cases r₂ <;> simp only [regionBounds]
    all_goals first
      | omega
      | (have hns : s₁ ≠ s₂ := fun h => hne (by subst h; rfl); omega)

/-! ## 2. DRF `SymTerm` Helpers & Arithmetic Evaluators -/

private def mkStageMod3 (x q : SymTerm) : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) x (.app2 (.ibin .mulLo ⟨.s, .w32⟩) q (.const 3))

private def d_t8 : SymTerm := mkStageMod3 m_t6 m_t7
private def d_t48 : SymTerm := mkStageMod3 m_t38 m_t39
private def d_t125 : SymTerm := mkStageMod3 m_t114 m_t115
private def d_t159 : SymTerm := mkStageMod3 m_t147 m_t148
private def d_t394 : SymTerm := mkStageMod3 m_t381 m_t382
private def d_t413 : SymTerm := mkStageMod3 m_t399 m_t400
private def d_t432 : SymTerm := mkStageMod3 m_t417 m_t418
private def d_t447 : SymTerm := mkStageMod3 m_t431 m_t432
private def d_t477 : SymTerm := mkStageMod3 m_t460 m_t461
private def d_t497 : SymTerm := mkStageMod3 m_t479 m_t480

private def d_t511 : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 4294967264))
    (.const 512)
private def d_t512 : SymTerm :=
  .app2 (.pbin .and) d_t511
    (.app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) (.var .tid) (.const 511)))
private def d_t513 : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w32⟩) (.var .tid) (.const 128)
private def d_wgGuard (wg : Nat) : SymTerm :=
  .app2 (.pbin .and) d_t512 (.app2 (.setp .eq ⟨.b, .w64⟩) d_t513 (.const wg))
private def d_mathQGuard (wg : Nat) : SymTerm :=
  .app2 (.pbin .and) m_t1 (d_wgGuard wg)
private def d_t550 : SymTerm := .app2 (.pbin .and) m_t1 m_t31
private def d_mathKVGuard (wg : Nat) : SymTerm :=
  .app2 (.pbin .and) d_t550 (d_wgGuard wg)

private def d_t587 : SymTerm :=
  .app2 (.pbin .and) (.app1 .pnot d_t511)
    (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩)
      (.app3 .selp
        (.app2 (.setp .eq ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31))
          (.const 0))
        (.const 1) (.const 0))
      (.const 0)))
private def d_t588 : SymTerm := .app2 (.pbin .and) m_t1 d_t587
private def d_t589 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) m_t1 m_t121) d_t587
private def d_t595 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) m_t1 m_t139) d_t587
private def d_t616 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) m_t1 m_t429) d_t587
private def d_t622 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) m_t1 m_t459) d_t587
private def d_t628 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) m_t1 m_t478) d_t587

private def d_t516 : SymTerm := .app2 (.ibin .rem ⟨.u, .w32⟩) (.var .tid) (.const 32)
private def d_t517 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) d_t8 (.const 9))
    (.app2 (.shl ⟨.b, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) d_t516 (.const 1)) (.const 6))
      (.const 2))
private def mkQWeightAddr (c : ℤ) : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32)
    (.app1 (.cvt false .w32 false .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩) d_t517 (.const c)))

private def d_t552 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) d_t48 (.const 10)) (.const 148992)
private def d_t553 : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5)) (.const 5))
      (.const 480))
    (.const 5)
private def d_t554 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) d_t553 (.const 4)
private def d_t555 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) d_t516 (.const 2)
private def d_t556 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) d_t554 d_t555
private def d_t557 : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32)
    (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w64) (.int false .w32) .w64 .w32)
      (.app2 (.ibin .add ⟨.s, .w32⟩) d_t552 (.app2 (.shl ⟨.b, .w32⟩) d_t556 (.const 2))))
private def d_t559 : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32)
    (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w64) (.int false .w32) .w64 .w32)
      (.app2 (.ibin .add ⟨.s, .w32⟩) d_t552
        (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) d_t556 (.const 8)) (.const 2))))

private def d_t560 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) d_t553 (.const 11)) (.const 4294959104))
      (.const 49152))
    (.app2 (.shl ⟨.b, .w32⟩) d_t48 (.const 15))

private def mkWgmmaKVAddr (base : SymTerm) : SymTerm :=
  .app2 (.ibin .and ⟨.u, .w32⟩)
    (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64)
          (.app2 (.ibin .or ⟨.b, .w64⟩)
            (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
              (.int false .w64) (.int false .w32) .w64 .w32)
              (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) base (.const 4)) (.const 16383)))
            (.const 4611686293305294848)))
        (.const 16383))
      (.const 4))
    (.const 4294967168)

private def d_t563 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) d_t8 (.const 14)

private def mkWgmmaQAddr (base : SymTerm) (mask : ℤ) : SymTerm :=
  .app2 (.ibin .and ⟨.u, .w32⟩)
    (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64)
          (.app2 (.ibin .or ⟨.b, .w64⟩)
            (.app1 (.cvt false .w32 false .w64 .w64)
              (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) base (.const 4)) (.const mask)))
            (.const 4611686293305294848)))
        (.const 16383))
      (.const 4))
    (.const 4294967168)

private def d_t591 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) d_t125 (.const 14)
private def d_t594 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) d_t125 (.const 9)) (.const 147456)
private def mkTmaKvAddr (st : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) st (.const 15)) (.const 49152)
private def mkTmaKvsAddr (st : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) st (.const 10)) (.const 148992)

section DRFCert
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem bitsOf_ityRead_nat (bas : Basic) (w : Width) (x : ℕ) (hx : x < 2 ^ w.bits) :
    bitsOf w (ITy.read ⟨bas, w⟩ (x : ℤ)) = x := by
  unfold bitsOf ITy.read
  have hmod : (x : ℤ) % 2 ^ w.bits = x := Int.emod_eq_of_lt (Int.natCast_nonneg x) (by exact_mod_cast hx)
  split_ifs
  · unfold toSigned; dsimp only
    split_ifs with hs
    · have hsub : ((x : ℤ) - 2 ^ w.bits) % 2 ^ w.bits = x := by
        rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, hmod]
      rw [hsub]; exact Int.toNat_natCast x
    · rw [hmod]; exact Int.toNat_natCast x
  · rw [hmod]; exact Int.toNat_natCast x

private theorem evW_div_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy0 : 0 < y) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) a b) =
      some (.int (x / y : ℕ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, false_and, or_false]
  have h1 : (x : ℤ) % 2 ^ 32 = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (y : ℤ) % 2 ^ 32 = y := Int.emod_eq_of_lt (by omega) (by omega)
  have hne : ¬((y : ℤ) = 0) := by omega
  have htdiv : Int.tdiv (x : ℤ) (y : ℤ) = (x / y : ℕ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv]
  have hlt : ((x / y : ℕ) : ℤ) < 2 ^ 32 := by have := Nat.div_le_self x y; omega
  simp only [h1, h2, hne, ↓reduceIte, reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq, htdiv]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt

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

private theorem evW_and_32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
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

private theorem evW_or_64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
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
  change (x : ℤ) % 2 ^ 32 = ((x % 2 ^ 32 : ℕ) : ℤ); omega

private theorem evW_shr_u32_drf {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) (hs : s < 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x / 2 ^ s : ℕ) : ℤ)) := by
  have hcast : (OfNat.ofNat s : ℤ) = (s : ℤ) := rfl
  rw [hcast]
  exact evW_shr_u32 (s := s) ha hx hs

private theorem evW_shl_32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hs : s < 32) (hlt : x * 2 ^ s < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shl ⟨bas, .w32⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x * 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  have hclamp : min (OfNat.ofNat s : ℤ).toNat 32 = s := by change min (s : ℤ).toNat 32 = s; omega
  rw [hclamp, show (x : ℤ) * (2 : ℤ) ^ s = ((x * 2 ^ s : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_cvt_u64_u32_drf {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

private theorem evW_cvtData_u32_to_u64_drf {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w64) (.int false .w32) .w64 .w32) a) = some (.int x) := by
  rw [DlfSummary.evalValWith, ha]
  have hrun : Fn1.evalVal M₀ (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w64) (.int false .w32) .w64 .w32) (.int x) =
      Scratch.run (.cvt none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w64) (.int false .w32) .w64 .w32 ⟨0⟩ (Scratch.r 1))
        (.bits .w64) 0 [.int x] := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, hrun]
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

private theorem evW_setp_ne_s32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) a b) =
      some (.int (if x ≠ y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    toSigned_of_nat_lt (w := .w32) hx, toSigned_of_nat_lt (w := .w32) hy,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x ≠ y <;> simp [h]

private theorem evW_setp_gt_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) a b) =
      some (.int (if y < x then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, reduceCtorEq,
    ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32)]
  by_cases h : y < x <;> simp [h] <;> omega

private theorem evW_setp_eq_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.u, .w32⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, reduceCtorEq,
    ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32)]
  by_cases h : x = y <;> simp [h]

private theorem evW_setp_eq_b64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.b, .w64⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, reduceCtorEq,
    ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 64),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 64)]
  by_cases h : x = y <;> simp [h]

private theorem evW_selp_prop {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm} {p : Prop} [Decidable p] {x y : ℤ}
    (hc : DlfSummary.evalValWith onC allowR env M₀ c = some (.int (if p then 1 else 0)))
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp c a b) =
      some (.int (if p then x else y)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hc, ha, hb, Option.bind_some,
    Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval]
  by_cases hp : p <;> simp [hp]

private theorem evW_mkStageMod3_cvt {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀ (mkStageMod3 a (mkDiv3Cvt a)) =
      some (.int (x % 3 : ℕ)) := by
  have hq := (evW_fastDiv3_cvt ha (by omega : x < 2 ^ 32)).1
  have hm := evW_mulLo_32 (bas := .s) (y := 3) hq (evW_const 3) (by omega)
  have hs := evW_sub_32_mod (bas := .s) ha hm
  rw [mkStageMod3, hs]
  exact congrArg (fun z => some (Val.int z)) (by
    have h1 : (x : ℤ) - ((x / 3 * 3 : ℕ) : ℤ) = ((x % 3 : ℕ) : ℤ) := by omega
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)])

private theorem evW_mkStageMod3_cvtData {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (mkStageMod3 a (mkDiv3CvtData a)) =
      some (.int (x % 3 : ℕ)) := by
  have hq := (evW_fastDiv3_cvtData ha hx).1
  have hm := evW_mulLo_32 (bas := .s) (y := 3) hq (evW_const 3) (by omega)
  have hs := evW_sub_32_mod (bas := .s) ha hm
  rw [mkStageMod3, hs]
  exact congrArg (fun z => some (Val.int z)) (by
    have h1 : (x : ℤ) - ((x / 3 * 3 : ℕ) : ℤ) = ((x % 3 : ℕ) : ℤ) := by omega
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)])

private theorem or_desc_mod32 {x : ℕ} (hx : x < 2 ^ 32) :
    (x ||| 4611686293305294848) % 2 ^ 32 = x := by
  have h : (4611686293305294848 : ℕ) = 1073741888 * 2 ^ 32 := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or]
    have h0 : (4611686293305294848 : ℕ).testBit i = false := by
      rw [h, Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(32 ≤ i) by omega]
    rw [h0, Bool.or_false]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem and_4294967168_of_mul128_add {m off : ℕ} (hm : 128 * m + off < 2 ^ 32) (hoff : off < 128) :
    (128 * m + off) &&& 4294967168 = 128 * m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hadd : 128 * m + off = 2 ^ 7 * m + off := by omega
  by_cases hi : i < 7
  · have hmask : (4294967168 : ℕ).testBit i = false := by
      interval_cases i <;> decide
    have hm0 : (128 * m).testBit i = false := by
      rw [show 128 * m = 2 ^ 7 * m by omega, Nat.testBit_two_pow_mul]; simp [show ¬(7 ≤ i) by omega]
    simp [hmask, hm0]
  · by_cases hi32 : i < 32
    · have hmask : (4294967168 : ℕ).testBit i = true := by
        interval_cases i <;> decide
      rw [hmask, Bool.and_true, hadd, Nat.testBit_two_pow_mul_add _ (by omega : off < 2 ^ 7),
        show 128 * m = 2 ^ 7 * m by omega, Nat.testBit_two_pow_mul]
      simp [show 7 ≤ i by omega, show ¬(i < 7) by omega]
    · have h1 : (128 * m + off).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : (128 * m).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 128 * m < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2]

private theorem evW_wgmma_kv_desc {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {base : SymTerm} {m off : ℕ}
    (hb : DlfSummary.evalValWith onC allowR env M₀ base = some (.int ((128 * m + off : ℕ) : ℤ)))
    (hm : 128 * m + off < 16384 * 16) (hoff : off < 128) (h16 : off % 16 = 0) :
    DlfSummary.evalValWith onC allowR env M₀ (mkWgmmaKVAddr base) =
      some (.int ((128 * m : ℕ) : ℤ)) := by
  unfold mkWgmmaKVAddr
  have hshr := evW_shr_u32_drf (s := 4) hb (by omega) (by decide)
  have hq : (128 * m + off) / 2 ^ 4 < 16384 := by omega
  have hand1 := evW_and_32 (bas := .b) hshr (evW_const 16383) (by omega) (by decide)
  have hand1_eq : (128 * m + off) / 2 ^ 4 &&& 16383 = (128 * m + off) / 16 := by
    rw [show 16383 = 2 ^ 14 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hq]; omega
  rw [hand1_eq] at hand1
  have hcvt := evW_cvtData_u32_to_u64_drf hand1 (by omega)
  have hor := evW_or_64 (bas := .b) hcvt (evW_const 4611686293305294848) (by omega) (by decide)
  have hlo := evW_lo_b64 hor
  rw [or_desc_mod32 (by omega)] at hlo
  have hand2 := evW_and_32 (bas := .u) hlo (evW_const 16383) (by omega) (by decide)
  have hand2_eq : (128 * m + off) / 16 &&& 16383 = (128 * m + off) / 16 := by
    rw [show 16383 = 2 ^ 14 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hand2_eq] at hand2
  have hshl := evW_shl_32 (bas := .u) (s := 4) hand2 (by decide) (by omega)
  have hshl_eq : (128 * m + off) / 16 * 2 ^ 4 = 128 * m + off := by omega
  rw [hshl_eq] at hshl
  have hand3 := evW_and_32 (bas := .u) hshl (evW_const 4294967168) (by omega) (by decide)
  rw [and_4294967168_of_mul128_add (by omega) hoff] at hand3
  exact hand3

private theorem evW_wgmma_q_desc {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {base : SymTerm} {s off mask : ℕ}
    (hb : DlfSummary.evalValWith onC allowR env M₀ base = some (.int ((s * 16384 + off : ℕ) : ℤ)))
    (hs : s < 3) (hoff : off ∈ ([0, 32, 64, 96] : List ℕ))
    (hmask : mask ∈ ([16320, 16382, 16380] : List ℕ)) :
    DlfSummary.evalValWith onC allowR env M₀ (mkWgmmaQAddr base (mask : ℤ)) =
      some (.int ((s * 16384 : ℕ) : ℤ)) := by
  unfold mkWgmmaQAddr
  have hoff_lt : off < 128 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega
  have hmask_lt : mask < 16384 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmask; omega
  have hshr := evW_shr_u32_drf (s := 4) hb (by omega) (by decide)
  have hand1 := evW_and_32 (bas := .b) hshr (evW_const mask) (by omega) (by omega)
  have hval_lt : (s * 16384 + off) / 2 ^ 4 &&& mask < 16384 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hmask_lt
  have hcvt := evW_cvt_u32_u64 hand1 (by omega)
  have hor := evW_or_64 (bas := .b) hcvt (evW_const 4611686293305294848) (by omega) (by decide)
  have hlo := evW_lo_b64 hor
  rw [or_desc_mod32 (by omega)] at hlo
  have hand2 := evW_and_32 (bas := .u) hlo (evW_const 16383) (by omega) (by decide)
  have hand2_eq : ((s * 16384 + off) / 2 ^ 4 &&& mask) &&& 16383 = (s * 16384 + off) / 2 ^ 4 &&& mask := by
    rw [show 16383 = 2 ^ 14 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hval_lt]
  rw [hand2_eq] at hand2
  have hshl := evW_shl_32 (bas := .u) (s := 4) hand2 (by decide) (by omega)
  have hand3 := evW_and_32 (bas := .u) hshl (evW_const 4294967168) (by omega) (by decide)
  have hfin : ((s * 16384 + off) / 2 ^ 4 &&& mask) * 2 ^ 4 &&& 4294967168 = s * 16384 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff hmask
    interval_cases s <;> rcases hoff with rfl | rfl | rfl | rfl <;>
      rcases hmask with rfl | rfl | rfl <;> decide
  rw [hfin] at hand3
  exact hand3

private theorem evW_t511_t512_t587 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 640) :
    DlfSummary.evalValWith onC allowR env M₀ d_t511 = some (.int (if ¬(512 ≤ t ∧ t < 544) then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ d_t512 = some (.int (if t < 512 then 1 else 0)) ∧
    (∀ wg < 4, DlfSummary.evalValWith onC allowR env M₀ (d_wgGuard wg) =
      some (.int (if t < 512 ∧ t / 128 = wg then 1 else 0))) ∧
    DlfSummary.evalValWith onC allowR env M₀ d_t587 = some (.int (if t = 512 then 1 else 0)) := by
  have hv : DlfSummary.evalValWith onC allowR env M₀ (.var .tid) = some (.int t) := evW_var htid
  have hand32 := evW_and_32 (bas := .b) hv (evW_const 4294967264) (by omega) (by decide)
  have hmask32 : t &&& 4294967264 = t / 32 * 32 := by
    have hlt : t < 640 := ht
    have hbit : ∀ i : ℕ, (t &&& 4294967264).testBit i = (t / 32 * 32).testBit i := by
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 5
      · have h0 : (4294967264 : ℕ).testBit i = false := by interval_cases i <;> decide
        have h1 : (t / 32 * 32).testBit i = false := by
          rw [show t / 32 * 32 = 2 ^ 5 * (t / 32) by omega, Nat.testBit_two_pow_mul]; simp [show ¬(5 ≤ i) by omega]
        simp [h0, h1]
      · by_cases hi10 : i < 10
        · have h1 : (4294967264 : ℕ).testBit i = true := by interval_cases i <;> decide
          rw [h1, Bool.and_true, show t / 32 * 32 = 2 ^ 5 * (t / 32) by omega, Nat.testBit_two_pow_mul]
          simp only [show 5 ≤ i by omega, decide_true, Bool.true_and]
          rw [show t / 32 = t / 2 ^ 5 by rfl, Nat.testBit_div_two_pow, show i - 5 + 5 = i by omega]
        · have h1 : t.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show t < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
          have h2 : (t / 32 * 32).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show t / 32 * 32 < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [h1, h2]
    exact Nat.eq_of_testBit_eq hbit
  rw [hmask32] at hand32
  have ht511 : DlfSummary.evalValWith onC allowR env M₀ d_t511 =
      some (.int (if ¬(512 ≤ t ∧ t < 544) then 1 else 0)) := by
    unfold d_t511
    rw [evW_setp_ne_s32 hand32 (evW_const 512) (by omega) (by decide)]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : 512 ≤ t ∧ t < 544 <;> simp [h] <;> omega)
  have ht512 : DlfSummary.evalValWith onC allowR env M₀ d_t512 =
      some (.int (if t < 512 then 1 else 0)) := by
    unfold d_t512
    have hgt := evW_setp_gt_u32 hv (evW_const 511) (by omega) (by decide)
    have hnot := evW_pnot hgt
    rw [evW_pand ht511 hnot]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : t < 512 <;> simp [h] <;> omega)
  have hwg : ∀ wg < 4, DlfSummary.evalValWith onC allowR env M₀ (d_wgGuard wg) =
      some (.int (if t < 512 ∧ t / 128 = wg then 1 else 0)) := by
    intro wg hwg_lt
    unfold d_wgGuard d_t513
    have hdiv : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .tid) (.const 128)) =
        some (.int (t / 128 : ℕ)) :=
      evW_div_u32 (y := 128) hv (evW_const 128) (by omega) (by decide) (by decide)
    have heq := evW_setp_eq_b64 (x := t / 128) (y := wg) hdiv (evW_const wg) (by omega) (by omega)
    exact evW_pand ht512 heq
  have ht587 : DlfSummary.evalValWith onC allowR env M₀ d_t587 =
      some (.int (if t = 512 then 1 else 0)) := by
    unfold d_t587
    have hnot511 := evW_pnot ht511
    have hand31 := evW_and_32 (bas := .b) hv (evW_const 31) (by omega) (by decide)
    have hm31 : t &&& 31 = t % 32 := by
      rw [show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [hm31] at hand31
    have heq0 := evW_setp_eq_u32 hand31 (evW_const 0) (by omega) (by decide)
    have hsel := evW_selp_prop heq0 (evW_const 1) (evW_const 0)
    have hsel' : DlfSummary.evalValWith onC allowR env M₀
        (.app3 .selp (.app2 (.setp .eq ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) (.const 0))
          (.const 1) (.const 0)) = some (.int ((if t % 32 = 0 then 1 else 0 : ℕ) : ℤ)) := by
      rw [hsel]; split_ifs <;> rfl
    have heqs := evW_setp_eq_s32 hsel' (evW_const 0) (by split_ifs <;> decide) (by decide)
    have hnot2 := evW_pnot heqs
    rw [evW_pand hnot511 hnot2]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : t = 512 <;> simp [h] <;> omega)
  exact ⟨ht511, ht512, hwg, ht587⟩

private theorem evW_t553 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 512) :
    DlfSummary.evalValWith onC allowR env M₀ d_t553 = some (.int (t / 32 : ℕ)) := by
  unfold d_t553
  have hv : DlfSummary.evalValWith onC allowR env M₀ (.var .tid) = some (.int t) := evW_var htid
  have h1 := evW_shr_u32_drf (s := 5) hv (by omega) (by decide)
  have h2 := evW_shl_32 (bas := .u) (s := 5) h1 (by decide) (by omega)
  have h3 := evW_and_32 (bas := .b) h2 (evW_const 480) (by omega) (by decide)
  have hlt3 : t / 2 ^ 5 * 2 ^ 5 &&& 480 < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h4 := evW_shr_u32_drf (s := 5) h3 hlt3 (by decide)
  have hval : (t / 2 ^ 5 * 2 ^ 5 &&& 480) / 2 ^ 5 = t / 32 := by
    have hq : t / 32 < 16 := by omega
    have hq5 : t / 2 ^ 5 = t / 32 := rfl
    rw [hq5]
    have : ∀ q < 16, (q * 32 &&& 480) / 32 = q := by intro q hq'; interval_cases q <;> decide
    exact this (t / 32) hq
  rw [h4, hval]

private theorem envBase_rvAccess {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3} {t p : Nat}
    (F : DlfPreFacts L M₀ sz inp) (iters : List (Nat × Nat)) :
    EnvBase L sz cid.x (rvAccessValEnv rv L cid t p iters) := by
  have hb := envBase_rv (rv := rv) (cid := cid) (t := t) F iters
  exact ⟨hb.hp0, hb.hp4, hb.hp16, hb.hp24, hb.hcx⟩

private theorem drf_carriedFolds_eq :
    DLF.summary.carriedFolds = [
      { site := 422, depth := 0, regClass := 3, regIdx := 1948, init := .const 0,
        update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t37 },
      { site := 118, depth := 0, regClass := 3, regIdx := 1952, init := .const 0,
        update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t146 }
    ] := rfl

private theorem evalCarried_both_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3} {t p : Nat}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (iters : List (Nat × Nat)) :
    let env := rvAccessValEnv rv L cid t p iters
    ∀ i ≤ mqaN sz.Sq cid.x,
      DlfSummary.evalCarried DLF.summary.carriedFolds env M₀ 422 3 1948 0 i =
        some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) ∧
      DlfSummary.evalCarried DLF.summary.carriedFolds env M₀ 118 3 1952 0 i =
        some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
  intro env
  have hprefLt := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hstep : ∀ (site idx : Nat) (ct : SymTerm)
      (hct : ct = .app2 (.carried site 3 idx) (.const 0) (.var (.iter 0)))
      (hfilt : DLF.summary.carriedFolds.filter (·.site == site) =
        [{ site := site, depth := 0, regClass := 3, regIdx := idx, init := .const 0,
           update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 ct }]),
      ∀ i ≤ mqaN sz.Sq cid.x,
        DlfSummary.stepSiteFolds (DLF.summary.carriedFolds.filter (·.site == site)) env M₀ site 0 i =
          [((3, idx), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))] := by
    intro site idx ct hct hfilt i
    induction i with
    | zero => intro _; rw [hfilt]; simp [DlfSummary.stepSiteFolds, DlfSummary.evalValWith, prefixSum]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [hfilt] at hprev ⊢
      simp only [DlfSummary.stepSiteFolds, List.map_cons, List.map_nil] at hprev ⊢
      rw [hprev]
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      let envF : Var → Option (Val 𝕜) := fun v =>
        if v == .iter 0 then some (.int i) else (if v == .tid then some (.int 0) else env v)
      have hEB : EnvBase L sz cid.x envF := by
        have hb := envBase_rvAccess (rv := rv) (cid := cid) (t := t) (p := p) F iters
        refine ⟨?_, ?_, fun hSq => ?_, fun hSq => ?_, ?_⟩ <;> simp [envF, env, hb.hp0, hb.hp4, hb.hp16, hb.hp24, hb.hcx, *]
      have ht30 := evW_mkKvTrips (onC := fun s c i' _ zb =>
          if s == site && zb == (i : ℤ) then (([((3, idx), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, i')).join else none)
        (allowR := false) F hEB hSafe hcid (by omega) (show envF (.iter 0) = some (.int i) by simp [envF])
      have hcprev : DlfSummary.evalValWith
          (fun s c i' _ zb =>
            if s == site && zb == (i : ℤ) then (([((3, idx), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, i')).join else none)
          false envF M₀ ct = some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
        rw [hct]; simp [DlfSummary.evalValWith, envF]
      have hsumLt : mqaK inp cid.x i + prefixSum (mqaK inp cid.x) i < 2 ^ 32 := by
        have hle := prefixSum_mono (mqaK inp cid.x) hi; simp only [prefixSum] at hle; omega
      have hadd := evW_add_32 (bas := .s) ht30 hcprev hsumLt
      rw [Nat.add_comm] at hadd; exact hadd
  have hf422 : DLF.summary.carriedFolds.filter (·.site == 422) =
      [{ site := 422, depth := 0, regClass := 3, regIdx := 1948, init := .const 0,
         update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t37 }] := by
    rw [drf_carriedFolds_eq]; rfl
  have hf118 : DLF.summary.carriedFolds.filter (·.site == 118) =
      [{ site := 118, depth := 0, regClass := 3, regIdx := 1952, init := .const 0,
         update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t146 }] := by
    rw [drf_carriedFolds_eq]; rfl
  intro i hi
  constructor
  · unfold DlfSummary.evalCarried
    simp only [show ¬((i : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast, hf422, List.isEmpty_cons,
      Bool.false_eq_true]
    rw [← hf422, hstep 422 1948 m_t37 rfl hf422 i hi]; rfl
  · unfold DlfSummary.evalCarried
    simp only [show ¬((i : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast, hf118, List.isEmpty_cons,
      Bool.false_eq_true]
    rw [← hf118, hstep 118 1952 m_t146 rfl hf118 i hi]; rfl

/-! ## 3. Tagged Synchronization Correspondence (`evalItemsTaggedExtRV` ↔ `Mqa2Loop.allThreadsR`) -/

private inductive TagActPat where
  | contrib (tag : SyncActTag) (o : Nat)
  | waitParity (tag : SyncActTag) (o : Nat)
  | other

private def matchesPat : TagActPat → (SyncActTag × SyncAct × ℤ) → Prop
  | .contrib tg o, (tg', .contrib o' _, _) => tg' = tg ∧ o' = o
  | .waitParity tg o, (tg', .waitParity o' _, _) => tg' = tg ∧ o' = o
  | .other, _ => True
  | _, _ => False

private def matchesRawPat : (TagActPat × Bool) → (SyncActTag × SyncAct × ℤ × Bool) → Prop
  | (p, b), (tg, act, n, b') =>
    b' = b ∧ matchesPat p (tg, act, n) ∧ (b' = true → ∃ o a, act = .contrib o a)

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

private theorem numberRawActsTagged_forall₂
    {rpats : List (TagActPat × Bool)} {raw : List (SyncActTag × SyncAct × ℤ × Bool)}
    (h : List.Forall₂ matchesRawPat rpats raw) :
    List.Forall₂ matchesPat (rpats.flatMap expandRawPat) (DlfSummary.numberRawActsTagged raw).1 := by
  have h1 := numberRawActsTagged_foldl_forall₂ rpats raw h [] [] ([] : List (Nat × Nat)) List.Forall₂.nil
  rw [List.nil_append] at h1
  unfold DlfSummary.numberRawActsTagged
  exact h1

private theorem evalItemsTaggedExtRV_cons (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pfx : List Nat) (iters : List (Nat × Nat))
    (x : SyncItemSummary) (rest : List SyncItemSummary) :
    evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters (x :: rest) =
      let r1 := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters [x]
      let r2 := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters rest
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  cases x <;> simp only [evalItemsTaggedExtRV, List.append_nil]

private theorem evalItemsTaggedExtRV_append (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pfx : List Nat) (iters : List (Nat × Nat))
    (xs ys : List SyncItemSummary) :
    evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters (xs ++ ys) =
      let r1 := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters xs
      let r2 := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters ys
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction xs with
  | nil => simp [evalItemsTaggedExtRV]
  | cons x rest ih =>
    rw [List.cons_append, evalItemsTaggedExtRV_cons _ _ _ _ _ _ _ x (rest ++ ys),
        evalItemsTaggedExtRV_cons _ _ _ _ _ _ _ x rest, ih]
    simp only [List.append_assoc]

private theorem evalItemsTaggedExtRV_loop (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pfx : List Nat) (iters : List (Nat × Nat))
    (d s pl : Nat) (g tr th : SymTerm) (body : List SyncItemSummary) :
    evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters [.loop d s pl g tr th body] =
      if DlfSummary.evalIntExt folds hasRed (iterListEnv env iters) M₀ g != some 1 then ([], [])
      else (List.range ((DlfSummary.evalIntExt folds hasRed (iterListEnv env iters) M₀ tr).getD 0).toNat).foldl
        (init := ([], [])) fun (aAcc, cAcc) k =>
          let (bA, bC) := evalItemsTaggedExtRV folds hasRed tid env M₀ (pfx ++ [pl]) ((d, k) :: iters) body
          (aAcc ++ bA, cAcc ++ bC) := by
  simp only [evalItemsTaggedExtRV, List.append_nil]

private theorem evalItemsTaggedExtRV_loop_foldl_forall₂
    (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pfx : List Nat) (depth : Nat) (iters : List (Nat × Nat)) (body : List SyncItemSummary)
    (fA : Nat → List (TagActPat × Bool)) (fC : Nat → List (List TagActPat))
    (ks : List Nat)
    (hbody : ∀ k ∈ ks,
      let r := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx ((depth, k) :: iters) body
      List.Forall₂ matchesRawPat (fA k) r.1 ∧ List.Forall₂ (List.Forall₂ matchesPat) (fC k) r.2)
    (pA : List (TagActPat × Bool)) (pC : List (List TagActPat))
    (aA : List (SyncActTag × SyncAct × ℤ × Bool)) (aC : List (List (SyncActTag × SyncAct × ℤ)))
    (hinitA : List.Forall₂ matchesRawPat pA aA)
    (hinitC : List.Forall₂ (List.Forall₂ matchesPat) pC aC) :
    let res := ks.foldl (init := (aA, aC)) fun (aAcc, cAcc) k =>
      let (bA, bC) := evalItemsTaggedExtRV folds hasRed tid env M₀ pfx ((depth, k) :: iters) body
      (aAcc ++ bA, cAcc ++ bC)
    List.Forall₂ matchesRawPat (pA ++ ks.flatMap fA) res.1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (pC ++ ks.flatMap fC) res.2 := by
  induction ks generalizing pA pC aA aC with
  | nil => simpa using ⟨hinitA, hinitC⟩
  | cons k rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    have hb := hbody k (List.mem_cons_self ..)
    have hstep := ih (fun j hj => hbody j (List.mem_cons_of_mem k hj))
      (pA ++ fA k) (pC ++ fC k)
      (aA ++ (evalItemsTaggedExtRV folds hasRed tid env M₀ pfx ((depth, k) :: iters) body).1)
      (aC ++ (evalItemsTaggedExtRV folds hasRed tid env M₀ pfx ((depth, k) :: iters) body).2)
      (forall₂_append hinitA hb.1) (forall₂_append hinitC hb.2)
    simpa only [List.append_assoc] using hstep

private def noCopyOp : SyncOpSym → Bool
  | .tmaLoad _ _ | .tmaLoadAt _ _ _ | .tmaLoadDyn _ _ _ | .cpIssue _ _ => false
  | _ => true

private def noCopyItems : List SyncItemSummary → Bool
  | [] => true
  | .op _ _ _ op _ :: rest => noCopyOp op && noCopyItems rest
  | .loop _ _ _ _ _ _ body :: rest => noCopyItems body && noCopyItems rest

private theorem evalItemsTaggedExtRV_copies_nil_of_noCopy
    (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    ∀ (pfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      noCopyItems items = true →
      (evalItemsTaggedExtRV folds hasRed tid env M₀ pfx iters items).2 = [] := by
  intro pfx iters items
  match items with
  | [] => intro _; simp [evalItemsTaggedExtRV]
  | .op s pl g op n :: rest =>
    intro h
    simp only [noCopyItems, Bool.and_eq_true] at h
    have hr := evalItemsTaggedExtRV_copies_nil_of_noCopy folds hasRed tid env M₀ pfx iters rest h.2
    rw [evalItemsTaggedExtRV_cons]
    dsimp only
    rw [hr, List.append_nil]
    simp only [evalItemsTaggedExtRV, List.append_nil]
    split_ifs
    · rfl
    · cases op <;> simp [noCopyOp] at h ⊢
      split_ifs <;> rfl
  | .loop d s pl g tr th body :: rest =>
    intro h
    simp only [noCopyItems, Bool.and_eq_true] at h
    have hr := evalItemsTaggedExtRV_copies_nil_of_noCopy folds hasRed tid env M₀ pfx iters rest h.2
    have hfold : ∀ (ks : List Nat) (a : List (SyncActTag × SyncAct × ℤ × Bool)),
        (ks.foldl (init := (a, ([] : List (List (SyncActTag × SyncAct × ℤ))))) fun (aAcc, cAcc) k =>
          let (bA, bC) := evalItemsTaggedExtRV folds hasRed tid env M₀ (pfx ++ [pl]) ((d, k) :: iters) body
          (aAcc ++ bA, cAcc ++ bC)).2 = [] := by
      intro ks
      induction ks with
      | nil => intro _; rfl
      | cons k tl ih =>
        intro a
        simp only [List.foldl_cons]
        have hb := evalItemsTaggedExtRV_copies_nil_of_noCopy folds hasRed tid env M₀ (pfx ++ [pl]) ((d, k) :: iters) body h.1
        rw [hb, List.append_nil]
        exact ih _
    rw [evalItemsTaggedExtRV_cons]
    dsimp only
    rw [hr, List.append_nil, evalItemsTaggedExtRV_loop]
    split_ifs
    · rfl
    · exact hfold _ []

/-! ### Tag Patterns for Math (`0..511`), TMA Leader (`512`), and Spawned Copies -/

private def mathRawInnerPats (K : Nat → Nat) (t i k : Nat) : List (TagActPat × Bool) :=
  let g := prefixSum K i + k
  [ (.waitParity ⟨t, [3, 3, g % 3], [(1, k), (0, i)], false⟩ (oKVFull (g % 3)), false),
    (.other, false), (.other, false),
    (.contrib ⟨t, [3, 3, 15 + g % 3], [(1, k), (0, i)], false⟩ (oKVEmpty (g % 3)), false),
    (.other, true), (.other, true), (.other, true), (.other, true),
    (.other, true), (.other, true), (.other, true), (.other, true) ]

private def mathTagInner (K : Nat → Nat) (t i k : Nat) : List TagActPat :=
  let g := prefixSum K i + k
  [ .waitParity ⟨t, [3, 3, g % 3], [(1, k), (0, i)], false⟩ (oKVFull (g % 3)),
    .other, .other,
    .contrib ⟨t, [3, 3, 15 + g % 3], [(1, k), (0, i)], false⟩ (oKVEmpty (g % 3)) ] ++
  List.replicate 16 .other

private theorem mathRawInnerPats_expand (K : Nat → Nat) (t i k : Nat) :
    (mathRawInnerPats K t i k).flatMap expandRawPat = mathTagInner K t i k := by
  rfl

private theorem mathTagInner_len (K : Nat → Nat) (t i k : Nat) :
    (mathTagInner K t i k).length = 20 := rfl

private def mathRawOuterPats (K : Nat → Nat) (t i : Nat) : List (TagActPat × Bool) :=
  [(.waitParity ⟨t, [3, i % 3], [(0, i)], false⟩ (oQFull (i % 3)), false)] ++
  (List.range (K i)).flatMap (mathRawInnerPats K t i) ++
  [(.contrib ⟨t, [3, 4 + i % 3], [(0, i)], false⟩ (oQEmpty (i % 3)), false)]

private def mathTagOuter (K : Nat → Nat) (t i : Nat) : List TagActPat :=
  [.waitParity ⟨t, [3, i % 3], [(0, i)], false⟩ (oQFull (i % 3))] ++
  (List.range (K i)).flatMap (mathTagInner K t i) ++
  [.contrib ⟨t, [3, 4 + i % 3], [(0, i)], false⟩ (oQEmpty (i % 3))]

private theorem mathRawOuterPats_expand (K : Nat → Nat) (t i : Nat) :
    (mathRawOuterPats K t i).flatMap expandRawPat = mathTagOuter K t i := by
  unfold mathRawOuterPats mathTagOuter
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, expandRawPat, List.append_nil,
    flatMap_flatMap_eq]
  rfl

private theorem mathTagOuter_len (K : Nat → Nat) (wg w t i : Nat) :
    (mathTagOuter K t i).length = (mathOuter K wg w i).length := by
  rw [mathOuter_len]
  unfold mathTagOuter
  have hfm : ((List.range (K i)).flatMap (mathTagInner K t i)).length = 20 * K i := by
    rw [List.length_flatMap, flatMap_range_const_sum (K i) 20 _ (fun _ _ => rfl)]
  simp [hfm]; omega

private def mathTagProg (N : Nat) (K : Nat → Nat) (t : Nat) : List TagActPat :=
  List.replicate 6 .other ++ (List.range N).flatMap (mathTagOuter K t)

private def tmaKvTagPathW (K : Nat → Nat) (i k : Nat) : List Nat :=
  let s := (prefixSum K i + k) % 3
  if k < K i / 4 * 4 then [21, 12, 12 * (k % 4) + s]
  else [21, 13 + 12 * (k - K i / 4 * 4) + s]

private def tmaKvTagPathA (K : Nat → Nat) (i k : Nat) : List Nat :=
  let s := (prefixSum K i + k) % 3
  if k < K i / 4 * 4 then [21, 12, 12 * (k % 4) + 3 + s]
  else [21, 13 + 12 * (k - K i / 4 * 4) + 3 + s]

private def tmaKvTagPathB (K : Nat → Nat) (i k : Nat) : List Nat :=
  let s := (prefixSum K i + k) % 3
  if k < K i / 4 * 4 then [21, 12, 12 * (k % 4) + 6 + s]
  else [21, 13 + 12 * (k - K i / 4 * 4) + 6 + s]

private def tmaKvTagIters (K : Nat → Nat) (i k : Nat) : List (Nat × Nat) :=
  if k < K i / 4 * 4 then [(1, k / 4), (0, i)] else [(0, i)]

private def tmaKvRawBlock (K : Nat → Nat) (i k : Nat) : List (TagActPat × Bool) :=
  let s := (prefixSum K i + k) % 3
  [ (.waitParity ⟨512, tmaKvTagPathW K i k, tmaKvTagIters K i k, false⟩ (oKVEmpty s), false),
    (.other, false), (.other, false), (.other, false) ]

private def tmaKvTagBlock (K : Nat → Nat) (i k : Nat) : List TagActPat :=
  let s := (prefixSum K i + k) % 3
  [ .waitParity ⟨512, tmaKvTagPathW K i k, tmaKvTagIters K i k, false⟩ (oKVEmpty s),
    .other, .other, .other ]

private theorem tmaKvRawBlock_expand (K : Nat → Nat) (i k : Nat) :
    (tmaKvRawBlock K i k).flatMap expandRawPat = tmaKvTagBlock K i k := rfl

private def tmaKvTagCopies (K : Nat → Nat) (i k : Nat) : List (List TagActPat) :=
  let s := (prefixSum K i + k) % 3
  [ [.other, .contrib ⟨512, tmaKvTagPathA K i k, tmaKvTagIters K i k, true⟩ (oKVFull s)],
    [.other, .contrib ⟨512, tmaKvTagPathB K i k, tmaKvTagIters K i k, true⟩ (oKVFull s)] ]

private def tmaRawOuterPats (N : Nat) (K : Nat → Nat) (i : Nat) : List (TagActPat × Bool) :=
  let j := i + 1
  [(.waitParity ⟨512, [21, j % 3], [(0, i)], false⟩ (oQEmpty (j % 3)), false)] ++
  (if j < N then [(.other, false), (.other, false), (.other, false)] else []) ++
  (List.range (K i)).flatMap (tmaKvRawBlock K i)

private def tmaTagOuter (N : Nat) (K : Nat → Nat) (i : Nat) : List TagActPat :=
  let j := i + 1
  [.waitParity ⟨512, [21, j % 3], [(0, i)], false⟩ (oQEmpty (j % 3))] ++
  (if j < N then [.other, .other, .other] else []) ++
  (List.range (K i)).flatMap (tmaKvTagBlock K i)

private theorem tmaRawOuterPats_expand (N : Nat) (K : Nat → Nat) (i : Nat) :
    (tmaRawOuterPats N K i).flatMap expandRawPat = tmaTagOuter N K i := by
  unfold tmaRawOuterPats tmaTagOuter
  by_cases h : i + 1 < N <;>
    simp [h, List.flatMap_append, expandRawPat, flatMap_flatMap_eq, tmaKvRawBlock_expand]

private theorem tmaTagOuter_len (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (i : Nat) :
    (tmaTagOuter N K i).length = (tmaOuter N K slots i).length := by
  unfold tmaTagOuter tmaOuter
  have h1 : ((List.range (K i)).flatMap (tmaKvTagBlock K i)).length =
      ((List.range (K i)).flatMap (tmaInner K slots i)).length :=
    flatMap_range_len_eq (K i) _ _ (fun _ _ => rfl)
  by_cases h : i + 1 < N <;> simp [h, h1]

private def tmaTagProg (N : Nat) (K : Nat → Nat) : List TagActPat :=
  List.replicate (12 + if 0 < N then 3 else 0) .other ++ (List.range N).flatMap (tmaTagOuter N K)

private def tmaOuterTagCopies (N : Nat) (K : Nat → Nat) (i : Nat) : List (List TagActPat) :=
  let j := i + 1
  (if j < N then
    [ [.other, .contrib ⟨512, [21, 3 + j % 3], [(0, i)], true⟩ (oQFull (j % 3))],
      [.other, .contrib ⟨512, [21, 6 + j % 3], [(0, i)], true⟩ (oQFull (j % 3))] ]
   else []) ++
  (List.range (K i)).flatMap (tmaKvTagCopies K i)

private theorem tmaOuterTagCopies_len (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (i : Nat) :
    (tmaOuterTagCopies N K i).length = (outerCopies N K slots i).length := by
  unfold tmaOuterTagCopies outerCopies
  have h1 : ((List.range (K i)).flatMap (tmaKvTagCopies K i)).length =
      ((List.range (K i)).flatMap (kvCopies K slots i)).length :=
    flatMap_range_len_eq (K i) _ _ (fun _ _ => rfl)
  by_cases h : i + 1 < N <;> simp [h, h1]

private def tmaAllTagCopies (N : Nat) (K : Nat → Nat) : List (List TagActPat) :=
  (if 0 < N then
    [ [.other, .contrib ⟨512, [17], [], true⟩ (oQFull 0)],
      [.other, .contrib ⟨512, [18], [], true⟩ (oQFull 0)] ]
   else []) ++
  (List.range N).flatMap (tmaOuterTagCopies N K)

/-! ### Exact Tagged Evaluation Lemmas -/

private theorem eval_tmaKvBlockT_tagged {env0 : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sW sA sB sArr p0 : Nat} {g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2 : SymTerm}
    {act : Bool} {s : Nat} (hs : s < 3)
    (tid : Nat) (pfx : List Nat) (iters : List (Nat × Nat))
    (hg0 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce (iterListEnv env0 iters) M₀ g0 =
      some (if act && decide (s = 0) then 1 else 0))
    (hg1 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce (iterListEnv env0 iters) M₀ g1 =
      some (if act && decide (s = 1) then 1 else 0))
    (hg2 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce (iterListEnv env0 iters) M₀ g2 =
      some (if act && decide (s = 2) then 1 else 0)) :
    let r := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce tid env0 M₀ pfx iters
      (tmaKvBlockT sW sA sB sArr p0 g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2)
    List.Forall₂ matchesRawPat
      (if act then
        [ (.waitParity ⟨tid, pfx ++ [p0 + s], iters, false⟩ (oKVEmpty s), false),
          (.other, false), (.other, false), (.other, false) ]
       else []) r.1 ∧
    List.Forall₂ (List.Forall₂ matchesPat)
      (if act then
        [ [.other, .contrib ⟨tid, pfx ++ [p0 + 3 + s], iters, true⟩ (oKVFull s)],
          [.other, .contrib ⟨tid, pfx ++ [p0 + 6 + s], iters, true⟩ (oKVFull s)] ]
       else []) r.2 := by
  cases act
  · simp [tmaKvBlockT, evalItemsTaggedExtRV, hg0, hg1, hg2]
  · have hsCases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hsCases with rfl | rfl | rfl <;>
      simp [tmaKvBlockT, evalItemsTaggedExtRV, hg0, hg1, hg2, oKVEmpty, oKVFull,
        matchesRawPat, matchesPat]

private theorem math_group_items_match (wg : Nat) (hwg : wg < 4) :
    ∃ th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2,
      (DLF.summary.groups[wg]'(by have : DLF.summary.groups.length = 7 := rfl; omega)).items =
        mathItemsT wg th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2 := by
  rcases (show wg = 0 ∨ wg = 1 ∨ wg = 2 ∨ wg = 3 by omega) with rfl | rfl | rfl | rfl
  · exact group_items_match 0 (by decide)
  · exact group_items_match 1 (by decide)
  · exact group_items_match 2 (by decide)
  · exact group_items_match 3 (by decide)

private theorem evalMathTagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (t : Nat) (ht512 : t < 512) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? = some xs ∧
      List.Forall₂ matchesPat (mathTagProg N K t) xs := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 20 := by unfold N mqaN; split_ifs <;> omega
  have hfind := summary_groups_find t (by omega)
  have hgrp_idx : (if t < 128 then 0 else if t < 256 then 1 else if t < 384 then 2
      else if t < 512 then 3 else if t = 512 then 4 else if t < 544 then 5 else 6) = t / 128 := by
    by_cases h0 : t < 128
    · simp [h0, show t / 128 = 0 by omega]
    · by_cases h1 : t < 256
      · simp [h0, h1, show t / 128 = 1 by omega]
      · by_cases h2 : t < 384
        · simp [h0, h1, h2, show t / 128 = 2 by omega]
        · simp [h0, h1, h2, ht512, show t / 128 = 3 by omega]
  obtain ⟨th0, th1, nQ0, nQ1, nQ2, nKV0, nKV1, nKV2, nKVE0, nKVE1, nKVE2, nQE0, nQE1, nQE2, hitems⟩ :=
    math_group_items_match (t / 128) (by omega)
  have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? =
      some (DlfSummary.numberRawActsTagged
        (evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce t
          (rvThreadEnv rv L cid t) M₀ [] []
          (mathItemsT (t / 128) th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2)).1).1 := by
    rw [drf_sync_eq]
    unfold DlfSummary.allEvaluatedThreadsTaggedRV
    have hntid : DLF.summary.ntid = 640 := rfl
    rw [hntid, toArray_getElem?, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem?_map, List.getElem?_range (show t < 640 by omega), Option.map_some, hfind, hgrp_idx, hitems]
  refine ⟨_, hget, ?_⟩
  set env := rvThreadEnv rv L cid t
  have ec1_0 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (.const 1) = some 1 :=
    evalIntExt_of_evW rfl
  have e014 := evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) (allowR := true) (M₀ := M₀)
    (by simpa [iterListEnv_nil] using envBase_rv (rv := rv) (cid := cid) (t := t) F []) hSafe hcid
  have et1 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ m_t1 =
      some (if 0 < N then 1 else 0) := evalIntExt_of_evW e014.2.1
  have et4 : 0 < N → DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ m_t4 = some (N : ℤ) :=
    fun h => evalIntExt_of_evW (e014.2.2 h)
  set rpats : List (TagActPat × Bool) :=
    [(.other, true), (.other, false), (.other, false), (.other, true)] ++
    (List.range N).flatMap (mathRawOuterPats K t)
  have hexp : rpats.flatMap expandRawPat = mathTagProg N K t := by
    simp only [rpats, mathTagProg, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      expandRawPat, List.append_nil, flatMap_flatMap_eq]
    congr 1
    apply List.flatMap_congr; intro i _; exact mathRawOuterPats_expand K t i
  rw [← hexp]
  apply numberRawActsTagged_forall₂
  -- Split prefix ++ [.loop ...]
  have hsplit : mathItemsT (t / 128) th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2 =
      [ .op 32 0 (.const 1) (.warpCollective 10 4294967295) (.const 0),
        .op 71 1 (.const 1) (.barSyncAt 0 640) (.const 0),
        .op 404 2 (.const 1) (.warpCollective 0 4294967295) (.const 0) ] ++
      [ .loop 0 422 3 m_t1 m_t4 th0
        ( [ .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
            .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
            .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2 ] ++
          [ .loop 1 569 3 m_t31 m_t35 th1 [
              .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
              .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
              .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
              .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 612 4 (.const 1) (.wgCommit (t / 128)) (.const 0),
              .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 624 6 (.const 1) (.wgCommit (t / 128)) (.const 0),
              .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 636 8 (.const 1) (.wgCommit (t / 128)) (.const 0),
              .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 648 10 (.const 1) (.wgIssue (t / 128)) m_t108,
              .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 649 12 (.const 1) (.wgCommit (t / 128)) (.const 0),
              .op 650 13 (.const 1) (.wgWait (t / 128) 0) m_t109,
              .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
              .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
              .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
              .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
              .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
              .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
            ] ] ++
          [ .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
            .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
            .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2 ] ) ] := rfl
  rw [hsplit, evalItemsTaggedExtRV_append]
  dsimp only [rpats]
  apply forall₂_append
  · simp only [evalItemsTaggedExtRV, iterListEnv_nil, ec1_0, ifwb_10, ifwb_0, ↓reduceIte,
      bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.cons_append, List.append_nil]
    exact List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩
      (List.Forall₂.cons ⟨rfl, trivial, fun h => by cases h⟩
      (List.Forall₂.cons ⟨rfl, trivial, fun h => by cases h⟩
      (List.Forall₂.cons ⟨rfl, trivial, fun _ => ⟨_, _, rfl⟩⟩ List.Forall₂.nil)))
  · rw [evalItemsTaggedExtRV_loop]
    simp only [iterListEnv_nil, et1, List.append_nil]
    by_cases hN0 : 0 < N
    · simp only [hN0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et4 hN0, Option.getD_some,
        Int.toNat_natCast, List.nil_append]
      have hbody : ∀ i ∈ List.range N,
          let rO := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce t env M₀ [3] [(0, i)]
            ( [ .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
                .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
                .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2 ] ++
              [ .loop 1 569 3 m_t31 m_t35 th1 [
                  .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
                  .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
                  .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
                  .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 612 4 (.const 1) (.wgCommit (t / 128)) (.const 0),
                  .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 624 6 (.const 1) (.wgCommit (t / 128)) (.const 0),
                  .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 636 8 (.const 1) (.wgCommit (t / 128)) (.const 0),
                  .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 648 10 (.const 1) (.wgIssue (t / 128)) m_t108,
                  .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 649 12 (.const 1) (.wgCommit (t / 128)) (.const 0),
                  .op 650 13 (.const 1) (.wgWait (t / 128) 0) m_t109,
                  .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                  .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
                  .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
                  .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
                  .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                  .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
                ] ] ++
              [ .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
                .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
                .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2 ] )
          List.Forall₂ matchesRawPat (mathRawOuterPats K t i) rO.1 ∧
          List.Forall₂ (List.Forall₂ matchesPat) [] rO.2 := by
        intro i hiR
        have hiN : i < N := List.mem_range.mp hiR
        set envI := iterListEnv env [(0, i)]
        set onCI := DlfSummary.evalCarried DLF.summary.carriedFolds envI M₀
        have hiterI : DlfSummary.evalValWith onCI true envI M₀ (.var (.iter 0)) = some (.int i) := by
          simp [DlfSummary.evalValWith, envI, iterListEnv]
        have ht6 : DlfSummary.evalValWith onCI true envI M₀ m_t6 = some (.int i) := by
          simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiterI (evW_const 1) (by omega)
        have ⟨ht7, ht8⟩ := evW_fastDiv3_cvt ht6 (by omega)
        have et9 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t9 =
            some (if i % 3 * 8 = 0 then 1 else 0) :=
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht8 (evW_const 0) (by omega) (by decide))
        have et17 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t17 =
            some (if i % 3 * 8 = 8 then 1 else 0) :=
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht8 (evW_const 8) (by omega) (by decide))
        have et20 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t20 =
            some (if i % 3 * 8 = 16 then 1 else 0) :=
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht8 (evW_const 16) (by omega) (by decide))
        have ht30 : DlfSummary.evalValWith onCI true envI M₀ m_t30 = some (.int (K i : ℤ)) :=
          evW_mkKvTrips (onC := onCI) (allowR := true) F (envBase_rv F [(0, i)]) hSafe hcid hiN
            (show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv])
        have et31 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t31 =
            some (if 0 < K i then 1 else 0) := by
          unfold m_t31
          have h := evalIntExt_of_evW (evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide)))
          simpa only [show (K i ≠ 0) ↔ (0 < K i) by omega] using h
        have et35 : K i ≠ 0 → DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t35 = some (K i : ℤ) := by
          intro hne
          apply evalIntExt_of_evW
          unfold m_t35 m_t34 m_t33 m_t32
          have hcvt := evW_cvt_u32_u64 ht30 (by have := hK_lt31 i; omega)
          have hsub : DlfSummary.evalValWith onCI true envI M₀
              (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t30) (.const 1)) =
              some (.int ((K i - 1 : ℕ) : ℤ)) := by
            rw [DlfSummary.evalValWith, hcvt, evW_const 1]
            · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
                Fn2.eval, IBin.eval, ITy.read, toSigned_of_nat_lt (w := .w64) (by have := hK_lt31 i; omega : K i < 2 ^ 63),
                show toSigned .w64 1 = 1 by decide, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
              have := hK_lt31 i; omega
            · intro _ _ _ h; cases h
          have hmax := evW_max_s64_signed (evW_const 0) hsub (by decide) (by decide) (by omega) (by have := hK_lt31 i; omega)
          have hmeq : max (0 : ℤ) ((K i - 1 : ℕ) : ℤ) % 2 ^ 64 = ((K i - 1 : ℕ) : ℤ) := by have := hK_lt31 i; omega
          rw [hmeq] at hmax
          have hadd := evW_add_64 (bas := .s) (y := 1) hmax (evW_const 1) (by have := hK_lt31 i; omega)
          rw [show K i - 1 + 1 = K i by omega] at hadd; exact hadd
        dsimp only
        rw [evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append]
        constructor
        · unfold mathRawOuterPats
          apply forall₂_append
          · apply forall₂_append
            · have hi3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
              rcases hi3 with h | h | h <;>
                simp [evalItemsTaggedExtRV, show iterListEnv env [(0, i)] = envI from rfl,
                  et9, et17, et20, h, oQFull, matchesRawPat, matchesPat]
            · rw [evalItemsTaggedExtRV_loop]
              simp only [show iterListEnv env [(0, i)] = envI from rfl, et31, List.append_nil]
              by_cases hK0 : 0 < K i
              · simp only [hK0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et35 (by omega), Option.getD_some,
                  Int.toNat_natCast, List.cons_append, List.nil_append]
                have hinner : ∀ k ∈ List.range (K i),
                    let rI := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce t env M₀ [3, 3] [(1, k), (0, i)] [
                      .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
                      .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
                      .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
                      .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 612 4 (.const 1) (.wgCommit (t / 128)) (.const 0),
                      .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 624 6 (.const 1) (.wgCommit (t / 128)) (.const 0),
                      .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 636 8 (.const 1) (.wgCommit (t / 128)) (.const 0),
                      .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 648 10 (.const 1) (.wgIssue (t / 128)) m_t108,
                      .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 649 12 (.const 1) (.wgCommit (t / 128)) (.const 0),
                      .op 650 13 (.const 1) (.wgWait (t / 128) 0) m_t109,
                      .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                      .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
                      .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
                      .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
                      .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                      .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
                    ]
                    List.Forall₂ matchesRawPat (mathRawInnerPats K t i k) rI.1 ∧
                    List.Forall₂ (List.Forall₂ matchesPat) [] rI.2 := by
                  intro k hkR
                  have hkK : k < K i := List.mem_range.mp hkR
                  set envIK := iterListEnv env [(1, k), (0, i)]
                  set onCIK := DlfSummary.evalCarried DLF.summary.carriedFolds envIK M₀
                  have hgLt : prefixSum K i + k < 4294967296 :=
                    Nat.lt_trans (prefixSum_add_lt hiN hkK) hprefLt
                  have hc422 : DlfSummary.evalValWith onCIK true envIK M₀ m_t37 = some (.int (prefixSum K i : ℤ)) := by
                    unfold m_t37
                    simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
                      show envIK (.iter 0) = some (.int i) by simp [envIK, iterListEnv, List.lookup], Option.bind_some]
                    exact (evalCarried_both F hSafe hcid [(1, k), (0, i)] i (Nat.le_of_lt hiN)).1
                  have hkV : DlfSummary.evalValWith onCIK true envIK M₀ (.var (.iter 1)) = some (.int k) := by
                    simp [DlfSummary.evalValWith, envIK, iterListEnv, List.lookup]
                  have ht38 : DlfSummary.evalValWith onCIK true envIK M₀ m_t38 = some (.int (prefixSum K i + k : ℕ)) := by
                    unfold m_t38
                    have hm1 := evW_mulLo_32 (bas := .s) (y := 1) hkV (evW_const 1) (by have := hK_lt31 i; omega)
                    rw [Nat.mul_one] at hm1
                    have ha := evW_add_32 (bas := .s) hm1 hc422 (by omega)
                    simpa [Nat.add_comm] using ha
                  have ⟨_, ht40⟩ := evW_fastDiv3_cvtData ht38 hgLt
                  have et41 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envIK M₀ m_t41 =
                      some (if (prefixSum K i + k) % 3 * 8 = 0 then 1 else 0) :=
                    evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht40 (evW_const 0) (by omega) (by decide))
                  have et85 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envIK M₀ m_t85 =
                      some (if (prefixSum K i + k) % 3 * 8 = 8 then 1 else 0) :=
                    evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht40 (evW_const 8) (by omega) (by decide))
                  have et96 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envIK M₀ m_t96 =
                      some (if (prefixSum K i + k) % 3 * 8 = 16 then 1 else 0) :=
                    evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht40 (evW_const 16) (by omega) (by decide))
                  have ec1 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envIK M₀ (.const 1) = some 1 :=
                    evalIntExt_of_evW rfl
                  have hg3 : (prefixSum K i + k) % 3 = 0 ∨ (prefixSum K i + k) % 3 = 1 ∨ (prefixSum K i + k) % 3 = 2 := by omega
                  rcases hg3 with h | h | h <;>
                    simp [evalItemsTaggedExtRV, show iterListEnv env [(1, k), (0, i)] = envIK from rfl,
                      et41, et85, et96, ec1, ifwb_11, ifwb_1, h, mathRawInnerPats, oKVFull, oKVEmpty,
                      matchesRawPat, matchesPat]
                have hf := (evalItemsTaggedExtRV_loop_foldl_forall₂ DLF.summary.carriedFolds DLF.summary.hasIntReduce
                  t env M₀ [3, 3] 1 [(0, i)] _ (mathRawInnerPats K t i) (fun _ => []) (List.range (K i))
                  hinner [] [] [] [] List.Forall₂.nil List.Forall₂.nil).1
                rw [List.nil_append] at hf
                exact hf
              · have hKz : K i = 0 := by omega
                simp [hK0, hKz]
          · have hi3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
            rcases hi3 with h | h | h <;>
              simp [evalItemsTaggedExtRV, show iterListEnv env [(0, i)] = envI from rfl,
                et9, et17, et20, h, oQEmpty, matchesRawPat, matchesPat]
        · have hnc : noCopyItems (
            [ .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
              .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
              .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2 ] ++
            [ .loop 1 569 3 m_t31 m_t35 th1 [
                .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
                .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
                .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
                .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 612 4 (.const 1) (.wgCommit (t / 128)) (.const 0),
                .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 624 6 (.const 1) (.wgCommit (t / 128)) (.const 0),
                .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 636 8 (.const 1) (.wgCommit (t / 128)) (.const 0),
                .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 648 10 (.const 1) (.wgIssue (t / 128)) m_t108,
                .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 649 12 (.const 1) (.wgCommit (t / 128)) (.const 0),
                .op 650 13 (.const 1) (.wgWait (t / 128) 0) m_t109,
                .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
                .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
                .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
                .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
                .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
                .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
              ] ] ++
            [ .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
              .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
              .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2 ] ) = true := by
            simp only [List.cons_append, List.nil_append, noCopyItems, noCopyOp, Bool.and_self]
          have hnil := evalItemsTaggedExtRV_copies_nil_of_noCopy DLF.summary.carriedFolds DLF.summary.hasIntReduce
            t env M₀ [3] [(0, i)] _ hnc
          rw [evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append] at hnil
          rw [hnil]; exact List.Forall₂.nil
      have hf := (evalItemsTaggedExtRV_loop_foldl_forall₂ DLF.summary.carriedFolds DLF.summary.hasIntReduce
        t env M₀ [3] 0 [] _ (mathRawOuterPats K t) (fun _ => []) (List.range N)
        hbody [] [] [] [] List.Forall₂.nil List.Forall₂.nil).1
      rw [List.nil_append] at hf
      exact hf
    · have hNz : N = 0 := by omega
      simp [hN0, hNz]

private theorem evalTma4xTagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (i : Nat) (hiN : i < mqaN sz.Sq cid.x)
    (u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
     u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2 : SymTerm) :
    let K := mqaK inp cid.x
    let env := rvThreadEnv rv L cid 512
    ∀ q ∈ List.range (K i / 4),
      let rQ := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21, 12] [(1, q), (0, i)]
        (tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
         tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
         tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
         tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
      List.Forall₂ matchesRawPat
        (tmaKvRawBlock K i (4 * q) ++ tmaKvRawBlock K i (4 * q + 1) ++
         tmaKvRawBlock K i (4 * q + 2) ++ tmaKvRawBlock K i (4 * q + 3)) rQ.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat)
        (tmaKvTagCopies K i (4 * q) ++ tmaKvTagCopies K i (4 * q + 1) ++
         tmaKvTagCopies K i (4 * q + 2) ++ tmaKvTagCopies K i (4 * q + 3)) rQ.2 := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  set env := rvThreadEnv rv L cid 512
  have hK_lt31 : K i < 2 ^ 31 := by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  intro q hqR
  have hq : q < K i / 4 := List.mem_range.mp hqR
  set envIQ := iterListEnv env [(1, q), (0, i)]
  set onCIQ := DlfSummary.evalCarried DLF.summary.carriedFolds envIQ M₀
  have hqV : DlfSummary.evalValWith onCIQ true envIQ M₀ (.var (.iter 1)) = some (.int q) := by
    simp [DlfSummary.evalValWith, envIQ, iterListEnv, List.lookup]
  have ht145 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t145 = some (.int (4 * q : ℕ)) := by
    unfold m_t145
    have h := evW_mulLo_32 (bas := .s) (y := 4) hqV (evW_const 4) (by omega)
    rw [show q * 4 = 4 * q by omega] at h; exact h
  have hc118 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
    unfold m_t146
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
      show envIQ (.iter 0) = some (.int i) by simp [envIQ, iterListEnv, List.lookup], Option.bind_some]
    exact (evalCarried_both F hSafe hcid [(1, q), (0, i)] i (Nat.le_of_lt hiN)).2
  have hblk : ∀ (d : ℕ) (hd : d < 4) (x : SymTerm)
      (hx : DlfSummary.evalValWith onCIQ true envIQ M₀ x = some (.int (prefixSum K i + (4 * q + d) : ℕ)))
      (sW sA sB sArr slA slB w0 w1 w2 a0 a1 a2 : SymTerm) (nW nA nB nArr : Nat),
      let r := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21, 12] [(1, q), (0, i)]
        (tmaKvBlockT nW nA nB nArr (12 * d)
          (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 0)
          (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 8)
          (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 16)
          (mkNotAnd1 (mkDiv3CvtData x)) slA slB w0 w1 w2 a0 a1 a2)
      List.Forall₂ matchesRawPat (tmaKvRawBlock K i (4 * q + d)) r.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (tmaKvTagCopies K i (4 * q + d)) r.2 := by
    intro d hd x hx _ _ _ _ slA slB w0 w1 w2 a0 a1 a2 nW nA nB nArr
    have hgLt : prefixSum K i + (4 * q + d) < 4294967296 :=
      Nat.lt_trans (prefixSum_add_lt hiN (by omega : 4 * q + d < K i)) hprefLt
    have ⟨_, hst⟩ := evW_fastDiv3_cvtData hx hgLt
    have hmk : ∀ sv : ℕ, sv < 3 →
        DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envIQ M₀
          (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (sv * 8)) =
        some (if true && decide ((prefixSum K i + (4 * q + d)) % 3 = sv) then 1 else 0) := by
      intro sv hsv
      have he := evalIntExt_of_evW (evW_setp_eq_s64 (y := sv * 8) hst (evW_const (sv * 8)) (by omega) (by omega))
      unfold mkEq64; rw [he]; exact congrArg (fun z => some z) (by by_cases h : (prefixSum K i + (4 * q + d)) % 3 = sv <;> simp [h] <;> omega)
    have hlt4 : 4 * q + d < K i / 4 * 4 := by omega
    have hdiv4 : (4 * q + d) / 4 = q := by omega
    have hmod4 : (4 * q + d) % 4 = d := by omega
    have hev := eval_tmaKvBlockT_tagged (env0 := env) (M₀ := M₀) (act := true)
      (s := (prefixSum K i + (4 * q + d)) % 3) (Nat.mod_lt _ (by decide))
      512 [21, 12] [(1, q), (0, i)]
      (hmk 0 (by decide)) (hmk 1 (by decide)) (hmk 2 (by decide))
      (sW := nW) (sA := nA) (sB := nB) (sArr := nArr) (p0 := 12 * d)
      (par := mkNotAnd1 (mkDiv3CvtData x)) (slA := slA) (slB := slB)
      (w0 := w0) (w1 := w1) (w2 := w2) (a0 := a0) (a1 := a1) (a2 := a2)
    simpa [tmaKvRawBlock, tmaKvTagCopies, tmaKvTagPathW, tmaKvTagPathA, tmaKvTagPathB,
      tmaKvTagIters, hlt4, hdiv4, hmod4] using hev
  have hx0 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t147 = some (.int (prefixSum K i + (4 * q + 0) : ℕ)) := by
    unfold m_t147
    have h := evW_add_32 (bas := .s) ht145 hc118 (by have := Nat.lt_trans (prefixSum_add_lt hiN (by omega : 4 * q < K i)) hprefLt; omega)
    simpa [Nat.add_comm] using h
  have hxd : ∀ d : ℕ, d < 4 →
      DlfSummary.evalValWith onCIQ true envIQ M₀
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t145 (.const (d : ℤ))) m_t146) =
      some (.int (prefixSum K i + (4 * q + d) : ℕ)) := by
    intro d hd
    have h1 := evW_add_32 (bas := .s) (y := d) ht145 (evW_const d) (by omega)
    have h2 := evW_add_32 (bas := .s) h1 hc118 (by have := Nat.lt_trans (prefixSum_add_lt hiN (by omega : 4 * q + d < K i)) hprefLt; omega)
    simpa [Nat.add_comm] using h2
  have hb0 := hblk 0 (by decide) m_t147 hx0 (.const 0) (.const 0) (.const 0) (.const 0) (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 198 208 212 214
  have hb1 := hblk 1 (by decide) m_t381 (hxd 1 (by decide)) (.const 0) (.const 0) (.const 0) (.const 0) (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 227 236 240 241
  have hb2 := hblk 2 (by decide) m_t399 (hxd 2 (by decide)) (.const 0) (.const 0) (.const 0) (.const 0) (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 254 263 267 268
  have hb3 := hblk 3 (by decide) m_t417 (hxd 3 (by decide)) (.const 0) (.const 0) (.const 0) (.const 0) (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2 281 290 294 295
  rw [evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append]
  exact ⟨forall₂_append (forall₂_append (forall₂_append hb0.1 hb1.1) hb2.1) hb3.1,
         forall₂_append (forall₂_append (forall₂_append hb0.2 hb1.2) hb2.2) hb3.2⟩

private theorem evW_t143 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {k : ℕ}
    (hk : k < 2 ^ 31)
    (ht30 : DlfSummary.evalValWith onC allowR env M₀ m_t30 = some (.int (k : ℤ)))
    (ht140 : DlfSummary.evalValWith onC allowR env M₀ m_t140 = some (.int ((k % 4 : ℕ) : ℤ))) :
    DlfSummary.evalValWith onC allowR env M₀ m_t143 =
      some (.int ((if 4 ≤ k then k / 4 else 1 : ℕ) : ℤ)) := by
  unfold m_t143 m_t142
  have hsub : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) m_t30 m_t140) =
      some (.int ((k - k % 4 : ℕ) : ℤ)) := by
    rw [evW_sub_32_mod (bas := .s) ht30 ht140]
    exact congrArg (fun z => some (Val.int z)) (by
      have h1 : (k : ℤ) - (k % 4 : ℕ) = ((k - k % 4 : ℕ) : ℤ) := by omega
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)])
  have hadd := evW_add_32_mod (bas := .s) hsub (evW_const 4294967292)
  have hcvt : DlfSummary.evalValWith onC allowR env M₀ m_t141 =
      some (.int (toSigned .w32 (((k - k % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64)) := by
    unfold m_t141
    exact evW_cvt_s32_u64 hadd (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  by_cases h4 : 4 ≤ k
  · have h1 : (((k - k % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) = ((k / 4 * 4 - 4 : ℕ) : ℤ) := by
      have hmod : (((k - k % 4 : ℕ) + 4294967292 : ℤ)) = 2 ^ 32 + ((k / 4 * 4 - 4 : ℕ) : ℤ) := by omega
      rw [hmod, Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hv : toSigned .w32 (((k - k % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64 =
        ((k / 4 * 4 - 4 : ℕ) : ℤ) := by
      rw [h1]
      have hs : toSigned .w32 ((k / 4 * 4 - 4 : ℕ) : ℤ) = ((k / 4 * 4 - 4 : ℕ) : ℤ) := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      rw [hs, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hv] at hcvt
    have hdiv := evW_div_s64 hcvt (evW_const 4) (by omega) (by omega) (by decide)
    have hd : (((k / 4 * 4 - 4 : ℕ) : ℤ).tdiv 4) % 2 ^ 64 = ((k / 4 - 1 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hd] at hdiv
    have hmax := evW_max_s64_signed (evW_const 0) hdiv (by decide) (by decide) (by omega) (by omega)
    have hm : max (0 : ℤ) ((k / 4 - 1 : ℕ) : ℤ) % 2 ^ 64 = ((k / 4 - 1 : ℕ) : ℤ) := by
      rw [max_eq_right (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm] at hmax
    have hadd1 := evW_add_64 (bas := .s) (y := 1) hmax (evW_const 1) (by omega)
    simp only [h4, ↓reduceIte]; rw [hadd1]; exact congrArg (fun z => some (Val.int z)) (by omega)
  · have hdiv0 : k - k % 4 = 0 := by omega
    have hv : toSigned .w32 (((k - k % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64 = (2 ^ 64 - 4 : ℤ) := by
      rw [hdiv0]
      have h1 : (((0 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) = 4294967292 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [h1]
      have hs : toSigned .w32 4294967292 = -4 := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      rw [hs, show (-4 : ℤ) = (-1) * 2 ^ 64 + (2 ^ 64 - 4) by omega, Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hv] at hcvt
    have hdiv : DlfSummary.evalValWith onC allowR env M₀
        (.app2 (.ibin .div ⟨.s, .w64⟩) m_t141 (.const 4)) = some (.int ((2 ^ 64 - 1 : ℤ))) := by
      have h1 : toSigned .w64 (2 ^ 64 - 4) = -4 := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have h2 : toSigned .w64 4 = 4 := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have h3 : (-4 : ℤ).tdiv 4 = -1 := by decide
      have h4m : (-1 : ℤ) % 2 ^ 64 = 2 ^ 64 - 1 := by
        rw [show (-1 : ℤ) = (-1) * 2 ^ 64 + (2 ^ 64 - 1) by omega, Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [DlfSummary.evalValWith, hcvt, evW_const 4]
      · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
          Fn2.eval, IBin.eval, ITy.read, Width.bits, h1, h2, h3,
          show (4 : ℤ) ≠ 0 by decide, show ¬((-4 : ℤ) = -2 ^ (64 - 1) ∧ (4 : ℤ) = -1) by omega,
          and_false, or_false, Option.map_some, Option.some.injEq, Val.int.injEq]
        exact h4m
      · intro _ _ _ h; cases h
    have hmax : DlfSummary.evalValWith onC allowR env M₀
        (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0) (.app2 (.ibin .div ⟨.s, .w64⟩) m_t141 (.const 4))) =
        some (.int ((0 : ℕ) : ℤ)) := by
      have h1 : toSigned .w64 0 = 0 := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have h2 : toSigned .w64 (2 ^ 64 - 1) = -1 := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      rw [DlfSummary.evalValWith, evW_const 0, hdiv]
      · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
          Fn2.eval, IBin.eval, ITy.read, Width.bits, h1, h2, Option.map_some, Option.some.injEq, Val.int.injEq, Nat.cast_zero]
        rw [max_eq_left (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
      · intro _ _ _ h; cases h
    have hadd1 := evW_add_64 (bas := .s) (x := 0) (y := 1) hmax (evW_const 1) (by omega)
    simp only [h4, ↓reduceIte]; exact hadd1

private theorem evalTmaOuterTagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
     u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
     u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
     r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
     r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 : SymTerm)
    (i : Nat) (hiN : i < mqaN sz.Sq cid.x) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let env := rvThreadEnv rv L cid 512
    let rO := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
      ([ .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
         .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
         .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
         .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
         .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
         .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
         .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
         .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
         .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
         .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
         .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
         .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
         .loop 1 185 12 m_t139 m_t143 th1 (
           tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
           tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
           tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
           tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
       ] ++
         tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
         tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
         tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
    List.Forall₂ matchesRawPat (tmaRawOuterPats N K i) rO.1 ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tmaOuterTagCopies N K i) rO.2 := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  set env := rvThreadEnv rv L cid 512
  have hK_lt31 : K i < 2 ^ 31 := by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 20 := by unfold N mqaN; split_ifs <;> omega
  set envI := iterListEnv env [(0, i)]
  set onCI := DlfSummary.evalCarried DLF.summary.carriedFolds envI M₀
  have hiterI : DlfSummary.evalValWith onCI true envI M₀ (.var (.iter 0)) = some (.int i) := by
    simp [DlfSummary.evalValWith, envI, iterListEnv]
  have ht6 : DlfSummary.evalValWith onCI true envI M₀ m_t6 = some (.int i) := by
    simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiterI (evW_const 1) (by omega)
  have ht114 : DlfSummary.evalValWith onCI true envI M₀ m_t114 = some (.int (i + 1 : ℕ)) :=
    evW_add_32 (bas := .s) (y := 1) ht6 (evW_const 1) (by omega)
  have ⟨_, ht116⟩ := evW_fastDiv3_cvt ht114 (by omega)
  have ht117 : DlfSummary.evalValWith onCI true envI M₀ m_t117 = some (.int (if (i + 1) % 3 = 0 then 1 else 0)) := by
    unfold m_t117 m_t116 m_t115 mkEq64; rw [evW_setp_eq_s64 (y := 0) ht116 (evW_const 0) (by omega) (by decide)]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : (i + 1) % 3 = 0 <;> simp [h] <;> omega)
  have ht119 : DlfSummary.evalValWith onCI true envI M₀ m_t119 = some (.int (if (i + 1) % 3 = 1 then 1 else 0)) := by
    unfold m_t119 m_t116 m_t115 mkEq64; rw [evW_setp_eq_s64 (y := 8) ht116 (evW_const 8) (by omega) (by decide)]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : (i + 1) % 3 = 1 <;> simp [h] <;> omega)
  have ht120 : DlfSummary.evalValWith onCI true envI M₀ m_t120 = some (.int (if (i + 1) % 3 = 2 then 1 else 0)) := by
    unfold m_t120 m_t116 m_t115 mkEq64; rw [evW_setp_eq_s64 (y := 16) ht116 (evW_const 16) (by omega) (by decide)]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h : (i + 1) % 3 = 2 <;> simp [h] <;> omega)
  have et117 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t117 =
      some (if (i + 1) % 3 = 0 then 1 else 0) := evalIntExt_of_evW ht117
  have et119 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t119 =
      some (if (i + 1) % 3 = 1 then 1 else 0) := evalIntExt_of_evW ht119
  have et120 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t120 =
      some (if (i + 1) % 3 = 2 then 1 else 0) := evalIntExt_of_evW ht120
  have hbI := envBase_rv (rv := rv) (cid := cid) (t := 512) F [(0, i)]
  have e014 := evW_t0_t1_t4 (onC := onCI) (allowR := true) (M₀ := M₀) hbI hSafe hcid
  have hmul132 := evW_mulLo_32 (bas := .s) (y := 132) hiterI (evW_const 132) (by omega)
  have hqidx : DlfSummary.evalValWith onCI true envI M₀ (mkCtaQIdx (.iter 0)) = some (.int (cid.x + i * 132 : ℕ)) :=
    evW_add_32 (bas := .s) (evW_var hbI.hcx) hmul132 (by omega)
  have hqnext := evW_add_32 (bas := .s) (y := 132) hqidx (evW_const 132) (by omega)
  have hge := evW_setp_ge_u32 hqnext e014.1 (by omega) (by omega)
  have ht121 : DlfSummary.evalValWith onCI true envI M₀ m_t121 = some (.int (if i + 1 < N then 1 else 0)) := by
    unfold m_t121; rw [evW_pnot hge]
    exact congrArg (fun z => some (Val.int z)) (by
      have hiff : ¬((sz.Sq + 1) / 2 ≤ cid.x + i * 132 + 132) ↔ i + 1 < N := by
        unfold N mqaN; split_ifs <;> omega
      by_cases h : i + 1 < N <;> simp [hiff, h])
  have et122 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t122 =
      some (if i + 1 < N ∧ (i + 1) % 3 = 0 then 1 else 0) := by
    unfold m_t122; exact evalIntExt_of_evW (evW_pand ht121 ht117)
  have et131 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t131 =
      some (if i + 1 < N ∧ (i + 1) % 3 = 1 then 1 else 0) := by
    unfold m_t131; exact evalIntExt_of_evW (evW_pand ht121 ht119)
  have et134 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀ m_t134 =
      some (if i + 1 < N ∧ (i + 1) % 3 = 2 then 1 else 0) := by
    unfold m_t134; exact evalIntExt_of_evW (evW_pand ht121 ht120)
  have ht30 : DlfSummary.evalValWith onCI true envI M₀ m_t30 = some (.int (K i : ℤ)) :=
    evW_mkKvTrips (onC := onCI) (allowR := true) F hbI hSafe hcid hiN
      (show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv])
  have ht31 : DlfSummary.evalValWith onCI true envI M₀ m_t31 = some (.int (if K i ≠ 0 then 1 else 0)) :=
    evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) hK_lt31 (by decide))
  have ht138 : DlfSummary.evalValWith onCI true envI M₀ m_t138 = some (.int (if K i < 4 ∧ 0 < K i then 1 else 0)) := by
    unfold m_t138
    have hadd := evW_add_32_mod (bas := .s) ht30 (evW_const 4294967295)
    by_cases h0 : K i = 0
    · have hm : ((K i : ℤ) + 4294967295) % 2 ^ 32 = (4294967295 : ℕ) := by rw [h0]; omega
      rw [hm] at hadd
      rw [evW_setp_lt_u32 hadd (evW_const 3) (by decide) (by decide)]
      simp [h0]
    · have hm : ((K i : ℤ) + 4294967295) % 2 ^ 32 = ((K i - 1 : ℕ) : ℤ) := by
        have h1 : (K i : ℤ) + 4294967295 = 2 ^ 32 + ((K i - 1 : ℕ) : ℤ) := by omega
        rw [h1, Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm] at hadd
      rw [evW_setp_lt_u32 hadd (evW_const 3) (by omega) (by decide)]
      exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : K i < 4 <;> simp [h0, h4] <;> omega)
  have ht139 : DlfSummary.evalValWith onCI true envI M₀ m_t139 = some (.int (if 4 ≤ K i then 1 else 0)) := by
    unfold m_t139; rw [evW_pand ht31 (evW_pnot ht138)]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [h4] <;> omega)
  have et139 := evalIntExt_of_evW ht139
  have ht140 : DlfSummary.evalValWith onCI true envI M₀ m_t140 = some (.int (K i % 4 : ℕ)) := by
    unfold m_t140
    have h := evW_and_b32 ht30 (evW_const 3) (by omega) (by decide)
    rw [nat_and_3] at h; exact h
  have ht143 : DlfSummary.evalValWith onCI true envI M₀ m_t143 =
      some (.int ((if 4 ≤ K i then K i / 4 else 1 : ℕ) : ℤ)) :=
    evW_t143 hK_lt31 ht30 ht140
  have et143 := evalIntExt_of_evW ht143
  have hc118I : DlfSummary.evalValWith onCI true envI M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
    unfold m_t146
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
      show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv], Option.bind_some]
    exact (evalCarried_both F hSafe hcid [(0, i)] i (Nat.le_of_lt hiN)).2
  have ht429 : DlfSummary.evalValWith onCI true envI M₀ m_t429 = some (.int (if 0 < K i % 4 then 1 else 0)) := by
    unfold m_t429
    rw [evW_pand ht31 (evW_pnot (evW_setp_eq_s32 (y := 0) ht140 (evW_const 0) (by omega) (by decide)))]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h0 : 0 < K i % 4 <;> simp [h0] <;> omega)
  have ht459 : DlfSummary.evalValWith onCI true envI M₀ m_t459 = some (.int (if 1 < K i % 4 then 1 else 0)) := by
    unfold m_t459
    rw [evW_pand ht429 (evW_pnot (evW_setp_eq_s32 (y := 1) ht140 (evW_const 1) (by omega) (by decide)))]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h1 : 1 < K i % 4 <;> simp [h1] <;> omega)
  have ht478 : DlfSummary.evalValWith onCI true envI M₀ m_t478 = some (.int (if 2 < K i % 4 then 1 else 0)) := by
    unfold m_t478
    rw [evW_pand ht459 (evW_pnot (evW_setp_eq_s32 (y := 2) ht140 (evW_const 2) (by omega) (by decide)))]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h2 : 2 < K i % 4 <;> simp [h2] <;> omega)
  have ht430 : 0 < K i % 4 → DlfSummary.evalValWith onCI true envI M₀ m_t430 = some (.int (K i / 4 * 4 : ℕ)) := by
    intro h0
    unfold m_t430
    have hmul4 : DlfSummary.evalValWith onCI true envI M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) m_t143 (.const 4)) =
        some (.int ((if 4 ≤ K i then K i / 4 else 1) * 4 : ℕ)) := by
      have h := evW_mulLo_32 (bas := .s) (y := 4) ht143 (evW_const 4) (by split_ifs <;> omega)
      simpa using h
    rw [evW_selp_prop ht138 (evW_const 0) hmul4]
    exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [h4, show ¬(K i < 4 ∧ 0 < K i) ↔ 4 ≤ K i ∨ K i = 0 by omega] <;> omega)
  have hrem_blk : ∀ (r : ℕ) (hr : r < 3) (gAct x slA slB w0 w1 w2 a0 a1 a2 : SymTerm) (nW nA nB nArr : Nat),
      DlfSummary.evalValWith onCI true envI M₀ gAct = some (.int (if r < K i % 4 then 1 else 0)) →
      (r < K i % 4 → DlfSummary.evalValWith onCI true envI M₀ x = some (.int (prefixSum K i + (K i / 4 * 4 + r) : ℕ))) →
      let res := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        (tmaKvBlockT nW nA nB nArr (13 + 12 * r)
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 0))
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 8))
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 16))
          (mkNotAnd1 (mkDiv3CvtData x)) slA slB w0 w1 w2 a0 a1 a2)
      List.Forall₂ matchesRawPat (if r < K i % 4 then tmaKvRawBlock K i (K i / 4 * 4 + r) else []) res.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (if r < K i % 4 then tmaKvTagCopies K i (K i / 4 * 4 + r) else []) res.2 := by
    intro r hr gAct x slA slB w0 w1 w2 a0 a1 a2 nW nA nB nArr hgAct hx
    by_cases hact : r < K i % 4
    · have hxv := hx hact
      have hgLt : prefixSum K i + (K i / 4 * 4 + r) < 4294967296 :=
        Nat.lt_trans (prefixSum_add_lt hiN (by omega : K i / 4 * 4 + r < K i)) hprefLt
      have ⟨_, hst⟩ := evW_fastDiv3_cvtData hxv hgLt
      have hmk : ∀ sv : ℕ, sv < 3 →
          DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀
            (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (sv * 8))) =
          some (if true && decide ((prefixSum K i + (K i / 4 * 4 + r)) % 3 = sv) then 1 else 0) := by
        intro sv hsv
        have he := evW_pand hgAct (evW_setp_eq_s64 (y := sv * 8) hst (evW_const (sv * 8)) (by omega) (by omega))
        unfold mkEq64; rw [evalIntExt_of_evW he]
        exact congrArg (fun z => some z) (by by_cases h : (prefixSum K i + (K i / 4 * 4 + r)) % 3 = sv <;> simp [hact, h] <;> omega)
      have hnot4 : ¬(K i / 4 * 4 + r < K i / 4 * 4) := by omega
      have hsub : K i / 4 * 4 + r - K i / 4 * 4 = r := by omega
      have hev := eval_tmaKvBlockT_tagged (env0 := env) (M₀ := M₀) (act := true)
        (s := (prefixSum K i + (K i / 4 * 4 + r)) % 3) (Nat.mod_lt _ (by decide))
        512 [21] [(0, i)]
        (hmk 0 (by decide)) (hmk 1 (by decide)) (hmk 2 (by decide))
        (sW := nW) (sA := nA) (sB := nB) (sArr := nArr) (p0 := 13 + 12 * r)
        (par := mkNotAnd1 (mkDiv3CvtData x)) (slA := slA) (slB := slB)
        (w0 := w0) (w1 := w1) (w2 := w2) (a0 := a0) (a1 := a1) (a2 := a2)
      simpa [hact, tmaKvRawBlock, tmaKvTagCopies, tmaKvTagPathW, tmaKvTagPathA, tmaKvTagPathB,
        tmaKvTagIters, hnot4, hsub] using hev
    · have hg0 : DlfSummary.evalValWith onCI true envI M₀ gAct = some (.int 0) := by
        simpa [hact] using hgAct
      have hzero : ∀ sv : ℕ,
          DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀
            (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (sv * 8))) ≠ some 1 := by
        intro sv h1
        unfold DlfSummary.evalIntExt DlfSummary.evalValExt at h1
        change (match DlfSummary.evalValWith onCI true envI M₀
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (sv * 8))) with
          | some (.int z) => some z | _ => none) = some 1 at h1
        rw [DlfSummary.evalValWith, hg0] at h1
        · cases hv2 : DlfSummary.evalValWith onCI true envI M₀ (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (sv * 8)) with
          | none => simp [hv2] at h1
          | some v2 =>
            cases v2 with
            | int z2 => simp [hv2, Fn2.evalVal, Fn2.isData, Fn2.eval] at h1
            | num _ | pair _ _ =>
              simp [hv2, Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set,
                Thread.next, Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd] at h1
        · intro _ _ _ h; cases h
      have hne0 : (DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 0)) != some 1) = true := by
        simpa [bne_iff_ne] using hzero 0
      have hne1 : (DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 8)) != some 1) = true := by
        simpa [bne_iff_ne] using hzero 1
      have hne2 : (DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce envI M₀
          (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 16)) != some 1) = true := by
        simpa [bne_iff_ne] using hzero 2
      simp [hact, tmaKvBlockT, evalItemsTaggedExtRV, show iterListEnv env [(0, i)] = envI from rfl,
        hne0, hne1, hne2]
  have hrem0 :
      let res := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        (tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2)
      List.Forall₂ matchesRawPat (if 0 < K i % 4 then tmaKvRawBlock K i (K i / 4 * 4 + 0) else []) res.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (if 0 < K i % 4 then tmaKvTagCopies K i (K i / 4 * 4 + 0) else []) res.2 :=
    hrem_blk 0 (by decide) m_t429 m_t431 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 314 325 329 331 ht429 (fun h0 => by
      unfold m_t431
      have h := evW_add_32 (bas := .s) (ht430 h0) hc118I (by have := Nat.lt_trans (prefixSum_add_lt hiN (by omega : K i / 4 * 4 < K i)) hprefLt; omega)
      simpa [Nat.add_comm] using h)
  have hrem1 :
      let res := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        (tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2)
      List.Forall₂ matchesRawPat (if 1 < K i % 4 then tmaKvRawBlock K i (K i / 4 * 4 + 1) else []) res.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (if 1 < K i % 4 then tmaKvTagCopies K i (K i / 4 * 4 + 1) else []) res.2 :=
    hrem_blk 1 (by decide) m_t459 m_t460 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 346 355 359 360 ht459 (fun h1 => by
      unfold m_t460
      have ha1 := evW_add_32 (bas := .s) (y := 1) (ht430 (by omega)) (evW_const 1) (by omega)
      have h := evW_add_32 (bas := .s) ha1 hc118I (by have := Nat.lt_trans (prefixSum_add_lt hiN (by omega : K i / 4 * 4 + 1 < K i)) hprefLt; omega)
      simpa [Nat.add_comm] using h)
  have hrem2 :
      let res := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        (tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
      List.Forall₂ matchesRawPat (if 2 < K i % 4 then tmaKvRawBlock K i (K i / 4 * 4 + 2) else []) res.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (if 2 < K i % 4 then tmaKvTagCopies K i (K i / 4 * 4 + 2) else []) res.2 :=
    hrem_blk 2 (by decide) m_t478 m_t479 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 376 387 391 393 ht478 (fun h2 => by
      unfold m_t479
      have ha2 := evW_add_32 (bas := .s) (y := 2) (ht430 (by omega)) (evW_const 2) (by omega)
      have h := evW_add_32 (bas := .s) ha2 hc118I (by have := Nat.lt_trans (prefixSum_add_lt hiN (by omega : K i / 4 * 4 + 2 < K i)) hprefLt; omega)
      simpa [Nat.add_comm] using h)
  -- Split prefix (12 ops) ++ [.loop 1 ...] ++ rem0 ++ rem1 ++ rem2
  have hsplit_o :
      ([ .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
         .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
         .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
         .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
         .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
         .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
         .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
         .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
         .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
         .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
         .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
         .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
         .loop 1 185 12 m_t139 m_t143 th1 (
           tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
           tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
           tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
           tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
       ] ++
         tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
         tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
         tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2) =
      [ .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
        .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
        .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
        .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
        .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
        .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
        .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
        .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
        .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
        .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
        .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
        .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2 ] ++
      [ .loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2) ] ++
      tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
      tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
      tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 := by
    simp [List.append_assoc]
  have hpfxQ :
      let rP := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        [ .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
          .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
          .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
          .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
          .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
          .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
          .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
          .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
          .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
          .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
          .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
          .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2 ]
      List.Forall₂ matchesRawPat
        ([(.waitParity ⟨512, [21, (i + 1) % 3], [(0, i)], false⟩ (oQEmpty ((i + 1) % 3)), false)] ++
         (if i + 1 < N then [(.other, false), (.other, false), (.other, false)] else [])) rP.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat)
        (if i + 1 < N then
          [ [.other, .contrib ⟨512, [21, 3 + (i + 1) % 3], [(0, i)], true⟩ (oQFull ((i + 1) % 3))],
            [.other, .contrib ⟨512, [21, 6 + (i + 1) % 3], [(0, i)], true⟩ (oQFull ((i + 1) % 3))] ]
         else []) rP.2 := by
    have hj3 : (i + 1) % 3 = 0 ∨ (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 := by omega
    by_cases hlt : i + 1 < N
    · rcases hj3 with h | h | h <;>
        simp [evalItemsTaggedExtRV, show iterListEnv env [(0, i)] = envI from rfl,
          et117, et119, et120, et122, et131, et134, hlt, h, oQEmpty, oQFull, matchesRawPat, matchesPat]
    · rcases hj3 with h | h | h <;>
        simp [evalItemsTaggedExtRV, show iterListEnv env [(0, i)] = envI from rfl,
          et117, et119, et120, et122, et131, et134, hlt, h, oQEmpty, oQFull, matchesRawPat, matchesPat]
  have h4x_loop :
      let r4 := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [21] [(0, i)]
        [.loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)]
      List.Forall₂ matchesRawPat
        ((List.range (K i / 4)).flatMap fun q =>
          tmaKvRawBlock K i (4 * q) ++ tmaKvRawBlock K i (4 * q + 1) ++
          tmaKvRawBlock K i (4 * q + 2) ++ tmaKvRawBlock K i (4 * q + 3)) r4.1 ∧
      List.Forall₂ (List.Forall₂ matchesPat)
        ((List.range (K i / 4)).flatMap fun q =>
          tmaKvTagCopies K i (4 * q) ++ tmaKvTagCopies K i (4 * q + 1) ++
          tmaKvTagCopies K i (4 * q + 2) ++ tmaKvTagCopies K i (4 * q + 3)) r4.2 := by
    dsimp only
    rw [evalItemsTaggedExtRV_loop]
    simp only [show iterListEnv env [(0, i)] = envI from rfl, et139, List.append_nil]
    by_cases h4 : 4 ≤ K i
    · simp only [h4, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et143, Option.getD_some,
        Int.toNat_natCast, List.cons_append, List.nil_append]
      have hf := evalItemsTaggedExtRV_loop_foldl_forall₂ DLF.summary.carriedFolds DLF.summary.hasIntReduce
        512 env M₀ [21, 12] 1 [(0, i)] _
        (fun q => tmaKvRawBlock K i (4 * q) ++ tmaKvRawBlock K i (4 * q + 1) ++
                  tmaKvRawBlock K i (4 * q + 2) ++ tmaKvRawBlock K i (4 * q + 3))
        (fun q => tmaKvTagCopies K i (4 * q) ++ tmaKvTagCopies K i (4 * q + 1) ++
                  tmaKvTagCopies K i (4 * q + 2) ++ tmaKvTagCopies K i (4 * q + 3))
        (List.range (K i / 4))
        (evalTma4xTagged_match F hSafe hcid i hiN
          u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
          u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
        [] [] [] [] List.Forall₂.nil List.Forall₂.nil
      simp only [List.nil_append] at hf
      exact hf
    · have h0 : K i / 4 = 0 := by omega
      simp [h4, h0]
  dsimp only
  rw [hsplit_o, evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append,
    evalItemsTaggedExtRV_append, evalItemsTaggedExtRV_append]
  unfold tmaRawOuterPats tmaOuterTagCopies
  rw [← flatMap_range_div4_mod4 (tmaKvRawBlock K i) (K i),
      ← flatMap_range_div4_mod4 (tmaKvTagCopies K i) (K i)]
  have h1 := forall₂_append (forall₂_append (forall₂_append (forall₂_append hpfxQ.1 h4x_loop.1) hrem0.1) hrem1.1) hrem2.1
  have h2 := forall₂_append (forall₂_append (forall₂_append (forall₂_append hpfxQ.2 h4x_loop.2) hrem0.2) hrem1.2) hrem2.2
  simpa only [List.append_assoc, Nat.add_zero] using And.intro h1 h2

private theorem evalTmaLeaderTagged_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    (∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512]? = some xs ∧
      List.Forall₂ matchesPat (tmaTagProg N K) xs) ∧
    List.Forall₂ (List.Forall₂ matchesPat) (tmaAllTagCopies N K)
      ((List.range 640).flatMap fun t =>
        match DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
        | none => []
        | some g => (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
            (rvThreadEnv rv L cid t) M₀ [] [] g.items).2) := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  obtain ⟨th0, th1, nWQ0, nWQ1, nWQ2, nQ0, nQ1, nQ2,
      u0w0, u0w1, u0w2, u0a0, u0a1, u0a2, u1w0, u1w1, u1w2, u1a0, u1a1, u1a2,
      u2w0, u2w1, u2w2, u2a0, u2a1, u2a2, u3w0, u3w1, u3w2, u3a0, u3a1, u3a2,
      r0w0, r0w1, r0w2, r0a0, r0a1, r0a2, r1w0, r1w1, r1w2, r1a0, r1a1, r1a2,
      r2w0, r2w1, r2w2, r2a0, r2a1, r2a2, hitems⟩ := group_items_match 4 (by decide)
  set env := rvThreadEnv rv L cid 512
  have ec1_0 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (.const 1) = some 1 :=
    evalIntExt_of_evW rfl
  have e014 := evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀) (allowR := true) (M₀ := M₀)
    (by simpa [iterListEnv_nil] using envBase_rv (rv := rv) (cid := cid) (t := 512) F []) hSafe hcid
  have et1 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ m_t1 =
      some (if 0 < N then 1 else 0) := evalIntExt_of_evW e014.2.1
  have et4 : 0 < N → DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ m_t4 = some (N : ℤ) :=
    fun h => evalIntExt_of_evW (e014.2.2 h)
  have h512_both :
      let r := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
        (DLF.summary.groups[4]'(by decide)).items
      List.Forall₂ matchesPat (tmaTagProg N K) (DlfSummary.numberRawActsTagged r.1).1 ∧
      List.Forall₂ (List.Forall₂ matchesPat) (tmaAllTagCopies N K) r.2 := by
    rw [hitems]
    have hsplit : tmaLeaderItemsT th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
          u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
          u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
          r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
          r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 =
        [ .op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
          .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
          .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
          .op 71 15 (.const 1) (.barSyncAt 0 640) (.const 0),
          .op 83 16 (.const 1) (.warpCollective 9 4294967295) (.const 0),
          .op 95 17 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
          .op 99 18 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
          .op 101 19 m_t1 (.mbarArrive 152064 (.const 1) (.const 16896)) (.const 0),
          .op 103 20 (.const 1) (.warpCollective 9 4294967295) (.const 0) ] ++
        [ .loop 0 118 21 m_t1 m_t4 th0 ([
            .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
            .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
            .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
            .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
            .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
            .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
            .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
            .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
            .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
            .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
            .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
            .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
            .loop 1 185 12 m_t139 m_t143 th1 (
              tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
              tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
              tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
              tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
          ] ++
            tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
            tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
            tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2) ] := rfl
    dsimp only
    rw [hsplit, evalItemsTaggedExtRV_append]
    set rpfx : List (TagActPat × Bool) :=
      [(.other, true), (.other, true), (.other, true), (.other, false), (.other, false), (.other, true)] ++
      (if 0 < N then [(.other, false), (.other, false), (.other, false)] else []) ++
      [(.other, true)]
    have hpfx :
        let rP := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
          [ .op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
            .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
            .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
            .op 71 15 (.const 1) (.barSyncAt 0 640) (.const 0),
            .op 83 16 (.const 1) (.warpCollective 9 4294967295) (.const 0),
            .op 95 17 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
            .op 99 18 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
            .op 101 19 m_t1 (.mbarArrive 152064 (.const 1) (.const 16896)) (.const 0),
            .op 103 20 (.const 1) (.warpCollective 9 4294967295) (.const 0) ]
        List.Forall₂ matchesRawPat rpfx rP.1 ∧
        List.Forall₂ (List.Forall₂ matchesPat)
          (if 0 < N then
            [ [.other, .contrib ⟨512, [17], [], true⟩ (oQFull 0)],
              [.other, .contrib ⟨512, [18], [], true⟩ (oQFull 0)] ]
           else []) rP.2 := by
      by_cases hN0 : 0 < N <;>
        simp [rpfx, evalItemsTaggedExtRV, iterListEnv_nil, ec1_0, et1, hN0, ifwb_9, ifwb_10,
          oQFull, matchesRawPat, matchesPat]
    have hloop :
        let rL := evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
          [ .loop 0 118 21 m_t1 m_t4 th0 ([
              .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
              .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
              .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
              .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
              .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
              .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
              .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
              .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
              .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
              .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
              .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
              .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
              .loop 1 185 12 m_t139 m_t143 th1 (
                tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
                tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
                tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
                tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
            ] ++
              tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
              tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
              tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2) ]
        List.Forall₂ matchesRawPat ((List.range N).flatMap (tmaRawOuterPats N K)) rL.1 ∧
        List.Forall₂ (List.Forall₂ matchesPat) ((List.range N).flatMap (tmaOuterTagCopies N K)) rL.2 := by
      dsimp only
      rw [evalItemsTaggedExtRV_loop]
      simp only [iterListEnv_nil, et1, List.append_nil]
      by_cases hN0 : 0 < N
      · simp only [hN0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et4 hN0, Option.getD_some,
          Int.toNat_natCast, List.nil_append]
        have hf := evalItemsTaggedExtRV_loop_foldl_forall₂ DLF.summary.carriedFolds DLF.summary.hasIntReduce
          512 env M₀ [21] 0 [] _ (tmaRawOuterPats N K) (tmaOuterTagCopies N K) (List.range N)
          (fun i hi => evalTmaOuterTagged_match F hSafe hcid th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
            u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
            u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
            r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
            r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 i (List.mem_range.mp hi))
          [] [] [] [] List.Forall₂.nil List.Forall₂.nil
        simp only [List.nil_append] at hf
        exact hf
      · have hNz : N = 0 := by omega
        simp [hN0, hNz]
    constructor
    · have hexp : (rpfx ++ (List.range N).flatMap (tmaRawOuterPats N K)).flatMap expandRawPat = tmaTagProg N K := by
        rw [List.flatMap_append, flatMap_flatMap_eq]
        unfold tmaTagProg
        congr 1
        · by_cases hN0 : 0 < N <;> simp [rpfx, hN0, expandRawPat]
        · apply List.flatMap_congr; intro i _; exact tmaRawOuterPats_expand N K i
      rw [← hexp]
      exact numberRawActsTagged_forall₂ (forall₂_append hpfx.1 hloop.1)
    · exact forall₂_append hpfx.2 hloop.2
  constructor
  · have hfind512 : DLF.summary.groups.find? (fun g => g.threads.contains 512) =
        some (DLF.summary.groups[4]'(by decide)) := by
      simpa using summary_groups_find 512 (by decide)
    have hget : (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512]? =
        some (DlfSummary.numberRawActsTagged
          (evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
            (DLF.summary.groups[4]'(by decide)).items).1).1 := by
      rw [drf_sync_eq]; unfold DlfSummary.allEvaluatedThreadsTaggedRV
      have hntid : DLF.summary.ntid = 640 := rfl
      rw [hntid, toArray_getElem?, List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem?_map, List.getElem?_range (by decide : 512 < 640), Option.map_some, hfind512]; rfl
    exact ⟨_, hget, h512_both.1⟩
  · have hflat : ((List.range 640).flatMap fun t =>
        match DRF.summary.sync.groups.find? (fun g => g.threads.contains t) with
        | none => []
        | some g => (evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce t
            (rvThreadEnv rv L cid t) M₀ [] [] g.items).2) =
        (evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
          (DLF.summary.groups[4]'(by decide)).items).2 := by
      rw [drf_sync_eq]
      have hcongr : (List.range 640).flatMap (fun t =>
          match DLF.summary.groups.find? (fun g => g.threads.contains t) with
          | none => []
          | some g => (evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce t
              (rvThreadEnv rv L cid t) M₀ [] [] g.items).2) =
          (List.range 640).flatMap (fun t =>
            if t = 512 then
              (evalItemsTaggedExtRV DLF.summary.carriedFolds DLF.summary.hasIntReduce 512 env M₀ [] []
                (DLF.summary.groups[4]'(by decide)).items).2
            else []) := by
        apply List.flatMap_congr
        intro t ht
        have ht640 : t < 640 := List.mem_range.mp ht
        rw [summary_groups_find t ht640]
        by_cases h512 : t = 512
        · subst h512; simp [env]
        · simp only [h512, ↓reduceIte]
          apply evalItemsTaggedExtRV_copies_nil_of_noCopy
          by_cases h0 : t < 128
          · simp only [h0, ↓reduceIte]
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hi⟩ := group_items_match 0 (by decide)
            rw [hi]; simp only [mathItemsT, noCopyItems, noCopyOp, Bool.and_self]
          · by_cases h1 : t < 256
            · simp only [h0, h1, ↓reduceIte]
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hi⟩ := group_items_match 1 (by decide)
              rw [hi]; simp only [mathItemsT, noCopyItems, noCopyOp, Bool.and_self]
            · by_cases h2 : t < 384
              · simp only [h0, h1, h2, ↓reduceIte]
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hi⟩ := group_items_match 2 (by decide)
                rw [hi]; simp only [mathItemsT, noCopyItems, noCopyOp, Bool.and_self]
              · by_cases h3 : t < 512
                · simp only [h0, h1, h2, h3, ↓reduceIte]
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hi⟩ := group_items_match 3 (by decide)
                  rw [hi]; simp only [mathItemsT, noCopyItems, noCopyOp, Bool.and_self]
                · by_cases h5 : t < 544
                  · simp only [h0, h1, h2, h3, h512, h5, ↓reduceIte]
                    rw [group_items_match 5 (by decide)]; simp only [tma0FollowItemsT, noCopyItems, noCopyOp, Bool.and_self]
                  · simp only [h0, h1, h2, h3, h512, h5, ↓reduceIte]
                    rw [group_items_match 6 (by decide)]; simp only [tmaOtherItemsT, noCopyItems, noCopyOp, Bool.and_self]
      rw [hcongr, flatMap_range640_tma512]
    rw [hflat]
    exact h512_both.2

/-! ### Clean Event Lookup Corollaries under Transported `mqa2Plan` -/

private theorem mqa2Plan_num_of_getElem? {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t pos : Nat} {h' : t < (allThreadsR N K slots).size} {a : SyncAct} {z : ℤ} {rk : Nat}
    (hg : ((allThreadsR N K slots)[t]'h')[pos]? = some (a, z, rk)) :
    (mqa2Plan N K slots).num (⟨t, h'⟩, pos) = z := by
  simp only [mqa2Plan, hg]

private theorem mqa2Plan_num_math (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    {t i : Nat} (ht : t < 512) (hi : i < N) :
    let base := 6 + ((List.range i).map (fun m => (mathTagOuter K t m).length)).sum
    (∀ h' : t < (allThreadsR N K slots).size,
      (mqa2Plan N K slots).num (⟨t, h'⟩, base) = ((i / 3 : Nat) : ℤ)) ∧
    (∀ h' : t < (allThreadsR N K slots).size,
      (mqa2Plan N K slots).num (⟨t, h'⟩, base + 1 + 20 * K i) = ((i / 3 : Nat) : ℤ)) ∧
    (∀ k < K i,
      let g := prefixSum K i + k
      (∀ h' : t < (allThreadsR N K slots).size,
        (mqa2Plan N K slots).num (⟨t, h'⟩, base + 1 + 20 * k) = ((g / 3 : Nat) : ℤ)) ∧
      (∀ h' : t < (allThreadsR N K slots).size,
        (mqa2Plan N K slots).num (⟨t, h'⟩, base + 1 + 20 * k + 3) = ((g / 3 : Nat) : ℤ))) := by
  dsimp only
  set base := 6 + ((List.range i).map (fun m => (mathTagOuter K t m).length)).sum
  have hsum_eq : ((List.range i).map (fun m => (mathTagOuter K t m).length)).sum =
      ((List.range i).map (fun m => (mathOuter K (t / 128) (t / 32) m).length)).sum :=
    flatMap_range_sum_eq i _ _ (fun m _ => mathTagOuter_len K (t / 128) (t / 32) t m)
  have hcta : ∀ h' : t < (allThreadsR N K slots).size,
      (allThreadsR N K slots)[t]'h' = mathProg N K (t / 128) (t / 32) := by
    intro h'; rw [allThreadsR_cta (show t < 640 by omega)]; simp [ctaProgR, ht]
  have hpfx_len : (mkWarpSync (t / 32) 0 20 ++ mkBar0 ++ mkWarpSync (t / 32) 1 60).length = 6 := rfl
  have hprog_eq : mathProg N K (t / 128) (t / 32) =
      (mkWarpSync (t / 32) 0 20 ++ mkBar0 ++ mkWarpSync (t / 32) 1 60) ++
      (List.range N).flatMap (mathOuter K (t / 128) (t / 32)) := by
    simp [mathProg, List.append_assoc]
  have hlenI_R : ((List.range (K i)).flatMap (mathInner K (t / 128) (t / 32) i)).length = 20 * K i := by
    rw [List.length_flatMap, flatMap_range_const_sum (K i) 20 _ (fun _ _ => mathInner_len K _ _ _ _)]
  have hR_at : ∀ j < 2 + 20 * K i, ∀ h' : t < (allThreadsR N K slots).size,
      ((allThreadsR N K slots)[t]'h')[base + j]? = (mathOuter K (t / 128) (t / 32) i)[j]? := by
    intro j hj h'
    rw [hcta h', hprog_eq, List.getElem?_append_right (by omega), hpfx_len,
      show base + j - 6 = ((List.range i).map (fun m => (mathTagOuter K t m).length)).sum + j by omega, hsum_eq]
    exact flatMap_range_getElem?_at N (mathOuter K (t / 128) (t / 32)) hi (by rw [mathOuter_len]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h'; apply mqa2Plan_num_of_getElem?
    have hR := hR_at 0 (by omega) h'; rw [Nat.add_zero] at hR; rw [hR]; simp [mathOuter]; exact ⟨rfl, rfl⟩
  · intro h'; apply mqa2Plan_num_of_getElem?
    have hR := hR_at (1 + 20 * K i) (by omega) h'
    rw [show base + (1 + 20 * K i) = base + 1 + 20 * K i by omega] at hR
    rw [hR]; unfold mathOuter
    rw [List.getElem?_append_right (by simp [hlenI_R]), List.length_append, List.length_singleton, hlenI_R, Nat.sub_self]; rfl
  · intro k hk
    have hsum_k_R : ((List.range k).map (fun m => (mathInner K (t / 128) (t / 32) i m).length)).sum = 20 * k :=
      flatMap_range_const_sum k 20 _ (fun _ _ => mathInner_len K _ _ _ _)
    refine ⟨?_, ?_⟩
    · intro h'; apply mqa2Plan_num_of_getElem?
      have hR := hR_at (1 + 20 * k) (by omega) h'
      rw [show base + (1 + 20 * k) = base + 1 + 20 * k by omega] at hR
      rw [hR]; unfold mathOuter
      rw [List.getElem?_append_left (by simp [hlenI_R]; omega), List.getElem?_append_right (by simp),
        List.length_singleton, Nat.add_sub_cancel_left]
      have h1 := flatMap_range_getElem?_at (K i) (mathInner K (t / 128) (t / 32) i) hk (j := 0) (by rw [mathInner_len]; decide)
      rw [hsum_k_R, Nat.add_zero] at h1; rw [h1]; rfl
    · intro h'; apply mqa2Plan_num_of_getElem?
      have hR := hR_at (1 + 20 * k + 3) (by omega) h'
      rw [show base + (1 + 20 * k + 3) = base + 1 + 20 * k + 3 by omega] at hR
      rw [hR]; unfold mathOuter
      rw [List.getElem?_append_left (by simp [hlenI_R]; omega), List.getElem?_append_right (by simp),
        List.length_singleton, show 1 + 20 * k + 3 - 1 = 20 * k + 3 by omega]
      have h1 := flatMap_range_getElem?_at (K i) (mathInner K (t / 128) (t / 32) i) hk (j := 3) (by rw [mathInner_len]; decide)
      rw [hsum_k_R] at h1; rw [h1]; rfl

private theorem mqa2Plan_num_tma (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    {i : Nat} (hi : i < N) :
    let base := 15 + ((List.range i).map (fun m => (tmaTagOuter N K m).length)).sum
    let qOff := 1 + if i + 1 < N then 3 else 0
    (∀ h' : 512 < (allThreadsR N K slots).size,
      (mqa2Plan N K slots).num (⟨512, h'⟩, base) = (((i + 1) / 3 : Nat) : ℤ) - 1) ∧
    (∀ k < K i, ∀ h' : 512 < (allThreadsR N K slots).size,
      (mqa2Plan N K slots).num (⟨512, h'⟩, base + (qOff + 4 * k)) = (((prefixSum K i + k) / 3 : Nat) : ℤ) - 1) := by
  dsimp only
  have hN0 : 0 < N := by omega
  set base := 15 + ((List.range i).map (fun m => (tmaTagOuter N K m).length)).sum
  set qOff := 1 + if i + 1 < N then 3 else 0
  have hsum_eq : ((List.range i).map (fun m => (tmaTagOuter N K m).length)).sum =
      ((List.range i).map (fun m => (tmaOuter N K slots m).length)).sum :=
    flatMap_range_sum_eq i _ _ (fun m _ => tmaTagOuter_len N K slots m)
  have hcta : ∀ h' : 512 < (allThreadsR N K slots).size,
      (allThreadsR N K slots)[512]'h' = tmaLeaderProg N K slots := by
    intro h'; rw [allThreadsR_cta (by decide : 512 < 640)]; simp [ctaProgR]
  let pfxR : List RAct :=
    mkWarpSync 16 0 10 ++ mkWarpSync 16 1 20 ++ mkWarpSync 16 2 30 ++ mkBar0 ++ mkWarpSync 16 3 60 ++
    [(.contrib (oCopySlot slots.q0A) 1, 0, 70), (.contrib (oCopySlot slots.q0B) 1, 0, 71), (.contrib (oQFull 0) 1, 0, 72)] ++
    mkWarpSync 16 4 80
  have hpfxR_len : pfxR.length = 15 := rfl
  have hprog_eq : tmaLeaderProg N K slots = pfxR ++ (List.range N).flatMap (tmaOuter N K slots) := by
    simp [tmaLeaderProg, pfxR, hN0, List.append_assoc]
  have hR_at : ∀ j < (tmaTagOuter N K i).length, ∀ h' : 512 < (allThreadsR N K slots).size,
      ((allThreadsR N K slots)[512]'h')[base + j]? = (tmaOuter N K slots i)[j]? := by
    intro j hj h'
    rw [hcta h', hprog_eq, List.getElem?_append_right (by omega), hpfxR_len,
      show base + j - 15 = ((List.range i).map (fun m => (tmaTagOuter N K m).length)).sum + j by omega, hsum_eq]
    exact flatMap_range_getElem?_at N (tmaOuter N K slots) hi (by rw [← tmaTagOuter_len]; exact hj)
  refine ⟨?_, ?_⟩
  · intro h'; apply mqa2Plan_num_of_getElem?
    have hR := hR_at 0 (by unfold tmaTagOuter; simp) h'; rw [Nat.add_zero] at hR; rw [hR]; simp [tmaOuter]; exact ⟨rfl, rfl⟩
  · intro k hk h'; apply mqa2Plan_num_of_getElem?
    have hlen_kv_tag : ((List.range (K i)).flatMap (tmaKvTagBlock K i)).length = 4 * K i := by
      rw [List.length_flatMap, flatMap_range_const_sum (K i) 4 _ (fun _ _ => rfl)]
    have hj : qOff + 4 * k < (tmaTagOuter N K i).length := by
      unfold tmaTagOuter; dsimp only [qOff]; by_cases hlt : i + 1 < N <;> simp [hlt, hlen_kv_tag] <;> omega
    have hR := hR_at (qOff + 4 * k) hj h'
    rw [hR]; unfold tmaOuter
    have hsum_k_R : ((List.range k).map (fun m => (tmaInner K slots i m).length)).sum = 4 * k :=
      flatMap_range_const_sum k 4 _ (fun _ _ => rfl)
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; dsimp only [qOff]; by_cases hlt : i + 1 < N <;> simp [hlt])]
    have hsub : qOff + 4 * k - (([(.waitParity (oQEmpty ((i + 1) % 3)) (parNat ((((i + 1) / 3 : Nat) : ℤ) - 1)), ((((i + 1) / 3 : Nat) : ℤ) - 1), outerRank K i + 10)] : List RAct) ++
        (if i + 1 < N then ([(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
          (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
          (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)] : List RAct) else [])).length = 4 * k := by
      dsimp only [qOff]; by_cases hlt : i + 1 < N <;> simp [hlt]
    rw [hsub]
    have h1 := flatMap_range_getElem?_at (K i) (tmaInner K slots i) hk (j := 0) (by simp [tmaInner])
    rw [hsum_k_R, Nat.add_zero] at h1; rw [h1]; rfl

private theorem mqa2Plan_num_copy (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (∀ (hN0 : 0 < N) (isW : Bool) (h' : 640 + (if isW then 1 else 0) < (allThreadsR N K slots).size),
      (mqa2Plan N K slots).num (⟨640 + (if isW then 1 else 0), h'⟩, 1) = 0) ∧
    (∀ (i : Nat) (hi1 : i + 1 < N) (isW : Bool),
      let cIdx := 2 + (((List.range i).map (fun m => (tmaOuterTagCopies N K m).length)).sum + (if isW then 1 else 0))
      ∀ h' : 640 + cIdx < (allThreadsR N K slots).size,
        (mqa2Plan N K slots).num (⟨640 + cIdx, h'⟩, 1) = (((i + 1) / 3 : Nat) : ℤ)) ∧
    (∀ (i : Nat) (hiN : i < N) (k : Nat) (hk : k < K i) (isS : Bool),
      let qOff := if i + 1 < N then 2 else 0
      let bOff := if isS then 1 else 0
      let cIdx := 2 + (((List.range i).map (fun m => (tmaOuterTagCopies N K m).length)).sum + (qOff + 2 * k + bOff))
      ∀ h' : 640 + cIdx < (allThreadsR N K slots).size,
        (mqa2Plan N K slots).num (⟨640 + cIdx, h'⟩, 1) = (((prefixSum K i + k) / 3 : Nat) : ℤ)) := by
  have hR_at : ∀ cIdx (h' : 640 + cIdx < (allThreadsR N K slots).size),
      ((allThreadsR N K slots)[640 + cIdx]'h') = (allCopies N K slots)[cIdx]'(by
        unfold allThreadsR at h'; simp at h'; omega) := by
    intro cIdx h'; unfold allThreadsR at h' ⊢
    simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ 640 + cIdx by simp)]
  refine ⟨?_, ?_, ?_⟩
  · intro hN0 isW h'; cases isW <;> (apply mqa2Plan_num_of_getElem?; rw [hR_at _ h']; unfold allCopies; simp [hN0]; exact ⟨rfl, rfl⟩)
  · intro i hi1 isW cIdx h'
    have hN0 : 0 < N := by omega
    have hiN : i < N := by omega
    let off := if isW then 1 else 0
    have hsum_eq : ((List.range i).map (fun m => (tmaOuterTagCopies N K m).length)).sum =
        ((List.range i).map (fun m => (outerCopies N K slots m).length)).sum :=
      flatMap_range_sum_eq i _ _ (fun m _ => tmaOuterTagCopies_len N K slots m)
    have hj : off < (tmaOuterTagCopies N K i).length := by
      unfold tmaOuterTagCopies; dsimp only [off]; cases isW <;> simp [hi1]
    have hgetC : (allCopies N K slots)[cIdx]? = (outerCopies N K slots i)[off]? := by
      unfold allCopies; simp only [hN0, ↓reduceIte, cIdx, off]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left, hsum_eq,
        flatMap_range_getElem?_at N (outerCopies N K slots) hiN (by rw [← tmaOuterTagCopies_len]; exact hj)]
    have hltC : cIdx < (allCopies N K slots).length := by unfold allThreadsR at h'; simp at h'; omega
    have hgetE : (allCopies N K slots)[cIdx]'hltC = (outerCopies N K slots i)[off]'(by rw [← tmaOuterTagCopies_len]; exact hj) := by
      rw [List.getElem?_eq_getElem hltC, List.getElem?_eq_getElem (by rw [← tmaOuterTagCopies_len]; exact hj)] at hgetC
      exact Option.some.inj hgetC
    have hR := (hR_at cIdx h').trans hgetE
    cases isW <;> (apply mqa2Plan_num_of_getElem?; rw [hR]; unfold outerCopies; simp [off, hi1]; exact ⟨rfl, rfl⟩)
  · intro i hiN k hk isS qOff bOff cIdx h'
    have hN0 : 0 < N := by omega
    let innerOff := qOff + 2 * k + bOff
    have hsum_eq : ((List.range i).map (fun m => (tmaOuterTagCopies N K m).length)).sum =
        ((List.range i).map (fun m => (outerCopies N K slots m).length)).sum :=
      flatMap_range_sum_eq i _ _ (fun m _ => tmaOuterTagCopies_len N K slots m)
    have hsum_k_R : ((List.range k).map (fun m => (kvCopies K slots i m).length)).sum = 2 * k :=
      flatMap_range_const_sum k 2 _ (fun _ _ => rfl)
    have hlen_kv_tag : ((List.range (K i)).flatMap (tmaKvTagCopies K i)).length = 2 * K i := by
      rw [List.length_flatMap, flatMap_range_const_sum (K i) 2 _ (fun _ _ => rfl)]
    have hj : innerOff < (tmaOuterTagCopies N K i).length := by
      unfold tmaOuterTagCopies; dsimp only [innerOff, qOff, bOff]
      by_cases hlt : i + 1 < N <;> cases isS <;> simp [hlt, hlen_kv_tag] <;> omega
    have hgetC : (allCopies N K slots)[cIdx]? = (outerCopies N K slots i)[innerOff]? := by
      unfold allCopies; simp only [hN0, ↓reduceIte, cIdx, innerOff]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left, hsum_eq,
        flatMap_range_getElem?_at N (outerCopies N K slots) hiN (by rw [← tmaOuterTagCopies_len]; exact hj)]
    have hltC : cIdx < (allCopies N K slots).length := by unfold allThreadsR at h'; simp at h'; omega
    have hgetE : (allCopies N K slots)[cIdx]'hltC = (outerCopies N K slots i)[innerOff]'(by rw [← tmaOuterTagCopies_len]; exact hj) := by
      rw [List.getElem?_eq_getElem hltC, List.getElem?_eq_getElem (by rw [← tmaOuterTagCopies_len]; exact hj)] at hgetC
      exact Option.some.inj hgetC
    have hgetI : (outerCopies N K slots i)[innerOff]? = (kvCopies K slots i k)[bOff]? := by
      unfold outerCopies
      have hlp : (if i + 1 < N then
        ([ [(.waitParity (oCopySlot (slots.qA i)) 0, 0, outerRank K i + 23),
            (.contrib (oQFull ((i + 1) % 3)) 16384, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 25)],
           [(.waitParity (oCopySlot (slots.qB i)) 0, 0, outerRank K i + 24),
            (.contrib (oQFull ((i + 1) % 3)) 512, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 26)] ] : List (List RAct))
        else []).length = qOff := by dsimp only [qOff]; by_cases hlt : i + 1 < N <;> simp [hlt]
      rw [List.getElem?_append_right (by dsimp only [innerOff]; omega), hlp,
        show innerOff - qOff = 2 * k + bOff by dsimp only [innerOff]; omega]
      have h1 := flatMap_range_getElem?_at (K i) (kvCopies K slots i) hk (j := bOff) (by cases isS <;> simp [bOff, kvCopies])
      rw [hsum_k_R] at h1; exact h1
    have hgetE2 : (outerCopies N K slots i)[innerOff]'(by rw [← tmaOuterTagCopies_len]; exact hj) =
        (kvCopies K slots i k)[bOff]'(by cases isS <;> simp [bOff, kvCopies]) := by
      rw [List.getElem?_eq_getElem (by rw [← tmaOuterTagCopies_len]; exact hj),
          List.getElem?_eq_getElem (by cases isS <;> simp [bOff, kvCopies])] at hgetI
      exact Option.some.inj hgetI
    have hR := ((hR_at cIdx h').trans hgetE).trans hgetE2
    cases isS <;> (apply mqa2Plan_num_of_getElem?; rw [hR]; unfold kvCopies; simp [bOff]; exact ⟨rfl, rfl⟩)

private theorem lookup_math_events {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (hK : ∀ j < mqaN sz.Sq cid.x, mqaK inp cid.x j < 4294967296)
    {nT : Nat}
    (hT_size : nT =
      (allThreadsR (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).size)
    {t i : Nat} (ht : t < 512) (hi : i < mqaN sz.Sq cid.x) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let slots := mkMqaSlots N K hK
    let P : SyncPlan nT :=
      { num := fun e => (mqa2Plan N K slots).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqa2Plan N K slots).phases }
    let base := 6 + ((List.range i).map (fun m => (mathTagOuter K t m).length)).sum
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[t]? = some xs ∧
      (∃ p n, xs[base]? = some (⟨t, [3, i % 3], [(0, i)], false⟩, .waitParity (oQFull (i % 3)) p, n) ∧
        ∀ h, P.num (⟨t, h⟩, base) = ((i / 3 : Nat) : ℤ)) ∧
      (∃ a n, xs[base + 1 + 20 * K i]? = some (⟨t, [3, 4 + i % 3], [(0, i)], false⟩, .contrib (oQEmpty (i % 3)) a, n) ∧
        ∀ h, P.num (⟨t, h⟩, base + 1 + 20 * K i) = ((i / 3 : Nat) : ℤ)) ∧
      (∀ k < K i,
        let g := prefixSum K i + k
        (∃ p n, xs[base + 1 + 20 * k]? = some (⟨t, [3, 3, g % 3], [(1, k), (0, i)], false⟩, .waitParity (oKVFull (g % 3)) p, n) ∧
          ∀ h, P.num (⟨t, h⟩, base + 1 + 20 * k) = ((g / 3 : Nat) : ℤ)) ∧
        (∃ a n, xs[base + 1 + 20 * k + 3]? = some (⟨t, [3, 3, 15 + g % 3], [(1, k), (0, i)], false⟩, .contrib (oKVEmpty (g % 3)) a, n) ∧
          ∀ h, P.num (⟨t, h⟩, base + 1 + 20 * k + 3) = ((g / 3 : Nat) : ℤ))) := by
  dsimp only
  obtain ⟨xs, hxs, hf2⟩ := evalMathTagged_match (rv := rv) F hSafe hcid t ht
  have hplan := mqa2Plan_num_math (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK) ht hi
  have hlenO : (mathTagOuter (mqaK inp cid.x) t i).length = 2 + 20 * mqaK inp cid.x i := by
    rw [mathTagOuter_len (mqaK inp cid.x) (t / 128) (t / 32) t i, mathOuter_len]
  have hlenI_tag : ((List.range (mqaK inp cid.x i)).flatMap (mathTagInner (mqaK inp cid.x) t i)).length = 20 * mqaK inp cid.x i := by
    rw [List.length_flatMap, flatMap_range_const_sum (mqaK inp cid.x i) 20 _ (fun _ _ => rfl)]
  have hget_at : ∀ j < 2 + 20 * mqaK inp cid.x i,
      (mathTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) t)[6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + j]? =
      (mathTagOuter (mqaK inp cid.x) t i)[j]? := by
    intro j hj
    unfold mathTagProg
    rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate,
      show 6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + j - 6 =
        ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + j by omega]
    exact flatMap_range_getElem?_at (mqaN sz.Sq cid.x) (mathTagOuter (mqaK inp cid.x) t) hi (by omega)
  refine ⟨xs, hxs, ?_, ?_, ?_⟩
  · have hpat := hget_at 0 (by omega)
    rw [Nat.add_zero] at hpat
    have hpat0 : (mathTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) t)[6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum]? =
        some (.waitParity ⟨t, [3, i % 3], [(0, i)], false⟩ (oQFull (i % 3))) := by
      rw [hpat]; simp [mathTagOuter]
    obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat0
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨p, n, hgi, fun h => hplan.1 (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])
  · have hpat := hget_at (1 + 20 * mqaK inp cid.x i) (by omega)
    rw [show 6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + (1 + 20 * mqaK inp cid.x i) =
      6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * mqaK inp cid.x i by omega] at hpat
    have hpat1 : (mathTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) t)[6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * mqaK inp cid.x i]? =
        some (.contrib ⟨t, [3, 4 + i % 3], [(0, i)], false⟩ (oQEmpty (i % 3))) := by
      rw [hpat]; unfold mathTagOuter
      rw [List.getElem?_append_right (by simp [hlenI_tag]), List.length_append, List.length_singleton, hlenI_tag,
        Nat.sub_self]; rfl
    obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat1
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨a, n, hgi, fun h => hplan.2.1 (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])
  · intro k hk
    have hsum_k_tag : ((List.range k).map (fun m => (mathTagInner (mqaK inp cid.x) t i m).length)).sum = 20 * k :=
      flatMap_range_const_sum k 20 _ (fun _ _ => rfl)
    constructor
    · have hpat := hget_at (1 + 20 * k) (by omega)
      rw [show 6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + (1 + 20 * k) =
        6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * k by omega] at hpat
      have hpatk : (mathTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) t)[6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * k]? =
          some (.waitParity ⟨t, [3, 3, (prefixSum (mqaK inp cid.x) i + k) % 3], [(1, k), (0, i)], false⟩ (oKVFull ((prefixSum (mqaK inp cid.x) i + k) % 3))) := by
        rw [hpat]; unfold mathTagOuter
        rw [List.getElem?_append_left (by simp [hlenI_tag]; omega), List.getElem?_append_right (by simp),
          List.length_singleton, Nat.add_sub_cancel_left]
        have h1 := flatMap_range_getElem?_at (mqaK inp cid.x i) (mathTagInner (mqaK inp cid.x) t i) hk (j := 0) (by simp [mathTagInner])
        rw [hsum_k_tag, Nat.add_zero] at h1; rw [h1]; rfl
      obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpatk
      cases act with
      | waitParity o p =>
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨p, n, hgi, fun h => (hplan.2.2 k hk).1 (hT_size ▸ h)⟩
      | _ => exact absurd hm (by simp [matchesPat])
    · have hpat := hget_at (1 + 20 * k + 3) (by omega)
      rw [show 6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + (1 + 20 * k + 3) =
        6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * k + 3 by omega] at hpat
      have hpatk : (mathTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) t)[6 + ((List.range i).map (fun m => (mathTagOuter (mqaK inp cid.x) t m).length)).sum + 1 + 20 * k + 3]? =
          some (.contrib ⟨t, [3, 3, 15 + (prefixSum (mqaK inp cid.x) i + k) % 3], [(1, k), (0, i)], false⟩ (oKVEmpty ((prefixSum (mqaK inp cid.x) i + k) % 3))) := by
        rw [hpat]; unfold mathTagOuter
        rw [List.getElem?_append_left (by simp [hlenI_tag]; omega), List.getElem?_append_right (by simp),
          List.length_singleton, show 1 + 20 * k + 3 - 1 = 20 * k + 3 by omega]
        have h1 := flatMap_range_getElem?_at (mqaK inp cid.x i) (mathTagInner (mqaK inp cid.x) t i) hk (j := 3) (by simp [mathTagInner])
        rw [hsum_k_tag] at h1; rw [h1]; rfl
      obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpatk
      cases act with
      | contrib o a =>
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨a, n, hgi, fun h => (hplan.2.2 k hk).2 (hT_size ▸ h)⟩
      | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_tma_waits {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (hK : ∀ j < mqaN sz.Sq cid.x, mqaK inp cid.x j < 4294967296)
    {nT : Nat}
    (hT_size : nT =
      (allThreadsR (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).size)
    {i : Nat} (hi : i < mqaN sz.Sq cid.x) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let slots := mkMqaSlots N K hK
    let P : SyncPlan nT :=
      { num := fun e => (mqa2Plan N K slots).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqa2Plan N K slots).phases }
    ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[512]? = some xs ∧
      (∃ idx p n, xs[idx]? = some (⟨512, [21, (i + 1) % 3], [(0, i)], false⟩, .waitParity (oQEmpty ((i + 1) % 3)) p, n) ∧
        ∀ h, P.num (⟨512, h⟩, idx) = (((i + 1) / 3 : Nat) : ℤ) - 1) ∧
      (∀ k < K i,
        let g := prefixSum K i + k
        ∃ idx p n, xs[idx]? = some (⟨512, tmaKvTagPathW K i k, tmaKvTagIters K i k, false⟩, .waitParity (oKVEmpty (g % 3)) p, n) ∧
          ∀ h, P.num (⟨512, h⟩, idx) = ((g / 3 : Nat) : ℤ) - 1) := by
  dsimp only
  have hN0 : 0 < mqaN sz.Sq cid.x := by omega
  obtain ⟨⟨xs, hxs, hf2⟩, _⟩ := evalTmaLeaderTagged_match (rv := rv) F hSafe hcid
  have hplan := mqa2Plan_num_tma (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK) hi
  have htag_eq : tmaTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x) =
      List.replicate 15 .other ++ (List.range (mqaN sz.Sq cid.x)).flatMap (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x)) := by
    simp [tmaTagProg, hN0]
  let base := 15 + ((List.range i).map (fun m => (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x) m).length)).sum
  have hget_at : ∀ j < (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x) i).length,
      (tmaTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x))[base + j]? = (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x) i)[j]? := by
    intro j hj
    rw [htag_eq, List.getElem?_append_right (by simp only [List.length_replicate, base]; omega), List.length_replicate,
      show base + j - 15 = ((List.range i).map (fun m => (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x) m).length)).sum + j by omega]
    exact flatMap_range_getElem?_at (mqaN sz.Sq cid.x) (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x)) hi hj
  refine ⟨xs, hxs, ?_, ?_⟩
  · have hpat := hget_at 0 (by unfold tmaTagOuter; simp)
    rw [Nat.add_zero] at hpat
    have hpat0 : (tmaTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x))[base]? =
        some (.waitParity ⟨512, [21, (i + 1) % 3], [(0, i)], false⟩ (oQEmpty ((i + 1) % 3))) := by
      rw [hpat]; simp [tmaTagOuter]
    obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpat0
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨base, p, n, hgi, fun h => hplan.1 (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])
  · intro k hk
    let qOff := 1 + if i + 1 < mqaN sz.Sq cid.x then 3 else 0
    have hsum_k_tag : ((List.range k).map (fun m => (tmaKvTagBlock (mqaK inp cid.x) i m).length)).sum = 4 * k :=
      flatMap_range_const_sum k 4 _ (fun _ _ => rfl)
    have hlen_kv_tag : ((List.range (mqaK inp cid.x i)).flatMap (tmaKvTagBlock (mqaK inp cid.x) i)).length = 4 * mqaK inp cid.x i := by
      rw [List.length_flatMap, flatMap_range_const_sum (mqaK inp cid.x i) 4 _ (fun _ _ => rfl)]
    have hj : qOff + 4 * k < (tmaTagOuter (mqaN sz.Sq cid.x) (mqaK inp cid.x) i).length := by
      unfold tmaTagOuter; dsimp only [qOff]; by_cases hlt : i + 1 < mqaN sz.Sq cid.x <;> simp [hlt, hlen_kv_tag] <;> omega
    have hpat := hget_at (qOff + 4 * k) hj
    have hpatk : (tmaTagProg (mqaN sz.Sq cid.x) (mqaK inp cid.x))[base + (qOff + 4 * k)]? =
        some (.waitParity ⟨512, tmaKvTagPathW (mqaK inp cid.x) i k, tmaKvTagIters (mqaK inp cid.x) i k, false⟩
          (oKVEmpty ((prefixSum (mqaK inp cid.x) i + k) % 3))) := by
      rw [hpat]; unfold tmaTagOuter
      have hlp : (([.waitParity ⟨512, [21, (i + 1) % 3], [(0, i)], false⟩ (oQEmpty ((i + 1) % 3))] : List TagActPat) ++
          (if i + 1 < mqaN sz.Sq cid.x then ([TagActPat.other, .other, .other] : List TagActPat) else [])).length = qOff := by
        dsimp only [qOff]; by_cases hlt : i + 1 < mqaN sz.Sq cid.x <;> simp [hlt]
      rw [List.getElem?_append_right (by omega), hlp, Nat.add_sub_cancel_left]
      have h1 := flatMap_range_getElem?_at (mqaK inp cid.x i) (tmaKvTagBlock (mqaK inp cid.x) i) hk (j := 0) (by simp [tmaKvTagBlock])
      rw [hsum_k_tag, Nat.add_zero] at h1; rw [h1]; rfl
    obtain ⟨⟨tg, act, n⟩, hgi, hm⟩ := forall₂_getElem?_of_left hf2 hpatk
    cases act with
    | waitParity o p =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨base + (qOff + 4 * k), p, n, hgi, fun h => hplan.2 k hk (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])

private theorem lookup_copy_contribs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (hK : ∀ j < mqaN sz.Sq cid.x, mqaK inp cid.x j < 4294967296)
    {nT : Nat}
    (hT_size : nT =
      (allThreadsR (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).size) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let slots := mkMqaSlots N K hK
    let P : SyncPlan nT :=
      { num := fun e => (mqa2Plan N K slots).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqa2Plan N K slots).phases }
    (0 < N → ∀ isW : Bool,
      ∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
        xs[1]? = some (⟨512, if isW then [18] else [17], [], true⟩, .contrib (oQFull 0) a, n) ∧
        ∀ h, P.num (⟨tid, h⟩, 1) = 0) ∧
    (∀ i, i + 1 < N → ∀ isW : Bool,
      ∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
        xs[1]? = some (⟨512, if isW then [21, 6 + (i + 1) % 3] else [21, 3 + (i + 1) % 3], [(0, i)], true⟩,
          .contrib (oQFull ((i + 1) % 3)) a, n) ∧
        ∀ h, P.num (⟨tid, h⟩, 1) = (((i + 1) / 3 : Nat) : ℤ)) ∧
    (∀ i < N, ∀ k < K i, ∀ isS : Bool,
      let g := prefixSum K i + k
      ∃ tid xs a n, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[tid]? = some xs ∧
        xs[1]? = some (⟨512, if isS then tmaKvTagPathB K i k else tmaKvTagPathA K i k, tmaKvTagIters K i k, true⟩,
          .contrib (oKVFull (g % 3)) a, n) ∧
        ∀ h, P.num (⟨tid, h⟩, 1) = ((g / 3 : Nat) : ℤ)) := by
  dsimp only
  obtain ⟨_, hcp⟩ := evalTmaLeaderTagged_match (rv := rv) F hSafe hcid
  have hplan := mqa2Plan_num_copy (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)
  have hcopy_at : ∀ cIdx pats, (tmaAllTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x))[cIdx]? = some pats →
      ∃ xs, (DRF.summary.sync.allEvaluatedThreadsTaggedRV L cid M₀ rv)[640 + cIdx]? = some xs ∧
        List.Forall₂ matchesPat pats xs := by
    intro cIdx pats hp
    obtain ⟨xs, hget_cp, hf2⟩ := forall₂_getElem?_of_left hcp hp
    refine ⟨xs, ?_, hf2⟩
    unfold DlfSummary.allEvaluatedThreadsTaggedRV
    have hntid : DRF.summary.sync.ntid = 640 := rfl
    rw [hntid, toArray_getElem?, List.getElem?_append_right (by simp), List.length_map, List.length_map,
      List.length_range, Nat.add_sub_cancel_left, List.flatMap_map]
    refine (congrArg (·[cIdx]?) ?_).trans hget_cp
    apply List.flatMap_congr; intro a _
    cases DRF.summary.sync.groups.find? (fun (g : SyncGroupSummary) => g.threads.contains a) with
    | none => rfl
    | some g =>
      cases evalItemsTaggedExtRV DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce a
          (rvThreadEnv rv L cid a) M₀ [] [] g.items with
      | mk raw copies => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hN0 isW
    let cIdx := if isW then 1 else 0
    have hp : (tmaAllTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x))[cIdx]? =
        some [.other, .contrib ⟨512, if isW then [18] else [17], [], true⟩ (oQFull 0)] := by
      unfold tmaAllTagCopies; dsimp only [cIdx]; cases isW <;> simp [hN0]
    obtain ⟨xs, hxs, hf2⟩ := hcopy_at cIdx _ hp
    obtain ⟨⟨tg, act, n⟩, h1, hm⟩ := forall₂_getElem?_of_left hf2 (i := 1) rfl
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨640 + cIdx, xs, a, n, hxs, h1, fun h => hplan.1 hN0 isW (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])
  · intro i hi1 isW
    have hN0 : 0 < mqaN sz.Sq cid.x := by omega
    have hiN : i < mqaN sz.Sq cid.x := by omega
    let off := if isW then 1 else 0
    let cIdx := 2 + (((List.range i).map (fun m => (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x) m).length)).sum + off)
    have hj : off < (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x) i).length := by
      unfold tmaOuterTagCopies; dsimp only [off]; cases isW <;> simp [hi1]
    have hp : (tmaAllTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x))[cIdx]? =
        some [.other, .contrib ⟨512, if isW then [21, 6 + (i + 1) % 3] else [21, 3 + (i + 1) % 3], [(0, i)], true⟩ (oQFull ((i + 1) % 3))] := by
      unfold tmaAllTagCopies
      simp only [hN0, ↓reduceIte, cIdx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at (mqaN sz.Sq cid.x) (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x)) hiN hj]
      unfold tmaOuterTagCopies; dsimp only [off]; cases isW <;> simp [hi1]
    obtain ⟨xs, hxs, hf2⟩ := hcopy_at cIdx _ hp
    obtain ⟨⟨tg, act, n⟩, h1, hm⟩ := forall₂_getElem?_of_left hf2 (i := 1) rfl
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨640 + cIdx, xs, a, n, hxs, h1, fun h => hplan.2.1 i hi1 isW (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])
  · intro i hiN k hk isS
    have hN0 : 0 < mqaN sz.Sq cid.x := by omega
    let qOff := if i + 1 < mqaN sz.Sq cid.x then 2 else 0
    let bOff := if isS then 1 else 0
    let innerOff := qOff + 2 * k + bOff
    let cIdx := 2 + (((List.range i).map (fun m => (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x) m).length)).sum + innerOff)
    have hsum_k_tag : ((List.range k).map (fun m => (tmaKvTagCopies (mqaK inp cid.x) i m).length)).sum = 2 * k :=
      flatMap_range_const_sum k 2 _ (fun _ _ => rfl)
    have hlen_kv_tag : ((List.range (mqaK inp cid.x i)).flatMap (tmaKvTagCopies (mqaK inp cid.x) i)).length = 2 * mqaK inp cid.x i := by
      rw [List.length_flatMap, flatMap_range_const_sum (mqaK inp cid.x i) 2 _ (fun _ _ => rfl)]
    have hj : innerOff < (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x) i).length := by
      unfold tmaOuterTagCopies; dsimp only [innerOff, qOff, bOff]
      by_cases hlt : i + 1 < mqaN sz.Sq cid.x <;> cases isS <;> simp [hlt, hlen_kv_tag] <;> omega
    have hp : (tmaAllTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x))[cIdx]? =
        some [.other, .contrib ⟨512, if isS then tmaKvTagPathB (mqaK inp cid.x) i k else tmaKvTagPathA (mqaK inp cid.x) i k,
          tmaKvTagIters (mqaK inp cid.x) i k, true⟩ (oKVFull ((prefixSum (mqaK inp cid.x) i + k) % 3))] := by
      unfold tmaAllTagCopies
      simp only [hN0, ↓reduceIte, cIdx]
      rw [List.getElem?_append_right (by simp), List.length_cons, List.length_singleton, Nat.add_sub_cancel_left,
        flatMap_range_getElem?_at (mqaN sz.Sq cid.x) (tmaOuterTagCopies (mqaN sz.Sq cid.x) (mqaK inp cid.x)) hiN hj]
      unfold tmaOuterTagCopies
      have hlp : (if i + 1 < mqaN sz.Sq cid.x then
        ([ [.other, .contrib ⟨512, [21, 3 + (i + 1) % 3], [(0, i)], true⟩ (oQFull ((i + 1) % 3))],
           [.other, .contrib ⟨512, [21, 6 + (i + 1) % 3], [(0, i)], true⟩ (oQFull ((i + 1) % 3))] ] : List (List TagActPat))
        else []).length = qOff := by dsimp only [qOff]; by_cases hlt : i + 1 < mqaN sz.Sq cid.x <;> simp [hlt]
      rw [List.getElem?_append_right (by dsimp only [innerOff]; omega), hlp,
        show innerOff - qOff = 2 * k + bOff by dsimp only [innerOff]; omega]
      have h1 := flatMap_range_getElem?_at (mqaK inp cid.x i) (tmaKvTagCopies (mqaK inp cid.x) i) hk (j := bOff) (by cases isS <;> simp [bOff, tmaKvTagCopies])
      rw [hsum_k_tag] at h1; rw [h1]; unfold tmaKvTagCopies; cases isS <;> simp [bOff]
    obtain ⟨xs, hxs, hf2⟩ := hcopy_at cIdx _ hp
    obtain ⟨⟨tg, act, n⟩, h1, hm⟩ := forall₂_getElem?_of_left hf2 (i := 1) rfl
    cases act with
    | contrib o a =>
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨640 + cIdx, xs, a, n, hxs, h1, fun h => hplan.2.2 i hiN k hk isS (hT_size ▸ h)⟩
    | _ => exact absurd hm (by simp [matchesPat])

/-! ## 4. Exact Classification of All 218 Shared-Memory Accesses -/

private def emptyEpoch : AccessEpoch :=
  { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }

private def mkMathGroupAccesses (wg : Nat) : List SharedAccessSummary :=
  let baseId := 42 * wg
  let gQ := d_mathQGuard wg
  let gKV := d_mathKVGuard wg
  ((List.range 32).map fun k =>
    { id := baseId + k, site := 468 + 3 * k, group := wg, write := false, async := false, engine := false,
      atomic := false, morallyStrong := false, guard := gQ,
      addr := mkQWeightAddr (147456 + (k / 2) * 32 + (k % 2) * 4),
      bytes := 4, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [3, 3], syncOrder := 431 + 3 * k }) ++
  [ { id := baseId + 32, site := 595, group := wg, write := false, async := false, engine := false,
      atomic := false, morallyStrong := false, guard := gKV, addr := d_t557, bytes := 4, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 3], syncOrder := 555 },
    { id := baseId + 33, site := 598, group := wg, write := false, async := false, engine := false,
      atomic := false, morallyStrong := false, guard := gKV, addr := d_t559, bytes := 4, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 3], syncOrder := 558 },
    { id := baseId + 34, site := 612, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaKVAddr d_t560, bytes := 8192, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 3], syncOrder := 572, donePath := [3, 3, 13] },
    { id := baseId + 35, site := 612, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaQAddr d_t563 16320, bytes := 16384, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 3], syncOrder := 572, donePath := [3, 3, 13] },
    { id := baseId + 36, site := 624, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaKVAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t560 (.const 32)), bytes := 8192, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 5], syncOrder := 584, donePath := [3, 3, 13] },
    { id := baseId + 37, site := 624, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaQAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t563 (.const 32)) 16382, bytes := 16384, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 5], syncOrder := 584, donePath := [3, 3, 13] },
    { id := baseId + 38, site := 636, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaKVAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t560 (.const 64)), bytes := 8192, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 7], syncOrder := 596, donePath := [3, 3, 13] },
    { id := baseId + 39, site := 636, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaQAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t563 (.const 64)) 16380, bytes := 16384, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 7], syncOrder := 596, donePath := [3, 3, 13] },
    { id := baseId + 40, site := 648, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaKVAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t560 (.const 96)), bytes := 8192, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 9], syncOrder := 608, donePath := [3, 3, 13] },
    { id := baseId + 41, site := 648, group := wg, write := false, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := gKV, addr := mkWgmmaQAddr (.app2 (.ibin .add ⟨.s, .w32⟩) d_t563 (.const 96)) 16382, bytes := 16384, parts := 1,
      values := [], iters := [(1, m_t35), (0, m_t4)], epoch := emptyEpoch, syncPath := [3, 3, 9], syncOrder := 608, donePath := [3, 3, 13] } ]

private def mkTmaKvBlockAccesses (baseId siteA siteB ordA ordB p0 : Nat)
    (pfx : List Nat) (its : List (Nat × SymTerm))
    (gBase g0 g1 g2 stMod3 : SymTerm) : List SharedAccessSummary :=
  [ { id := baseId + 0, site := siteA, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g0, addr := mkTmaKvAddr stMod3,
      bytes := 32768, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 3], syncOrder := ordA, donePath := pfx ++ [p0 + 3] },
    { id := baseId + 1, site := siteA, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g1, addr := mkTmaKvAddr stMod3,
      bytes := 32768, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 4], syncOrder := ordA, donePath := pfx ++ [p0 + 4] },
    { id := baseId + 2, site := siteA, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g2, addr := mkTmaKvAddr stMod3,
      bytes := 32768, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 5], syncOrder := ordA, donePath := pfx ++ [p0 + 5] },
    { id := baseId + 3, site := siteB, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g0, addr := mkTmaKvsAddr stMod3,
      bytes := 1024, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 6], syncOrder := ordB, donePath := pfx ++ [p0 + 6] },
    { id := baseId + 4, site := siteB, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g1, addr := mkTmaKvsAddr stMod3,
      bytes := 1024, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 7], syncOrder := ordB, donePath := pfx ++ [p0 + 7] },
    { id := baseId + 5, site := siteB, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) gBase g2, addr := mkTmaKvsAddr stMod3,
      bytes := 1024, parts := 1, values := [], iters := its, epoch := emptyEpoch,
      syncPath := pfx ++ [p0 + 8], syncOrder := ordB, donePath := pfx ++ [p0 + 8] } ]

private def drfSharedAccessesT : List SharedAccessSummary :=
  mkMathGroupAccesses 0 ++ mkMathGroupAccesses 1 ++ mkMathGroupAccesses 2 ++ mkMathGroupAccesses 3 ++
  [ { id := 168, site := 95, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := d_t588, addr := .const 0,
      bytes := 16384, parts := 1, values := [], iters := [], epoch := emptyEpoch,
      syncPath := [17], syncOrder := 87, donePath := [17] },
    { id := 169, site := 99, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := d_t588, addr := .const 147456,
      bytes := 512, parts := 1, values := [], iters := [], epoch := emptyEpoch,
      syncPath := [18], syncOrder := 91, donePath := [18] },
    { id := 170, site := 167, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t122, addr := d_t591,
      bytes := 16384, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 3], syncOrder := 155, donePath := [21, 3] },
    { id := 171, site := 167, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t131, addr := d_t591,
      bytes := 16384, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 4], syncOrder := 155, donePath := [21, 4] },
    { id := 172, site := 167, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t134, addr := d_t591,
      bytes := 16384, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 5], syncOrder := 155, donePath := [21, 5] },
    { id := 173, site := 172, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t122, addr := d_t594,
      bytes := 512, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 6], syncOrder := 160, donePath := [21, 6] },
    { id := 174, site := 172, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t131, addr := d_t594,
      bytes := 512, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 7], syncOrder := 160, donePath := [21, 7] },
    { id := 175, site := 172, group := 4, write := true, async := true, engine := true,
      atomic := false, morallyStrong := false, guard := .app2 (.pbin .and) d_t589 m_t134, addr := d_t594,
      bytes := 512, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
      syncPath := [21, 8], syncOrder := 160, donePath := [21, 8] } ] ++
  mkTmaKvBlockAccesses 176 208 212 192 196 0 [21, 12] [(1, m_t143), (0, m_t4)] d_t595 m_t150 m_t286 m_t327 d_t159 ++
  mkTmaKvBlockAccesses 182 236 240 218 222 12 [21, 12] [(1, m_t143), (0, m_t4)] d_t595 m_t384 m_t388 m_t391 d_t394 ++
  mkTmaKvBlockAccesses 188 263 267 243 247 24 [21, 12] [(1, m_t143), (0, m_t4)] d_t595 m_t402 m_t406 m_t409 d_t413 ++
  mkTmaKvBlockAccesses 194 290 294 268 272 36 [21, 12] [(1, m_t143), (0, m_t4)] d_t595 m_t420 m_t422 m_t423 d_t432 ++
  mkTmaKvBlockAccesses 200 325 329 299 303 13 [21] [(0, m_t4)] d_t616 m_t434 m_t441 m_t446 d_t447 ++
  mkTmaKvBlockAccesses 206 355 359 326 330 25 [21] [(0, m_t4)] d_t622 m_t463 m_t467 m_t470 d_t477 ++
  mkTmaKvBlockAccesses 212 387 391 355 359 37 [21] [(0, m_t4)] d_t628 m_t482 m_t484 m_t485 d_t497

private theorem sharedAccesses_eq :
    DRF.summary.sharedAccesses = drfSharedAccessesT := rfl

private theorem math_wgmma_hasCopyOpAt (g c : Nat) (hg : g < 4)
    (hc : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9) :
    DRF.summary.sync.hasCopyOpAt g [3, 3, c] = false := by
  rw [drf_sync_eq]
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Semantic role of an active occurrence of `DRF.summary.sharedAccesses[idx]`. -/
private inductive AccessRole (L : Launch 𝕜) (M₀ : Mem 𝕜) (rv : RunVal 𝕜) (cid : Dim3)
    (N : Nat) (K : Nat → Nat) (idx : Nat) (a : SharedAccessSummary)
    (t p : Nat) (iters : List (Nat × Nat)) : Prop where
  | mathQ (r : SmemRegion) (i : Nat)
      (hwr : a.write = false) (ht : t < 512) (hp : p = 0) (hi : i < N)
      (hr : r = .q ∨ r = .qw) (hb : 0 < a.bytes)
      (hbef : ProgramPosLt [3, i % 3] [(0, i)] a.syncPath iters)
      (hafter : if a.engine then
          a.donePath ≠ [] ∧ DRF.summary.sync.hasCopyOpAt a.group a.syncPath = false ∧
          ProgramPosLe a.donePath (DlfSummary.shiftDoneIters a.doneDelta iters) [3, 4 + i % 3] [(0, i)]
        else ProgramPosLe a.syncPath iters [3, 4 + i % 3] [(0, i)])
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
        ((regionBounds r (i % 3)).1 : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ ((regionBounds r (i % 3)).2 : ℤ))
  | mathKV (r : SmemRegion) (i k : Nat)
      (hwr : a.write = false) (ht : t < 512) (hp : p = 0) (hi : i < N) (hk : k < K i)
      (hr : r = .kv ∨ r = .kvs) (hb : 0 < a.bytes)
      (hbef : ProgramPosLt [3, 3, (prefixSum K i + k) % 3] [(1, k), (0, i)] a.syncPath iters)
      (hafter : if a.engine then
          a.donePath ≠ [] ∧ DRF.summary.sync.hasCopyOpAt a.group a.syncPath = false ∧
          ProgramPosLe a.donePath (DlfSummary.shiftDoneIters a.doneDelta iters)
            [3, 3, 15 + (prefixSum K i + k) % 3] [(1, k), (0, i)]
        else ProgramPosLe a.syncPath iters [3, 3, 15 + (prefixSum K i + k) % 3] [(1, k), (0, i)])
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
        ((regionBounds r ((prefixSum K i + k) % 3)).1 : ℤ) ≤ addr ∧
        addr + (a.bytes : ℤ) ≤ ((regionBounds r ((prefixSum K i + k) % 3)).2 : ℤ))
  | tmaQ (r : SmemRegion) (isW : Bool) (j : Nat)
      (hwr : a.write = true) (heng : a.engine = true) (ht : t = 512) (hp : p = 0) (hj : j < N)
      (hr : r = if isW then .qw else .q) (hb : 0 < a.bytes)
      (hsp : if j = 0 then
          idx = (if isW then 169 else 168) ∧ iters = [] ∧ a.syncPath = (if isW then [18] else [17])
        else
          idx = (if isW then 173 else 170) + j % 3 ∧ iters = [(0, j - 1)] ∧
          a.syncPath = [21, (if isW then 6 else 3) + j % 3])
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
        ((regionBounds r (j % 3)).1 : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ ((regionBounds r (j % 3)).2 : ℤ))
  | tmaKV (r : SmemRegion) (isS : Bool) (i k : Nat)
      (hwr : a.write = true) (heng : a.engine = true) (ht : t = 512) (hp : p = 0) (hi : i < N) (hk : k < K i)
      (hr : r = if isS then .kvs else .kv) (hb : 0 < a.bytes)
      (hsp : a.syncPath = (if isS then tmaKvTagPathB K i k else tmaKvTagPathA K i k) ∧
        iters = tmaKvTagIters K i k ∧
        idx = (if k < K i / 4 * 4 then 176 + 6 * (k % 4) else 200 + 6 * (k - K i / 4 * 4)) +
              (if isS then 3 else 0) + (prefixSum K i + k) % 3)
      (haddr : ∀ addr, DlfSummary.evalIntExt DRF.summary.sync.carriedFolds DRF.summary.sync.hasIntReduce
        (rvAccessValEnv rv L cid t p iters) M₀ a.addr = some addr →
        ((regionBounds r ((prefixSum K i + k) % 3)).1 : ℤ) ≤ addr ∧
        addr + (a.bytes : ℤ) ≤ ((regionBounds r ((prefixSum K i + k) % 3)).2 : ℤ))

private theorem evalValWith_pand_nonzero_parts {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {z : ℤ}
    (h1 : DlfSummary.evalValWith onC true env M₀ (.app2 (.pbin .and) a b) = some (.int z)) (hz : z ≠ 0) :
    (∃ za, DlfSummary.evalValWith onC true env M₀ a = some (.int za) ∧ za ≠ 0) ∧
    (∃ zb, DlfSummary.evalValWith onC true env M₀ b = some (.int zb) ∧ zb ≠ 0) := by
  rw [DlfSummary.evalValWith] at h1
  · cases hva : DlfSummary.evalValWith onC true env M₀ a with
    | none => simp [hva] at h1
    | some va =>
      cases hvb : DlfSummary.evalValWith onC true env M₀ b with
      | none => simp [hva, hvb] at h1
      | some vb =>
        simp only [hva, hvb, Option.bind_eq_bind, Option.bind_some] at h1
        cases va with
        | num _ _ | pair _ _ =>
          simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set,
            Thread.next, Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd] at h1
          exact absurd h1.symm hz
        | int za =>
          cases vb with
          | num _ _ | pair _ _ =>
            simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set,
              Thread.next, Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd] at h1
            exact absurd h1.symm hz
          | int zb =>
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              Option.some.injEq, Val.int.injEq] at h1
            by_cases ha1 : za = 1 <;> by_cases hb1 : zb = 1 <;> simp [ha1, hb1] at h1
            · subst ha1; subst hb1; exact ⟨⟨1, rfl, by decide⟩, ⟨1, rfl, by decide⟩⟩
            all_goals exact absurd h1.symm hz
  · intro _ _ _ h; cases h

private theorem evalIntExt_pand_eq_one_parts {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (hon : DlfSummary.evalCarried DLF.summary.carriedFolds env M₀ = onC)
    (h1 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (.app2 (.pbin .and) a b) = some 1) :
    (∃ za, DlfSummary.evalValWith onC true env M₀ a = some (.int za) ∧ za ≠ 0) ∧
    (∃ zb, DlfSummary.evalValWith onC true env M₀ b = some (.int zb) ∧ zb ≠ 0) := by
  unfold DlfSummary.evalIntExt DlfSummary.evalValExt at h1
  rw [show DLF.summary.carriedFolds.isEmpty = false from rfl,
      show DLF.summary.hasIntReduce = true from rfl, hon] at h1
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1
  cases hv : DlfSummary.evalValWith onC true env M₀ (.app2 (.pbin .and) a b) with
  | none => simp [hv] at h1
  | some v =>
    cases v with
    | int z =>
      simp only [hv, Option.some.injEq] at h1; subst h1
      exact evalValWith_pand_nonzero_parts hv (by decide)
    | num _ _ | pair _ _ => simp [hv] at h1

private theorem classify_math_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {wg loc t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hwg : wg < 4) (hloc : loc < 42)
    (ha : (mkMathGroupAccesses wg)[loc]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) (42 * wg + loc) a t p iters := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 20 := by unfold N mqaN; split_ifs <;> omega
  obtain ⟨ht640, hp_lt, hvit, hguard⟩ := hocc
  have hntid : DRF.summary.ntid = 640 := rfl
  rw [hntid] at ht640
  set env := rvAccessValEnv rv L cid t p iters
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have htid : env .tid = some (.int t) := by simp [env, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
  have e014 := evW_t0_t1_t4 (onC := onC) (allowR := true) (M₀ := M₀) (envBase_rvAccess (rv := rv) (t := t) (p := p) F iters) hSafe hcid
  have htidG := evW_t511_t512_t587 (onC := onC) (allowR := true) (M₀ := M₀) htid ht640
  by_cases h32 : loc < 32
  · -- QWeights read
    have ha_eq : a =
        { id := 42 * wg + loc, site := 468 + 3 * loc, group := wg, write := false, async := false, engine := false,
          atomic := false, morallyStrong := false, guard := d_mathQGuard wg,
          addr := mkQWeightAddr (147456 + (loc / 2) * 32 + (loc % 2) * 4),
          bytes := 4, parts := 1, values := [], iters := [(0, m_t4)], epoch := emptyEpoch,
          syncPath := [3, 3], syncOrder := 431 + 3 * loc } := by
      unfold mkMathGroupAccesses at ha
      rw [List.getElem?_append_left (by simp [h32]), List.getElem?_map, List.getElem?_range h32,
        Option.map_some, Option.some.injEq] at ha
      exact ha.symm
    subst ha_eq
    have hp0 : p = 0 := by simp at hp_lt; omega
    have hg1 : 0 < N ∧ t < 512 ∧ t / 128 = wg := by
      have hgW := evW_pand e014.2.1 (htidG.2.2.1 wg hwg)
      have hev := evalIntExt_of_evW hgW
      rw [drf_sync_eq] at hguard
      change DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (d_mathQGuard wg) = some 1 at hguard
      rw [d_mathQGuard, hev] at hguard
      by_contra hc; dsimp only [N] at hc; simp [hc] at hguard
    obtain ⟨hN0, ht512, _⟩ := hg1
    obtain ⟨hm_eq, htrips⟩ := hvit
    cases iters with
    | nil => simp at hm_eq
    | cons p0 rest =>
      cases rest with
      | cons _ _ => simp at hm_eq
      | nil =>
        rcases p0 with ⟨d0, i⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
        subst hm_eq
        obtain ⟨n0, hn0, hi_lt⟩ := htrips 0 m_t4 i (by simp) (by simp)
        have het4 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
            (iterListEnv (rvThreadEnv rv L cid t) [(0, i)]) M₀ m_t4 = some (N : ℤ) :=
          evalIntExt_of_evW ((evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds _ M₀)
            (allowR := true) (M₀ := M₀) (envBase_rv F [(0, i)]) hSafe hcid).2.2 hN0)
        rw [drf_sync_eq, het4, Option.some.injEq] at hn0
        have hiN : i < N := by omega
        apply AccessRole.mathQ .qw i rfl ht512 hp0 hiN (Or.inr rfl) (by simp)
          (programPosLt_2_2 (Nat.mod_lt i (by decide)))
          (by dsimp only; exact programPosLe_2_2 (by omega))
        intro addr haddr
        rw [drf_sync_eq] at haddr
        have hiter0 : DlfSummary.evalValWith onC true env M₀ (.var (.iter 0)) = some (.int i) := by
          simp [DlfSummary.evalValWith, env, rvAccessValEnv]
        have ht6 : DlfSummary.evalValWith onC true env M₀ m_t6 = some (.int i) := by
          simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiter0 (evW_const 1) (by omega)
        have ht8 : DlfSummary.evalValWith onC true env M₀ d_t8 = some (.int (i % 3 : ℕ)) :=
          evW_mkStageMod3_cvt ht6 (by omega)
        have hsh9 := evW_shl_32 (bas := .b) (s := 9) ht8 (by decide) (by omega)
        rw [show (2 : ℕ) ^ 9 = 512 by decide] at hsh9
        have hv_t : DlfSummary.evalValWith onC true env M₀ (.var .tid) = some (.int t) := evW_var htid
        have ht516 : DlfSummary.evalValWith onC true env M₀ d_t516 = some (.int (t % 32 : ℕ)) :=
          evW_rem_u32 hv_t (evW_const 32) (by omega) (by decide) (by decide)
        have hsh1 := evW_shl_32 (bas := .b) (s := 1) ht516 (by decide) (by omega)
        rw [show (2 : ℕ) ^ 1 = 2 by decide] at hsh1
        have hand6 := evW_and_32 (bas := .b) (y := 6) hsh1 (evW_const 6) (by omega) (by decide)
        have hle6 : (t % 32 * 2) &&& 6 ≤ 6 := Nat.and_le_right
        have hsh2 := evW_shl_32 (bas := .b) (s := 2) hand6 (by decide) (by omega)
        rw [show (2 : ℕ) ^ 2 = 4 by decide] at hsh2
        have ht517 : DlfSummary.evalValWith onC true env M₀ d_t517 =
            some (.int (i % 3 * 512 + (((t % 32 * 2) &&& 6) * 4) : ℕ)) := by
          unfold d_t517; simpa using evW_add_32 (bas := .s) hsh9 hsh2 (by omega)
        have haddC := evW_add_32 (bas := .s) (y := 147456 + loc / 2 * 32 + loc % 2 * 4) ht517
          (evW_const (147456 + loc / 2 * 32 + loc % 2 * 4)) (by omega)
        have hcvt1 := evW_cvt_u32_u64 haddC (by omega)
        have hcvt2 := evW_cvt_u64_u32_drf hcvt1 (by omega)
        have hevA : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀
            (mkQWeightAddr (147456 + (loc / 2) * 32 + (loc % 2) * 4)) =
            some ((i % 3 * 512 + ((t % 32 * 2) &&& 6) * 4 + (147456 + loc / 2 * 32 + loc % 2 * 4) : ℕ) : ℤ) := by
          have hc_eq : (147456 + (loc : ℤ) / 2 * 32 + (loc : ℤ) % 2 * 4) =
              ((147456 + loc / 2 * 32 + loc % 2 * 4 : ℕ) : ℤ) := by omega
          unfold mkQWeightAddr; rw [hc_eq]; exact evalIntExt_of_evW hcvt2
        rw [hevA, Option.some.injEq] at haddr; subst haddr
        simp only [regionBounds]; omega
  · -- Inner-loop math reads (`loc ∈ 32..41`)
    have hloc' : loc - 32 < 10 := by omega
    have hspec_a : a.write = false ∧ a.group = wg ∧ a.parts = 1 ∧ a.guard = d_mathKVGuard wg ∧
        a.iters = [(1, m_t35), (0, m_t4)] ∧ a.doneDelta = 0 ∧
        (loc = 32 ∧ a.engine = false ∧ a.bytes = 4 ∧ a.syncPath = [3, 3, 3] ∧ a.addr = d_t557 ∨
         loc = 33 ∧ a.engine = false ∧ a.bytes = 4 ∧ a.syncPath = [3, 3, 3] ∧ a.addr = d_t559 ∨
         (∃ (c off : ℕ), (c = 3 ∧ off = 0 ∨ c = 5 ∧ off = 32 ∨ c = 7 ∧ off = 64 ∨ c = 9 ∧ off = 96) ∧
           a.engine = true ∧ a.bytes = 8192 ∧ a.syncPath = [3, 3, c] ∧ a.donePath = [3, 3, 13] ∧
           a.addr = mkWgmmaKVAddr (if off = 0 then d_t560 else .app2 (.ibin .add ⟨.s, .w32⟩) d_t560 (.const off))) ∨
         (∃ (c off mask : ℕ),
           (c = 3 ∧ off = 0 ∧ mask = 16320 ∨ c = 5 ∧ off = 32 ∧ mask = 16382 ∨
            c = 7 ∧ off = 64 ∧ mask = 16380 ∨ c = 9 ∧ off = 96 ∧ mask = 16382) ∧
           a.engine = true ∧ a.bytes = 16384 ∧ a.syncPath = [3, 3, c] ∧ a.donePath = [3, 3, 13] ∧
           a.addr = mkWgmmaQAddr (if off = 0 then d_t563 else .app2 (.ibin .add ⟨.s, .w32⟩) d_t563 (.const off)) mask)) := by
      unfold mkMathGroupAccesses at ha
      rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range] at ha
      have hcases : loc = 32 ∨ loc = 33 ∨ loc = 34 ∨ loc = 35 ∨ loc = 36 ∨
                    loc = 37 ∨ loc = 38 ∨ loc = 39 ∨ loc = 40 ∨ loc = 41 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨3, 0, Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨3, 0, 16320, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨5, 32, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨5, 32, 16382, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨7, 64, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨7, 64, 16380, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨9, 96, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, rfl, rfl, rfl, rfl⟩))⟩
      · simp at ha; subst ha; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨9, 96, 16382, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), rfl, rfl, rfl, rfl, rfl⟩))⟩
    obtain ⟨hwr, hgrp, hparts, hg_eq, hit_eq, hdd, hkind⟩ := hspec_a
    have hp0 : p = 0 := by rw [hparts] at hp_lt; omega
    obtain ⟨hm_eq, htrips⟩ := hvit
    rw [hit_eq] at hm_eq htrips
    cases iters with
    | nil => simp at hm_eq
    | cons p1 rest1 =>
      cases rest1 with
      | nil => simp at hm_eq
      | cons p0 rest2 =>
        cases rest2 with
        | cons _ _ => simp at hm_eq
        | nil =>
          rcases p1 with ⟨d1, k⟩; rcases p0 with ⟨d0, i⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
          obtain ⟨rfl, rfl⟩ := hm_eq
          -- Extract 0 < N, t < 512, i < N, k < K i
          have hN_t : 0 < N ∧ t < 512 := by
            rw [drf_sync_eq, hg_eq] at hguard
            unfold d_mathKVGuard d_t550 at hguard
            obtain ⟨⟨z0, h550_1, hz0⟩, ⟨zt, htg_1, hzt⟩⟩ := evalIntExt_pand_eq_one_parts rfl hguard
            obtain ⟨⟨zm, hm1_1, hzm⟩, _⟩ := evalValWith_pand_nonzero_parts h550_1 hz0
            constructor
            · by_contra hc; dsimp only [N] at hc
              have h0 : DlfSummary.evalValWith onC true env M₀ m_t1 = some (.int 0) := by simpa [hc] using e014.2.1
              rw [h0, Option.some.injEq, Val.int.injEq] at hm1_1; exact hzm hm1_1.symm
            · by_contra hc
              have h0 := htidG.2.2.1 wg hwg
              simp only [hc, false_and, ↓reduceIte] at h0
              rw [h0, Option.some.injEq, Val.int.injEq] at htg_1; exact hzt htg_1.symm
          obtain ⟨hN0, ht512⟩ := hN_t
          obtain ⟨n0, hn0, hi_lt⟩ := htrips 0 m_t4 i (by simp) (by simp)
          have het4 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
              (iterListEnv (rvThreadEnv rv L cid t) [(1, k), (0, i)]) M₀ m_t4 = some (N : ℤ) :=
            evalIntExt_of_evW ((evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds _ M₀)
              (allowR := true) (M₀ := M₀) (envBase_rv F [(1, k), (0, i)]) hSafe hcid).2.2 hN0)
          rw [drf_sync_eq, het4, Option.some.injEq] at hn0
          have hiN : i < N := by omega
          have ht30 : DlfSummary.evalValWith onC true env M₀ m_t30 = some (.int (K i : ℤ)) :=
            evW_mkKvTrips (onC := onC) (allowR := true) F (envBase_rvAccess (rv := rv) (t := t) (p := p) F [(1, k), (0, i)]) hSafe hcid hiN
              (by simp [env, rvAccessValEnv, List.lookup])
          have ht31 : DlfSummary.evalValWith onC true env M₀ m_t31 = some (.int (if K i ≠ 0 then 1 else 0)) :=
            evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide))
          have hK0 : K i ≠ 0 := by
            rw [drf_sync_eq, hg_eq] at hguard
            have hgW := evW_pand (evW_pand e014.2.1 ht31) (htidG.2.2.1 wg hwg)
            rw [d_mathKVGuard, d_t550, evalIntExt_of_evW hgW] at hguard
            by_contra hc; simp [hc] at hguard
          obtain ⟨n1, hn1, hk_lt⟩ := htrips 1 m_t35 k (by simp) (by simp)
          have het35 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
              (iterListEnv (rvThreadEnv rv L cid t) [(1, k), (0, i)]) M₀ m_t35 = some (K i : ℤ) := by
            apply evalIntExt_of_evW
            set envIK := iterListEnv (rvThreadEnv rv L cid t) [(1, k), (0, i)]
            set onCIK := DlfSummary.evalCarried DLF.summary.carriedFolds envIK M₀
            have ht30' : DlfSummary.evalValWith onCIK true envIK M₀ m_t30 = some (.int (K i : ℤ)) :=
              evW_mkKvTrips (onC := onCIK) (allowR := true) F (envBase_rv F [(1, k), (0, i)]) hSafe hcid hiN
                (by simp [envIK, iterListEnv, List.lookup])
            unfold m_t35 m_t34 m_t33 m_t32
            have hcvt := evW_cvt_u32_u64 ht30' (by have := hK_lt31 i; omega)
            have hsub : DlfSummary.evalValWith onCIK true envIK M₀
                (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t30) (.const 1)) =
                some (.int ((K i - 1 : ℕ) : ℤ)) := by
              rw [DlfSummary.evalValWith, hcvt, evW_const 1]
              · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
                  Fn2.eval, IBin.eval, ITy.read, toSigned_of_nat_lt (w := .w64) (by have := hK_lt31 i; omega : K i < 2 ^ 63),
                  show toSigned .w64 1 = 1 by decide, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
                have := hK_lt31 i; omega
              · intro _ _ _ h; cases h
            have hmax := evW_max_s64_signed (evW_const 0) hsub (by decide) (by decide) (by omega) (by have := hK_lt31 i; omega)
            have hmeq : max (0 : ℤ) ((K i - 1 : ℕ) : ℤ) % 2 ^ 64 = ((K i - 1 : ℕ) : ℤ) := by have := hK_lt31 i; omega
            rw [hmeq] at hmax
            have hadd := evW_add_64 (bas := .s) (y := 1) hmax (evW_const 1) (by have := hK_lt31 i; omega)
            rw [show K i - 1 + 1 = K i by omega] at hadd; exact hadd
          rw [drf_sync_eq, het35, Option.some.injEq] at hn1
          have hkK : k < K i := by omega
          have hgLt : prefixSum K i + k < 4294967296 := Nat.lt_trans (prefixSum_add_lt hiN hkK) hprefLt
          -- Shared evaluators for `d_t48`, `d_t553`, `d_t556`, `d_t560`
          have ht48 : DlfSummary.evalValWith onC true env M₀ d_t48 = some (.int ((prefixSum K i + k) % 3 : ℕ)) := by
            have hc422 : DlfSummary.evalValWith onC true env M₀ m_t37 = some (.int (prefixSum K i : ℤ)) := by
              unfold m_t37
              simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
                show env (.iter 0) = some (.int i) by simp [env, rvAccessValEnv, List.lookup], Option.bind_some]
              exact (evalCarried_both_access F hSafe hcid [(1, k), (0, i)] i (Nat.le_of_lt hiN)).1
            have hkV : DlfSummary.evalValWith onC true env M₀ (.var (.iter 1)) = some (.int k) := by
              simp [DlfSummary.evalValWith, env, rvAccessValEnv]
            have ht38 : DlfSummary.evalValWith onC true env M₀ m_t38 = some (.int (prefixSum K i + k : ℕ)) := by
              unfold m_t38
              have hm1 := evW_mulLo_32 (bas := .s) (y := 1) hkV (evW_const 1) (by have := hK_lt31 i; omega)
              rw [Nat.mul_one] at hm1
              simpa [Nat.add_comm] using evW_add_32 (bas := .s) hm1 hc422 (by omega)
            exact evW_mkStageMod3_cvtData ht38 hgLt
          have ht553 := evW_t553 (onC := onC) (allowR := true) (M₀ := M₀) htid ht512
          rcases hkind with ⟨_, heng, hby, hsp, had⟩ | ⟨_, heng, hby, hsp, had⟩ |
              ⟨c, off, hc_cases, heng, hby, hsp, hdp, had⟩ | ⟨c, off, mask, hc_cases, heng, hby, hsp, hdp, had⟩
          · -- KVScales site 595 (`d_t557`)
            apply AccessRole.mathKV .kvs i k hwr ht512 hp0 hiN hkK (Or.inr rfl) (by omega)
              (by rw [hsp]; exact programPosLt_3_3 (Nat.mod_lt _ (by decide)))
              (by rw [heng, hsp]; exact programPosLe_3_3 (by omega))
            intro addr haddr; rw [drf_sync_eq, had] at haddr
            have ht552 : DlfSummary.evalValWith onC true env M₀ d_t552 =
                some (.int ((prefixSum K i + k) % 3 * 1024 + 148992 : ℕ)) := by
              unfold d_t552
              exact evW_add_32 (bas := .s) (evW_shl_32 (bas := .b) (s := 10) ht48 (by decide) (by omega)) (evW_const 148992) (by omega)
            have ht516 : DlfSummary.evalValWith onC true env M₀ d_t516 = some (.int (t % 32 : ℕ)) :=
              evW_rem_u32 (evW_var htid) (evW_const 32) (by omega) (by decide) (by decide)
            have ht556 : DlfSummary.evalValWith onC true env M₀ d_t556 = some (.int (t / 32 * 16 + t % 32 / 4 : ℕ)) := by
              unfold d_t556 d_t554 d_t555
              exact evW_add_32 (bas := .s) (evW_shl_32 (bas := .b) (s := 4) ht553 (by decide) (by omega))
                (evW_shr_u32_drf (s := 2) ht516 (by omega) (by decide)) (by omega)
            have hadd := evW_add_32 (bas := .s) ht552 (evW_shl_32 (bas := .b) (s := 2) ht556 (by decide) (by omega)) (by omega)
            have hfin := evalIntExt_of_evW (evW_cvt_u64_u32_drf (evW_cvtData_u32_to_u64_drf hadd (by omega)) (by omega))
            rw [d_t557, hfin, Option.some.injEq] at haddr; subst haddr
            simp only [regionBounds, hby]; omega
          · -- KVScales site 598 (`d_t559`)
            apply AccessRole.mathKV .kvs i k hwr ht512 hp0 hiN hkK (Or.inr rfl) (by omega)
              (by rw [hsp]; exact programPosLt_3_3 (Nat.mod_lt _ (by decide)))
              (by rw [heng, hsp]; exact programPosLe_3_3 (by omega))
            intro addr haddr; rw [drf_sync_eq, had] at haddr
            have ht552 : DlfSummary.evalValWith onC true env M₀ d_t552 =
                some (.int ((prefixSum K i + k) % 3 * 1024 + 148992 : ℕ)) := by
              unfold d_t552
              exact evW_add_32 (bas := .s) (evW_shl_32 (bas := .b) (s := 10) ht48 (by decide) (by omega)) (evW_const 148992) (by omega)
            have ht516 : DlfSummary.evalValWith onC true env M₀ d_t516 = some (.int (t % 32 : ℕ)) :=
              evW_rem_u32 (evW_var htid) (evW_const 32) (by omega) (by decide) (by decide)
            have ht556 : DlfSummary.evalValWith onC true env M₀ d_t556 = some (.int (t / 32 * 16 + t % 32 / 4 : ℕ)) := by
              unfold d_t556 d_t554 d_t555
              exact evW_add_32 (bas := .s) (evW_shl_32 (bas := .b) (s := 4) ht553 (by decide) (by omega))
                (evW_shr_u32_drf (s := 2) ht516 (by omega) (by decide)) (by omega)
            have hadd8 := evW_add_32 (bas := .s) (y := 8) ht556 (evW_const 8) (by omega)
            have hadd := evW_add_32 (bas := .s) ht552 (evW_shl_32 (bas := .b) (s := 2) hadd8 (by decide) (by omega)) (by omega)
            have hfin := evalIntExt_of_evW (evW_cvt_u64_u32_drf (evW_cvtData_u32_to_u64_drf hadd (by omega)) (by omega))
            rw [d_t559, hfin, Option.some.injEq] at haddr; subst haddr
            simp only [regionBounds, hby]; omega
          · -- wgmma KV read (sites 612/624/636/648, `bytes = 8192`, `donePath = [3, 3, 13]`)
            have hc_ok : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 := by rcases hc_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
            have hc_ge : 3 ≤ c := by rcases hc_ok with rfl | rfl | rfl | rfl <;> omega
            apply AccessRole.mathKV .kv i k hwr ht512 hp0 hiN hkK (Or.inl rfl) (by omega)
              (by rw [hsp]; exact programPosLt_3_3 (by have := Nat.mod_lt (prefixSum K i + k) (by decide : 0 < 3); omega))
              (by
                rw [heng, hdp, hgrp, hsp, hdd]
                refine ⟨by decide, math_wgmma_hasCopyOpAt wg c hwg hc_ok, ?_⟩
                simp only [DlfSummary.shiftDoneIters, Nat.add_zero]
                exact programPosLe_3_3 (by omega))
            intro addr haddr; rw [drf_sync_eq, had] at haddr
            have ht560 : DlfSummary.evalValWith onC true env M₀ d_t560 =
                some (.int (t / 128 * 8192 + 49152 + (prefixSum K i + k) % 3 * 32768 : ℕ)) := by
              unfold d_t560
              have hsh11 := evW_shl_32 (bas := .b) (s := 11) ht553 (by decide) (by omega)
              rw [show (2 : ℕ) ^ 11 = 2048 by decide] at hsh11
              have hand := evW_and_32 (bas := .b) (y := 4294959104) hsh11 (evW_const 4294959104) (by omega) (by decide)
              have hval : (t / 32 * 2048) &&& 4294959104 = t / 128 * 8192 := by
                have hq : t / 32 < 16 := by omega
                have hdiv : t / 128 = (t / 32) / 4 := by omega
                rw [hdiv]
                have : ∀ q < 16, (q * 2048) &&& 4294959104 = (q / 4) * 8192 := by intro q hq'; interval_cases q <;> decide
                exact this (t / 32) hq
              rw [hval] at hand
              have ha1 := evW_add_32 (bas := .s) (y := 49152) hand (evW_const 49152) (by omega)
              have hsh15 := evW_shl_32 (bas := .b) (s := 15) ht48 (by decide) (by omega)
              rw [show (2 : ℕ) ^ 15 = 32768 by decide] at hsh15
              exact evW_add_32 (bas := .s) ha1 hsh15 (by omega)
            set m := t / 128 * 64 + 384 + (prefixSum K i + k) % 3 * 256
            have hm_eq : 128 * m = t / 128 * 8192 + 49152 + (prefixSum K i + k) % 3 * 32768 := by omega
            have hbase : DlfSummary.evalValWith onC true env M₀
                (if off = 0 then d_t560 else .app2 (.ibin .add ⟨.s, .w32⟩) d_t560 (.const off)) =
                some (.int (128 * m + off : ℕ)) := by
              rcases hc_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · simpa [hm_eq] using ht560
              · simpa [hm_eq] using evW_add_32 (bas := .s) (y := 32) ht560 (evW_const 32) (by omega)
              · simpa [hm_eq] using evW_add_32 (bas := .s) (y := 64) ht560 (evW_const 64) (by omega)
              · simpa [hm_eq] using evW_add_32 (bas := .s) (y := 96) ht560 (evW_const 96) (by omega)
            have hoff_p : off < 128 ∧ off % 16 = 0 := by
              rcases hc_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
            have hfin := evalIntExt_of_evW (evW_wgmma_kv_desc hbase (by omega) hoff_p.1 hoff_p.2)
            rw [hfin, Option.some.injEq] at haddr; subst haddr
            simp only [regionBounds, hby, hm_eq]; omega
          · -- wgmma Q read (sites 612/624/636/648, `bytes = 16384`, `donePath = [3, 3, 13]`)
            have hc_ok : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 := by
              rcases hc_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
            apply AccessRole.mathQ .q i hwr ht512 hp0 hiN (Or.inl rfl) (by omega)
              (by rw [hsp]; exact programPosLt_2_3 (Nat.mod_lt i (by decide)))
              (by
                rw [heng, hdp, hgrp, hsp, hdd]
                refine ⟨by decide, math_wgmma_hasCopyOpAt wg c hwg hc_ok, ?_⟩
                simp only [DlfSummary.shiftDoneIters, Nat.add_zero]
                exact programPosLe_3_2 (by omega))
            intro addr haddr; rw [drf_sync_eq, had] at haddr
            have hiter0 : DlfSummary.evalValWith onC true env M₀ (.var (.iter 0)) = some (.int i) := by
              simp [DlfSummary.evalValWith, env, rvAccessValEnv, List.lookup]
            have ht6 : DlfSummary.evalValWith onC true env M₀ m_t6 = some (.int i) := by
              simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiter0 (evW_const 1) (by omega)
            have ht8 : DlfSummary.evalValWith onC true env M₀ d_t8 = some (.int (i % 3 : ℕ)) :=
              evW_mkStageMod3_cvt ht6 (by omega)
            have ht563 : DlfSummary.evalValWith onC true env M₀ d_t563 = some (.int (i % 3 * 16384 : ℕ)) :=
              evW_shl_32 (bas := .b) (s := 14) ht8 (by decide) (by omega)
            have hbase : DlfSummary.evalValWith onC true env M₀
                (if off = 0 then d_t563 else .app2 (.ibin .add ⟨.s, .w32⟩) d_t563 (.const off)) =
                some (.int (i % 3 * 16384 + off : ℕ)) := by
              rcases hc_cases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
              · simpa using ht563
              · exact evW_add_32 (bas := .s) (y := 32) ht563 (evW_const 32) (by omega)
              · exact evW_add_32 (bas := .s) (y := 64) ht563 (evW_const 64) (by omega)
              · exact evW_add_32 (bas := .s) (y := 96) ht563 (evW_const 96) (by omega)
            have hoff_m : off ∈ ([0, 32, 64, 96] : List ℕ) ∧ mask ∈ ([16320, 16382, 16380] : List ℕ) := by
              rcases hc_cases with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> decide
            have hfin := evalIntExt_of_evW (evW_wgmma_q_desc hbase (Nat.mod_lt i (by decide)) hoff_m.1 hoff_m.2)
            rw [hfin, Option.some.injEq] at haddr; subst haddr
            simp only [regionBounds, hby]; omega

private theorem classify_tma_q_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {idx t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hidx_lo : 168 ≤ idx) (hidx_hi : idx < 176)
    (ha : DRF.summary.sharedAccesses[idx]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) idx a t p iters := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 20 := by unfold N mqaN; split_ifs <;> omega
  obtain ⟨ht640, hp_lt, hvit, hguard⟩ := hocc
  have hntid : DRF.summary.ntid = 640 := rfl
  rw [hntid] at ht640
  set env := rvAccessValEnv rv L cid t p iters
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have htid : env .tid = some (.int t) := by simp [env, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
  have e014 := evW_t0_t1_t4 (onC := onC) (allowR := true) (M₀ := M₀) (envBase_rvAccess (rv := rv) (t := t) (p := p) F iters) hSafe hcid
  have ht587 := (evW_t511_t512_t587 (onC := onC) (allowR := true) (M₀ := M₀) htid ht640).2.2.2
  rw [sharedAccesses_eq] at ha
  by_cases h168 : idx = 168
  · subst h168
    have ha_eq : a =
        ({ id := 168, site := 95, group := 4, write := true, async := true, engine := true,
           atomic := false, morallyStrong := false, guard := d_t588, addr := .const 0,
           bytes := 16384, parts := 1, values := [], iters := [], epoch := emptyEpoch,
           syncPath := [17], syncOrder := 87, donePath := [17] } : SharedAccessSummary) := by
      have : drfSharedAccessesT[168]? = some _ := rfl; rw [this, Option.some.injEq] at ha; exact ha.symm
    subst ha_eq
    have hp0 : p = 0 := by simp at hp_lt; omega
    have hit_nil : iters = [] := by cases iters with | nil => rfl | cons _ _ => exact absurd hvit.1 (by simp)
    have hgt : 0 < N ∧ t = 512 := by
      rw [drf_sync_eq] at hguard
      rw [d_t588, evalIntExt_of_evW (evW_pand e014.2.1 ht587)] at hguard
      by_contra hc; dsimp only [N] at hc; simp [hc] at hguard
    apply AccessRole.tmaQ .q false 0 rfl rfl hgt.2 hp0 hgt.1 rfl (by decide) (by simp [hit_nil])
    intro addr haddr; rw [drf_sync_eq] at haddr
    have : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (.const 0) = some 0 := evalIntExt_of_evW rfl
    rw [this, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]
  · by_cases h169 : idx = 169
    · subst h169
      have ha_eq : a =
          ({ id := 169, site := 99, group := 4, write := true, async := true, engine := true,
             atomic := false, morallyStrong := false, guard := d_t588, addr := .const 147456,
             bytes := 512, parts := 1, values := [], iters := [], epoch := emptyEpoch,
             syncPath := [18], syncOrder := 91, donePath := [18] } : SharedAccessSummary) := by
        have : drfSharedAccessesT[169]? = some _ := rfl; rw [this, Option.some.injEq] at ha; exact ha.symm
      subst ha_eq
      have hp0 : p = 0 := by simp at hp_lt; omega
      have hit_nil : iters = [] := by cases iters with | nil => rfl | cons _ _ => exact absurd hvit.1 (by simp)
      have hgt : 0 < N ∧ t = 512 := by
        rw [drf_sync_eq] at hguard
        rw [d_t588, evalIntExt_of_evW (evW_pand e014.2.1 ht587)] at hguard
        by_contra hc; dsimp only [N] at hc; simp [hc] at hguard
      apply AccessRole.tmaQ .qw true 0 rfl rfl hgt.2 hp0 hgt.1 rfl (by decide) (by simp [hit_nil])
      intro addr haddr; rw [drf_sync_eq] at haddr
      have : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀ (.const 147456) = some 147456 := evalIntExt_of_evW rfl
      rw [this, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]
    · -- idx ∈ 170..175: Q / QWeights loop write
      have hspec : ∃ (isW : Bool) (sv : Nat),
          sv < 3 ∧ idx = (if isW then 173 else 170) + sv ∧
          a.write = true ∧ a.engine = true ∧ a.parts = 1 ∧ a.iters = [(0, m_t4)] ∧
          a.bytes = (if isW then 512 else 16384) ∧
          a.syncPath = [21, (if isW then 6 else 3) + sv] ∧
          a.guard = .app2 (.pbin .and) d_t589 (.app2 (.pbin .and) m_t121 (mkEq64 m_t116 (sv * 8))) ∧
          a.addr = (if isW then d_t594 else d_t591) := by
        have hcases : idx = 170 ∨ idx = 171 ∨ idx = 172 ∨ idx = 173 ∨ idx = 174 ∨ idx = 175 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · have : drfSharedAccessesT[170]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨false, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have : drfSharedAccessesT[171]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨false, 1, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have : drfSharedAccessesT[172]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨false, 2, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have : drfSharedAccessesT[173]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨true, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have : drfSharedAccessesT[174]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨true, 1, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have : drfSharedAccessesT[175]? = some _ := rfl; rw [this, Option.some.injEq] at ha; subst ha
          exact ⟨true, 2, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨isW, sv, hsv, hidx_eq, hwr, heng, hparts, hit_eq, hby, hsp, hg_eq, had⟩ := hspec
      have hp0 : p = 0 := by rw [hparts] at hp_lt; omega
      obtain ⟨hm_eq, htrips⟩ := hvit
      rw [hit_eq] at hm_eq htrips
      cases iters with
      | nil => simp at hm_eq
      | cons p0 rest =>
        cases rest with
        | cons _ _ => simp at hm_eq
        | nil =>
          rcases p0 with ⟨d0, i⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
          subst hm_eq
          have hiter0 : DlfSummary.evalValWith onC true env M₀ (.var (.iter 0)) = some (.int i) := by
            simp [DlfSummary.evalValWith, env, rvAccessValEnv]
          have hN_t : 0 < N ∧ t = 512 := by
            rw [drf_sync_eq, hg_eq] at hguard
            unfold d_t589 at hguard
            obtain ⟨⟨z0, h589_1, hz0⟩, _⟩ := evalIntExt_pand_eq_one_parts rfl hguard
            obtain ⟨⟨z1, h1_1, hz1⟩, ⟨zt, ht587_1, hzt⟩⟩ := evalValWith_pand_nonzero_parts h589_1 hz0
            obtain ⟨⟨zm, hm1_1, hzm⟩, _⟩ := evalValWith_pand_nonzero_parts h1_1 hz1
            constructor
            · by_contra hc; dsimp only [N] at hc
              have h0 : DlfSummary.evalValWith onC true env M₀ m_t1 = some (.int 0) := by simpa [hc] using e014.2.1
              rw [h0, Option.some.injEq, Val.int.injEq] at hm1_1; exact hzm hm1_1.symm
            · by_contra hc
              have h0 : DlfSummary.evalValWith onC true env M₀ d_t587 = some (.int 0) := by simpa [hc] using ht587
              rw [h0, Option.some.injEq, Val.int.injEq] at ht587_1; exact hzt ht587_1.symm
          obtain ⟨hN0, ht512⟩ := hN_t
          obtain ⟨n0, hn0, hi_lt⟩ := htrips 0 m_t4 i (by simp) (by simp)
          have het4 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
              (iterListEnv (rvThreadEnv rv L cid t) [(0, i)]) M₀ m_t4 = some (N : ℤ) :=
            evalIntExt_of_evW ((evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds _ M₀)
              (allowR := true) (M₀ := M₀) (envBase_rv F [(0, i)]) hSafe hcid).2.2 hN0)
          rw [drf_sync_eq, het4, Option.some.injEq] at hn0
          have hiN : i < N := by omega
          have ht6 : DlfSummary.evalValWith onC true env M₀ m_t6 = some (.int i) := by
            simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiter0 (evW_const 1) (by omega)
          have ht114 : DlfSummary.evalValWith onC true env M₀ m_t114 = some (.int (i + 1 : ℕ)) :=
            evW_add_32 (bas := .s) (y := 1) ht6 (evW_const 1) (by omega)
          have ⟨_, ht116⟩ := evW_fastDiv3_cvt ht114 (by omega)
          have hbI := envBase_rvAccess (rv := rv) (cid := cid) (t := t) (p := p) F [(0, i)]
          have hmul132 := evW_mulLo_32 (bas := .s) (y := 132) hiter0 (evW_const 132) (by omega)
          have hqidx : DlfSummary.evalValWith onC true env M₀ (mkCtaQIdx (.iter 0)) = some (.int (cid.x + i * 132 : ℕ)) :=
            evW_add_32 (bas := .s) (evW_var hbI.hcx) hmul132 (by omega)
          have hqnext := evW_add_32 (bas := .s) (y := 132) hqidx (evW_const 132) (by omega)
          have ht121 : DlfSummary.evalValWith onC true env M₀ m_t121 = some (.int (if i + 1 < N then 1 else 0)) := by
            unfold m_t121; rw [evW_pnot (evW_setp_ge_u32 hqnext e014.1 (by omega) (by omega))]
            exact congrArg (fun z => some (Val.int z)) (by
              have hiff : ¬((sz.Sq + 1) / 2 ≤ cid.x + i * 132 + 132) ↔ i + 1 < N := by
                unfold N mqaN; split_ifs <;> omega
              by_cases h : i + 1 < N <;> simp [hiff, h])
          have hsv_eq : i + 1 < N ∧ (i + 1) % 3 = sv := by
            rw [drf_sync_eq, hg_eq] at hguard
            have heq := evW_setp_eq_s64 (y := sv * 8) ht116 (evW_const (sv * 8)) (by omega) (by omega)
            have hAll := evW_pand (evW_pand (evW_pand e014.2.1 ht121) ht587) (evW_pand ht121 heq)
            have hguard' := hguard
            unfold d_t589 mkEq64 m_t116 m_t115 at hguard'
            rw [evalIntExt_of_evW hAll] at hguard'
            simp at hguard'
            exact ⟨hguard'.2.1, hguard'.2.2.2.2⟩
          obtain ⟨hjN, hmod⟩ := hsv_eq
          apply AccessRole.tmaQ (if isW then .qw else .q) isW (i + 1) hwr heng ht512 hp0 hjN rfl (by rw [hby]; cases isW <;> decide)
            (by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hmod]; exact ⟨hidx_eq, trivial, hsp⟩)
          intro addr haddr; rw [drf_sync_eq, had] at haddr
          have ht125 : DlfSummary.evalValWith onC true env M₀ d_t125 = some (.int ((i + 1) % 3 : ℕ)) :=
            evW_mkStageMod3_cvt ht114 (by omega)
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte] at haddr hby ⊢
            have hsh := evalIntExt_of_evW (evW_shl_32 (bas := .b) (s := 14) ht125 (by decide) (by omega))
            rw [d_t591, hsh, Option.some.injEq] at haddr; subst haddr; simp [regionBounds, hby]
          · simp only [↓reduceIte] at haddr hby ⊢
            have hsh := evW_shl_32 (bas := .b) (s := 9) ht125 (by decide) (by omega)
            rw [show (2 : ℕ) ^ 9 = 512 by decide] at hsh
            have hadd := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 147456) hsh (evW_const 147456) (by omega))
            rw [d_t594, hadd, Option.some.injEq] at haddr; subst haddr; simp [regionBounds, hby]; omega

private theorem classify_tma_kv_block {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {baseId siteA siteB ordA ordB p0 loc t p : Nat}
    {pfx : List Nat} {its : List (Nat × SymTerm)}
    {gBase g0 g1 g2 stMod3 : SymTerm} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    {i k : Nat} (hloc : loc < 6)
    (ha : (mkTmaKvBlockAccesses baseId siteA siteB ordA ordB p0 pfx its gBase g0 g1 g2 stMod3)[loc]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters)
    (ht : t = 512) (hi : i < mqaN sz.Sq cid.x) (hk : k < mqaK inp cid.x i)
    (hgS : ∀ sv < 3,
      DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
        (rvAccessValEnv rv L cid t p iters) M₀
        (.app2 (.pbin .and) gBase (if sv = 0 then g0 else if sv = 1 then g1 else g2)) =
        some (if (prefixSum (mqaK inp cid.x) i + k) % 3 = sv then 1 else 0))
    (hst : DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds (rvAccessValEnv rv L cid t p iters) M₀)
        true (rvAccessValEnv rv L cid t p iters) M₀ stMod3 =
        some (.int ((prefixSum (mqaK inp cid.x) i + k) % 3 : ℕ)))
    (hpath : ∀ isS : Bool,
      pfx ++ [p0 + (if isS then 6 else 3) + (prefixSum (mqaK inp cid.x) i + k) % 3] =
        (if isS then tmaKvTagPathB (mqaK inp cid.x) i k else tmaKvTagPathA (mqaK inp cid.x) i k))
    (hiters_eq : iters = tmaKvTagIters (mqaK inp cid.x) i k)
    (hbase_eq : baseId = if k < mqaK inp cid.x i / 4 * 4 then 176 + 6 * (k % 4) else 200 + 6 * (k - mqaK inp cid.x i / 4 * 4)) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) (baseId + loc) a t p iters := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  set env := rvAccessValEnv rv L cid t p iters
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  obtain ⟨_, hp_lt, _, hguard⟩ := hocc
  rw [drf_sync_eq] at hguard
  have hmod3_lt : (prefixSum (mqaK inp cid.x) i + k) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (
    simp only [mkTmaKvBlockAccesses, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha
    subst ha
    have hp0 : p = 0 := by simp at hp_lt; omega)
  · have hmod : (prefixSum K i + k) % 3 = 0 := by
      have hg0 := hgS 0 (by decide); simp at hg0; rw [hg0] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kv false i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod] using hpath false, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod, Bool.false_eq_true, ↓reduceIte]⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 15) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 15 = 32768 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 49152) hsh (evW_const 49152) (by omega))
    rw [mkTmaKvAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega
  · have hmod : (prefixSum K i + k) % 3 = 1 := by
      have hg1 := hgS 1 (by decide); simp at hg1; rw [hg1] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kv false i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod, show p0 + 3 + 1 = p0 + 4 by omega] using hpath false, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod, Bool.false_eq_true, ↓reduceIte]⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 15) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 15 = 32768 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 49152) hsh (evW_const 49152) (by omega))
    rw [mkTmaKvAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega
  · have hmod : (prefixSum K i + k) % 3 = 2 := by
      have hg2 := hgS 2 (by decide); simp at hg2; rw [hg2] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kv false i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod, show p0 + 3 + 2 = p0 + 5 by omega] using hpath false, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod, Bool.false_eq_true, ↓reduceIte]⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 15) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 15 = 32768 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 49152) hsh (evW_const 49152) (by omega))
    rw [mkTmaKvAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega
  · have hmod : (prefixSum K i + k) % 3 = 0 := by
      have hg0 := hgS 0 (by decide); simp at hg0; rw [hg0] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kvs true i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod] using hpath true, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod]; split_ifs <;> omega⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 10) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 10 = 1024 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 148992) hsh (evW_const 148992) (by omega))
    rw [mkTmaKvsAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega
  · have hmod : (prefixSum K i + k) % 3 = 1 := by
      have hg1 := hgS 1 (by decide); simp at hg1; rw [hg1] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kvs true i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod, show p0 + 6 + 1 = p0 + 7 by omega] using hpath true, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod]; split_ifs <;> omega⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 10) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 10 = 1024 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 148992) hsh (evW_const 148992) (by omega))
    rw [mkTmaKvsAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega
  · have hmod : (prefixSum K i + k) % 3 = 2 := by
      have hg2 := hgS 2 (by decide); simp at hg2; rw [hg2] at hguard; by_contra hc; simp [hc] at hguard
    apply AccessRole.tmaKV .kvs true i k rfl rfl ht hp0 hi hk rfl (by simp)
      ⟨by simpa [hmod, show p0 + 6 + 2 = p0 + 8 by omega] using hpath true, hiters_eq, by rw [hbase_eq]; dsimp only [K] at *; simp only [hmod]; split_ifs <;> omega⟩
    intro addr haddr; rw [drf_sync_eq] at haddr
    have hsh := evW_shl_32 (bas := .b) (s := 10) hst (by decide) (by omega)
    rw [show (2 : ℕ) ^ 10 = 1024 by decide] at hsh
    have hev := evalIntExt_of_evW (evW_add_32 (bas := .s) (y := 148992) hsh (evW_const 148992) (by omega))
    rw [mkTmaKvsAddr, hev, Option.some.injEq] at haddr; subst haddr; simp [regionBounds]; omega

private theorem eval_tma_4x_header {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {t p : Nat} {iters : List (Nat × Nat)}
    (ht640 : t < 640)
    (hvit : DRF.summary.ValidItersRV (rvThreadEnv rv L cid t) M₀ [(1, m_t143), (0, m_t4)] iters)
    {gS : SymTerm}
    (hguard : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
      (rvAccessValEnv rv L cid t p iters) M₀ (.app2 (.pbin .and) d_t595 gS) = some 1) :
    ∃ q i, iters = [(1, q), (0, i)] ∧ t = 512 ∧ i < mqaN sz.Sq cid.x ∧ q < mqaK inp cid.x i / 4 ∧
      DlfSummary.evalValWith (DlfSummary.evalCarried DLF.summary.carriedFolds (rvAccessValEnv rv L cid t p iters) M₀)
        true (rvAccessValEnv rv L cid t p iters) M₀ d_t595 = some (.int 1) := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  set env := rvAccessValEnv rv L cid t p iters
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have htid : env .tid = some (.int t) := by simp [env, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
  have e014 := evW_t0_t1_t4 (onC := onC) (allowR := true) (M₀ := M₀) (envBase_rvAccess (rv := rv) (t := t) (p := p) F iters) hSafe hcid
  have ht587 := (evW_t511_t512_t587 (onC := onC) (allowR := true) (M₀ := M₀) htid ht640).2.2.2
  obtain ⟨hm_eq, htrips⟩ := hvit
  cases iters with
  | nil => simp at hm_eq
  | cons p1 rest1 =>
    cases rest1 with
    | nil => simp at hm_eq
    | cons p0 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hm_eq
      | nil =>
        rcases p1 with ⟨d1, q⟩; rcases p0 with ⟨d0, i⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
        obtain ⟨rfl, rfl⟩ := hm_eq
        have hN_t : 0 < N ∧ t = 512 := by
          unfold d_t595 at hguard
          obtain ⟨⟨z0, h595_1, hz0⟩, _⟩ := evalIntExt_pand_eq_one_parts rfl hguard
          obtain ⟨⟨z1, h1_1, hz1⟩, ⟨zt, ht587_1, hzt⟩⟩ := evalValWith_pand_nonzero_parts h595_1 hz0
          obtain ⟨⟨zm, hm1_1, hzm⟩, _⟩ := evalValWith_pand_nonzero_parts h1_1 hz1
          constructor
          · by_contra hc; dsimp only [N] at hc
            have h0 : DlfSummary.evalValWith onC true env M₀ m_t1 = some (.int 0) := by simpa [hc] using e014.2.1
            rw [h0, Option.some.injEq, Val.int.injEq] at hm1_1; exact hzm hm1_1.symm
          · by_contra hc; have h0 : DlfSummary.evalValWith onC true env M₀ d_t587 = some (.int 0) := by simpa [hc] using ht587
            rw [h0, Option.some.injEq, Val.int.injEq] at ht587_1; exact hzt ht587_1.symm
        obtain ⟨hN0, ht512⟩ := hN_t
        obtain ⟨n0, hn0, hi_lt⟩ := htrips 0 m_t4 i (by simp) (by simp)
        have het4 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
            (iterListEnv (rvThreadEnv rv L cid t) [(1, q), (0, i)]) M₀ m_t4 = some (N : ℤ) :=
          evalIntExt_of_evW ((evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds _ M₀)
            (allowR := true) (M₀ := M₀) (envBase_rv F [(1, q), (0, i)]) hSafe hcid).2.2 hN0)
        rw [drf_sync_eq, het4, Option.some.injEq] at hn0
        have hiN : i < N := by omega
        have ht30 : DlfSummary.evalValWith onC true env M₀ m_t30 = some (.int (K i : ℤ)) :=
          evW_mkKvTrips (onC := onC) (allowR := true) F (envBase_rvAccess (rv := rv) (t := t) (p := p) F [(1, q), (0, i)]) hSafe hcid hiN
            (by simp [env, rvAccessValEnv, List.lookup])
        have ht31 : DlfSummary.evalValWith onC true env M₀ m_t31 = some (.int (if K i ≠ 0 then 1 else 0)) :=
          evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide))
        have ht138 : DlfSummary.evalValWith onC true env M₀ m_t138 = some (.int (if K i < 4 ∧ 0 < K i then 1 else 0)) := by
          unfold m_t138
          have hadd := evW_add_32_mod (bas := .s) ht30 (evW_const 4294967295)
          by_cases h0 : K i = 0
          · have hm : ((K i : ℤ) + 4294967295) % 2 ^ 32 = (4294967295 : ℕ) := by rw [h0]; omega
            rw [hm] at hadd; rw [evW_setp_lt_u32 hadd (evW_const 3) (by decide) (by decide)]; simp [h0]
          · have hm : ((K i : ℤ) + 4294967295) % 2 ^ 32 = ((K i - 1 : ℕ) : ℤ) := by
              rw [show (K i : ℤ) + 4294967295 = 2 ^ 32 + ((K i - 1 : ℕ) : ℤ) by omega,
                Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by have := hK_lt31 i; omega)]
            rw [hm] at hadd; rw [evW_setp_lt_u32 hadd (evW_const 3) (by have := hK_lt31 i; omega) (by decide)]
            exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : K i < 4 <;> simp [h0, h4] <;> omega)
        have ht139 : DlfSummary.evalValWith onC true env M₀ m_t139 = some (.int (if 4 ≤ K i then 1 else 0)) := by
          unfold m_t139; rw [evW_pand ht31 (evW_pnot ht138)]
          exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [h4] <;> omega)
        have ht595 : DlfSummary.evalValWith onC true env M₀ d_t595 = some (.int (if 4 ≤ K i then 1 else 0)) := by
          unfold d_t595; rw [evW_pand (evW_pand e014.2.1 ht139) ht587]
          have hN0' : 0 < mqaN sz.Sq cid.x := hN0
          exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [hN0', ht512, h4])
        have h4 : 4 ≤ K i := by
          obtain ⟨⟨z0, h595_1, hz0⟩, _⟩ := evalIntExt_pand_eq_one_parts rfl hguard
          by_contra hc
          have h0 : DlfSummary.evalValWith onC true env M₀ d_t595 = some (.int 0) := by simpa [hc] using ht595
          rw [h0, Option.some.injEq, Val.int.injEq] at h595_1; exact hz0 h595_1.symm
        obtain ⟨n1, hn1, hq_lt⟩ := htrips 1 m_t143 q (by simp) (by simp)
        have het143 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
            (iterListEnv (rvThreadEnv rv L cid t) [(1, q), (0, i)]) M₀ m_t143 = some ((K i / 4 : ℕ) : ℤ) := by
          apply evalIntExt_of_evW
          set envIQ := iterListEnv (rvThreadEnv rv L cid t) [(1, q), (0, i)]
          set onCIQ := DlfSummary.evalCarried DLF.summary.carriedFolds envIQ M₀
          have ht30' : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t30 = some (.int (K i : ℤ)) :=
            evW_mkKvTrips (onC := onCIQ) (allowR := true) F (envBase_rv F [(1, q), (0, i)]) hSafe hcid hiN
              (by simp [envIQ, iterListEnv, List.lookup])
          have ht140' : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t140 = some (.int (K i % 4 : ℕ)) := by
            unfold m_t140; rw [evW_and_b32 ht30' (evW_const 3) (by have := hK_lt31 i; omega) (by decide), nat_and_3]
          simpa [h4] using evW_t143 (hK_lt31 i) ht30' ht140'
        rw [drf_sync_eq, het143, Option.some.injEq] at hn1
        exact ⟨q, i, rfl, ht512, hiN, by omega, by simpa [h4] using ht595⟩

private theorem classify_tma_4x_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {d loc t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hd : d < 4) (hloc : loc < 6)
    (ha : DRF.summary.sharedAccesses[176 + 6 * d + loc]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) (176 + 6 * d + loc) a t p iters := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hblk_eq : ∃ (siteA siteB ordA ordB : Nat) (x : SymTerm),
      (d = 0 ∧ x = m_t147 ∨ d = 1 ∧ x = m_t381 ∨ d = 2 ∧ x = m_t399 ∨ d = 3 ∧ x = m_t417) ∧
      (mkTmaKvBlockAccesses (176 + 6 * d) siteA siteB ordA ordB (12 * d) [21, 12] [(1, m_t143), (0, m_t4)]
        d_t595
        (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 0)
        (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 8)
        (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 16)
        (mkStageMod3 x (mkDiv3CvtData x)))[loc]? = some a := by
    rw [sharedAccesses_eq] at ha
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · refine ⟨208, 212, 192, 196, m_t147, Or.inl ⟨rfl, rfl⟩, ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
    · refine ⟨236, 240, 218, 222, m_t381, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
    · refine ⟨263, 267, 243, 247, m_t399, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
    · refine ⟨290, 294, 268, 272, m_t417, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
  obtain ⟨siteA, siteB, ordA, ordB, x, hx_cases, ha_blk⟩ := hblk_eq
  have hit_a : a.iters = [(1, m_t143), (0, m_t4)] ∧ ∃ gS, a.guard = .app2 (.pbin .and) d_t595 gS := by
    have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
    rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mkTmaKvBlockAccesses, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha_blk;
       subst ha_blk; exact ⟨rfl, _, rfl⟩)
  obtain ⟨hit_eq, gS, hg_eq⟩ := hit_a
  have hocc' := hocc
  obtain ⟨ht640, _, hvit, hguard⟩ := hocc'
  have hntid : DRF.summary.ntid = 640 := rfl; rw [hntid] at ht640
  rw [hit_eq] at hvit; rw [drf_sync_eq, hg_eq] at hguard
  obtain ⟨q, i, hiters_eq, ht512, hiN, hq_lt, ht595⟩ := eval_tma_4x_header F hSafe hcid ht640 hvit hguard
  subst hiters_eq
  change i < N at hiN; change q < K i / 4 at hq_lt
  set env := rvAccessValEnv rv L cid t p [(1, q), (0, i)]
  set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
  have hkK : 4 * q + d < K i := by omega
  have hgLt : prefixSum K i + (4 * q + d) < 4294967296 := Nat.lt_trans (prefixSum_add_lt hiN hkK) hprefLt
  have hx_val : DlfSummary.evalValWith onC true env M₀ x = some (.int (prefixSum K i + (4 * q + d) : ℕ)) := by
    have hqV : DlfSummary.evalValWith onC true env M₀ (.var (.iter 1)) = some (.int q) := by
      simp [DlfSummary.evalValWith, env, rvAccessValEnv]
    have ht145 : DlfSummary.evalValWith onC true env M₀ m_t145 = some (.int (4 * q : ℕ)) := by
      unfold m_t145
      have h := evW_mulLo_32 (bas := .s) (y := 4) hqV (evW_const 4) (by have := hK_lt31 i; omega)
      rw [show q * 4 = 4 * q by omega] at h; exact h
    have hc118 : DlfSummary.evalValWith onC true env M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
      unfold m_t146
      simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
        show env (.iter 0) = some (.int i) by simp [env, rvAccessValEnv, List.lookup], Option.bind_some]
      exact (evalCarried_both_access F hSafe hcid [(1, q), (0, i)] i (Nat.le_of_lt hiN)).2
    rcases hx_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold m_t147; simpa [Nat.add_comm] using evW_add_32 (bas := .s) ht145 hc118 (by omega)
    · unfold m_t381
      have h1 := evW_add_32 (bas := .s) (y := 1) ht145 (evW_const 1) (by have := hK_lt31 i; omega)
      simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118 (by omega)
    · unfold m_t399
      have h1 := evW_add_32 (bas := .s) (y := 2) ht145 (evW_const 2) (by have := hK_lt31 i; omega)
      simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118 (by omega)
    · unfold m_t417
      have h1 := evW_add_32 (bas := .s) (y := 3) ht145 (evW_const 3) (by have := hK_lt31 i; omega)
      simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118 (by omega)
  have ⟨_, hst8⟩ := evW_fastDiv3_cvtData hx_val hgLt
  have hstMod3 := evW_mkStageMod3_cvtData hx_val hgLt
  have hlt4 : 4 * q + d < K i / 4 * 4 := by omega
  have hdiv4 : (4 * q + d) / 4 = q := by omega
  have hmod4 : (4 * q + d) % 4 = d := by omega
  apply classify_tma_kv_block F hSafe hcid hloc ha_blk hocc ht512 hiN hkK
  · intro sv hsv
    have ht595' : DlfSummary.evalValWith onC true env M₀ d_t595 = some (.int (if True then 1 else 0)) := by simpa using ht595
    have hmk : ∀ c : ℕ, c < 3 →
        DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀
          (.app2 (.pbin .and) d_t595 (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (c * 8))) =
        some (if (prefixSum K i + (4 * q + d)) % 3 = c then 1 else 0) := by
      intro c hc
      have he := evW_pand ht595' (evW_setp_eq_s64 (y := c * 8) hst8 (evW_const (c * 8)) (by omega) (by omega))
      unfold mkEq64; rw [evalIntExt_of_evW he]
      exact congrArg (fun z => some z) (by by_cases h : (prefixSum K i + (4 * q + d)) % 3 = c <;> simp [h] <;> omega)
    rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 by omega) with rfl | rfl | rfl
    · simpa using hmk 0 (by decide)
    · simpa using hmk 1 (by decide)
    · simpa using hmk 2 (by decide)
  · exact hstMod3
  · dsimp only [K] at hlt4 hmod4; intro isS; cases isS <;> simp [tmaKvTagPathA, tmaKvTagPathB, hlt4, hmod4, Nat.add_assoc]
  · dsimp only [K] at hlt4 hdiv4; simp [tmaKvTagIters, hlt4, hdiv4]
  · dsimp only [K] at hlt4 hmod4; simp [hlt4, hmod4]

private theorem classify_tma_rem_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {r loc t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hr : r < 3) (hloc : loc < 6)
    (ha : DRF.summary.sharedAccesses[200 + 6 * r + loc]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) (200 + 6 * r + loc) a t p iters := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hblk_eq : ∃ (siteA siteB ordA ordB : Nat) (gAct x : SymTerm),
      (r = 0 ∧ gAct = m_t429 ∧ x = m_t431 ∨
       r = 1 ∧ gAct = m_t459 ∧ x = m_t460 ∨
       r = 2 ∧ gAct = m_t478 ∧ x = m_t479) ∧
      (mkTmaKvBlockAccesses (200 + 6 * r) siteA siteB ordA ordB (13 + 12 * r) [21] [(0, m_t4)]
        (.app2 (.pbin .and) (.app2 (.pbin .and) m_t1 gAct) d_t587)
        (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 0))
        (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 8))
        (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) 16))
        (mkStageMod3 x (mkDiv3CvtData x)))[loc]? = some a := by
    rw [sharedAccesses_eq] at ha
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · refine ⟨325, 329, 299, 303, m_t429, m_t431, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
    · refine ⟨355, 359, 326, 330, m_t459, m_t460, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
    · refine ⟨387, 391, 355, 359, m_t478, m_t479, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩
      have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
      rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha
  obtain ⟨siteA, siteB, ordA, ordB, gAct, x, hgx_cases, ha_blk⟩ := hblk_eq
  have hit_a : a.iters = [(0, m_t4)] ∧ ∃ gS, a.guard = .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) m_t1 gAct) d_t587) gS := by
    have hloc_c : loc = 0 ∨ loc = 1 ∨ loc = 2 ∨ loc = 3 ∨ loc = 4 ∨ loc = 5 := by omega
    rcases hloc_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mkTmaKvBlockAccesses, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha_blk;
       subst ha_blk; exact ⟨rfl, _, rfl⟩)
  obtain ⟨hit_eq, gS, hg_eq⟩ := hit_a
  have hocc' := hocc
  obtain ⟨ht640, _, hvit, hguard⟩ := hocc'
  have hntid : DRF.summary.ntid = 640 := rfl; rw [hntid] at ht640
  rw [hit_eq] at hvit; rw [drf_sync_eq, hg_eq] at hguard
  obtain ⟨hm_eq, htrips⟩ := hvit
  cases iters with
  | nil => simp at hm_eq
  | cons p0 rest =>
    cases rest with
    | cons _ _ => simp at hm_eq
    | nil =>
      rcases p0 with ⟨d0, i⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
      subst hm_eq
      set env := rvAccessValEnv rv L cid t p [(0, i)]
      set onC := DlfSummary.evalCarried DLF.summary.carriedFolds env M₀
      have htid : env .tid = some (.int t) := by simp [env, rvAccessValEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
      have e014 := evW_t0_t1_t4 (onC := onC) (allowR := true) (M₀ := M₀) (envBase_rvAccess (rv := rv) (t := t) (p := p) F [(0, i)]) hSafe hcid
      have ht587 := (evW_t511_t512_t587 (onC := onC) (allowR := true) (M₀ := M₀) htid ht640).2.2.2
      have hN_t : 0 < N ∧ t = 512 := by
        obtain ⟨⟨z0, hbase_1, hz0⟩, _⟩ := evalIntExt_pand_eq_one_parts rfl hguard
        obtain ⟨⟨z1, h1_1, hz1⟩, ⟨zt, ht587_1, hzt⟩⟩ := evalValWith_pand_nonzero_parts hbase_1 hz0
        obtain ⟨⟨zm, hm1_1, hzm⟩, _⟩ := evalValWith_pand_nonzero_parts h1_1 hz1
        constructor
        · by_contra hc; dsimp only [N] at hc
          have h0 : DlfSummary.evalValWith onC true env M₀ m_t1 = some (.int 0) := by simpa [hc] using e014.2.1
          rw [h0, Option.some.injEq, Val.int.injEq] at hm1_1; exact hzm hm1_1.symm
        · by_contra hc; have h0 : DlfSummary.evalValWith onC true env M₀ d_t587 = some (.int 0) := by simpa [hc] using ht587
          rw [h0, Option.some.injEq, Val.int.injEq] at ht587_1; exact hzt ht587_1.symm
      obtain ⟨hN0, ht512⟩ := hN_t
      obtain ⟨n0, hn0, hi_lt⟩ := htrips 0 m_t4 i (by simp) (by simp)
      have het4 : DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce
          (iterListEnv (rvThreadEnv rv L cid t) [(0, i)]) M₀ m_t4 = some (N : ℤ) :=
        evalIntExt_of_evW ((evW_t0_t1_t4 (onC := DlfSummary.evalCarried DLF.summary.carriedFolds _ M₀)
          (allowR := true) (M₀ := M₀) (envBase_rv F [(0, i)]) hSafe hcid).2.2 hN0)
      rw [drf_sync_eq, het4, Option.some.injEq] at hn0
      have hiN : i < N := by omega
      have ht30 : DlfSummary.evalValWith onC true env M₀ m_t30 = some (.int (K i : ℤ)) :=
        evW_mkKvTrips (onC := onC) (allowR := true) F (envBase_rvAccess (rv := rv) (t := t) (p := p) F [(0, i)]) hSafe hcid hiN
          (by simp [env, rvAccessValEnv])
      have ht31 : DlfSummary.evalValWith onC true env M₀ m_t31 = some (.int (if K i ≠ 0 then 1 else 0)) :=
        evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide))
      have ht140 : DlfSummary.evalValWith onC true env M₀ m_t140 = some (.int (K i % 4 : ℕ)) := by
        unfold m_t140; rw [evW_and_b32 ht30 (evW_const 3) (by have := hK_lt31 i; omega) (by decide), nat_and_3]
      have ht429 : DlfSummary.evalValWith onC true env M₀ m_t429 = some (.int (if 0 < K i % 4 then 1 else 0)) := by
        unfold m_t429
        rw [evW_pand ht31 (evW_pnot (evW_setp_eq_s32 (y := 0) ht140 (evW_const 0) (by omega) (by decide)))]
        exact congrArg (fun z => some (Val.int z)) (by by_cases h0 : 0 < K i % 4 <;> simp [h0] <;> omega)
      have ht459 : DlfSummary.evalValWith onC true env M₀ m_t459 = some (.int (if 1 < K i % 4 then 1 else 0)) := by
        unfold m_t459
        rw [evW_pand ht429 (evW_pnot (evW_setp_eq_s32 (y := 1) ht140 (evW_const 1) (by omega) (by decide)))]
        exact congrArg (fun z => some (Val.int z)) (by by_cases h1 : 1 < K i % 4 <;> simp [h1] <;> omega)
      have ht478 : DlfSummary.evalValWith onC true env M₀ m_t478 = some (.int (if 2 < K i % 4 then 1 else 0)) := by
        unfold m_t478
        rw [evW_pand ht459 (evW_pnot (evW_setp_eq_s32 (y := 2) ht140 (evW_const 2) (by omega) (by decide)))]
        exact congrArg (fun z => some (Val.int z)) (by by_cases h2 : 2 < K i % 4 <;> simp [h2] <;> omega)
      have hgAct_val : DlfSummary.evalValWith onC true env M₀ gAct = some (.int (if r < K i % 4 then 1 else 0)) := by
        rcases hgx_cases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact ht429
        · exact ht459
        · exact ht478
      have hr_lt : r < K i % 4 := by
        obtain ⟨⟨z0, hbase_1, hz0⟩, _⟩ := evalIntExt_pand_eq_one_parts rfl hguard
        obtain ⟨⟨z1, h1_1, hz1⟩, _⟩ := evalValWith_pand_nonzero_parts hbase_1 hz0
        obtain ⟨_, ⟨za, hact_1, hza⟩⟩ := evalValWith_pand_nonzero_parts h1_1 hz1
        by_contra hc
        have h0 : DlfSummary.evalValWith onC true env M₀ gAct = some (.int 0) := by simpa [hc] using hgAct_val
        rw [h0, Option.some.injEq, Val.int.injEq] at hact_1; exact hza hact_1.symm
      have hkK : K i / 4 * 4 + r < K i := by omega
      have hgLt : prefixSum K i + (K i / 4 * 4 + r) < 4294967296 := Nat.lt_trans (prefixSum_add_lt hiN hkK) hprefLt
      have ht138 : DlfSummary.evalValWith onC true env M₀ m_t138 = some (.int (if K i < 4 ∧ 0 < K i then 1 else 0)) := by
        unfold m_t138
        have hadd := evW_add_32_mod (bas := .s) ht30 (evW_const 4294967295)
        have h0 : K i ≠ 0 := by omega
        have hm : ((K i : ℤ) + 4294967295) % 2 ^ 32 = ((K i - 1 : ℕ) : ℤ) := by
          rw [show (K i : ℤ) + 4294967295 = 2 ^ 32 + ((K i - 1 : ℕ) : ℤ) by omega,
            Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by have := hK_lt31 i; omega)]
        rw [hm] at hadd; rw [evW_setp_lt_u32 hadd (evW_const 3) (by have := hK_lt31 i; omega) (by decide)]
        exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : K i < 4 <;> simp [h0, h4] <;> omega)
      have ht430 : DlfSummary.evalValWith onC true env M₀ m_t430 = some (.int (K i / 4 * 4 : ℕ)) := by
        unfold m_t430
        have ht143 := evW_t143 (hK_lt31 i) ht30 ht140
        have hmul4 := evW_mulLo_32 (bas := .s) (y := 4) ht143 (evW_const 4) (by have := hK_lt31 i; split_ifs <;> omega)
        rw [evW_selp_prop ht138 (evW_const 0) hmul4]
        exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [h4, show ¬(K i < 4 ∧ 0 < K i) ↔ 4 ≤ K i ∨ K i = 0 by omega] <;> omega)
      have hc118 : DlfSummary.evalValWith onC true env M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
        unfold m_t146
        simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
          show env (.iter 0) = some (.int i) by simp [env, rvAccessValEnv], Option.bind_some]
        exact (evalCarried_both_access F hSafe hcid [(0, i)] i (Nat.le_of_lt hiN)).2
      have hx_val : DlfSummary.evalValWith onC true env M₀ x = some (.int (prefixSum K i + (K i / 4 * 4 + r) : ℕ)) := by
        rcases hgx_cases with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · unfold m_t431; simpa [Nat.add_comm] using evW_add_32 (bas := .s) ht430 hc118 (by omega)
        · unfold m_t460
          have h1 := evW_add_32 (bas := .s) (y := 1) ht430 (evW_const 1) (by have := hK_lt31 i; omega)
          simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118 (by omega)
        · unfold m_t479
          have h1 := evW_add_32 (bas := .s) (y := 2) ht430 (evW_const 2) (by have := hK_lt31 i; omega)
          simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118 (by omega)
      have ⟨_, hst8⟩ := evW_fastDiv3_cvtData hx_val hgLt
      have hstMod3 := evW_mkStageMod3_cvtData hx_val hgLt
      have hnot4 : ¬(K i / 4 * 4 + r < K i / 4 * 4) := by omega
      have hsubr : K i / 4 * 4 + r - K i / 4 * 4 = r := by omega
      apply classify_tma_kv_block F hSafe hcid hloc ha_blk hocc ht512 hiN hkK
      · intro sv hsv
        have hN0' : 0 < mqaN sz.Sq cid.x := hN0
        have hbaseW : DlfSummary.evalValWith onC true env M₀
            (.app2 (.pbin .and) (.app2 (.pbin .and) m_t1 gAct) d_t587) = some (.int (if True then 1 else 0)) := by
          rw [evW_pand (evW_pand e014.2.1 hgAct_val) ht587]; simp [hN0', hr_lt, ht512]
        have hmk : ∀ c : ℕ, c < 3 →
            DlfSummary.evalIntExt DLF.summary.carriedFolds DLF.summary.hasIntReduce env M₀
              (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) m_t1 gAct) d_t587)
                (.app2 (.pbin .and) gAct (mkEq64 (mkStage8 x (mkDiv3CvtData x)) (c * 8)))) =
            some (if (prefixSum K i + (K i / 4 * 4 + r)) % 3 = c then 1 else 0) := by
          intro c hc
          have he := evW_pand hbaseW (evW_pand hgAct_val (evW_setp_eq_s64 (y := c * 8) hst8 (evW_const (c * 8)) (by omega) (by omega)))
          unfold mkEq64; rw [evalIntExt_of_evW he]
          exact congrArg (fun z => some z) (by by_cases h : (prefixSum K i + (K i / 4 * 4 + r)) % 3 = c <;> simp [hr_lt, h] <;> omega)
        rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 by omega) with rfl | rfl | rfl
        · simpa using hmk 0 (by decide)
        · simpa using hmk 1 (by decide)
        · simpa using hmk 2 (by decide)
      · exact hstMod3
      · dsimp only [K] at *; intro isS; cases isS <;> simp [tmaKvTagPathA, tmaKvTagPathB, hnot4, hsubr, Nat.add_assoc]
      · dsimp only [K] at *; simp [tmaKvTagIters, hnot4]
      · dsimp only [K] at *; simp [hnot4, hsubr]

private theorem classify_access {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    {idx t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hidx : idx < DRF.summary.sharedAccesses.length)
    (ha : DRF.summary.sharedAccesses[idx]? = some a)
    (hocc : DRF.summary.ActiveSharedOccRV L cid M₀ rv a t p iters) :
    AccessRole L M₀ rv cid (mqaN sz.Sq cid.x) (mqaK inp cid.x) idx a t p iters := by
  have hlen : DRF.summary.sharedAccesses.length = 218 := rfl
  rw [hlen] at hidx
  by_cases h168 : idx < 168
  · have hwg : idx / 42 < 4 := by omega
    have hloc : idx % 42 < 42 := by omega
    have hidx_eq : 42 * (idx / 42) + idx % 42 = idx := by omega
    have ha_m : (mkMathGroupAccesses (idx / 42))[idx % 42]? = some a := by
      rw [sharedAccesses_eq] at ha
      unfold drfSharedAccessesT at ha
      have hmlen : ∀ g, (mkMathGroupAccesses g).length = 42 := fun _ => rfl
      have hwg_c : idx / 42 = 0 ∨ idx / 42 = 1 ∨ idx / 42 = 2 ∨ idx / 42 = 3 := by omega
      rcases hwg_c with h | h | h | h
      · rw [h]
        have hlt42 : idx < 42 := by omega
        have heq : idx % 42 = idx := Nat.mod_eq_of_lt hlt42
        rw [heq]
        simp only [List.append_assoc] at ha
        rwa [List.getElem?_append_left (by simp [hmlen, hlt42])] at ha
      · rw [h]
        have hge42 : 42 ≤ idx ∧ idx < 84 := by omega
        have heq : idx % 42 = idx - 42 := by omega
        rw [heq]
        simp only [List.append_assoc] at ha
        rw [List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_left (by simp [hmlen]; omega)] at ha
        exact ha
      · rw [h]
        have hge84 : 84 ≤ idx ∧ idx < 126 := by omega
        have heq : idx % 42 = idx - 84 := by omega
        rw [heq]
        simp only [List.append_assoc] at ha
        rw [List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_left (by simp [hmlen]; omega), show idx - 42 - 42 = idx - 84 by omega] at ha
        exact ha
      · rw [h]
        have hge126 : 126 ≤ idx ∧ idx < 168 := by omega
        have heq : idx % 42 = idx - 126 := by omega
        rw [heq]
        simp only [List.append_assoc] at ha
        rw [List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_right (by simp [hmlen]; omega), hmlen,
            List.getElem?_append_left (by simp [hmlen]; omega), show idx - 42 - 42 - 42 = idx - 126 by omega] at ha
        exact ha
    simpa [hidx_eq] using classify_math_access F hSafe hcid hwg hloc ha_m hocc
  · by_cases h176 : idx < 176
    · exact classify_tma_q_access F hSafe hcid (by omega) h176 ha hocc
    · by_cases h200 : idx < 200
      · have hd : (idx - 176) / 6 < 4 := by omega
        have hloc : (idx - 176) % 6 < 6 := by omega
        have heq : 176 + 6 * ((idx - 176) / 6) + (idx - 176) % 6 = idx := by omega
        simpa [heq] using classify_tma_4x_access F hSafe hcid hd hloc (by simpa [heq] using ha) hocc
      · have hr : (idx - 200) / 6 < 3 := by omega
        have hloc : (idx - 200) % 6 < 6 := by omega
        have heq : 200 + 6 * ((idx - 200) / 6) + (idx - 200) % 6 = idx := by omega
        simpa [heq] using classify_tma_rem_access F hSafe hcid hr hloc (by simpa [heq] using ha) hocc

/-! ## 5. Pairwise Shared-Memory DRF under the Certified `SyncPlan` -/

private theorem tracked_shared_drf_with_plan {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (hK : ∀ j < mqaN sz.Sq cid.x, mqaK inp cid.x j < 4294967296)
    (hT_size : DRF.summary.sync.numSyncThreadsRV L cid M₀ rv =
      (allThreadsR (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).size)
    (P : SyncPlan (DRF.summary.sync.numSyncThreadsRV L cid M₀ rv))
    (hP_eq : P =
      { num := fun e => (mqa2Plan (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
        phases := (mqa2Plan (mqaN sz.Sq cid.x) (mqaK inp cid.x) (mkMqaSlots (mqaN sz.Sq cid.x) (mqaK inp cid.x) hK)).phases })
    (hE : (DRF.summary.sync.syncModelRV L cid M₀ rv).Exact P)
    (hN : (DRF.summary.sync.syncModelRV L cid M₀ rv).Enough P)
    (hG1 : (DRF.summary.sync.syncModelRV L cid M₀ rv).NoEarlyArrival P) :
    DRF.summary.TrackedSharedDRFWithPlanRV L cid M₀ rv P := by
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  -- 4 core ordering helpers: Q (W↔R, W→W) and KV (W↔R, W→W)
  have hQ_wr : ∀ {aW aR : SharedAccessSummary} {tR j i : Nat} {itW itR : List (Nat × Nat)} {isW : Bool},
      aW.engine = true → tR < 512 → j < N → i < N → j % 3 = i % 3 →
      (if j = 0 then itW = [] ∧ aW.syncPath = (if isW then [18] else [17])
       else itW = [(0, j - 1)] ∧ aW.syncPath = [21, (if isW then 6 else 3) + j % 3]) →
      ProgramPosLt [3, i % 3] [(0, i)] aR.syncPath itR →
      (if aR.engine then
          aR.donePath ≠ [] ∧ DRF.summary.sync.hasCopyOpAt aR.group aR.syncPath = false ∧
          ProgramPosLe aR.donePath (DlfSummary.shiftDoneIters aR.doneDelta itR) [3, 4 + i % 3] [(0, i)]
       else ProgramPosLe aR.syncPath itR [3, 4 + i % 3] [(0, i)]) →
      DRF.summary.SyncHbOrderedWithPlanRV L cid M₀ rv P aW 512 itW aR tR itR := by
    intro aW aR tR j i itW itR isW hengW htR hj hi hmod hspW hbefR hafterR
    obtain ⟨xsR, hxsR, ⟨pR, nR, hgetR_w, hnumR_w⟩, ⟨aRq, nRq, hgetR_c, hnumR_c⟩, _⟩ :=
      lookup_math_events F hSafe hcid hK hT_size htR hi
    by_cases hle : j ≤ i
    · left
      obtain ⟨hcp0, hcpL, _⟩ := lookup_copy_contribs F hSafe hcid hK hT_size
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte] at hspW
        obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcp0 (by omega) isW
        have himod : i % 3 = 0 := by omega
        rw [himod] at hgetR_w
        exact DrfSummary.syncBeforeWithPlanRV_of_tagged_one_hop
          hxs1 hget1 ⟨rfl, by simp [hengW, hspW.1, hspW.2]⟩
          hxsR hgetR_w (Or.inl ⟨pR, rfl⟩) ⟨rfl, rfl, by simpa [himod] using hbefR⟩
          (fun h1 h2 => by rw [hP_eq]; rw [hnum1 h1, hnumR_w h2]; omega) hE hN hG1
      · simp only [hj0, ↓reduceIte] at hspW
        obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcpL (j - 1) (by omega) isW
        rw [show j - 1 + 1 = j by omega] at hget1 hnum1
        rw [← hmod] at hgetR_w
        exact DrfSummary.syncBeforeWithPlanRV_of_tagged_one_hop
          hxs1 hget1 ⟨rfl, by simp [hengW, hspW.1, hspW.2]; cases isW <;> rfl⟩
          hxsR hgetR_w (Or.inl ⟨pR, rfl⟩) ⟨rfl, rfl, by simpa [hmod] using hbefR⟩
          (fun h1 h2 => by rw [hP_eq]; rw [hnum1 h1, hnumR_w h2]; omega) hE hN hG1
    · right
      have hj3 : 3 ≤ j := by omega
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte] at hspW
      obtain ⟨xsT, hxsT, ⟨idxT, pT, nT, hgetT, hnumT⟩, _⟩ := lookup_tma_waits F hSafe hcid hK hT_size (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hgetT hnumT
      rw [hmod] at hgetT
      exact DrfSummary.syncBeforeWithPlanRV_of_tagged_one_hop
        hxsR hgetR_c ⟨rfl, by cases he : aR.engine <;> simp [he] at hafterR ⊢ <;> (first | exact Or.inr hafterR | exact hafterR)⟩
        hxsT hgetT (Or.inl ⟨pT, rfl⟩)
        ⟨rfl, rfl, by
          rw [hspW.1, hspW.2]
          exact programPosLt_2_2 (by cases isW <;> simp <;> omega)⟩
        (fun h1 h2 => by rw [hP_eq]; rw [hnumR_c h1, hnumT h2]; omega) hE hN hG1
  have hQ_ww : ∀ {a₁ a₂ : SharedAccessSummary} {j₁ j₂ : Nat} {it₁ it₂ : List (Nat × Nat)} {isW₁ isW₂ : Bool},
      a₁.engine = true → j₁ < j₂ → j₂ < N → j₁ % 3 = j₂ % 3 →
      (if j₁ = 0 then it₁ = [] ∧ a₁.syncPath = (if isW₁ then [18] else [17])
       else it₁ = [(0, j₁ - 1)] ∧ a₁.syncPath = [21, (if isW₁ then 6 else 3) + j₁ % 3]) →
      (if j₂ = 0 then it₂ = [] ∧ a₂.syncPath = (if isW₂ then [18] else [17])
       else it₂ = [(0, j₂ - 1)] ∧ a₂.syncPath = [21, (if isW₂ then 6 else 3) + j₂ % 3]) →
      DRF.summary.SyncBeforeWithPlanRV L cid M₀ rv P a₁ 512 it₁ a₂ 512 it₂ := by
    intro a₁ a₂ j₁ j₂ it₁ it₂ isW₁ isW₂ heng₁ hlt hj₂ hmod hsp₁ hsp₂
    have hj2_3 : 3 ≤ j₂ := by omega
    have hj2_ne : j₂ ≠ 0 := by omega
    simp only [hj2_ne, ↓reduceIte] at hsp₂
    obtain ⟨xsM, hxsM, ⟨pM, nM, hgetM_w, hnumM_w⟩, ⟨aMq, nMq, hgetM_c, hnumM_c⟩, _⟩ :=
      lookup_math_events F hSafe hcid hK hT_size (t := 0) (by decide) (show j₁ < N by omega)
    obtain ⟨xsT, hxsT, ⟨idxT, pT, nT, hgetT, hnumT⟩, _⟩ :=
      lookup_tma_waits F hSafe hcid hK hT_size (i := j₂ - 1) (by omega)
    rw [show j₂ - 1 + 1 = j₂ by omega] at hgetT hnumT
    rw [← hmod] at hgetT
    obtain ⟨hcp0, hcpL, _⟩ := lookup_copy_contribs F hSafe hcid hK hT_size
    by_cases hj1_0 : j₁ = 0
    · subst hj1_0
      simp only [↓reduceIte] at hsp₁
      obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcp0 (by omega) isW₁
      exact DrfSummary.syncBeforeWithPlanRV_of_tagged_two_hops
        hxs1 hget1 ⟨rfl, by simp [heng₁, hsp₁.1, hsp₁.2]⟩
        hxsM hgetM_w (Or.inl ⟨pM, rfl⟩) hgetM_c (by omega)
        hxsT hgetT (Or.inl ⟨pT, rfl⟩)
        ⟨rfl, rfl, by rw [hsp₂.1, hsp₂.2]; exact programPosLt_2_2 (by cases isW₂ <;> simp <;> omega)⟩
        (fun h1 hM => by rw [hP_eq]; rw [hnum1 h1, hnumM_w hM]; omega)
        (fun hM h2 => by rw [hP_eq]; rw [hnumM_c hM, hnumT h2]; omega) hE hN hG1
    · simp only [hj1_0, ↓reduceIte] at hsp₁
      obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcpL (j₁ - 1) (by omega) isW₁
      rw [show j₁ - 1 + 1 = j₁ by omega] at hget1 hnum1
      exact DrfSummary.syncBeforeWithPlanRV_of_tagged_two_hops
        hxs1 hget1 ⟨rfl, by simp [heng₁, hsp₁.1, hsp₁.2]; cases isW₁ <;> rfl⟩
        hxsM hgetM_w (Or.inl ⟨pM, rfl⟩) hgetM_c (by omega)
        hxsT hgetT (Or.inl ⟨pT, rfl⟩)
        ⟨rfl, rfl, by rw [hsp₂.1, hsp₂.2]; exact programPosLt_2_2 (by cases isW₂ <;> simp <;> omega)⟩
        (fun h1 hM => by rw [hP_eq, hnum1 h1, hnumM_w hM])
        (fun hM h2 => by rw [hP_eq]; rw [hnumM_c hM, hnumT h2]; omega) hE hN hG1
  have hKV_tma_lt : ∀ {i k : Nat} {isS : Bool},
      ProgramPosLt (tmaKvTagPathW K i k) (tmaKvTagIters K i k)
        (if isS then tmaKvTagPathB K i k else tmaKvTagPathA K i k) (tmaKvTagIters K i k) := by
    intro i k isS
    unfold tmaKvTagPathW tmaKvTagPathA tmaKvTagPathB tmaKvTagIters
    cases isS <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      first | exact programPosLt_3_3 (by omega) | exact programPosLt_2_2 (by omega)
  have hKV_wr : ∀ {aW aR : SharedAccessSummary} {tR iW kW iR kR : Nat} {itW itR : List (Nat × Nat)} {isS : Bool},
      aW.engine = true → tR < 512 → iW < N → kW < K iW → iR < N → kR < K iR →
      (prefixSum K iW + kW) % 3 = (prefixSum K iR + kR) % 3 →
      aW.syncPath = (if isS then tmaKvTagPathB K iW kW else tmaKvTagPathA K iW kW) →
      itW = tmaKvTagIters K iW kW →
      ProgramPosLt [3, 3, (prefixSum K iR + kR) % 3] [(1, kR), (0, iR)] aR.syncPath itR →
      (if aR.engine then
          aR.donePath ≠ [] ∧ DRF.summary.sync.hasCopyOpAt aR.group aR.syncPath = false ∧
          ProgramPosLe aR.donePath (DlfSummary.shiftDoneIters aR.doneDelta itR)
            [3, 3, 15 + (prefixSum K iR + kR) % 3] [(1, kR), (0, iR)]
       else ProgramPosLe aR.syncPath itR [3, 3, 15 + (prefixSum K iR + kR) % 3] [(1, kR), (0, iR)]) →
      DRF.summary.SyncHbOrderedWithPlanRV L cid M₀ rv P aW 512 itW aR tR itR := by
    intro aW aR tR iW kW iR kR itW itR isS hengW htR hiW hkW hiR hkR hmod hspW hitW hbefR hafterR
    obtain ⟨xsR, hxsR, _, _, hkvR⟩ := lookup_math_events F hSafe hcid hK hT_size htR hiR
    obtain ⟨⟨pR, nR, hgetR_w, hnumR_w⟩, ⟨aRk, nRk, hgetR_c, hnumR_c⟩⟩ := hkvR kR hkR
    by_cases hle : prefixSum K iW + kW ≤ prefixSum K iR + kR
    · left
      obtain ⟨_, _, hcpKV⟩ := lookup_copy_contribs F hSafe hcid hK hT_size
      obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcpKV iW hiW kW hkW isS
      rw [← hmod] at hgetR_w
      exact DrfSummary.syncBeforeWithPlanRV_of_tagged_one_hop
        hxs1 hget1 ⟨rfl, by simp [hengW, hspW, hitW, K]⟩
        hxsR hgetR_w (Or.inl ⟨pR, rfl⟩) ⟨rfl, rfl, by simpa [hmod] using hbefR⟩
        (fun h1 h2 => by rw [hP_eq]; rw [hnum1 h1, hnumR_w h2]; dsimp only [K] at *; omega) hE hN hG1
    · right
      obtain ⟨xsT, hxsT, _, hkvT⟩ := lookup_tma_waits F hSafe hcid hK hT_size hiW
      obtain ⟨idxT, pT, nT, hgetT, hnumT⟩ := hkvT kW hkW
      rw [hmod] at hgetT
      exact DrfSummary.syncBeforeWithPlanRV_of_tagged_one_hop
        hxsR hgetR_c ⟨rfl, by cases he : aR.engine <;> simp [he] at hafterR ⊢ <;> (first | exact Or.inr hafterR | exact hafterR)⟩
        hxsT hgetT (Or.inl ⟨pT, rfl⟩) ⟨rfl, rfl, by rw [hspW, hitW]; exact hKV_tma_lt⟩
        (fun h1 h2 => by rw [hP_eq]; rw [hnumR_c h1, hnumT h2]; dsimp only [K] at *; omega) hE hN hG1
  have hKV_ww : ∀ {a₁ a₂ : SharedAccessSummary} {i₁ k₁ i₂ k₂ : Nat} {it₁ it₂ : List (Nat × Nat)} {isS₁ isS₂ : Bool},
      a₁.engine = true → i₁ < N → k₁ < K i₁ → i₂ < N → k₂ < K i₂ →
      prefixSum K i₁ + k₁ < prefixSum K i₂ + k₂ →
      (prefixSum K i₁ + k₁) % 3 = (prefixSum K i₂ + k₂) % 3 →
      a₁.syncPath = (if isS₁ then tmaKvTagPathB K i₁ k₁ else tmaKvTagPathA K i₁ k₁) →
      it₁ = tmaKvTagIters K i₁ k₁ →
      a₂.syncPath = (if isS₂ then tmaKvTagPathB K i₂ k₂ else tmaKvTagPathA K i₂ k₂) →
      it₂ = tmaKvTagIters K i₂ k₂ →
      DRF.summary.SyncBeforeWithPlanRV L cid M₀ rv P a₁ 512 it₁ a₂ 512 it₂ := by
    intro a₁ a₂ i₁ k₁ i₂ k₂ it₁ it₂ isS₁ isS₂ heng₁ hi₁ hk₁ hi₂ hk₂ hlt hmod hsp₁ hit₁ hsp₂ hit₂
    obtain ⟨_, _, hcpKV⟩ := lookup_copy_contribs F hSafe hcid hK hT_size
    obtain ⟨tid1, xs1, a1, n1, hxs1, hget1, hnum1⟩ := hcpKV i₁ hi₁ k₁ hk₁ isS₁
    obtain ⟨xsM, hxsM, _, _, hkvM⟩ := lookup_math_events F hSafe hcid hK hT_size (t := 0) (by decide) hi₁
    obtain ⟨⟨pM, nM, hgetM_w, hnumM_w⟩, ⟨aMk, nMk, hgetM_c, hnumM_c⟩⟩ := hkvM k₁ hk₁
    obtain ⟨xsT, hxsT, _, hkvT⟩ := lookup_tma_waits F hSafe hcid hK hT_size hi₂
    obtain ⟨idxT, pT, nT, hgetT, hnumT⟩ := hkvT k₂ hk₂
    rw [← hmod] at hgetT
    exact DrfSummary.syncBeforeWithPlanRV_of_tagged_two_hops
      hxs1 hget1 ⟨rfl, by simp [heng₁, hsp₁, hit₁, K]⟩
      hxsM hgetM_w (Or.inl ⟨pM, rfl⟩) hgetM_c (by omega)
      hxsT hgetT (Or.inl ⟨pT, rfl⟩) ⟨rfl, rfl, by rw [hsp₂, hit₂]; exact hKV_tma_lt⟩
      (fun h1 hM => by rw [hP_eq, hnum1 h1, hnumM_w hM])
      (fun hM h2 => by rw [hP_eq]; rw [hnumM_c hM, hnumT h2]; dsimp only [K] at *; omega) hE hN hG1
  -- Main upper-triangle pair dispatch
  apply DrfSummary.trackedSharedDRFWithPlanRV_of_upper
  intro idx₁ hidx₁ idx₂ hidx₂ _
  unfold DrfSummary.TrackedPairSafeWithPlanRV
  cases ha₁ : DRF.summary.sharedAccesses[idx₁]? with
  | none => trivial
  | some a₁ =>
    cases ha₂ : DRF.summary.sharedAccesses[idx₂]? with
    | none => trivial
    | some a₂ =>
      intro hwr t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
      have R₁ := classify_access F hSafe hcid hidx₁ ha₁ hocc₁
      have R₂ := classify_access F hSafe hcid hidx₂ ha₂ hocc₂
      cases R₁ with
      | mathQ r₁ i₁ hwr₁ ht₁ hp₁ hi₁ hr₁ hb₁ hbef₁ hafter₁ haddr₁ =>
        cases R₂ with
        | mathQ _ _ hwr₂ _ _ _ _ _ _ _ _ => simp [hwr₁, hwr₂] at hwr
        | mathKV _ _ _ hwr₂ _ _ _ _ _ _ _ _ _ => simp [hwr₁, hwr₂] at hwr
        | tmaQ r₂ isW₂ j₂ hwr₂ heng₂ ht₂ hp₂ hj₂ hr₂ hb₂ hsp₂ haddr₂ =>
          by_cases hsame : (r₁, i₁ % 3) = (r₂, j₂ % 3)
          · have hmod : j₂ % 3 = i₁ % 3 := (Prod.mk.inj hsame).2.symm
            subst ht₂
            left
            exact (hQ_wr (isW := isW₂) heng₂ ht₁ hj₂ hi₁ hmod
              (by by_cases hj : j₂ = 0 <;> simp only [hj, ↓reduceIte] at hsp₂ ⊢ <;> exact ⟨hsp₂.2.1, hsp₂.2.2⟩) hbef₁ hafter₁).symm
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ i₂ k₂ _ _ _ _ _ _ hr₂ hb₂ _ haddr₂ =>
          have hne_rg : (r₁, i₁ % 3) ≠ (r₂, (prefixSum K i₂ + k₂) % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₂] at h1; rcases hr₁ with rfl | rfl <;> cases isS₂ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
      | mathKV r₁ i₁ k₁ hwr₁ ht₁ hp₁ hi₁ hk₁ hr₁ hb₁ hbef₁ hafter₁ haddr₁ =>
        cases R₂ with
        | mathQ _ _ hwr₂ _ _ _ _ _ _ _ _ => simp [hwr₁, hwr₂] at hwr
        | mathKV _ _ _ hwr₂ _ _ _ _ _ _ _ _ _ => simp [hwr₁, hwr₂] at hwr
        | tmaQ r₂ isW₂ j₂ _ _ _ _ _ hr₂ hb₂ _ haddr₂ =>
          have hne_rg : (r₁, (prefixSum K i₁ + k₁) % 3) ≠ (r₂, j₂ % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₂] at h1; rcases hr₁ with rfl | rfl <;> cases isW₂ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ i₂ k₂ hwr₂ heng₂ ht₂ hp₂ hi₂ hk₂ hr₂ hb₂ hsp₂ haddr₂ =>
          by_cases hsame : (r₁, (prefixSum K i₁ + k₁) % 3) = (r₂, (prefixSum K i₂ + k₂) % 3)
          · have hmod : (prefixSum K i₂ + k₂) % 3 = (prefixSum K i₁ + k₁) % 3 := (Prod.mk.inj hsame).2.symm
            subst ht₂
            left
            exact (hKV_wr heng₂ ht₁ hi₂ hk₂ hi₁ hk₁ hmod hsp₂.1 hsp₂.2.1 hbef₁ hafter₁).symm
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
      | tmaQ r₁ isW₁ j₁ hwr₁ heng₁ ht₁ hp₁ hj₁ hr₁ hb₁ hsp₁ haddr₁ =>
        cases R₂ with
        | mathQ r₂ i₂ hwr₂ ht₂ hp₂ hi₂ hr₂ hb₂ hbef₂ hafter₂ haddr₂ =>
          by_cases hsame : (r₁, j₁ % 3) = (r₂, i₂ % 3)
          · have hmod : j₁ % 3 = i₂ % 3 := (Prod.mk.inj hsame).2
            subst ht₁
            left
            exact hQ_wr (isW := isW₁) heng₁ ht₂ hj₁ hi₂ hmod
              (by by_cases hj : j₁ = 0 <;> simp only [hj, ↓reduceIte] at hsp₁ ⊢ <;> exact ⟨hsp₁.2.1, hsp₁.2.2⟩) hbef₂ hafter₂
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | mathKV r₂ i₂ k₂ _ _ _ _ _ hr₂ hb₂ _ _ haddr₂ =>
          have hne_rg : (r₁, j₁ % 3) ≠ (r₂, (prefixSum K i₂ + k₂) % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₁] at h1; rcases hr₂ with rfl | rfl <;> cases isW₁ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaQ r₂ isW₂ j₂ hwr₂ heng₂ ht₂ hp₂ hj₂ hr₂ hb₂ hsp₂ haddr₂ =>
          by_cases hsame : (r₁, j₁ % 3) = (r₂, j₂ % 3)
          · have hmod : j₁ % 3 = j₂ % 3 := (Prod.mk.inj hsame).2
            have hisW : isW₁ = isW₂ := by
              have h1 := (Prod.mk.inj hsame).1; rw [hr₁, hr₂] at h1; cases isW₁ <;> cases isW₂ <;> first | rfl | cases h1
            subst hisW ht₁ ht₂ hp₁ hp₂
            rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
            · left; left; exact hQ_ww (isW₁ := isW₁) (isW₂ := isW₁) heng₁ hlt hj₂ hmod
                (by by_cases hj : j₁ = 0 <;> simp only [hj, ↓reduceIte] at hsp₁ ⊢ <;> exact ⟨hsp₁.2.1, hsp₁.2.2⟩)
                (by by_cases hj : j₂ = 0 <;> simp only [hj, ↓reduceIte] at hsp₂ ⊢ <;> exact ⟨hsp₂.2.1, hsp₂.2.2⟩)
            · subst heq
              by_cases hj0 : j₁ = 0
              · simp only [hj0, ↓reduceIte] at hsp₁ hsp₂
                have hid : idx₁ = idx₂ := hsp₁.1.trans hsp₂.1.symm
                have hit : it₁ = it₂ := hsp₁.2.1.trans hsp₂.2.1.symm
                exact absurd (by simp [hid, hit]) hne
              · simp only [hj0, ↓reduceIte] at hsp₁ hsp₂
                have hid : idx₁ = idx₂ := hsp₁.1.trans hsp₂.1.symm
                have hit : it₁ = it₂ := hsp₁.2.1.trans hsp₂.2.1.symm
                exact absurd (by simp [hid, hit]) hne
            · left; right; exact hQ_ww (isW₁ := isW₁) (isW₂ := isW₁) heng₂ hgt hj₁ hmod.symm
                (by by_cases hj : j₂ = 0 <;> simp only [hj, ↓reduceIte] at hsp₂ ⊢ <;> exact ⟨hsp₂.2.1, hsp₂.2.2⟩)
                (by by_cases hj : j₁ = 0 <;> simp only [hj, ↓reduceIte] at hsp₁ ⊢ <;> exact ⟨hsp₁.2.1, hsp₁.2.2⟩)
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ i₂ k₂ _ _ _ _ _ _ hr₂ hb₂ _ haddr₂ =>
          have hne_rg : (r₁, j₁ % 3) ≠ (r₂, (prefixSum K i₂ + k₂) % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₁, hr₂] at h1; cases isW₁ <;> cases isS₂ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
      | tmaKV r₁ isS₁ i₁ k₁ hwr₁ heng₁ ht₁ hp₁ hi₁ hk₁ hr₁ hb₁ hsp₁ haddr₁ =>
        cases R₂ with
        | mathQ r₂ i₂ _ _ _ _ hr₂ hb₂ _ _ haddr₂ =>
          have hne_rg : (r₁, (prefixSum K i₁ + k₁) % 3) ≠ (r₂, i₂ % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₁] at h1; rcases hr₂ with rfl | rfl <;> cases isS₁ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | mathKV r₂ i₂ k₂ hwr₂ ht₂ hp₂ hi₂ hk₂ hr₂ hb₂ hbef₂ hafter₂ haddr₂ =>
          by_cases hsame : (r₁, (prefixSum K i₁ + k₁) % 3) = (r₂, (prefixSum K i₂ + k₂) % 3)
          · have hmod : (prefixSum K i₁ + k₁) % 3 = (prefixSum K i₂ + k₂) % 3 := (Prod.mk.inj hsame).2
            subst ht₁
            left
            exact hKV_wr heng₁ ht₂ hi₁ hk₁ hi₂ hk₂ hmod hsp₁.1 hsp₁.2.1 hbef₂ hafter₂
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi
        | tmaQ r₂ isW₂ j₂ _ _ _ _ _ hr₂ hb₂ _ haddr₂ =>
          have hne_rg : (r₁, (prefixSum K i₁ + k₁) % 3) ≠ (r₂, j₂ % 3) := by
            intro h; have h1 := (Prod.mk.inj h).1; rw [hr₁, hr₂] at h1; cases isS₁ <;> cases isW₂ <;> cases h1
          right; intro addr₁ addr₂ hev₁ hev₂; left
          obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
          obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
          exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne_rg h1lo h1hi h2lo h2hi
        | tmaKV r₂ isS₂ i₂ k₂ hwr₂ heng₂ ht₂ hp₂ hi₂ hk₂ hr₂ hb₂ hsp₂ haddr₂ =>
          by_cases hsame : (r₁, (prefixSum K i₁ + k₁) % 3) = (r₂, (prefixSum K i₂ + k₂) % 3)
          · have hmod : (prefixSum K i₁ + k₁) % 3 = (prefixSum K i₂ + k₂) % 3 := (Prod.mk.inj hsame).2
            have hisS : isS₁ = isS₂ := by
              have h1 := (Prod.mk.inj hsame).1; rw [hr₁, hr₂] at h1; cases isS₁ <;> cases isS₂ <;> first | rfl | cases h1
            subst hisS ht₁ ht₂ hp₁ hp₂
            rcases Nat.lt_trichotomy (prefixSum K i₁ + k₁) (prefixSum K i₂ + k₂) with hlt | heq | hgt
            · left; left; exact hKV_ww heng₁ hi₁ hk₁ hi₂ hk₂ hlt hmod hsp₁.1 hsp₁.2.1 hsp₂.1 hsp₂.2.1
            · obtain ⟨rfl, rfl⟩ := prefixSum_inj hk₁ hk₂ heq
              have hid : idx₁ = idx₂ := hsp₁.2.2.trans hsp₂.2.2.symm
              have hit : it₁ = it₂ := hsp₁.2.1.trans hsp₂.2.1.symm
              exact absurd (by simp [hid, hit]) hne
            · left; right; exact hKV_ww heng₂ hi₂ hk₂ hi₁ hk₁ hgt hmod.symm hsp₂.1 hsp₂.2.1 hsp₁.1 hsp₁.2.1
          · right; intro addr₁ addr₂ hev₁ hev₂; left
            obtain ⟨h1lo, h1hi⟩ := haddr₁ addr₁ hev₁
            obtain ⟨h2lo, h2hi⟩ := haddr₂ addr₂ hev₂
            exact regionBounds_disjointMod hb₁ hb₂ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsame h1lo h1hi h2lo h2hi

/-! ## 6. Global `OneWriter` & Master DRF / DRF-SC Certificate -/

private theorem bumpLast_zero_drf : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [_] => by simp [bumpLast]
  | _ :: y :: rest => by simp [bumpLast, bumpLast_zero_drf (y :: rest)]

private theorem mqa_output0_buffer_none (sz : Sizes)
    (lay : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    (o : TensorLayout (Spec.Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)))
    (ho : lay.outputs[0]? = some o) : o.buffer = none := by
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
  cases hlay
  simp only [List.getElem?_cons_zero] at ho
  cases ho; rfl

/-- Global `OneWriter` freedom for all 16 global writes of `sm90_fp8_mqa_logits` (`eaf9e9d8fe`):
all writes have uniform `span = 1, bytes = 4, elem.view = 0` into the sole output tensor `logits`
(`buffer = none`, host-allocated with `allocated = some ...`), so any byte overlap forces identical
element indices (or identical allocation cells `base + c * 4`) and identical start addresses. -/
theorem mqa_global_one_writer :
    DRF.summary.GlobalOneWriterUnderRV (memSpec (𝕜 := 𝕜)) SafeMqaDlfRun := by
  intro L M₀ sz s i rv _hSafe _hL _hM _hSpec _hpre _hcuts hplaced w₁ hw₁ w₂ hw₂
    cid cid' t t' iter₁ iter₂ a₁ a₂ hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  have hwf : ∀ w ∈ DRF.summary.globalWrites, w.elem.view = 0 ∧ w.span = 1 ∧ w.bytes = 4 := by
    intro w hw
    simp only [DRF.summary, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hv₁, hsp₁, hby₁⟩ := hwf w₁ hw₁
  obtain ⟨hv₂, hsp₂, hby₂⟩ := hwf w₂ hw₂
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  rcases sz with ⟨Sq, H, D, Skv, L_s⟩
  have hlay_ex : ∃ layout, ((memSpec (𝕜 := 𝕜)).spec { Sq, H, D, Skv, L := L_s }).Layout = some layout := ⟨_, rfl⟩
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
  have hbuf_none : o₁.buffer = none :=
    mqa_output0_buffer_none _ layout hl o₁ (by rwa [hv₁] at ho₁)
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
      rcases hbc₁ with ⟨_, hb1, -⟩ | ⟨b1, tg1, n1, hall1, _, c1, _, _, hp1_eq⟩
      · rw [hbuf_none] at hb1; cases hb1
      rcases hbc₂ with ⟨_, hb2, -⟩ | ⟨b2, tg2, n2, hall2, _, c2, _, _, hp2_eq⟩
      · rw [hbuf_none] at hb2; cases hb2
      rw [hall1, Option.some.injEq] at hall2
      injection hall2 with hb_eq _; subst hb_eq
      rw [hwt1_4] at hp1_eq; rw [hwt2_4] at hp2_eq
      have ha_eq : a₂ = a₁ := by
        rw [ha1_eq, ha2_eq, hp1_eq, hp2_eq, hby₁, hby₂] at hmeet
        rw [ha1_eq, ha2_eq, hp1_eq, hp2_eq]
        omega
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
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`) over the exact `RunVal`-evaluated PTX synchronization model
`DRF.summary.sync.syncModelRV` (with faithful 32-lane full-warp collective barriers, all 32 `wgmma`
shared-memory reads across sites `612, 624, 636, 648`, and exact 2-loop parameterized KV pipeline). -/
theorem mqa_drf_cert :
    DRF.summary.TrackedDRFUnderRV (memSpec (𝕜 := 𝕜)) params binding SafeMqaDlfRun := by
  apply DrfSummary.trackedDRFUnderRV_of_parts
  · intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre _hcuts hcid
    have F := extract_pre_facts hL hSafe.1 hpre
    have hcidX : cid.x < 132 := by rw [F.hgx] at hcid; exact hcid.1
    have hK : ∀ j < mqaN sz.Sq cid.x, mqaK i cid.x j < 4294967296 := fun j _ => by
      have := mqaK_le F.hValid cid.x j; have := hSafe.2.2.2; omega
    obtain ⟨hT_size, hE, hN, hG1, hG2, hO, hW⟩ :=
      mqa_dlf_plan_match hSafe hL hM hSpec hpre hcid
    refine ⟨_, hE, hN, hG1, hG2, hO, hW, ?_⟩
    exact tracked_shared_drf_with_plan F hSafe.2 hcidX hK hT_size _ rfl hE hN hG1
  · exact mqa_global_one_writer

end DRFCert

#print axioms mqa_drf_cert

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.DRF
