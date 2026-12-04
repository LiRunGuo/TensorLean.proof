import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.DLF.Summary
import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.Structural.Structural
import Reconstruct.DlfDrf.MqaPipeModel
import Reconstruct.DlfDrf.PipeDlf

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `HB`, zero `DRF`, zero SMT,
zero `sorryAx`, zero `native_decide`) Deadlock-Freedom & Termination certificate for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`).

Proves `summary.AllCtasDeadlockFreeRV memSpec params binding SafePagedMqaDlfRun` over the exact
`RunVal`-evaluated PTX synchronization program `summary.syncModelRV L cid M₀ rv` (with genuine
runtime `Var.ctaTrips 343` / `Var.ctaTrips 183` and faithful 32-lane full-warp barriers) by:
1. Establishing the exact deterministic recurrence of `SM90PagedMQALogitsScheduler`'s 12 transitively
   closed `carriedFolds` at both `site 343` (math warps) and `site 183` (TMA warps), aligning the
   peeled `Q0` prefetch with `qCount` / `prefQCount` from `Reconstruct.DlfDrf.MqaPipeModel`.
2. Extracting all 4 TMA descriptor byte counts (`8192, 8192, 256, 256`) directly from
   `memSpec.Specialized L` via `tmapBytes_of_descsLaid`.
3. Transporting all six `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`,
   `NoCircularWait`, `WellNumbered`) from `mqaModel_conditions` onto `summary.syncModelRV`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.MqaPipe
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
open _ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_
open DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Structural (SafePagedMqaLaunch)

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DLF

/-! ## 1. Pure `SM90PagedMQALogitsScheduler` Combinatorics -/

/-- Number of 256-key splits for request `q` (`max 1 ((context_lens[q, 0] + 255) / 256)`). -/
def schedSplitsOf (ctxLen : Nat → Nat) (q : Nat) : Nat :=
  max 1 ((ctxLen q + 255) / 256)

/-- Number of 64-key KV blocks for request `q` (`(context_lens[q, 0] + 63) / 64`). -/
def schedNumBlocksOf (ctxLen : Nat → Nat) (q : Nat) : Nat :=
  (ctxLen q + 63) / 64

/-- Key identity connecting the PTX split-loop step test `4 * sp + 4 < nb` to `sp + 1 < splits`. -/
theorem kv_step_iff_split_lt (c sp : Nat) :
    4 * sp + 4 < (c + 63) / 64 ↔ sp + 1 < max 1 ((c + 255) / 256) := by
  omega

/-- One step of `SM90PagedMQALogitsScheduler::fetch_next_task`. -/
def schedStep (splits : Nat → Nat) (q sp : Nat) : Nat × Nat :=
  if sp + 1 < splits q then (q, sp + 1) else (q + 1, 0)

/-- Position `(q_k, sp_k)` visited at iteration `k` starting from `(sq, ssp)`. -/
def schedPos (splits : Nat → Nat) (sq ssp : Nat) : Nat → Nat × Nat
  | 0 => (sq, ssp)
  | k + 1 =>
    let p := schedPos splits sq ssp k
    schedStep splits p.1 p.2

/-- Exact number of scheduler tasks in `[(sq, ssp), (eq, esp))`. -/
def schedTrips (splits : Nat → Nat) (sq ssp eq esp : Nat) : Nat :=
  if sq < eq then
    (splits sq - ssp) + ((List.range (eq - (sq + 1))).map fun d => splits (sq + 1 + d)).sum + esp
  else
    esp - ssp

/-- Whether request `q'` has reached or passed the SM's end boundary `(eq, esp)` (matches `t78`). -/
def schedAtEnd (eq esp q' : Nat) : Bool :=
  decide (eq ≤ q') && (decide (q' ≠ eq) || decide (esp = 0))

/-- Q-change indicator at iteration `k` (`k = 0` always changes Q from sentinel `B` to `sq < B`). -/
def schedQCh (splits : Nat → Nat) (sq ssp : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => decide ((schedPos splits sq ssp k).1 ≠ (schedPos splits sq ssp (k + 1)).1)

theorem schedPos_succ_shift (splits : Nat → Nat) (sq ssp k : Nat) :
    schedPos splits sq ssp (k + 1) =
      schedPos splits (schedStep splits sq ssp).1 (schedStep splits sq ssp).2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change schedStep splits (schedPos splits sq ssp (k + 1)).1 (schedPos splits sq ssp (k + 1)).2 = _
    rw [ih]; rfl

theorem schedTrips_zero_iff {splits : Nat → Nat} {sq ssp eq esp : Nat}
    (hle : sq < eq ∨ (sq = eq ∧ ssp ≤ esp))
    (hsp : sq < eq → ssp < splits sq) :
    schedTrips splits sq ssp eq esp = 0 ↔ (sq = eq ∧ ssp = esp) := by
  unfold schedTrips
  by_cases hlt : sq < eq
  · simp only [hlt, ↓reduceIte]
    have := hsp hlt
    omega
  · simp only [hlt, ↓reduceIte]
    omega

private theorem range_map_sum_succ_left (n : Nat) (f : Nat → Nat) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map fun d => f (d + 1)).sum := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih f]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

theorem schedTrips_step {splits : Nat → Nat} {sq ssp eq esp : Nat}
    (hle : sq < eq ∨ (sq = eq ∧ ssp ≤ esp))
    (hsp : sq < eq → ssp < splits sq)
    (hesp : sq = eq → esp < splits eq)
    (hne : ¬(sq = eq ∧ ssp = esp))
    (hpos : ∀ q, sq < q → q < eq → 1 ≤ splits q) :
    let nxt := schedStep splits sq ssp
    (nxt.1 < eq ∨ (nxt.1 = eq ∧ nxt.2 ≤ esp)) ∧
    (nxt.1 < eq → nxt.2 < splits nxt.1) ∧
    schedTrips splits sq ssp eq esp = 1 + schedTrips splits nxt.1 nxt.2 eq esp := by
  dsimp only
  unfold schedStep
  by_cases hlt : sq < eq
  · have hsp' := hsp hlt
    by_cases hinc : ssp + 1 < splits sq
    · rw [if_pos hinc]
      refine ⟨Or.inl hlt, fun _ => hinc, ?_⟩
      unfold schedTrips
      simp only [hlt, ↓reduceIte]
      omega
    · rw [if_neg hinc]
      have hsub1 : splits sq - ssp = 1 := by omega
      by_cases hlt2 : sq + 1 < eq
      · refine ⟨Or.inl hlt2, fun _ => hpos (sq + 1) (by omega) hlt2, ?_⟩
        unfold schedTrips
        simp only [hlt, hlt2, ↓reduceIte, Nat.sub_zero, hsub1]
        have hlen : eq - (sq + 1) = (eq - (sq + 1 + 1)) + 1 := by omega
        rw [hlen, range_map_sum_succ_left]
        have hcongr : ((List.range (eq - (sq + 1 + 1))).map fun d => splits (sq + 1 + (d + 1))) =
            ((List.range (eq - (sq + 1 + 1))).map fun d => splits (sq + 1 + 1 + d)) := by
          apply List.map_congr_left; intro d _; congr 1; omega
        rw [Nat.add_zero, hcongr]; omega
      · have heq2 : sq + 1 = eq := by omega
        refine ⟨Or.inr ⟨heq2, Nat.zero_le _⟩, fun h => by omega, ?_⟩
        unfold schedTrips
        simp only [hlt, show ¬(sq + 1 < eq) by omega, ↓reduceIte, hsub1,
          show eq - (sq + 1) = 0 by omega, List.range_zero, List.map_nil, List.sum_nil,
          Nat.add_zero, Nat.sub_zero]
  · have heq : sq = eq := by omega
    have hlt_sp : ssp < esp := by omega
    have hesp' : esp < splits eq := hesp heq
    have hinc : ssp + 1 < splits sq := by rw [heq]; omega
    rw [if_pos hinc]
    refine ⟨Or.inr ⟨heq, by omega⟩, fun h => by omega, ?_⟩
    unfold schedTrips
    simp only [hlt, ↓reduceIte]
    omega

theorem schedPos_spec {splits : Nat → Nat} {B sq ssp eq esp : Nat}
    (hle : sq < eq ∨ (sq = eq ∧ ssp ≤ esp))
    (hsqB : sq < B)
    (hssp : ssp < splits sq)
    (heqB : eq < B ∨ (eq = B ∧ esp = 0))
    (hesp : eq < B → esp < splits eq)
    (hpos : ∀ q, 1 ≤ splits q) :
    ∀ k, k ≤ schedTrips splits sq ssp eq esp →
      let p := schedPos splits sq ssp k
      (p.1 < eq ∨ (p.1 = eq ∧ p.2 ≤ esp)) ∧
      (p.1 < eq → p.2 < splits p.1) ∧
      sq ≤ p.1 ∧
      schedTrips splits p.1 p.2 eq esp = schedTrips splits sq ssp eq esp - k ∧
      (k < schedTrips splits sq ssp eq esp → p.1 < B ∧ p.2 < splits p.1 ∧ (p.1 < eq ∨ (p.1 = eq ∧ p.2 < esp))) ∧
      (k = schedTrips splits sq ssp eq esp → p = (eq, esp)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [schedPos]
    refine ⟨hle, fun _ => hssp, Nat.le_refl _, (Nat.sub_zero _).symm, ?_, ?_⟩
    · intro hTpos
      have hne : ¬(sq = eq ∧ ssp = esp) := by
        intro h; have := (schedTrips_zero_iff hle (fun _ => hssp)).mpr h; omega
      refine ⟨hsqB, hssp, by rcases hle with h | ⟨h1, h2⟩ <;> [exact Or.inl h; exact Or.inr ⟨h1, by omega⟩]⟩
    · intro hT0
      have := (schedTrips_zero_iff hle (fun _ => hssp)).mp hT0.symm
      exact Prod.ext this.1 this.2
  | succ k ih =>
    intro hk
    have hkle : k ≤ schedTrips splits sq ssp eq esp := by omega
    have hklt : k < schedTrips splits sq ssp eq esp := by omega
    obtain ⟨hple, hpsp, hsqp, hrem, hltinfo, _⟩ := ih hkle
    obtain ⟨hpB, hpspAll, hplt⟩ := hltinfo hklt
    have hne : ¬((schedPos splits sq ssp k).1 = eq ∧ (schedPos splits sq ssp k).2 = esp) := by
      rcases hplt with h | ⟨_, h⟩ <;> omega
    have hst := schedTrips_step hple hpsp (fun he => hesp (he ▸ hpB)) hne (fun q _ _ => hpos q)
    dsimp only
    have hstep_eq : schedPos splits sq ssp (k + 1) =
        schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2 := rfl
    rw [hstep_eq]
    have hrem' : schedTrips splits (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1
        (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).2 eq esp =
        schedTrips splits sq ssp eq esp - (k + 1) := by
      omega
    have hsq_mono : sq ≤ (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 := by
      unfold schedStep; split_ifs <;> omega
    refine ⟨hst.1, hst.2.1, hsq_mono, hrem', ?_, ?_⟩
    · intro hk1lt
      have hne' : ¬((schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 = eq ∧
          (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).2 = esp) := by
        intro h
        have := (schedTrips_zero_iff hst.1 hst.2.1).mpr h
        omega
      have hplt' : (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 < eq ∨
          ((schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 = eq ∧
           (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).2 < esp) := by
        rcases hst.1 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
      have hpB' : (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 < B := by
        rcases hplt' with h | ⟨h1, h2⟩
        · rcases heqB with hB | ⟨hB, _⟩ <;> omega
        · rcases heqB with hB | ⟨hB, h0⟩ <;> omega
      have hpsp' : (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).2 <
          splits (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1 := by
        rcases hplt' with h | ⟨h1, h2⟩
        · exact hst.2.1 h
        · rw [h1]; exact Nat.lt_trans h2 (hesp (h1 ▸ hpB'))
      exact ⟨hpB', hpsp', hplt'⟩
    · intro hk1eq
      have h0 : schedTrips splits (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).1
          (schedStep splits (schedPos splits sq ssp k).1 (schedPos splits sq ssp k).2).2 eq esp = 0 := by omega
      have := (schedTrips_zero_iff hst.1 hst.2.1).mp h0
      exact Prod.ext this.1 this.2

theorem schedQCount_eq (splits : Nat → Nat) (sq ssp : Nat) :
    ∀ k,
      let q := (schedPos splits sq ssp k).1
      sq ≤ q ∧
      qCount (schedQCh splits sq ssp) k =
        if schedQCh splits sq ssp k then q - sq else q - sq + 1 := by
  intro k
  induction k with
  | zero =>
    simp [schedPos, schedQCh, qCount]
  | succ k ih =>
    obtain ⟨hsq, hqc⟩ := ih
    have hstep : (schedPos splits sq ssp (k + 1)).1 =
        if (schedPos splits sq ssp k).2 + 1 < splits (schedPos splits sq ssp k).1 then
          (schedPos splits sq ssp k).1
        else (schedPos splits sq ssp k).1 + 1 := by
      simp only [schedPos, schedStep]; split_ifs <;> rfl
    have hqch : schedQCh splits sq ssp (k + 1) =
        !decide ((schedPos splits sq ssp k).2 + 1 < splits (schedPos splits sq ssp k).1) := by
      simp only [schedQCh, hstep]
      split_ifs with h <;> simp [h]
    have hqc_succ : qCount (schedQCh splits sq ssp) (k + 1) = (schedPos splits sq ssp k).1 - sq + 1 := by
      simp only [qCount, hqc]
      cases schedQCh splits sq ssp k <;> simp <;> omega
    dsimp only
    rw [hqc_succ, hqch, hstep]
    by_cases hinc : (schedPos splits sq ssp k).2 + 1 < splits (schedPos splits sq ssp k).1
    · rw [if_pos hinc, decide_eq_true hinc, Bool.not_true, if_neg (by decide)]
      exact ⟨hsq, rfl⟩
    · rw [if_neg hinc, decide_eq_false hinc, Bool.not_false, if_pos rfl]
      exact ⟨by omega, by omega⟩

theorem schedQCount_T {splits : Nat → Nat} {B sq ssp eq esp : Nat}
    (hle : sq < eq ∨ (sq = eq ∧ ssp ≤ esp))
    (hsqB : sq < B) (hssp : ssp < splits sq)
    (heqB : eq < B ∨ (eq = B ∧ esp = 0))
    (hesp : eq < B → esp < splits eq)
    (hpos : ∀ q, 1 ≤ splits q)
    (hTpos : 0 < schedTrips splits sq ssp eq esp) :
    qCount (schedQCh splits sq ssp) (schedTrips splits sq ssp eq esp) =
      if esp = 0 then eq - sq else eq - sq + 1 := by
  set T := schedTrips splits sq ssp eq esp
  have hT_eq : T = (T - 1) + 1 := by omega
  have hposT : schedPos splits sq ssp T = (eq, esp) :=
    (schedPos_spec hle hsqB hssp heqB hesp hpos T (Nat.le_refl T)).2.2.2.2.2 rfl
  obtain ⟨hsq_prev, hqc_prev⟩ := schedQCount_eq splits sq ssp (T - 1)
  have hprev_lt : T - 1 < T := by omega
  have hstep : schedStep splits (schedPos splits sq ssp (T - 1)).1 (schedPos splits sq ssp (T - 1)).2 = (eq, esp) := by
    have : schedPos splits sq ssp ((T - 1) + 1) = (eq, esp) := hT_eq ▸ hposT
    exact this
  have hqcT : qCount (schedQCh splits sq ssp) T = (schedPos splits sq ssp (T - 1)).1 - sq + 1 := by
    rw [hT_eq, qCount, hqc_prev]
    cases schedQCh splits sq ssp (T - 1) <;> simp <;> omega
  rw [hqcT]
  unfold schedStep at hstep
  split_ifs at hstep with hinc
  · have hqeq : (schedPos splits sq ssp (T - 1)).1 = eq := congrArg Prod.fst hstep
    have hspeq : (schedPos splits sq ssp (T - 1)).2 + 1 = esp := congrArg Prod.snd hstep
    have hesp_ne : esp ≠ 0 := by omega
    simp [hqeq, hesp_ne]
  · have hqeq : (schedPos splits sq ssp (T - 1)).1 + 1 = eq := congrArg Prod.fst hstep
    have hspeq : (0 : Nat) = esp := congrArg Prod.snd hstep
    have hesp0 : esp = 0 := hspeq.symm
    simp only [hesp0, ↓reduceIte]
    omega

theorem schedPrefQ_iff {splits : Nat → Nat} {B sq ssp eq esp : Nat}
    (hle : sq < eq ∨ (sq = eq ∧ ssp ≤ esp))
    (hsqB : sq < B) (hssp : ssp < splits sq)
    (heqB : eq < B ∨ (eq = B ∧ esp = 0))
    (hesp : eq < B → esp < splits eq)
    (hpos : ∀ q, 1 ≤ splits q)
    {k : Nat} (hk : k < schedTrips splits sq ssp eq esp)
    (hqk : schedQCh splits sq ssp k = true) :
    prefQ (schedQCh splits sq ssp) (schedTrips splits sq ssp eq esp) k =
      !schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1) := by
  set T := schedTrips splits sq ssp eq esp
  have hTpos : 0 < T := by omega
  have hspec := schedPos_spec hle hsqB hssp heqB hesp hpos k (Nat.le_of_lt hk)
  have hqle := hspec.1
  have hsqq := hspec.2.2.1
  have hqc := (schedQCount_eq splits sq ssp k).2
  rw [hqk] at hqc
  rw [if_pos rfl] at hqc
  have hqcT := schedQCount_T hle hsqB hssp heqB hesp hpos hTpos
  unfold prefQ schedAtEnd
  rw [hqk, Bool.true_and, hqc, hqcT]
  by_cases hesp0 : esp = 0
  · simp only [hesp0, ↓reduceIte, decide_true, Bool.or_true, Bool.and_true]
    by_cases hlt : (schedPos splits sq ssp k).1 + 1 < eq
    · have h1 : (schedPos splits sq ssp k).1 - sq + 1 < eq - sq := by omega
      have h2 : ¬(eq ≤ (schedPos splits sq ssp k).1 + 1) := by omega
      simp [h1, h2]
    · have h1 : ¬((schedPos splits sq ssp k).1 - sq + 1 < eq - sq) := by omega
      have h2 : eq ≤ (schedPos splits sq ssp k).1 + 1 := by omega
      simp [h1, h2]
  · simp only [hesp0, ↓reduceIte, decide_false, Bool.or_false]
    by_cases hlt : (schedPos splits sq ssp k).1 < eq
    · have h1 : (schedPos splits sq ssp k).1 - sq + 1 < eq - sq + 1 := by omega
      by_cases hne : (schedPos splits sq ssp k).1 + 1 = eq
      · simp [h1, hne]
      · have h2 : ¬(eq ≤ (schedPos splits sq ssp k).1 + 1) := by omega
        simp [h1, h2]
    · have hqe : (schedPos splits sq ssp k).1 = eq := by rcases hqle with h | ⟨h, _⟩ <;> omega
      have h1 : ¬((schedPos splits sq ssp k).1 - sq + 1 < eq - sq + 1) := by omega
      have h2 : eq ≤ (schedPos splits sq ssp k).1 + 1 := by omega
      have h3 : (schedPos splits sq ssp k).1 + 1 ≠ eq := by omega
      simp [h1, h2, h3]

/-! ## 2. `SafePagedMqaDlfRun` and Precondition Extraction -/

section Certificate
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

abbrev toNat0 (x : Tensor ℕ []) : ℕ := x

def pBase (L : Launch 𝕜) (o : ℕ) : ℕ :=
  (MemRead.intAt? L.param o .w64).getD 0 |>.toNat

/-- Context length lookup `context_lens[q, 0]` extended by `0` outside `q < B`. -/
def ctxLenOf {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) (q : ℕ) : ℕ :=
  if hq : q < sz.B then
    if hn : 0 < sz.Nn then toNat0 (i.context_lens ⟨q, hq⟩ ⟨0, hn⟩) else 0
  else 0

/-- Faithful `RunVal` DLF contract for `sm90_fp8_paged_mqa_logits` (`0fe5864333`):
1. `(memSpec (𝕜 := 𝕜)).pre L M₀` (standard host launch & TMA descriptor contract).
2. `SafePagedMqaLaunch L sz i` (at least one positive `context_lens` entry, excluding the verified
   all-zero `context_lens` OOB bug; non-wrapping launch extents).
3. Each SM `s < S` executes `T = schedTrips ...` tasks in both the math loop (`site 343`) and the
   TMA loop (`site 183`), with `T < 2^31`. -/
def SafePagedMqaDlfRun (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    (rv : RunVal 𝕜) : Prop :=
  (memSpec (𝕜 := 𝕜)).pre L M₀ ∧
  SafePagedMqaLaunch L sz i ∧
  ∀ s : Fin sz.S,
    let T := schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1))
    rv.ctaTrips 343 s.val = some (T : ℤ) ∧
    rv.ctaTrips 183 s.val = some (T : ℤ) ∧
    T < 2 ^ 31

structure DlfPreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : Prop where
  hValid : PagedMqaLogitsIn.Valid sz.L i.toPagedMqaLogitsIn
  hSched : PagedMqaLogitsIn.ScheduleValid sz.SPLIT sz.S i.toPagedMqaLogitsIn i.schedule_meta
  hB_pos : 0 < sz.B
  hNn : sz.Nn = 1
  hL_pos : 0 < sz.L
  hSPLIT : sz.SPLIT = 256
  hL_div : sz.L % 256 = 0
  hgx : L.nctaid.x = sz.S
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hload_0 : MemRead.load L.param 0 .w32 = some (.int (sz.B : ℤ))
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (pBase L 16 : ℤ))
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (pBase L 48 : ℤ))
  hb16_lt : pBase L 16 < 2 ^ 64
  hb48_lt : pBase L 48 < 2 ^ 64
  hSchedCell : ∀ (s : Fin (sz.S + 1)) (c : Fin 2),
    MemRead.load M₀ (pBase L 48 + (s.val * 2 + c.val) * 4) .w32 = some (.int (i.schedule_meta s c : ℤ)) ∧
    pBase L 48 + (s.val * 2 + c.val) * 4 + 4 ≤ 2 ^ 64 ∧ i.schedule_meta s c < 2 ^ 32
  hCtxCell : ∀ (b : Fin sz.B) (ht : 0 < sz.Nn),
    MemRead.load M₀ (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
    pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 ∧ i.context_lens b ⟨0, ht⟩ < 2 ^ 32
  htmap64 : ∃ m, L.tmaps 64 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 8192
  htmap192 : ∃ m, L.tmaps 192 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 8192
  htmap320 : ∃ m, L.tmaps 320 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 256
  htmap448 : ∃ m, L.tmaps 448 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 256

private theorem load_of_intAt_eq {m : Mem 𝕜} {a : Addr} {w : Width} {z : ℤ}
    (h : MemRead.intAt? m a w = some z) : MemRead.load m a w = some (.int z) := by
  unfold MemRead.intAt? at h
  cases hld : MemRead.load m a w with
  | none => rw [hld] at h; cases h
  | some v =>
    cases v with
    | int z' =>
      rw [hld] at h
      have := Option.some.inj h
      subst this; rfl
    | _ => rw [hld] at h; cases h

private theorem dlf_summary_params :
    summary.params = [(48, .w64), (16, .w64), (32, .w64), (8, .w32), (24, .w64), (4, .w32)] := rfl

private theorem hb_tmap_q : binding "tensor_map_q" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_tmap_kv : binding "tensor_map_kv" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_tmap_kvs : binding "tensor_map_kv_scales" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_10"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem hb_tmap_w : binding "tensor_map_weights" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11"
    0 .base (.pointer (.float .fp32))) := rfl

theorem extract_dlf_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    DlfPreFacts L M₀ sz i := by
  have hParamFit : MemIntFits L.param := hL.2.2.2.2.2
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i hSp
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  obtain ⟨_, _, _, hDescs, _, hall⟩ := hSp
  have ⟨hmem, _, _, _, _, _, _⟩ := hall { B, Nn, H, D, NP, BS, MB, L := L_s, S := S_s, SPLIT } s i hpre_orig
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_paged_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, hB_pos, _, _, _, _, _, hL_pos, hL_mod⟩, hSched, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hctx_in, _, hsch_in, _, hB_in, _, hSPLIT_in, hNn_in, _, _, _, hGrid_in, _⟩
  have hSPLIT_u := hSPLIT_in PUnit.unit
  have hNn_u := hNn_in PUnit.unit
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hSPLIT_u hNn_u hGrid_in
  have hSPLIT_eq : SPLIT = 256 := by omega
  have hNn_eq : Nn = 1 := by omega
  have hL_div : L_s % 256 = 0 := hSPLIT_eq ▸ hL_mod
  have hgx : L.nctaid.x = S_s := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (B : ℤ) := by
    have h := hB_in PUnit.unit
    cases h0 : MemRead.intAt? L.param 0 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
    | some z =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
      exact congrArg some h
  have hload0 : MemRead.load L.param 0 .w32 = some (.int (B : ℤ)) := load_of_intAt_eq hint0
  have hp16_ex : ∃ z16 : ℤ, MemRead.intAt? L.param 16 .w64 = some z16 := by
    have hc := hctx_in ⟨⟨0, hB_pos⟩, ⟨0, by dsimp only; omega⟩, ()⟩
    cases h16 : MemRead.intAt? L.param 16 .w64 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h16] at hc
    | some z => exact ⟨z, rfl⟩
  obtain ⟨z16, hz16⟩ := hp16_ex
  have hld16 : MemRead.load L.param 16 .w64 = some (.int z16) := load_of_intAt_eq hz16
  have hfit16 := hParamFit 16 .w64 z16 hld16
  simp only [Width.bits] at hfit16
  have hp48_ex : ∃ z48 : ℤ, MemRead.intAt? L.param 48 .w64 = some z48 := by
    have hc := hsch_in ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, by decide⟩, ()⟩
    cases h48 : MemRead.intAt? L.param 48 .w64 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h48] at hc
    | some z => exact ⟨z, rfl⟩
  obtain ⟨z48, hz48⟩ := hp48_ex
  have hld48 : MemRead.load L.param 48 .w64 = some (.int z48) := load_of_intAt_eq hz48
  have hfit48 := hParamFit 48 .w64 z48 hld48
  simp only [Width.bits] at hfit48
  have hb16_eq : (pBase L 16 : ℤ) = z16 := by
    unfold pBase; rw [hz16]; exact Int.toNat_of_nonneg hfit16.1
  have hb48_eq : (pBase L 48 : ℤ) = z48 := by
    unfold pBase; rw [hz48]; exact Int.toNat_of_nonneg hfit48.1
  have hSchedCell : ∀ (sm : Fin (S_s + 1)) (c : Fin 2),
      MemRead.load M₀ (pBase L 48 + (sm.val * 2 + c.val) * 4) .w32 = some (.int (i.schedule_meta sm c : ℤ)) ∧
      pBase L 48 + (sm.val * 2 + c.val) * 4 + 4 ≤ 2 ^ 64 ∧ i.schedule_meta sm c < 2 ^ 32 := by
    intro sm c
    have hv := hsch_in ⟨sm, c, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hz48] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.2.1 _ rfl ⟨sm, c, ⟨⟩⟩ (pBase L 48 + ((sm.val : ℤ) * 2 + (c.val : ℤ)) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hz48, ← hb48_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 48 + ((sm.val : ℤ) * 2 + (c.val : ℤ)) * 4).toNat = pBase L 48 + (sm.val * 2 + c.val) * 4 := by omega
    have h_bound : pBase L 48 + (sm.val * 2 + c.val) * 4 + 4 ≤ 2 ^ 64 := by omega
    cases hld : M₀.load (pBase L 48 + (sm.val * 2 + c.val) * 4) .w32 with
    | none => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb48_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.schedule_meta sm c : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        subst hz_eq
        have hbd := hM _ .w32 _ hld
        exact ⟨hld, h_bound, by exact_mod_cast hbd.2⟩
  have hCtxCell : ∀ (b : Fin B) (ht : 0 < Nn),
      MemRead.load M₀ (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
      pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 ∧ i.context_lens b ⟨0, ht⟩ < 2 ^ 32 := by
    intro b ht
    have hv := hctx_in ⟨b, ⟨0, ht⟩, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hz16, hNn_eq] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨b, ⟨0, ht⟩, ⟨⟩⟩ (pBase L 16 + (b.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hz16, hNn_eq, ← hb16_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 16 + (b.val : ℤ) * 4).toNat = pBase L 16 + b.val * 4 := by omega
    have h_bound : pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 := by omega
    cases hld : M₀.load (pBase L 16 + b.val * 4) .w32 with
    | none => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb16_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.context_lens b ⟨0, ht⟩ : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        subst hz_eq
        have hbd := hM _ .w32 _ hld
        exact ⟨hld, h_bound, by exact_mod_cast hbd.2⟩
  have htmap64 : ∃ m, L.tmaps 64 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 8192 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_q") (desc := { box := [128, 64], swizzle := 128, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_q (p := params[8]'(by decide)) (List.getElem_mem _) rfl (w := .w8) rfl
  have htmap192 : ∃ m, L.tmaps 192 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 8192 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_kv") (desc := { box := [128, 64, 1], swizzle := 128, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_kv (p := params[9]'(by decide)) (List.getElem_mem _) rfl (w := .w8) rfl
  have htmap320 : ∃ m, L.tmaps 320 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 256 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_kv_scales") (desc := { box := [64, 1], swizzle := 0, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_kvs (p := params[10]'(by decide)) (List.getElem_mem _) rfl (w := .w32) rfl
  have htmap448 : ∃ m, L.tmaps 448 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 256 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_weights") (desc := { box := [64, 1], swizzle := 0, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_w (p := params[11]'(by decide)) (List.getElem_mem _) rfl (w := .w32) rfl
  exact ⟨hValid, hSched, hB_pos, hNn_eq, hL_pos, hSPLIT_eq, hL_div, hgx, hgy, hgz,
    hload0, by rwa [← hb16_eq] at hld16, by rwa [← hb48_eq] at hld48,
    by omega, by omega, hSchedCell, hCtxCell, htmap64, htmap192, htmap320, htmap448⟩

private theorem schedSplitsOf_eq_spec {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (F : DlfPreFacts L M₀ sz i) (b : Fin sz.B) :
    schedSplitsOf (ctxLenOf i) b.val = i.toPagedMqaLogitsIn.splits 256 b := by
  have hNn := F.hNn
  dsimp only [schedSplitsOf, ctxLenOf, PagedMqaLogitsIn.splits, GetElem.getElem]
  simp only [b.isLt, ↓reduceDIte, show 0 < sz.Nn by omega]
  have hsub : sz.Nn - 1 = 0 := by omega
  rw [hsub]
  simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]
  rfl

theorem dlf_sched_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (s : Fin sz.S) :
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    sq < sz.B ∧ ssp < splits sq ∧ ssp * 256 < sz.L ∧
    (eq < sz.B ∨ (eq = sz.B ∧ esp = 0)) ∧
    (eq < sz.B → esp < splits eq) ∧
    esp * 256 ≤ sz.L ∧
    (sq < eq ∨ (sq = eq ∧ ssp ≤ esp)) := by
  have hS := F.hSched
  have hNn := F.hNn
  have hL_pos := F.hL_pos
  have hL_div := F.hL_div
  rw [F.hSPLIT] at hS
  obtain ⟨h0, hlast, hitem, hmono⟩ := hS
  dsimp only [GetElem.getElem] at h0 hlast hitem hmono
  have hnot_all_zero : ¬ (∀ b : Fin sz.B, (Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 + 256 - 1) / 256 = 0) := by
    obtain ⟨b0, t0, hpos⟩ := hSafe.1
    intro hall
    have hb0 := hall b0
    have ht0 : t0.val = 0 := by have := t0.isLt; omega
    have hsub : sz.Nn - 1 = 0 := by omega
    have hget : Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b0) (sz.Nn - 1) 0 = toNat0 (i.context_lens b0 t0) := by
      rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]
      change i.context_lens b0 ⟨0, by omega⟩ = i.context_lens b0 t0
      congr 1; exact Fin.ext ht0.symm
    change (Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b0) (sz.Nn - 1) 0 + 256 - 1) / 256 = 0 at hb0
    rw [hget] at hb0
    have hpos' : 0 < toNat0 (i.context_lens b0 t0) := hpos
    omega
  have hsplits_le : ∀ b : Fin sz.B, i.toPagedMqaLogitsIn.splits 256 b * 256 ≤ sz.L := by
    intro b
    dsimp only [PagedMqaLogitsIn.splits, GetElem.getElem]
    set c : ℕ := i.context_lens b ⟨0, by omega⟩
    have hcl : c ≤ sz.L := (F.hValid.2 b ⟨0, by omega⟩).1
    have hsub : sz.Nn - 1 = 0 := by omega
    have hget : Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 = c := by
      rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]; rfl
    change max 1 ((Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 + 256 - 1) / 256) * 256 ≤ sz.L
    rw [hget]
    have hL256 : 256 ≤ sz.L := by omega
    have hdiv : (c + 256 - 1) / 256 * 256 ≤ sz.L := by
      have h1 : sz.L = (sz.L / 256) * 256 := by omega
      have h2 : (c + 256 - 1) / 256 ≤ sz.L / 256 := by omega
      nlinarith
    rcases le_total 1 ((c + 256 - 1) / 256) with hm | hm
    · rw [max_eq_right hm]; exact hdiv
    · rw [max_eq_left hm]; omega
  have hsq_all : toNat0 (i.schedule_meta s.castSucc 0) < sz.B ∧
      toNat0 (i.schedule_meta s.castSucc 1) < schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0)) ∧
      toNat0 (i.schedule_meta s.castSucc 1) * 256 < sz.L := by
    rcases hitem s with ⟨hall, _⟩ | ⟨b, hbeq, hsp⟩
    · exact absurd hall hnot_all_zero
    · have hsq_lt : toNat0 (i.schedule_meta s.castSucc 0) < sz.B := by rw [← hbeq]; exact b.isLt
      have hsp_eq := schedSplitsOf_eq_spec F b
      refine ⟨hsq_lt, ?_, ?_⟩
      · rw [← hbeq, hsp_eq]; exact hsp
      · have hle := hsplits_le b
        have hsp' : toNat0 (i.schedule_meta s.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 b := hsp
        have hlt : (toNat0 (i.schedule_meta s.castSucc 1) + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 b * 256 :=
          Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hsp')
        omega
  have heq_all : (toNat0 (i.schedule_meta s.succ 0) < sz.B ∨
        (toNat0 (i.schedule_meta s.succ 0) = sz.B ∧ toNat0 (i.schedule_meta s.succ 1) = 0)) ∧
      (toNat0 (i.schedule_meta s.succ 0) < sz.B →
        toNat0 (i.schedule_meta s.succ 1) < schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.succ 0))) ∧
      toNat0 (i.schedule_meta s.succ 1) * 256 ≤ sz.L := by
    by_cases hlast_s : s.val + 1 = sz.S
    · have hfin : s.succ = Fin.last sz.S := Fin.ext (by simp [hlast_s])
      rw [hfin]
      have he0 : toNat0 (i.schedule_meta (Fin.last sz.S) 0) = sz.B := congrArg Prod.fst hlast
      have he1 : toNat0 (i.schedule_meta (Fin.last sz.S) 1) = 0 := congrArg Prod.snd hlast
      exact ⟨Or.inr ⟨he0, he1⟩, fun h => by omega, by rw [he1]; omega⟩
    · let s' : Fin sz.S := ⟨s.val + 1, by have := s.isLt; omega⟩
      have hfin : s.succ = s'.castSucc := Fin.ext rfl
      rw [hfin]
      rcases hitem s' with ⟨hall, _⟩ | ⟨b, hbeq, hsp⟩
      · exact absurd hall hnot_all_zero
      · have hle := hsplits_le b
        have hsp_eq := schedSplitsOf_eq_spec F b
        have hsp' : toNat0 (i.schedule_meta s'.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 b := hsp
        have hlt : toNat0 (i.schedule_meta s'.castSucc 1) * 256 < sz.L := by
          have : (toNat0 (i.schedule_meta s'.castSucc 1) + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 b * 256 :=
            Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hsp')
          omega
        exact ⟨Or.inl (by rw [← hbeq]; exact b.isLt), fun _ => by rw [← hbeq, hsp_eq]; exact hsp, by omega⟩
  exact ⟨hsq_all.1, hsq_all.2.1, hsq_all.2.2, heq_all.1, heq_all.2.1, heq_all.2.2, hmono s⟩

/-! ## 3. Exact Copy of `Summary.lean` Terms (Private, Definitional `rfl` Bridge) -/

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
private def t36 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.const 3))) (SymTerm.const 3)
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 0))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t35) (SymTerm.const 1)
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t40 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t40) (SymTerm.const 1)) (SymTerm.const 1))
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t21) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t43 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t21) (t42)) (SymTerm.const 3)
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 0))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t44) (SymTerm.const 0)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 8))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 8))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t48 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t47) (SymTerm.const 0)
private def t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 16))
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 16))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t51 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t50) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t53 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t52) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t54 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t52) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.const 3))) (SymTerm.const 3)
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 0)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t53) (SymTerm.const 1)
private def t57 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t60 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t59)) (SymTerm.const 1) (SymTerm.const 0)))
private def t61 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t60) (SymTerm.const 0)
private def t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 8)
private def t63 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t59)) (SymTerm.const 1) (SymTerm.const 0)))
private def t64 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t63) (SymTerm.const 0)
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 16)
private def t66 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (t58)
private def t67 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t66) (SymTerm.const 0)
private def t68 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t68) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 1)
private def t70 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.const 1) (SymTerm.const 0))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w64) (Width.w64)) (SymTerm.var (Var.ctaTrips 183))) (SymTerm.const 1))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.const 1)
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 18446744073709551614)
private def t74 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (t74)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.const 1)
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 0)
private def t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t76) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t76) (t3)) (t77))
private def t79 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t75)) (SymTerm.app1 (Fn1.pnot) (t78))
private def t80 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t81 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t80) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.const 3))) (SymTerm.const 3)
private def t83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 0))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t81)) (SymTerm.const 1)
private def t85 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t86 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t85)) (SymTerm.const 1)) (SymTerm.const 1))
private def t87 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t87) (SymTerm.const 1)
private def t89 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))) (t87))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t88) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t88) (t3)) (t77))))
private def t90 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t90) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t92 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t90) (t91)) (SymTerm.const 3)
private def t93 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 0))
private def t94 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t93) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 8))
private def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 8))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t96) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 16))
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 16))
private def t100 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t99) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t101 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 67108864) (SymTerm.var (Var.iter 0))
private def t102 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 237568) (SymTerm.var (Var.tid))) (t101)
private def t103 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t93))
private def t104 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t96)
private def t105 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t99)
private def t106 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 241664) (SymTerm.var (Var.tid))) (t101)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t53)) (SymTerm.const 1)
private def t108 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t60) (SymTerm.const 1)) (SymTerm.const 0)
private def t109 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t63) (SymTerm.const 1)) (SymTerm.const 0)
private def t110 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t66) (SymTerm.const 1)) (SymTerm.const 0)
private def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 291840) (SymTerm.var (Var.tid))) (t101)
private def t112 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 295936) (SymTerm.var (Var.tid))) (t101)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1007) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (SymTerm.const 4)
private def t126 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1013) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t127 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t125) (t126)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 1)
private def t129 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1034) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t130 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t1) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t131 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4)
private def t133 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t132) (t130)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 1)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1035) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (SymTerm.const 4)
private def t136 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1036) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t137 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t135) (t136)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t129) (SymTerm.const 1)
private def t139 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t134) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t140 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t138) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)

/-! ## 4. Compact `evalValWith` / `evalIntExt` Helpers -/

private theorem ity_read_mod_local (bas : Basic) (w : Width) (x : ℤ) :
    ITy.read ⟨bas, w⟩ x % 2 ^ w.bits = x % 2 ^ w.bits := by
  cases bas <;> simp only [ITy.read, toSigned, reduceCtorEq, ↓reduceIte]
  split_ifs
  · rw [show x - 2 ^ w.bits = x + (-1) * 2 ^ w.bits by ring, Int.add_mul_emod_self_right]
  · rfl

theorem evW_const {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (n : ℕ) :
    DlfSummary.evalValWith onC allowR env M₀ (.const (OfNat.ofNat n)) = some (.int (n : ℤ)) := rfl

theorem evW_sub_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hle : y ≤ x) (hx : x < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) a b) =
      some (.int ((x - y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    toSigned, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
  have h1 : ¬((2 : ℤ) ^ 63 ≤ (x : ℤ)) := by omega
  have h2 : ¬((2 : ℤ) ^ 63 ≤ (y : ℤ)) := by omega
  simp only [h1, h2, ↓reduceIte]
  have : ((x : ℤ) - (y : ℤ)) % 2 ^ 64 = ((x - y : ℕ) : ℤ) := by omega
  exact this

theorem evW_max_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .max ⟨.s, .w64⟩) a b) =
      some (.int ((max x y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    toSigned, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
  have h1 : ¬((2 : ℤ) ^ 63 ≤ (x : ℤ)) := by omega
  have h2 : ¬((2 : ℤ) ^ 63 ≤ (y : ℤ)) := by omega
  simp only [h1, h2, ↓reduceIte]
  have : max (x : ℤ) (y : ℤ) % 2 ^ 64 = ((max x y : ℕ) : ℤ) := by omega
  exact this

theorem evW_setp_le_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) a b) =
      some (.int (if x ≤ y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, toSigned, Width.bits,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have h1 : ¬((2 : ℤ) ^ 63 ≤ (x : ℤ)) := by omega
  have h2 : ¬((2 : ℤ) ^ 63 ≤ (y : ℤ)) := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases h : x ≤ y <;> simp [h]

theorem evW_add_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x + y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) =
      some (.int ((x + y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod_local bas .w32 x, ity_read_mod_local bas .w32 y, ← Int.add_emod]
  simp only [Width.bits]
  rw [show (x : ℤ) + (y : ℤ) = ((x + y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxy)

theorem evW_sub1_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx0 : 0 < x) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) a (.const 4294967295)) =
      some (.int ((x - 1 : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod_local .s .w32 x, ity_read_mod_local .s .w32 4294967295, ← Int.add_emod]
  simp only [Width.bits]
  have : ((x : ℤ) + 4294967295) % 2 ^ 32 = ((x - 1 : ℕ) : ℤ) := by omega
  exact this

theorem evW_add_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x + y < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) =
      some (.int ((x + y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod_local bas .w64 x, ity_read_mod_local bas .w64 y, ← Int.add_emod]
  simp only [Width.bits]
  rw [show (x : ℤ) + (y : ℤ) = ((x + y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxy)

theorem evW_sub_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hle : y ≤ x) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) =
      some (.int ((x - y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.sub_emod, ity_read_mod_local bas .w32 x, ity_read_mod_local bas .w32 y, ← Int.sub_emod]
  simp only [Width.bits]
  have : ((x : ℤ) - (y : ℤ)) % 2 ^ 32 = ((x - y : ℕ) : ℤ) := by omega
  exact this

theorem evW_mulLo_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x * y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) =
      some (.int ((x * y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.mul_emod, ity_read_mod_local bas .w32 x, ity_read_mod_local bas .w32 y, ← Int.mul_emod]
  simp only [Width.bits]
  rw [show (x : ℤ) * (y : ℤ) = ((x * y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxy)

theorem evW_mulWide_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a b) =
      some (.int ((x * y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.dbl,
    Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : x * y < 2 ^ 64 := by
    calc x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hx hy
      _ = 2 ^ 64 := by decide
  rw [show (x : ℤ) * (y : ℤ) = ((x * y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evW_shl_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hs : s < 32) (hlt : x * 2 ^ s < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shl ⟨.b, .w32⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x * 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  have hclamp : min (OfNat.ofNat s : ℤ).toNat 32 = s := by
    change min (s : ℤ).toNat 32 = s; omega
  rw [hclamp, show (x : ℤ) * (2 : ℤ) ^ s = ((x * 2 ^ s : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evW_shr_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hs : s < 32) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x / 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hclamp : min (OfNat.ofNat s : ℤ).toNat 32 = s := by
    change min (s : ℤ).toNat 32 = s; omega
  rw [hclamp, show (x : ℤ) / (2 : ℤ) ^ s = ((x / 2 ^ s : ℕ) : ℤ) by exact_mod_cast rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)

theorem evW_shr_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hs : s < 64) (hx : x < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w64⟩) a (.const (OfNat.ofNat s))) =
      some (.int ((x / 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hclamp : min (OfNat.ofNat s : ℤ).toNat 64 = s := by
    change min (s : ℤ).toNat 64 = s; omega
  rw [hclamp, show (x : ℤ) / (2 : ℤ) ^ s = ((x / 2 ^ s : ℕ) : ℤ) by exact_mod_cast rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)

theorem evW_cvtData_u64_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w32) (.int false .w64) .w32 .w64) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some]
  have hrun : Fn1.evalVal M₀ (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w32) (.int false .w64) .w32 .w64) (.int x) =
      Scratch.run (.cvt none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w32) (.int false .w64) .w32 .w64 ⟨0⟩ (Scratch.r 1))
        (.bits .w32) 0 [.int x] := rfl
  rw [hrun]
  have hchop : Val.chop (𝕜 := 𝕜) .w64 .w64 (.int x) = some (.int x) := by
    simp [Val.chop, Width.halves, Width.bits]
  have hwiden : ITy.widen ⟨.u, .w32⟩ .w32 (Val.int (𝕜 := 𝕜) ((x : ℤ) % 2 ^ 32)) = some (.int ((x : ℤ) % 2 ^ 32)) := by
    simp [ITy.widen, Width.bits]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, withSome, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, hchop, Val.bits?, CTy.width, CTy.ity,
    Width.bits, Bool.false_eq_true, hwiden, upd, Option.bind_some, Option.some.injEq, Val.int.injEq]
  have : ((x : ℤ) % 2 ^ 32) = (x : ℤ) := by omega
  exact this

theorem evW_cvt_u64_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, Bool.false_and, false_and, ↓reduceIte, Fn1.eval,
    Width.bits, toSigned, Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

theorem evW_cvt_u64_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w64 false .w64 .w64) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, Bool.false_and, false_and, ↓reduceIte, Fn1.eval,
    Width.bits, toSigned, Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

private theorem fast_div3 (x : ℕ) (hx : x < 2 ^ 32) : (x * 2863311531) / 2 ^ 33 = x / 3 := by
  omega

theorem evW_and1_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 1)) =
      some (.int ((x % 2 : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hbx : bitsOf .w32 (x : ℤ) = x := by
    unfold bitsOf; simp only [Width.bits]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (x : ℤ) < 2 ^ 32)]
    exact Int.toNat_natCast x
  have hb1 : bitsOf .w32 1 = 1 := by decide
  rw [hbx, hb1]
  have h1 : x &&& 1 = x % 2 := by simpa using Nat.and_two_pow_sub_one_eq_mod x 1
  rw [h1]; omega

theorem evW_not_and1_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.iun .not ⟨.b, .w32⟩) a) (.const 1)) =
      some (.int ((parNat ((x : ℤ) - 1) : ℕ) : ℤ)) := by
  have hnot : DlfSummary.evalValWith onC allowR env M₀ (.app1 (.iun .not ⟨.b, .w32⟩) a) =
      some (.int ((2 ^ 32 - 1 - x : ℕ) : ℤ)) := by
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    omega
  rw [evW_and1_u32 hnot (by omega)]
  simp only [Option.some.injEq, Val.int.injEq, parNat]
  omega

theorem evW_setp_eq {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31)
    (hw : w = .w32 ∨ w = .w64 := by simp) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.s, w⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, toSigned,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hbits : 2 ^ 31 ≤ (2 : ℤ) ^ (w.bits - 1) := by
    rcases hw with rfl | rfl <;> decide
  have hx2 : ¬((2 : ℤ) ^ (w.bits - 1) ≤ (x : ℤ)) := by omega
  have hy2 : ¬((2 : ℤ) ^ (w.bits - 1) ≤ (y : ℤ)) := by omega
  simp only [hx2, hy2, ↓reduceIte]
  by_cases h : x = y <;> simp [h]

theorem evW_setp_ne {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31)
    (hw : w = .w32 ∨ w = .w64 := by simp) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .ne ⟨.s, w⟩) a b) =
      some (.int (if x ≠ y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, toSigned,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hbits : 2 ^ 31 ≤ (2 : ℤ) ^ (w.bits - 1) := by
    rcases hw with rfl | rfl <;> decide
  have hx2 : ¬((2 : ℤ) ^ (w.bits - 1) ≤ (x : ℤ)) := by omega
  have hy2 : ¬((2 : ℤ) ^ (w.bits - 1) ≤ (y : ℤ)) := by omega
  simp only [hx2, hy2, ↓reduceIte]
  by_cases h : x = y <;> simp [h]

theorem evW_setp_lt_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) a b) =
      some (.int (if x < y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x < y <;> simp [h]

theorem evW_setp_ge_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) a b) =
      some (.int (if y ≤ x then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    reduceCtorEq, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : y ≤ x <;> simp [h]

theorem evW_pnot {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {p : Bool}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int (if p then 1 else 0))) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 .pnot a) =
      some (.int (if !p then 1 else 0)) := by
  cases p <;> simp [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Fn1.evalVal, Fn1.isData, Fn1.eval]

theorem evW_pand {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {p q : Bool}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int (if p then 1 else 0)))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int (if q then 1 else 0))) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.pbin .and) a b) =
      some (.int (if p && q then 1 else 0)) := by
  cases p <;> cases q <;> simp [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evW_por {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {p q : Bool}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int (if p then 1 else 0)))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int (if q then 1 else 0))) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.pbin .or) a b) =
      some (.int (if p || q then 1 else 0)) := by
  cases p <;> cases q <;> simp [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]

theorem evW_selp_true {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm}
    (hc : DlfSummary.evalValWith onC allowR env M₀ c = some (.int 1)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp c a b) =
      DlfSummary.evalValWith onC allowR env M₀ a := by
  simp [DlfSummary.evalValWith, Option.bind_eq_bind, hc]

theorem evW_selp_false {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm}
    (hc : DlfSummary.evalValWith onC allowR env M₀ c = some (.int 0)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp c a b) =
      DlfSummary.evalValWith onC allowR env M₀ b := by
  simp [DlfSummary.evalValWith, Option.bind_eq_bind, hc]

theorem evW_initCell32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {addr : ℕ} {v : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int addr))
    (hld : MemRead.load M₀ addr .w32 = some (.int v)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.initCell .w32) a) = some (.int v) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalVal,
    Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hld]

theorem evW_nb_of_q {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {qT : SymTerm} {q : ℕ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hqT : DlfSummary.evalValWith onC allowR env M₀ qT = some (.int q))
    (hqB : q < sz.B) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.shr ⟨.u, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app1 (.initCell .w32)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 16 .w64))
              (.app2 (.mulWide ⟨.u, .w32⟩) qT (.const 4))))
          (.const 63))
        (.const 6)) =
      some (.int (schedNumBlocksOf (ctxLenOf i) q : ℕ)) := by
  have hNn : 0 < sz.Nn := by have := F.hNn; omega
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hctx := F.hCtxCell ⟨q, hqB⟩ hNn
  have hctx_bnd := hctx.2.1
  have hcl : toNat0 (i.context_lens ⟨q, hqB⟩ ⟨0, hNn⟩) ≤ sz.L := (F.hValid.2 ⟨q, hqB⟩ ⟨0, hNn⟩).1
  dsimp only [toNat0] at hcl
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hm := evW_mulWide_u32 hqT (evW_const 4) (by omega) (by decide)
  have hadd64 := evW_add_u64 (bas := .s) (show DlfSummary.evalValWith onC allowR env M₀ (.var (.param 16 .w64)) = some (.int (pBase L 16 : ℤ)) by simp [DlfSummary.evalValWith, hp16]) hm (by dsimp only at hctx_bnd; omega)
  have hcell := evW_initCell32 hadd64 hctx.1
  have hadd32 := evW_add_u32 (bas := .s) hcell (evW_const 63) (by omega)
  have hshr := evW_shr_u32 hadd32 (by decide : 6 < 32) (by omega)
  rw [hshr]
  simp only [Option.some.injEq, Val.int.injEq, schedNumBlocksOf, ctxLenOf, hqB, hNn, ↓reduceDIte]
  rfl

private theorem evW_sched_base {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    DlfSummary.evalValWith onC allowR env M₀ t1 = some (.int sq) ∧
    DlfSummary.evalValWith onC allowR env M₀ t3 = some (.int eq) ∧
    DlfSummary.evalValWith onC allowR env M₀ t4 = some (.int (ssp * 4 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t5 = some (.int (esp * 4 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t6 = some (.int (if sq = eq ∧ ssp = esp then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t7 = some (.int (if sq = eq ∧ ssp = esp then 0 else 1)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t70 = some (.int (if sq = eq ∧ ssp = esp then 0 else 1)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t77 = some (.int (if esp = 0 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t130 = some (.int (schedNumBlocksOf (ctxLenOf i) sq : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t132 = some (.int (ssp * 4 + 4 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t133 =
      some (.int (if ssp + 1 < schedSplitsOf (ctxLenOf i) sq then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t134 = some (.int (sq + 1 : ℕ)) := by
  have hb := dlf_sched_bounds F hSafe s
  have hS_lt : sz.S < 2 ^ 30 := hSafe.2.2.2.2.1
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hNn : 0 < sz.Nn := by have := F.hNn; omega
  have hsc00 := F.hSchedCell s.castSucc 0
  have hsc01 := F.hSchedCell s.castSucc 1
  have hsc10 := F.hSchedCell s.succ 0
  have hsc11 := F.hSchedCell s.succ 1
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one] at hsc00 hsc01 hsc10 hsc11
  have hp48e : DlfSummary.evalValWith onC allowR env M₀ (.var (.param 48 .w64)) = some (.int (pBase L 48 : ℤ)) := by
    simp [DlfSummary.evalValWith, hp48]
  have hcxe : DlfSummary.evalValWith onC allowR env M₀ (.var (.sreg .ctaidX)) = some (.int s.val) := by
    simp [DlfSummary.evalValWith, hcx]
  have ht0 : DlfSummary.evalValWith onC allowR env M₀ t0 = some (.int (pBase L 48 + (s.val * 2 + 0) * 4 : ℕ)) := by
    unfold t0
    have hm := evW_mulWide_u32 hcxe (evW_const 8) (by have := s.isLt; omega) (by decide)
    have ha := evW_add_u64 (bas := .s) hp48e hm (by omega)
    rw [show pBase L 48 + s.val * 8 = pBase L 48 + (s.val * 2 + 0) * 4 by omega] at ha
    exact ha
  have ht1 : DlfSummary.evalValWith onC allowR env M₀ t1 = some (.int (toNat0 (i.schedule_meta s.castSucc 0) : ℕ)) :=
    evW_initCell32 ht0 hsc00.1
  have ht2 : DlfSummary.evalValWith onC allowR env M₀ t2 = some (.int (pBase L 48 + ((s.val + 1) * 2 + 0) * 4 : ℕ)) := by
    unfold t2
    have ha := evW_add_u64 (bas := .b) ht0 (evW_const 8) (by omega)
    rw [show pBase L 48 + (s.val * 2 + 0) * 4 + 8 = pBase L 48 + ((s.val + 1) * 2 + 0) * 4 by omega] at ha
    exact ha
  have ht3 : DlfSummary.evalValWith onC allowR env M₀ t3 = some (.int (toNat0 (i.schedule_meta s.succ 0) : ℕ)) :=
    evW_initCell32 ht2 hsc10.1
  have ht4_a : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t0 (.const 4)) =
      some (.int (pBase L 48 + (s.val * 2 + 1) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .b) ht0 (evW_const 4) (by omega)
    rw [show pBase L 48 + (s.val * 2 + 0) * 4 + 4 = pBase L 48 + (s.val * 2 + 1) * 4 by omega] at ha
    exact ha
  have ht4 : DlfSummary.evalValWith onC allowR env M₀ t4 = some (.int (toNat0 (i.schedule_meta s.castSucc 1) * 4 : ℕ)) := by
    unfold t4
    exact evW_shl_u32 (evW_initCell32 ht4_a hsc01.1) (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
  have ht5_a : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t2 (.const 4)) =
      some (.int (pBase L 48 + ((s.val + 1) * 2 + 1) * 4 : ℕ)) := by
    have ha := evW_add_u64 (bas := .b) ht2 (evW_const 4) (by omega)
    rw [show pBase L 48 + ((s.val + 1) * 2 + 0) * 4 + 4 = pBase L 48 + ((s.val + 1) * 2 + 1) * 4 by omega] at ha
    exact ha
  have ht5 : DlfSummary.evalValWith onC allowR env M₀ t5 = some (.int (toNat0 (i.schedule_meta s.succ 1) * 4 : ℕ)) := by
    unfold t5
    exact evW_shl_u32 (evW_initCell32 ht5_a hsc11.1) (by decide : 2 < 32) (by simp only [Nat.reducePow]; omega)
  have hsq_lt : toNat0 (i.schedule_meta s.castSucc 0) < 2 ^ 31 := by omega
  have heq_lt : toNat0 (i.schedule_meta s.succ 0) < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
  have ht6 : DlfSummary.evalValWith onC allowR env M₀ t6 =
      some (.int (if toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                     toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) then 1 else 0)) := by
    unfold t6
    have he1 := evW_setp_eq (w := .w32) ht1 ht3 hsq_lt heq_lt
    have he2 := evW_setp_eq (w := .w32) ht4 ht5 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have ha := evW_pand (p := decide (toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0)))
      (q := decide (toNat0 (i.schedule_meta s.castSucc 1) * 4 = toNat0 (i.schedule_meta s.succ 1) * 4))
      (by simpa using he1) (by simpa using he2)
    rw [ha]
    congr 2; by_cases h1 : toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) <;>
      by_cases h2 : toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) <;> simp [h1, h2]
  have ht7 : DlfSummary.evalValWith onC allowR env M₀ t7 =
      some (.int (if toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                     toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) then 0 else 1)) := by
    unfold t7
    have hn := evW_pnot (p := decide (toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                                      toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1)))
      (by simpa using ht6)
    rw [hn]; congr 2
    by_cases h : toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                 toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) <;> simp [h]
  have ht70 : DlfSummary.evalValWith onC allowR env M₀ t70 =
      some (.int (if toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                     toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1) then 0 else 1)) := by
    unfold t70
    by_cases h : toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
                 toNat0 (i.schedule_meta s.castSucc 1) = toNat0 (i.schedule_meta s.succ 1)
    · simp only [h, ↓reduceIte] at ht6 ⊢
      have hs : DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp t6 (.const 1) (.const 0)) =
          some (.int (if true then 1 else 0)) := evW_selp_true ht6
      exact evW_pnot hs
    · simp only [h, ↓reduceIte] at ht6 ⊢
      have hs : DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp t6 (.const 1) (.const 0)) =
          some (.int (if false then 1 else 0)) := evW_selp_false ht6
      exact evW_pnot hs
  have ht77 : DlfSummary.evalValWith onC allowR env M₀ t77 =
      some (.int (if toNat0 (i.schedule_meta s.succ 1) = 0 then 1 else 0)) := by
    unfold t77
    have he := evW_setp_eq (w := .w32) ht5 (evW_const 0) (by simp [Width.bits]; omega) (by decide)
    rw [he]; congr 2; by_cases h : toNat0 (i.schedule_meta s.succ 1) = 0 <;> simp [h]
  have ht130 : DlfSummary.evalValWith onC allowR env M₀ t130 =
      some (.int (schedNumBlocksOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0)) : ℕ)) :=
    evW_nb_of_q F hSafe hp16 ht1 hb.1
  have ht132 : DlfSummary.evalValWith onC allowR env M₀ t132 =
      some (.int (toNat0 (i.schedule_meta s.castSucc 1) * 4 + 4 : ℕ)) :=
    evW_add_u32 (bas := .s) ht4 (evW_const 4) (by omega)
  have hcl_sq : ctxLenOf i (toNat0 (i.schedule_meta s.castSucc 0)) ≤ sz.L := by
    dsimp only [ctxLenOf]; simp only [hb.1, hNn, ↓reduceDIte]
    exact (F.hValid.2 ⟨toNat0 (i.schedule_meta s.castSucc 0), hb.1⟩ ⟨0, hNn⟩).1
  have hnb_sq_lt : schedNumBlocksOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0)) < 2 ^ 32 := by
    dsimp only [schedNumBlocksOf]; omega
  have ht133 : DlfSummary.evalValWith onC allowR env M₀ t133 =
      some (.int (if toNat0 (i.schedule_meta s.castSucc 1) + 1 <
                     schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0)) then 1 else 0)) := by
    unfold t133
    rw [evW_setp_lt_u32 ht132 ht130 (by omega) hnb_sq_lt]
    have hiff := kv_step_iff_split_lt (ctxLenOf i (toNat0 (i.schedule_meta s.castSucc 0)))
      (toNat0 (i.schedule_meta s.castSucc 1))
    dsimp only [schedNumBlocksOf, schedSplitsOf]
    congr 2
    have hmul : toNat0 (i.schedule_meta s.castSucc 1) * 4 + 4 = 4 * toNat0 (i.schedule_meta s.castSucc 1) + 4 := by omega
    rw [hmul]
    by_cases h : toNat0 (i.schedule_meta s.castSucc 1) + 1 < max 1 ((ctxLenOf i (toNat0 (i.schedule_meta s.castSucc 0)) + 255) / 256)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have ht134 : DlfSummary.evalValWith onC allowR env M₀ t134 =
      some (.int (toNat0 (i.schedule_meta s.castSucc 0) + 1 : ℕ)) :=
    evW_add_u32 (bas := .s) ht1 (evW_const 1) (by omega)
  exact ⟨ht1, ht3, ht4, ht5, ht6, ht7, ht70, ht77, ht130, ht132, ht133, ht134⟩

private theorem evW_atEnd {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {qT : SymTerm} {q' eq esp : ℕ}
    (hq : DlfSummary.evalValWith onC allowR env M₀ qT = some (.int q'))
    (heq : DlfSummary.evalValWith onC allowR env M₀ t3 = some (.int eq))
    (ht77 : DlfSummary.evalValWith onC allowR env M₀ t77 = some (.int (if esp = 0 then 1 else 0)))
    (hq_lt : q' < 2 ^ 31) (heq_lt : eq < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.pbin .and)
        (.app2 (.setp .ge ⟨.u, .w32⟩) qT t3)
        (.app2 (.pbin .or) (.app2 (.setp .ne ⟨.s, .w32⟩) qT t3) t77)) =
      some (.int (if schedAtEnd eq esp q' then 1 else 0)) := by
  have hge := evW_setp_ge_u32 hq heq (by omega) (by omega)
  have hne := evW_setp_ne (w := .w32) hq heq hq_lt heq_lt
  have hor := evW_por (p := decide (q' ≠ eq)) (q := decide (esp = 0))
    (by simpa using hne) (by simpa using ht77)
  have hand := evW_pand (p := decide (eq ≤ q')) (q := decide (q' ≠ eq) || decide (esp = 0))
    (by simpa using hge) hor
  simpa [schedAtEnd] using hand

theorem evW_mod3_shl3 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 31) :
    let q3 := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64))
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) a (SymTerm.const 2863311531))
        (SymTerm.const 33))
    DlfSummary.evalValWith onC allowR env M₀ q3 = some (.int (x / 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀
      (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) a
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) q3 (SymTerm.const 3)))
        (SymTerm.const 3)) =
      some (.int ((x % 3) * 8 : ℕ)) := by
  have hm := evW_mulWide_u32 ha (evW_const 2863311531) (by omega) (by decide)
  have hmul_lt : x * 2863311531 < 2 ^ 64 := by omega
  have hshr := evW_shr_u64 hm (by decide : 33 < 64) hmul_lt
  rw [fast_div3 x (by omega)] at hshr
  have hq3 := evW_cvtData_u64_u32 hshr (by omega)
  have hmul3 := evW_mulLo_u32 (bas := .s) hq3 (evW_const 3) (by omega)
  have hsub := evW_sub_u32 (bas := .s) ha hmul3 (by omega) (by omega)
  have hrem_eq : x - x / 3 * 3 = x % 3 := by omega
  have hshl := evW_shl_u32 hsub (by decide : 3 < 32) (by rw [hrem_eq]; omega)
  refine ⟨hq3, ?_⟩
  rw [hshl]; congr 2; omega

theorem evW_mod3_shl3_cvt {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 31) :
    let q3 := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32))
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) a (SymTerm.const 2863311531))
        (SymTerm.const 33))
    DlfSummary.evalValWith onC allowR env M₀ q3 = some (.int (x / 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀
      (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) a
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) q3 (SymTerm.const 3)))
        (SymTerm.const 3)) =
      some (.int ((x % 3) * 8 : ℕ)) := by
  have hm := evW_mulWide_u32 ha (evW_const 2863311531) (by omega) (by decide)
  have hmul_lt : x * 2863311531 < 2 ^ 64 := by omega
  have hshr := evW_shr_u64 hm (by decide : 33 < 64) hmul_lt
  rw [fast_div3 x (by omega)] at hshr
  have hq3 := evW_cvt_u64_u32 hshr (by omega)
  have hmul3 := evW_mulLo_u32 (bas := .s) hq3 (evW_const 3) (by omega)
  have hsub := evW_sub_u32 (bas := .s) ha hmul3 (by omega) (by omega)
  have hrem_eq : x - x / 3 * 3 = x % 3 := by omega
  have hshl := evW_shl_u32 hsub (by decide : 3 < 32) (by rw [hrem_eq]; omega)
  refine ⟨hq3, ?_⟩
  rw [hshl]; congr 2; omega

theorem evW_trips_term {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {site T : ℕ}
    (hvar : env (.ctaTrips site) = some (.int T)) (hTpos : 0 < T) (hTlt : T < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
          (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w64 false .w64 .w64) (.var (.ctaTrips site))) (.const 1)))
        (.const 1)) =
      some (.int T) := by
  have hv : DlfSummary.evalValWith onC allowR env M₀ (.var (.ctaTrips site)) = some (.int T) := by
    simp [DlfSummary.evalValWith, hvar]
  have hcvt := evW_cvt_u64_u64 hv (by omega)
  have hsub := evW_sub_s64 hcvt (evW_const 1) (by omega) (by omega)
  have hmax := evW_max_s64 (evW_const 0) hsub (by decide) (by omega)
  have hadd := evW_add_u64 (bas := .s) hmax (evW_const 1) (by omega)
  rw [show max 0 (T - 1) + 1 = T by omega] at hadd
  exact hadd

/-! ## 5. Exact Recurrence Proofs for `carriedFolds` at `site 343` and `site 183` -/

private def folds343Spec : List CarriedFoldSpec := [
  { site := 343, regClass := 3, regIdx := 1010, depth := 0, init := SymTerm.var (Var.param 0 (Width.w32)), update := t11 },
  { site := 343, regClass := 3, regIdx := 1011, depth := 0, init := t1, update := SymTerm.app3 (Fn3.selp) (t127) (t11) (t128) },
  { site := 343, regClass := 3, regIdx := 1015, depth := 0, init := SymTerm.const 0, update := SymTerm.app3 (Fn3.selp) (t12) (t14) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 1)) },
  { site := 343, regClass := 3, regIdx := 1007, depth := 0, init := t4, update := SymTerm.app3 (Fn3.selp) (t127) (t125) (SymTerm.const 0) },
  { site := 343, regClass := 3, regIdx := 1013, depth := 0, init := t130, update := SymTerm.app3 (Fn3.selp) (t127) (t126) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t128) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t128) (t3)) (t77))) (t126) (t131)) },
  { site := 343, regClass := 3, regIdx := 1014, depth := 0, init := SymTerm.unknown, update := SymTerm.app3 (Fn3.selp) (t12) (SymTerm.app2 (Fn2.carried 343 3 1014) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t34)) (SymTerm.const 3))) }
]

private def folds183Spec : List CarriedFoldSpec := [
  { site := 183, regClass := 3, regIdx := 1010, depth := 0, init := SymTerm.var (Var.param 0 (Width.w32)), update := t74 },
  { site := 183, regClass := 3, regIdx := 1011, depth := 0, init := t1, update := t129 },
  { site := 183, regClass := 3, regIdx := 1031, depth := 0, init := SymTerm.const 1, update := SymTerm.app3 (Fn3.selp) (t75) (t80) (SymTerm.app3 (Fn3.selp) (t78) (t80) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 1))) },
  { site := 183, regClass := 3, regIdx := 1034, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t1) (t134), update := SymTerm.app3 (Fn3.selp) (t137) (t129) (t138) },
  { site := 183, regClass := 3, regIdx := 1035, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t132) (SymTerm.const 0), update := SymTerm.app3 (Fn3.selp) (t137) (t135) (SymTerm.const 0) },
  { site := 183, regClass := 3, regIdx := 1036, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t130) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t134) (t3)) (t139) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t134) (t3)) (t77)) (t130) (t139))), update := SymTerm.app3 (Fn3.selp) (t137) (t136) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t138) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t138) (t3)) (t77))) (t136) (t140)) }
]

private theorem summary_folds_343 :
    summary.carriedFolds.filter (·.site == 343) = folds343Spec := rfl

private theorem summary_folds_183 :
    summary.carriedFolds.filter (·.site == 183) = folds183Spec := rfl

def prevQOf (splits : Nat → Nat) (B sq ssp : Nat) : Nat → Nat
  | 0 => B
  | k + 1 => (schedPos splits sq ssp k).1

private theorem stepSiteFolds_343 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {tidZ : ℤ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let nb := schedNumBlocksOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∀ k, k < T →
      let st := DlfSummary.stepSiteFolds folds343Spec env M₀ 343 tidZ k
      let p := schedPos splits sq ssp k
      (st.lookup (3, 1010)).join = some (.int (prevQOf splits sz.B sq ssp k : ℕ)) ∧
      (st.lookup (3, 1011)).join = some (.int p.1) ∧
      (st.lookup (3, 1015)).join = some (.int (qCount qCh k : ℕ)) ∧
      (st.lookup (3, 1007)).join = some (.int (p.2 * 4 : ℕ)) ∧
      (st.lookup (3, 1013)).join = some (.int (nb p.1 : ℕ)) := by
  have hb := dlf_sched_bounds F hSafe s
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hNn : 0 < sz.Nn := by have := F.hNn; omega
  have hpos_sp : ∀ q, 1 ≤ schedSplitsOf (ctxLenOf i) q := fun q => by unfold schedSplitsOf; omega
  dsimp only
  intro k
  induction k with
  | zero =>
    intro _
    set envF : Var → Option (Val 𝕜) := fun v =>
      if v == .iter 0 then some (.int 0) else if v == .tid then some (.int tidZ) else env v
    have hbase := evW_sched_base (onC := fun _ _ _ _ _ => none) (allowR := false)
      (env := envF) F hSafe
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp48)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hcx)
    simp only [DlfSummary.stepSiteFolds, folds343Spec, List.map, List.lookup, BEq.beq, decide_true,
      decide_false, Option.join_some, schedPos, prevQOf, qCount]
    refine ⟨?_, hbase.1, rfl, hbase.2.2.1, hbase.2.2.2.2.2.2.2.2.1⟩
    dsimp only [DlfSummary.evalValWith, envF]
    rw [if_neg (by decide), if_neg (by decide)]; exact hp0
  | succ k ih =>
    intro hk1
    have hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
        (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
        (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) := by omega
    obtain ⟨h1010, h1011, h1015, h1007, h1013⟩ := ih hk
    have hpos_k := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
    have hpos_k1 := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp (k + 1) (Nat.le_of_lt hk1)).2.2.2.2.1 hk1
    set p := schedPos (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
      (toNat0 (i.schedule_meta s.castSucc 1)) k
    set qCh := schedQCh (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
      (toNat0 (i.schedule_meta s.castSucc 1))
    set prev := DlfSummary.stepSiteFolds folds343Spec env M₀ 343 tidZ k
    set onPrev : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜) := fun s' c idx _ zb =>
      if s' == 343 && zb == (k : ℤ) then (prev.lookup (c, idx)).join else none
    set envF : Var → Option (Val 𝕜) := fun v =>
      if v == .iter 0 then some (.int (k : ℤ)) else if v == .tid then some (.int tidZ) else env v
    have hbase := evW_sched_base (onC := onPrev) (allowR := false) (env := envF) F hSafe
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp48)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hcx)
    have hc1010 : DlfSummary.evalValWith onPrev false envF M₀
        (.app2 (.carried 343 3 1010) (.const 0) (.var (.iter 0))) =
        some (.int (prevQOf (schedSplitsOf (ctxLenOf i)) sz.B (toNat0 (i.schedule_meta s.castSucc 0))
          (toNat0 (i.schedule_meta s.castSucc 1)) k : ℕ)) := by
      simpa [DlfSummary.evalValWith, envF, onPrev] using h1010
    have hc1011 : DlfSummary.evalValWith onPrev false envF M₀ t11 = some (.int p.1) := by
      simpa [t11, DlfSummary.evalValWith, envF, onPrev] using h1011
    have hc1015 : DlfSummary.evalValWith onPrev false envF M₀ t14 = some (.int (qCount qCh k : ℕ)) := by
      simpa [t14, DlfSummary.evalValWith, envF, onPrev] using h1015
    have hc1007 : DlfSummary.evalValWith onPrev false envF M₀
        (.app2 (.carried 343 3 1007) (.const 0) (.var (.iter 0))) = some (.int (p.2 * 4 : ℕ)) := by
      simpa [DlfSummary.evalValWith, envF, onPrev] using h1007
    have hc1013 : DlfSummary.evalValWith onPrev false envF M₀ t126 =
        some (.int (schedNumBlocksOf (ctxLenOf i) p.1 : ℕ)) := by
      simpa [t126, DlfSummary.evalValWith, envF, onPrev] using h1013
    have hprevQ_le : prevQOf (schedSplitsOf (ctxLenOf i)) sz.B (toNat0 (i.schedule_meta s.castSucc 0))
        (toNat0 (i.schedule_meta s.castSucc 1)) k ≤ sz.B := by
      cases k with
      | zero => exact Nat.le_refl _
      | succ k' =>
        have hk' := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (by omega)).2.2.2.2.1 (by omega)
        exact Nat.le_of_lt hk'.1
    have hcl_p : ctxLenOf i p.1 ≤ sz.L := by
      dsimp only [ctxLenOf]; simp only [hpos_k.1, hNn, ↓reduceDIte]
      exact (F.hValid.2 ⟨p.1, hpos_k.1⟩ ⟨0, hNn⟩).1
    have hsp_lt : p.2 * 4 + 4 < 2 ^ 32 := by
      have h1 : p.2 < schedSplitsOf (ctxLenOf i) p.1 := hpos_k.2.1
      dsimp only [schedSplitsOf] at h1; omega
    have hnb_lt : schedNumBlocksOf (ctxLenOf i) p.1 < 2 ^ 32 := by
      dsimp only [schedNumBlocksOf]; omega
    have ht125 : DlfSummary.evalValWith onPrev false envF M₀ t125 = some (.int (p.2 * 4 + 4 : ℕ)) :=
      evW_add_u32 (bas := .s) hc1007 (evW_const 4) hsp_lt
    have ht127 : DlfSummary.evalValWith onPrev false envF M₀ t127 =
        some (.int (if p.2 + 1 < schedSplitsOf (ctxLenOf i) p.1 then 1 else 0)) := by
      unfold t127
      rw [evW_setp_lt_u32 ht125 hc1013 hsp_lt hnb_lt]
      have hiff := kv_step_iff_split_lt (ctxLenOf i p.1) p.2
      dsimp only [schedNumBlocksOf, schedSplitsOf]
      congr 2
      rw [show p.2 * 4 + 4 = 4 * p.2 + 4 by omega]
      by_cases h : p.2 + 1 < max 1 ((ctxLenOf i p.1 + 255) / 256)
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have ht128 : DlfSummary.evalValWith onPrev false envF M₀ t128 = some (.int (p.1 + 1 : ℕ)) :=
      evW_add_u32 (bas := .s) hc1011 (evW_const 1) (by omega)
    have hqc_lt : qCount qCh k ≤ sz.B := by
      have h := (schedQCount_eq (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
        (toNat0 (i.schedule_meta s.castSucc 1)) k).2
      have h1 : (schedPos (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
        (toNat0 (i.schedule_meta s.castSucc 1)) k).1 < sz.B := hpos_k.1
      change qCount qCh k = (if qCh k then _ else _) at h
      cases hq : qCh k <;> simp only [hq, ↓reduceIte, Bool.false_eq_true] at h <;> omega
    have hqc_lt32 : qCount qCh k + 1 < 2 ^ 32 := by omega
    have hprev_iff_qCh : (prevQOf (schedSplitsOf (ctxLenOf i)) sz.B (toNat0 (i.schedule_meta s.castSucc 0))
        (toNat0 (i.schedule_meta s.castSucc 1)) k = p.1) ↔ qCh k = false := by
      cases k with
      | zero =>
        simp only [prevQOf, p, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]
        exact Nat.ne_of_gt hb.1
      | succ k' =>
        simp only [prevQOf, p, qCh, schedQCh, decide_eq_false_iff_not, not_not]
    have ht12 : DlfSummary.evalValWith onPrev false envF M₀ t12 =
        some (.int (if qCh k = false then 1 else 0)) := by
      unfold t12
      rw [evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by omega)]
      simp only [hprev_iff_qCh]
    simp only [DlfSummary.stepSiteFolds, folds343Spec, List.map, List.lookup, BEq.beq, decide_true,
      decide_false, Option.join_some]
    change DlfSummary.evalValWith onPrev false envF M₀ t11 = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t127 t11 t128) = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t12 t14 (.app2 (.ibin .add ⟨.s, .w32⟩) t14 (.const 1))) = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t127 t125 (.const 0)) = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t127 t126 (.app3 .selp
        (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.u, .w32⟩) t128 t3)
          (.app2 (.pbin .or) (.app2 (.setp .ne ⟨.s, .w32⟩) t128 t3) t77)) t126 t131)) = _
    refine ⟨hc1011, ?_, ?_, ?_, ?_⟩
    · by_cases hinc : p.2 + 1 < schedSplitsOf (ctxLenOf i) p.1
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_true ht127, hc1011]; simp [schedPos, schedStep, p, hinc]
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_false ht127, ht128]; simp [schedPos, schedStep, p, hinc]
    · cases hqk : qCh k
      · simp only [hqk, ↓reduceIte] at ht12
        rw [evW_selp_true ht12, hc1015]; simp [qCount, qCh, hqk]
      · simp only [hqk, Bool.true_eq_false, ↓reduceIte] at ht12
        rw [evW_selp_false ht12, evW_add_u32 (bas := .s) hc1015 (evW_const 1) hqc_lt32]
        simp [qCount, qCh, hqk]
    · by_cases hinc : p.2 + 1 < schedSplitsOf (ctxLenOf i) p.1
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_true ht127, ht125]
        simp only [schedPos, schedStep, p, hinc, ↓reduceIte, Option.some.injEq, Val.int.injEq]
        exact_mod_cast (show p.2 * 4 + 4 = (p.2 + 1) * 4 by omega)
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_false ht127]; simp [DlfSummary.evalValWith, schedPos, schedStep, p, hinc]
    · by_cases hinc : p.2 + 1 < schedSplitsOf (ctxLenOf i) p.1
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_true ht127, hc1013]; simp [schedPos, schedStep, p, hinc]
      · simp only [hinc, ↓reduceIte] at ht127
        rw [evW_selp_false ht127]
        have hp1_eq : (schedPos (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
            (toNat0 (i.schedule_meta s.castSucc 1)) (k + 1)) = (p.1 + 1, 0) := by
          simp [schedPos, schedStep, p, hinc]
        have hp1B : p.1 + 1 < sz.B := by
          have := hpos_k1.1; rw [hp1_eq] at this; exact this
        have hnotEnd : schedAtEnd (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) (p.1 + 1) = false := by
          have hlt := hpos_k1.2.2; rw [hp1_eq] at hlt
          unfold schedAtEnd
          rcases hlt with h | ⟨h1, h2⟩
          · have : ¬(toNat0 (i.schedule_meta s.succ 0) ≤ p.1 + 1) := by omega
            simp [this]
          · dsimp only at h1 h2
            have hne : ¬(toNat0 (i.schedule_meta s.succ 1) = 0) := by omega
            simp [h1, hne]
        have heq_lt : toNat0 (i.schedule_meta s.succ 0) < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
        have hend := evW_atEnd ht128 hbase.2.1 hbase.2.2.2.2.2.2.2.1 (by omega) heq_lt
        rw [hnotEnd] at hend; simp only [Bool.false_eq_true, ↓reduceIte] at hend
        rw [evW_selp_false hend]
        have hnb1 : DlfSummary.evalValWith onPrev false envF M₀ t131 =
            some (.int (schedNumBlocksOf (ctxLenOf i) (p.1 + 1) : ℕ)) :=
          evW_nb_of_q F hSafe (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16) ht128 hp1B
        rw [hnb1, hp1_eq]

private theorem stepSiteFolds_183 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {tidZ : ℤ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let nb := schedNumBlocksOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∀ k, k < T →
      let st := DlfSummary.stepSiteFolds folds183Spec env M₀ 183 tidZ k
      let p := schedPos splits sq ssp k
      let pn := schedPos splits sq ssp (k + 1)
      (st.lookup (3, 1010)).join = some (.int (prevQOf splits sz.B sq ssp k : ℕ)) ∧
      (st.lookup (3, 1011)).join = some (.int p.1) ∧
      (st.lookup (3, 1031)).join = some (.int (1 + prefQCount qCh T k : ℕ)) ∧
      (st.lookup (3, 1034)).join = some (.int pn.1) ∧
      (st.lookup (3, 1035)).join = some (.int (pn.2 * 4 : ℕ)) ∧
      (k + 1 < T → (st.lookup (3, 1036)).join = some (.int (nb pn.1 : ℕ))) := by
  have hb := dlf_sched_bounds F hSafe s
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hNn : 0 < sz.Nn := by have := F.hNn; omega
  have heq_lt : toNat0 (i.schedule_meta s.succ 0) < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
  have hpos_sp : ∀ q, 1 ≤ schedSplitsOf (ctxLenOf i) q := fun q => by unfold schedSplitsOf; omega
  dsimp only
  intro k
  induction k with
  | zero =>
    intro h0T
    set envF : Var → Option (Val 𝕜) := fun v =>
      if v == .iter 0 then some (.int 0) else if v == .tid then some (.int tidZ) else env v
    have hbase := evW_sched_base (onC := fun _ _ _ _ _ => none) (allowR := false)
      (env := envF) F hSafe
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp48)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hcx)
    simp only [DlfSummary.stepSiteFolds, folds183Spec, List.map, List.lookup, BEq.beq, decide_true,
      decide_false, Option.join_some, schedPos, prevQOf, prefQCount, Nat.add_zero]
    change DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ (.var (.param 0 .w32)) = _ ∧
      DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ t1 = _ ∧
      DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ (.const 1) = _ ∧
      DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ (.app3 .selp t133 t1 t134) = _ ∧
      DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ (.app3 .selp t133 t132 (.const 0)) = _ ∧
      (1 < schedTrips (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
        (toNat0 (i.schedule_meta s.castSucc 1)) (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) →
        DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀
          (.app3 .selp t133 t130
            (.app3 .selp (.app2 (.setp .lt ⟨.u, .w32⟩) t134 t3) t139
              (.app3 .selp (.app2 (.pbin .or) (.app2 (.setp .ne ⟨.s, .w32⟩) t134 t3) t77) t130 t139))) = _)
    refine ⟨by dsimp only [DlfSummary.evalValWith, envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp0, hbase.1, rfl, ?_, ?_, ?_⟩
    · by_cases hinc : toNat0 (i.schedule_meta s.castSucc 1) + 1 <
          schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0))
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_true h133, hbase.1]; simp [schedStep, hinc]
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_false h133, hbase.2.2.2.2.2.2.2.2.2.2.2]; simp [schedStep, hinc]
    · by_cases hinc : toNat0 (i.schedule_meta s.castSucc 1) + 1 <
          schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0))
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_true h133, hbase.2.2.2.2.2.2.2.2.2.1]
        simp only [schedStep, hinc, ↓reduceIte, Option.some.injEq, Val.int.injEq]
        exact_mod_cast (show toNat0 (i.schedule_meta s.castSucc 1) * 4 + 4 =
          (toNat0 (i.schedule_meta s.castSucc 1) + 1) * 4 by omega)
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_false h133]; simp [DlfSummary.evalValWith, schedStep, hinc]
    · intro h1T
      have hpos1 := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp 1 (Nat.le_of_lt h1T)).2.2.2.2.1 h1T
      by_cases hinc : toNat0 (i.schedule_meta s.castSucc 1) + 1 <
          schedSplitsOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0))
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_true h133, hbase.2.2.2.2.2.2.2.2.1]; simp [schedStep, hinc]
      · have h133 := hbase.2.2.2.2.2.2.2.2.2.2.1; simp only [hinc, ↓reduceIte] at h133
        rw [evW_selp_false h133]
        have hp1_eq : schedStep (schedSplitsOf (ctxLenOf i)) (toNat0 (i.schedule_meta s.castSucc 0))
            (toNat0 (i.schedule_meta s.castSucc 1)) = (toNat0 (i.schedule_meta s.castSucc 0) + 1, 0) := by
          simp [schedStep, hinc]
        have hp1B : toNat0 (i.schedule_meta s.castSucc 0) + 1 < sz.B := by
          have := hpos1.1; simpa [schedPos, hp1_eq] using this
        have hp1_lt : toNat0 (i.schedule_meta s.castSucc 0) + 1 < toNat0 (i.schedule_meta s.succ 0) ∨
            (toNat0 (i.schedule_meta s.castSucc 0) + 1 = toNat0 (i.schedule_meta s.succ 0) ∧
             0 < toNat0 (i.schedule_meta s.succ 1)) := by
          have := hpos1.2.2; simpa [schedPos, hp1_eq] using this
        have hnb1 : DlfSummary.evalValWith (fun _ _ _ _ _ => none) false envF M₀ t139 =
            some (.int (schedNumBlocksOf (ctxLenOf i) (toNat0 (i.schedule_meta s.castSucc 0) + 1) : ℕ)) :=
          evW_nb_of_q F hSafe (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16) hbase.2.2.2.2.2.2.2.2.2.2.2 hp1B
        have hlt_e := evW_setp_lt_u32 hbase.2.2.2.2.2.2.2.2.2.2.2 hbase.2.1 (by omega) (by omega)
        rcases hp1_lt with hlt | ⟨he1, hpos_esp⟩
        · simp only [hlt, ↓reduceIte] at hlt_e
          rw [evW_selp_true hlt_e, hnb1, hp1_eq]
        · have hnotlt : ¬(toNat0 (i.schedule_meta s.castSucc 0) + 1 < toNat0 (i.schedule_meta s.succ 0)) := by omega
          simp only [hnotlt, ↓reduceIte] at hlt_e
          rw [evW_selp_false hlt_e]
          have hne_e := evW_setp_ne (w := .w32) hbase.2.2.2.2.2.2.2.2.2.2.2 hbase.2.1 (by omega) heq_lt
          have hor_e := evW_por (p := decide (toNat0 (i.schedule_meta s.castSucc 0) + 1 ≠ toNat0 (i.schedule_meta s.succ 0)))
            (q := decide (toNat0 (i.schedule_meta s.succ 1) = 0)) (by simpa using hne_e) (by simpa using hbase.2.2.2.2.2.2.2.1)
          have hboth : (decide (toNat0 (i.schedule_meta s.castSucc 0) + 1 ≠ toNat0 (i.schedule_meta s.succ 0)) ||
              decide (toNat0 (i.schedule_meta s.succ 1) = 0)) = false := by
            simp [he1, show toNat0 (i.schedule_meta s.succ 1) ≠ 0 by omega]
          rw [hboth] at hor_e; simp only [Bool.false_eq_true, ↓reduceIte] at hor_e
          rw [evW_selp_false hor_e, hnb1, hp1_eq]
  | succ k ih =>
    intro hk1
    set splits := schedSplitsOf (ctxLenOf i)
    set sq := toNat0 (i.schedule_meta s.castSucc 0)
    set ssp := toNat0 (i.schedule_meta s.castSucc 1)
    set eq := toNat0 (i.schedule_meta s.succ 0)
    set esp := toNat0 (i.schedule_meta s.succ 1)
    set T := schedTrips splits sq ssp eq esp
    set qCh := schedQCh splits sq ssp
    have hk : k < T := by omega
    obtain ⟨h1010, h1011, h1031, h1034, h1035, h1036_fn⟩ := ih hk
    have h1036 := h1036_fn hk1
    have hpos_k := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
    have hpos_k1 := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp (k + 1) (Nat.le_of_lt hk1)).2.2.2.2.1 hk1
    set p := schedPos splits sq ssp k
    set pn := schedPos splits sq ssp (k + 1)
    set prev := DlfSummary.stepSiteFolds folds183Spec env M₀ 183 tidZ k
    set onPrev : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜) := fun s' c idx _ zb =>
      if s' == 183 && zb == (k : ℤ) then (prev.lookup (c, idx)).join else none
    set envF : Var → Option (Val 𝕜) := fun v =>
      if v == .iter 0 then some (.int (k : ℤ)) else if v == .tid then some (.int tidZ) else env v
    have hbase := evW_sched_base (onC := onPrev) (allowR := false) (env := envF) F hSafe
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp48)
      (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hcx)
    have hc1010 : DlfSummary.evalValWith onPrev false envF M₀
        (.app2 (.carried 183 3 1010) (.const 0) (.var (.iter 0))) =
        some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := by
      simpa [DlfSummary.evalValWith, envF, onPrev] using h1010
    have hc1011 : DlfSummary.evalValWith onPrev false envF M₀ t74 = some (.int p.1) := by
      simpa [t74, DlfSummary.evalValWith, envF, onPrev] using h1011
    have hc1031 : DlfSummary.evalValWith onPrev false envF M₀ t80 = some (.int (1 + prefQCount qCh T k : ℕ)) := by
      simpa [t80, DlfSummary.evalValWith, envF, onPrev] using h1031
    have hc1034 : DlfSummary.evalValWith onPrev false envF M₀ t129 = some (.int pn.1) := by
      simpa [t129, DlfSummary.evalValWith, envF, onPrev] using h1034
    have hc1035 : DlfSummary.evalValWith onPrev false envF M₀
        (.app2 (.carried 183 3 1035) (.const 0) (.var (.iter 0))) = some (.int (pn.2 * 4 : ℕ)) := by
      simpa [DlfSummary.evalValWith, envF, onPrev] using h1035
    have hc1036 : DlfSummary.evalValWith onPrev false envF M₀ t136 =
        some (.int (schedNumBlocksOf (ctxLenOf i) pn.1 : ℕ)) := by
      simpa [t136, DlfSummary.evalValWith, envF, onPrev] using h1036
    have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
      cases k with
      | zero => exact Nat.le_refl _
      | succ k' =>
        have hk' := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (by omega)).2.2.2.2.1 (by omega)
        exact Nat.le_of_lt hk'.1
    have hprev_iff_qCh : (prevQOf splits sz.B sq ssp k = p.1) ↔ qCh k = false := by
      cases k with
      | zero =>
        simp only [prevQOf, p, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]
        exact Nat.ne_of_gt hb.1
      | succ k' =>
        simp only [prevQOf, p, qCh, schedQCh, decide_eq_false_iff_not, not_not]
    have ht75 : DlfSummary.evalValWith onPrev false envF M₀ t75 =
        some (.int (if qCh k = false then 1 else 0)) := by
      unfold t75
      rw [evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by omega)]
      simp only [hprev_iff_qCh]
    have ht76 : DlfSummary.evalValWith onPrev false envF M₀ t76 = some (.int (p.1 + 1 : ℕ)) :=
      evW_add_u32 (bas := .s) hc1011 (evW_const 1) (by omega)
    have ht78 : DlfSummary.evalValWith onPrev false envF M₀ t78 =
        some (.int (if schedAtEnd eq esp (p.1 + 1) then 1 else 0)) :=
      evW_atEnd ht76 hbase.2.1 hbase.2.2.2.2.2.2.2.1 (by omega) heq_lt
    have hpref_lt : 1 + prefQCount qCh T k + 1 < 2 ^ 32 := by
      have h1 : prefQCount qCh T k ≤ qCount qCh T - 1 := by
        rw [prefQCount_eq_min k (Nat.le_of_lt hk)]; exact Nat.min_le_right _ _
      have h2 := schedQCount_T hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp (by omega)
      change qCount qCh T = (if esp = 0 then eq - sq else eq - sq + 1) at h2
      have h3 : eq ≤ sz.B := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
      split_ifs at h2 <;> omega
    have hcl_pn : ctxLenOf i pn.1 ≤ sz.L := by
      dsimp only [ctxLenOf]; simp only [hpos_k1.1, hNn, ↓reduceDIte]
      exact (F.hValid.2 ⟨pn.1, hpos_k1.1⟩ ⟨0, hNn⟩).1
    have hspn_lt : pn.2 * 4 + 4 < 2 ^ 32 := by
      have h1 : pn.2 < splits pn.1 := hpos_k1.2.1
      dsimp only [splits, schedSplitsOf] at h1; omega
    have hnbn_lt : schedNumBlocksOf (ctxLenOf i) pn.1 < 2 ^ 32 := by
      dsimp only [schedNumBlocksOf]; omega
    have ht135 : DlfSummary.evalValWith onPrev false envF M₀ t135 = some (.int (pn.2 * 4 + 4 : ℕ)) :=
      evW_add_u32 (bas := .s) hc1035 (evW_const 4) hspn_lt
    have ht137 : DlfSummary.evalValWith onPrev false envF M₀ t137 =
        some (.int (if pn.2 + 1 < splits pn.1 then 1 else 0)) := by
      unfold t137
      rw [evW_setp_lt_u32 ht135 hc1036 hspn_lt hnbn_lt]
      have hiff := kv_step_iff_split_lt (ctxLenOf i pn.1) pn.2
      dsimp only [splits, schedNumBlocksOf, schedSplitsOf]
      congr 2
      rw [show pn.2 * 4 + 4 = 4 * pn.2 + 4 by omega]
      by_cases h : pn.2 + 1 < max 1 ((ctxLenOf i pn.1 + 255) / 256)
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have ht138 : DlfSummary.evalValWith onPrev false envF M₀ t138 = some (.int (pn.1 + 1 : ℕ)) :=
      evW_add_u32 (bas := .s) hc1034 (evW_const 1) (by omega)
    simp only [DlfSummary.stepSiteFolds, folds183Spec, List.map, List.lookup, BEq.beq, decide_true,
      decide_false, Option.join_some]
    change DlfSummary.evalValWith onPrev false envF M₀ t74 = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ t129 = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t75 t80 (.app3 .selp t78 t80 (.app2 (.ibin .add ⟨.s, .w32⟩) t80 (.const 1)))) = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t137 t129 t138) = _ ∧
      DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t137 t135 (.const 0)) = _ ∧
      (k + 1 + 1 < T → DlfSummary.evalValWith onPrev false envF M₀ (.app3 .selp t137 t136 (.app3 .selp
        (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.u, .w32⟩) t138 t3)
          (.app2 (.pbin .or) (.app2 (.setp .ne ⟨.s, .w32⟩) t138 t3) t77)) t136 t140)) = _)
    have hstep : schedPos splits sq ssp (k + 1 + 1) = schedStep splits pn.1 pn.2 := rfl
    refine ⟨hc1011, hc1034, ?_, ?_, ?_, ?_⟩
    · cases hqk : qCh k
      · simp only [hqk, ↓reduceIte] at ht75
        rw [evW_selp_true ht75, hc1031]
        simp [prefQCount, prefQ, qCh, hqk]
      · simp only [hqk, Bool.true_eq_false, ↓reduceIte] at ht75
        rw [evW_selp_false ht75]
        have hpf := schedPrefQ_iff hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp hk hqk
        cases hae : schedAtEnd eq esp (p.1 + 1)
        · simp only [hae, Bool.false_eq_true, ↓reduceIte] at ht78
          rw [evW_selp_false ht78, evW_add_u32 (bas := .s) hc1031 (evW_const 1) hpref_lt]
          have hpfT : prefQ qCh T k = true := by simpa [qCh, T, p, hae] using hpf
          simp only [prefQCount, hpfT, ↓reduceIte, Option.some.injEq, Val.int.injEq]
          exact_mod_cast (show 1 + prefQCount qCh T k + 1 = 1 + (prefQCount qCh T k + 1) by omega)
        · simp only [hae, ↓reduceIte] at ht78
          rw [evW_selp_true ht78, hc1031]
          have hpfF : prefQ qCh T k = false := by simpa [qCh, T, p, hae] using hpf
          simp [prefQCount, hpfF]
    · by_cases hinc : pn.2 + 1 < splits pn.1
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_true ht137, hc1034, hstep]; simp [schedStep, hinc]
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_false ht137, ht138, hstep]; simp [schedStep, hinc]
    · by_cases hinc : pn.2 + 1 < splits pn.1
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_true ht137, ht135, hstep]
        simp only [schedStep, hinc, ↓reduceIte, Option.some.injEq, Val.int.injEq]
        exact_mod_cast (show pn.2 * 4 + 4 = (pn.2 + 1) * 4 by omega)
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_false ht137, hstep]; simp [DlfSummary.evalValWith, schedStep, hinc]
    · intro hk2
      have hpos_k2 := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp (k + 1 + 1) (Nat.le_of_lt hk2)).2.2.2.2.1 hk2
      by_cases hinc : pn.2 + 1 < splits pn.1
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_true ht137, hc1036, hstep]; simp [schedStep, hinc]
      · simp only [hinc, ↓reduceIte] at ht137
        rw [evW_selp_false ht137]
        have hp2_eq : schedPos splits sq ssp (k + 1 + 1) = (pn.1 + 1, 0) := by
          rw [hstep]; simp [schedStep, hinc]
        have hp2B : pn.1 + 1 < sz.B := by
          have := hpos_k2.1; rw [hp2_eq] at this; exact this
        have hnotEnd : schedAtEnd eq esp (pn.1 + 1) = false := by
          have hlt := hpos_k2.2.2; rw [hp2_eq] at hlt
          unfold schedAtEnd
          rcases hlt with h | ⟨h1, h2⟩
          · have : ¬(eq ≤ pn.1 + 1) := by omega
            simp [this]
          · dsimp only at h1 h2
            have : ¬(esp = 0) := by omega
            simp [h1, this]
        have hend := evW_atEnd ht138 hbase.2.1 hbase.2.2.2.2.2.2.2.1 (by omega) heq_lt
        rw [hnotEnd] at hend; simp only [Bool.false_eq_true, ↓reduceIte] at hend
        rw [evW_selp_false hend]
        have hnb2 : DlfSummary.evalValWith onPrev false envF M₀ t140 =
            some (.int (schedNumBlocksOf (ctxLenOf i) (pn.1 + 1) : ℕ)) :=
          evW_nb_of_q F hSafe (by dsimp only [envF]; rw [if_neg (by decide), if_neg (by decide)]; exact hp16) ht138 hp2B
        rw [hnb2, hp2_eq]

theorem stepSiteFolds_343_pub {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {tidZ : ℤ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let nb := schedNumBlocksOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∀ k, k < T →
      let st := DlfSummary.stepSiteFolds (summary.carriedFolds.filter (·.site == 343)) env M₀ 343 tidZ k
      let p := schedPos splits sq ssp k
      (st.lookup (3, 1010)).join = some (.int (prevQOf splits sz.B sq ssp k : ℕ)) ∧
      (st.lookup (3, 1011)).join = some (.int p.1) ∧
      (st.lookup (3, 1015)).join = some (.int (qCount qCh k : ℕ)) ∧
      (st.lookup (3, 1007)).join = some (.int (p.2 * 4 : ℕ)) ∧
      (st.lookup (3, 1013)).join = some (.int (nb p.1 : ℕ)) :=
  stepSiteFolds_343 F hSafe hp0 hp16 hp48 hcx

theorem stepSiteFolds_183_pub {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {env : Var → Option (Val 𝕜)} {s : Fin sz.S} {tidZ : ℤ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp0 : env (.param 0 .w32) = some (.int sz.B))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int s.val)) :
    let splits := schedSplitsOf (ctxLenOf i)
    let nb := schedNumBlocksOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp := toNat0 (i.schedule_meta s.castSucc 1)
    let eq := toNat0 (i.schedule_meta s.succ 0)
    let esp := toNat0 (i.schedule_meta s.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∀ k, k < T →
      let st := DlfSummary.stepSiteFolds (summary.carriedFolds.filter (·.site == 183)) env M₀ 183 tidZ k
      let p := schedPos splits sq ssp k
      let pn := schedPos splits sq ssp (k + 1)
      (st.lookup (3, 1010)).join = some (.int (prevQOf splits sz.B sq ssp k : ℕ)) ∧
      (st.lookup (3, 1011)).join = some (.int p.1) ∧
      (st.lookup (3, 1031)).join = some (.int (1 + prefQCount qCh T k : ℕ)) ∧
      (st.lookup (3, 1034)).join = some (.int pn.1) ∧
      (st.lookup (3, 1035)).join = some (.int (pn.2 * 4 : ℕ)) ∧
      (k + 1 < T → (st.lookup (3, 1036)).join = some (.int (nb pn.1 : ℕ))) :=
  stepSiteFolds_183 F hSafe hp0 hp16 hp48 hcx

/-! ## 6. Action-Sequence & Copy-Thread Equivalence to `MqaPipeModel` -/

/-- Projection of a single raw item `(act, fixedNum, isSym)` to its `SyncAct` list after `numberRawActs`. -/
private def rawActProj : SyncAct × ℤ × Bool → List SyncAct
  | (act, _, false) => [act]
  | (.contrib o a, _, true) => [.contrib o a, .waitRound o]
  | (_, _, true) => []

private theorem numberRawActs_foldl_proj (raw : List (SyncAct × ℤ × Bool))
    (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    (raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
      if !isSym then
        (acc ++ [(act, fixedNum)], cnts)
      else
        match act with
        | .contrib o a =>
          let r := (cnts.lookup o).getD 0
          let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
          (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
        | _ => (acc, cnts)).1.map (·.1) =
    acc.map (·.1) ++ raw.flatMap rawActProj := by
  induction raw generalizing acc cnts with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨act, fixedNum, isSym⟩
    cases isSym
    · simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, ih, List.map_append, List.map_cons,
        List.map_nil, List.flatMap_cons, rawActProj, List.append_assoc]
    · cases act with
      | contrib o a =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.map_append, List.map_cons, List.map_nil, List.flatMap_cons, rawActProj, List.append_assoc]
      | waitParity o p =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.flatMap_cons, rawActProj, List.nil_append]
      | waitRound o =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.flatMap_cons, rawActProj, List.nil_append]

private theorem numberRawActs_map_fst (raw : List (SyncAct × ℤ × Bool)) :
    (DlfSummary.numberRawActs raw).1.map (·.1) = raw.flatMap rawActProj := by
  unfold DlfSummary.numberRawActs
  exact (numberRawActs_foldl_proj raw [] []).trans (List.nil_append _)

private theorem numberRawActs_cnts_mod5_4 (raw : List (SyncAct × ℤ × Bool))
    (h : ∀ x ∈ raw, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) :
    ∀ p ∈ (DlfSummary.numberRawActs raw).2, p.1 % 5 = 4 := by
  have hgen : ∀ (raw : List (SyncAct × ℤ × Bool)) (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat)),
      (∀ p ∈ cnts, p.1 % 5 = 4) →
      (∀ x ∈ raw, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) →
      ∀ p ∈ (raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
        if !isSym then
          (acc ++ [(act, fixedNum)], cnts)
        else
          match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).2, p.1 % 5 = 4 := by
    intro raw
    induction raw with
    | nil => intro acc cnts hc _ p hp; exact hc p hp
    | cons x rest ih =>
      intro acc cnts hc hx
      rcases x with ⟨act, fixedNum, isSym⟩
      have hrest : ∀ y ∈ rest, y.2.2 = true → ∃ o a, y.1 = .contrib o a ∧ o % 5 = 4 :=
        fun y hy => hx y (List.mem_cons_of_mem _ hy)
      cases isSym
      · exact ih _ cnts hc hrest
      · obtain ⟨o, a, hact, ho4⟩ := hx (act, fixedNum, true) (List.mem_cons_self ..) rfl
        subst hact
        apply ih _ _ _ hrest
        intro p hp
        simp only [List.mem_cons, List.mem_filter] at hp
        rcases hp with rfl | ⟨hp', _⟩
        · exact ho4
        · exact hc p hp'
  exact hgen raw [] [] (fun _ h => nomatch h) h

theorem foldl_pair_append_eq_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β × List γ) (a0 : List β) (c0 : List γ) :
    xs.foldl (init := (a0, c0)) (fun (a, c) k => let (bA, bC) := f k; (a ++ bA, c ++ bC)) =
      (a0 ++ xs.flatMap (fun k => (f k).1), c0 ++ xs.flatMap (fun k => (f k).2)) := by
  induction xs generalizing a0 c0 with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih (a0 ++ (f x).1) (c0 ++ (f x).2)]
    simp [List.append_assoc]

theorem evalIntExt_of_evW {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : DlfSummary.evalValWith (DlfSummary.evalCarried summary.carriedFolds env M₀) true env M₀ t = some (.int z)) :
    DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t = some z := by
  have he : summary.carriedFolds.isEmpty = false := rfl
  have hr : summary.hasIntReduce = true := rfl
  simp only [DlfSummary.evalIntExt, DlfSummary.evalValExt, he, hr, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, h]

private theorem evW_t68_t69 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {k : ℕ}
    (hiter : env (.iter 0) = some (.int k)) (hk_lt : k < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀ t68 = some (.int k) ∧
    DlfSummary.evalValWith onC allowR env M₀ t69 = some (.int k) := by
  have ht68 : DlfSummary.evalValWith onC allowR env M₀ t68 = some (.int k) := by
    unfold t68 t57
    by_cases hk0 : k = 0
    · subst hk0
      simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hiter, Option.bind_some,
        Fn2.evalVal, Cmp.eval, Nat.cast_zero, le_refl, decide_true, ↓reduceIte]
    · have hne : ¬((k : ℤ) ≤ 0) := by omega
      simp only [DlfSummary.evalValWith, Option.bind_eq_bind, hiter, Option.bind_some,
        Fn2.evalVal, Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Val.int.injEq,
        show (0 : ℤ) ≠ 1 by decide]
  have ht39 : DlfSummary.evalValWith onC allowR env M₀ t39 = some (.int 1) := by
    unfold t39
    have hi : DlfSummary.evalValWith onC allowR env M₀ (.var (.iter 0)) = some (.int k) := by
      simp [DlfSummary.evalValWith, hiter]
    have hle := evW_setp_le_s64 (evW_const 0) hi (by decide) (by omega)
    simpa [Nat.zero_le] using hle
  have ht69 : DlfSummary.evalValWith onC allowR env M₀ t69 = some (.int k) := by
    unfold t69
    have hs : DlfSummary.evalValWith onC allowR env M₀ (.app3 .selp t39 (.const 1) (.const 0)) =
        some (.int 1) := evW_selp_true (a := .const 1) (b := .const 0) ht39
    have hzadd : DlfSummary.evalValWith onC allowR env M₀
        (.app2 (.zbin .add .int) t68 (.app3 .selp t39 (.const 1) (.const 0))) =
        some (.int ((k + 1 : ℕ) : ℤ)) := by
      unfold DlfSummary.evalValWith
      simp only [Option.bind_eq_bind, ht68, hs, Option.bind_some,
        Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
      push_cast; rfl
    have hsub := evW_sub_s64 hzadd (evW_const 1) (by omega) (by omega)
    simpa [Nat.add_sub_cancel] using hsub
  exact ⟨ht68, ht69⟩

private theorem evW_t52_56_107 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {k : ℕ}
    (hiter : env (.iter 0) = some (.int k)) (hk_lt : k < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀ t53 = some (.int (k / 3 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t54 = some (.int ((k % 3) * 8 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t55 = some (.int (if k % 3 = 0 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t62 = some (.int (if k % 3 = 1 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t65 = some (.int (if k % 3 = 2 then 1 else 0)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t56 = some (.int ((k / 3) % 2 : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t107 = some (.int (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ)) := by
  have hi : DlfSummary.evalValWith onC allowR env M₀ (.var (.iter 0)) = some (.int k) := by
    simp [DlfSummary.evalValWith, hiter]
  have ht52 : DlfSummary.evalValWith onC allowR env M₀ t52 = some (.int k) := by
    unfold t52
    simpa [Nat.mul_one] using evW_mulLo_u32 (bas := .s) hi (evW_const 1) (by omega)
  obtain ⟨ht53, ht54⟩ := evW_mod3_shl3_cvt ht52 hk_lt
  change DlfSummary.evalValWith onC allowR env M₀ t54 = some (.int ((k % 3) * 8 : ℕ)) at ht54
  have ht55 : DlfSummary.evalValWith onC allowR env M₀ t55 = some (.int (if k % 3 = 0 then 1 else 0)) := by
    unfold t55; rw [evW_setp_eq (w := .w64) ht54 (evW_const 0) (by omega) (by decide)]
    congr 2; by_cases h : k % 3 = 0 <;> simp [h, show (k % 3) * 8 = 0 ↔ k % 3 = 0 by omega]
  have ht62 : DlfSummary.evalValWith onC allowR env M₀ t62 = some (.int (if k % 3 = 1 then 1 else 0)) := by
    unfold t62; rw [evW_setp_eq (w := .w64) ht54 (evW_const 8) (by omega) (by decide)]
    congr 2; by_cases h : k % 3 = 1 <;> simp [h, show (k % 3) * 8 = 8 ↔ k % 3 = 1 by omega]
  have ht65 : DlfSummary.evalValWith onC allowR env M₀ t65 = some (.int (if k % 3 = 2 then 1 else 0)) := by
    unfold t65; rw [evW_setp_eq (w := .w64) ht54 (evW_const 16) (by omega) (by decide)]
    congr 2; by_cases h : k % 3 = 2 <;> simp [h, show (k % 3) * 8 = 16 ↔ k % 3 = 2 by omega]
  have ht56 : DlfSummary.evalValWith onC allowR env M₀ t56 = some (.int ((k / 3) % 2 : ℕ)) :=
    evW_and1_u32 ht53 (by omega)
  have ht107 : DlfSummary.evalValWith onC allowR env M₀ t107 = some (.int (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ)) :=
    evW_not_and1_u32 ht53 (by omega)
  exact ⟨ht53, ht54, ht55, ht62, ht65, ht56, ht107⟩

private theorem evW_t102_106_111_112 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t k : ℕ}
    (htid : env .tid = some (.int t)) (hiter : env (.iter 0) = some (.int k)) :
    DlfSummary.evalValWith onC allowR env M₀ t102 = some (.int (237568 + t + 67108864 * k : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t106 = some (.int (241664 + t + 67108864 * k : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t111 = some (.int (291840 + t + 67108864 * k : ℕ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ t112 = some (.int (295936 + t + 67108864 * k : ℕ)) := by
  have hzadd : ∀ (a b : SymTerm) (x y : ℤ),
      DlfSummary.evalValWith onC allowR env M₀ a = some (.int x) →
      DlfSummary.evalValWith onC allowR env M₀ b = some (.int y) →
      DlfSummary.evalValWith onC allowR env M₀ (.app2 (.zbin .add .int) a b) = some (.int (x + y)) := by
    intro a b x y ha hb; simp [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
  have ht101 : DlfSummary.evalValWith onC allowR env M₀ t101 = some (.int (67108864 * (k : ℤ))) := by
    simp [t101, DlfSummary.evalValWith, Option.bind_eq_bind, hiter, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
  have htid' : DlfSummary.evalValWith onC allowR env M₀ (.var .tid) = some (.int t) := by
    simp [DlfSummary.evalValWith, htid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold t102; rw [hzadd _ _ _ _ (hzadd _ _ _ _ (evW_const 237568) htid') ht101]; congr 2
  · unfold t106; rw [hzadd _ _ _ _ (hzadd _ _ _ _ (evW_const 241664) htid') ht101]; congr 2
  · unfold t111; rw [hzadd _ _ _ _ (hzadd _ _ _ _ (evW_const 291840) htid') ht101]; congr 2
  · unfold t112; rw [hzadd _ _ _ _ (hzadd _ _ _ _ (evW_const 295936) htid') ht101]; congr 2

theorem ifwb_0 : isFullWarpBarrier 0 4294967295 = true := rfl
theorem ifwb_1 : isFullWarpBarrier 1 4294967295 = true := rfl
theorem ifwb_9 : isFullWarpBarrier 9 4294967295 = true := rfl
theorem ifwb_10 : isFullWarpBarrier 10 4294967295 = true := rfl
theorem ifwb_11 : isFullWarpBarrier 11 4294967295 = false := rfl

private theorem mem_if_sym_false {p : Bool} {a : SyncAct} {n : ℤ} {x : SyncAct × ℤ × Bool}
    (hx : x ∈ (if p = true then [] else [(a, n, false)])) (hsym : x.2.2 = true) : False := by
  split_ifs at hx
  · simp at hx
  · simp at hx; subst hx; simp at hsym

private def mathBodyItems (kvFull0 wg : Nat) : List SyncItemSummary := [
  .op 376 0 (t19) (SyncOpSym.mbarArrive 27672 (SymTerm.const 1) (SymTerm.const 0)) (t27),
  .op 376 1 (t28) (SyncOpSym.mbarArrive 27680 (SymTerm.const 1) (SymTerm.const 0)) (t30),
  .op 376 2 (t31) (SyncOpSym.mbarArrive 27688 (SymTerm.const 1) (SymTerm.const 0)) (t33),
  .op 388 3 (t37) (SyncOpSym.mbarWaitParity 27648 (t38)) (t45),
  .op 388 4 (t46) (SyncOpSym.mbarWaitParity 27656 (t38)) (t48),
  .op 388 5 (t49) (SyncOpSym.mbarWaitParity 27664 (t38)) (t51),
  .op 462 6 (t55) (SyncOpSym.mbarWaitParity kvFull0 (t56)) (t61),
  .op 462 7 (t62) (SyncOpSym.mbarWaitParity (kvFull0 + 8) (t56)) (t64),
  .op 462 8 (t65) (SyncOpSym.mbarWaitParity (kvFull0 + 16) (t56)) (t67),
  .op 481 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 481 10 (SymTerm.const 1) (SyncOpSym.wgCommit wg) (SymTerm.const 0),
  .op 493 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 493 12 (SymTerm.const 1) (SyncOpSym.wgCommit wg) (SymTerm.const 0),
  .op 505 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 505 14 (SymTerm.const 1) (SyncOpSym.wgCommit wg) (SymTerm.const 0),
  .op 517 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 517 16 (SymTerm.const 1) (SyncOpSym.wgIssue wg) (t68),
  .op 518 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 518 18 (SymTerm.const 1) (SyncOpSym.wgCommit wg) (SymTerm.const 0),
  .op 531 19 (SymTerm.const 1) (SyncOpSym.wgWait wg 0) (t69),
  .op 531 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
  .op 533 21 (t55) (SyncOpSym.mbarArrive (kvFull0 + 24) (SymTerm.const 1) (SymTerm.const 0)) (t60),
  .op 533 22 (t62) (SyncOpSym.mbarArrive (kvFull0 + 32) (SymTerm.const 1) (SymTerm.const 0)) (t63),
  .op 533 23 (t65) (SyncOpSym.mbarArrive (kvFull0 + 40) (SymTerm.const 1) (SymTerm.const 0)) (t66),
  .op 607 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
  .op 611 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
  .op 615 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
  .op 619 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
]

private def mathGroupItems (g : Nat) : List SyncItemSummary := [
  .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
  .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 94 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
  .loop 0 343 4 (t7) (t9) (t10) (mathBodyItems (56320 + 28672 * g) g)
]

private def tma0LeaderBodyItems : List SyncItemSummary := [
  .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
  .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
  .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
  .op 221 3 (t79) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 232 4 (t83) (SyncOpSym.tmaLoadAt 27648 (t102) (SymTerm.var (Var.tmapBytes 64))) (t103),
  .op 232 5 (t95) (SyncOpSym.tmaLoadAt 27656 (t102) (SymTerm.var (Var.tmapBytes 64))) (t104),
  .op 232 6 (t98) (SyncOpSym.tmaLoadAt 27664 (t102) (SymTerm.var (Var.tmapBytes 64))) (t105),
  .op 236 7 (t83) (SyncOpSym.tmaLoadAt 27648 (t106) (SymTerm.var (Var.tmapBytes 448))) (t103),
  .op 236 8 (t95) (SyncOpSym.tmaLoadAt 27656 (t106) (SymTerm.var (Var.tmapBytes 448))) (t104),
  .op 236 9 (t98) (SyncOpSym.tmaLoadAt 27664 (t106) (SymTerm.var (Var.tmapBytes 448))) (t105),
  .op 238 10 (t83) (SyncOpSym.mbarArrive 27648 (SymTerm.const 1) (SymTerm.const 8448)) (t103),
  .op 238 11 (t95) (SyncOpSym.mbarArrive 27656 (SymTerm.const 1) (SymTerm.const 8448)) (t104),
  .op 238 12 (t98) (SyncOpSym.mbarArrive 27664 (SymTerm.const 1) (SymTerm.const 8448)) (t105),
  .op 258 13 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 271 14 (t55) (SyncOpSym.mbarWaitParity 56344 (t107)) (t108),
  .op 271 15 (t62) (SyncOpSym.mbarWaitParity 56352 (t107)) (t109),
  .op 271 16 (t65) (SyncOpSym.mbarWaitParity 56360 (t107)) (t110),
  .op 276 17 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 285 18 (t55) (SyncOpSym.tmaLoadAt 56320 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
  .op 285 19 (t62) (SyncOpSym.tmaLoadAt 56328 (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
  .op 285 20 (t65) (SyncOpSym.tmaLoadAt 56336 (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
  .op 289 21 (t55) (SyncOpSym.tmaLoadAt 56320 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
  .op 289 22 (t62) (SyncOpSym.tmaLoadAt 56328 (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
  .op 289 23 (t65) (SyncOpSym.tmaLoadAt 56336 (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
  .op 291 24 (t55) (SyncOpSym.mbarArrive 56320 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
  .op 291 25 (t62) (SyncOpSym.mbarArrive 56328 (SymTerm.const 1) (SymTerm.const 8448)) (t63),
  .op 291 26 (t65) (SyncOpSym.mbarArrive 56336 (SymTerm.const 1) (SymTerm.const 8448)) (t66)
]

private def tma0LeaderItems : List SyncItemSummary := [
  .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 23 1 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 36 2 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
  .op 42 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 52 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 94 17 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
  .op 152 18 (t70) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 162 19 (t70) (SyncOpSym.tmaLoadAt 27648 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 165888) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 64))) (SymTerm.const 0),
  .op 165 20 (t70) (SyncOpSym.tmaLoadAt 27648 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 168960) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 448))) (SymTerm.const 0),
  .op 167 21 (t70) (SyncOpSym.mbarArrive 27648 (SymTerm.const 1) (SymTerm.const 8448)) (SymTerm.const 0),
  .loop 0 183 22 (t70) (t72) (t73) tma0LeaderBodyItems
]

private def tma0FollowerBodyItems : List SyncItemSummary := [
  .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
  .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
  .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
  .op 221 3 (t79) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 258 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 271 5 (t55) (SyncOpSym.mbarWaitParity 56344 (t107)) (t108),
  .op 271 6 (t62) (SyncOpSym.mbarWaitParity 56352 (t107)) (t109),
  .op 271 7 (t65) (SyncOpSym.mbarWaitParity 56360 (t107)) (t110),
  .op 276 8 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
]

private def tma0FollowerItems : List SyncItemSummary := [
  .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 23 1 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 36 2 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
  .op 42 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 52 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 94 5 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
  .op 152 6 (t70) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .loop 0 183 7 (t70) (t72) (t73) tma0FollowerBodyItems
]

private def tmaGLeaderBodyItems (g : Nat) : List SyncItemSummary :=
  let kvFull0 := 56320 + 28672 * g
  [
    .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
    .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
    .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
    .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
    .op 271 4 (t55) (SyncOpSym.mbarWaitParity (kvFull0 + 24) (t107)) (t108),
    .op 271 5 (t62) (SyncOpSym.mbarWaitParity (kvFull0 + 32) (t107)) (t109),
    .op 271 6 (t65) (SyncOpSym.mbarWaitParity (kvFull0 + 40) (t107)) (t110),
    .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
    .op 285 8 (t55) (SyncOpSym.tmaLoadAt kvFull0 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
    .op 285 9 (t62) (SyncOpSym.tmaLoadAt (kvFull0 + 8) (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
    .op 285 10 (t65) (SyncOpSym.tmaLoadAt (kvFull0 + 16) (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
    .op 289 11 (t55) (SyncOpSym.tmaLoadAt kvFull0 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
    .op 289 12 (t62) (SyncOpSym.tmaLoadAt (kvFull0 + 8) (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
    .op 289 13 (t65) (SyncOpSym.tmaLoadAt (kvFull0 + 16) (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
    .op 291 14 (t55) (SyncOpSym.mbarArrive kvFull0 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
    .op 291 15 (t62) (SyncOpSym.mbarArrive (kvFull0 + 8) (SymTerm.const 1) (SymTerm.const 8448)) (t63),
    .op 291 16 (t65) (SyncOpSym.mbarArrive (kvFull0 + 16) (SymTerm.const 1) (SymTerm.const 8448)) (t66)
  ]

private def tmaGLeaderItems (g : Nat) : List SyncItemSummary := [
  .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
  .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 94 10 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
  .loop 0 183 11 (t70) (t72) (t73) (tmaGLeaderBodyItems g)
]

private def tmaGFollowerBodyItems (g : Nat) : List SyncItemSummary :=
  let kvFull0 := 56320 + 28672 * g
  [
    .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
    .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
    .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
    .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
    .op 271 4 (t55) (SyncOpSym.mbarWaitParity (kvFull0 + 24) (t107)) (t108),
    .op 271 5 (t62) (SyncOpSym.mbarWaitParity (kvFull0 + 32) (t107)) (t109),
    .op 271 6 (t65) (SyncOpSym.mbarWaitParity (kvFull0 + 40) (t107)) (t110),
    .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
  ]

private def tmaGFollowerItems (g : Nat) : List SyncItemSummary := [
  .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
  .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
  .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
  .op 94 4 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
  .loop 0 183 5 (t70) (t72) (t73) (tmaGFollowerBodyItems g)
]

private def expectedItemsFor (t : Nat) : List SyncItemSummary :=
  if t < 512 then mathGroupItems (t / 128)
  else if t = 512 then tma0LeaderItems
  else if t < 544 then tma0FollowerItems
  else if t % 32 = 0 then tmaGLeaderItems ((t - 512) / 32)
  else tmaGFollowerItems ((t - 512) / 32)

private theorem summary_find_items_eq :
    ∀ t < 640, (summary.groups.find? (fun g => g.threads.contains t)).map (·.items) =
      some (expectedItemsFor t) := by
  have hth : (List.range 640).all (fun t =>
      (summary.groups.map (·.threads)).findIdx (·.contains t) ==
        if t < 128 then 0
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
        else 11) = true := by decide
  have hmem : (List.range 640).all (fun t =>
      (summary.groups.map (·.threads)).any (·.contains t)) = true := by decide
  have hitems : ∀ idx < 12,
      (summary.groups[idx]?).map (·.items) =
        some (match idx with
          | 0 => mathGroupItems 0
          | 1 => mathGroupItems 1
          | 2 => mathGroupItems 2
          | 3 => mathGroupItems 3
          | 4 => tma0LeaderItems
          | 5 => tma0FollowerItems
          | 6 => tmaGLeaderItems 1
          | 7 => tmaGFollowerItems 1
          | 8 => tmaGLeaderItems 2
          | 9 => tmaGFollowerItems 2
          | 10 => tmaGLeaderItems 3
          | _ => tmaGFollowerItems 3) := by
    intro idx hidx
    interval_cases idx <;> rfl
  intro t ht
  have h1 := beq_iff_eq.mp ((List.all_eq_true.mp hth) t (List.mem_range.mpr ht))
  have hfind_idx : summary.groups.find? (fun g => g.threads.contains t) =
      summary.groups[(summary.groups.map (·.threads)).findIdx (·.contains t)]? := by
    have hidx_eq : summary.groups.findIdx (fun g => g.threads.contains t) =
        (summary.groups.map (·.threads)).findIdx (·.contains t) := by
      rw [List.findIdx_map]; rfl
    rw [← hidx_eq, List.find?_eq_getElem?_findIdx]
  rw [hfind_idx, h1]
  split_ifs with h0 h1' h2' h3 h4 h5 h6 h7 h8 h9 h10
  · rw [hitems 0 (by decide)]; unfold expectedItemsFor; simp [h0, show t < 512 by omega, show t / 128 = 0 by omega]
  · rw [hitems 1 (by decide)]; unfold expectedItemsFor; simp [show t < 512 by omega, show t / 128 = 1 by omega]
  · rw [hitems 2 (by decide)]; unfold expectedItemsFor; simp [show t < 512 by omega, show t / 128 = 2 by omega]
  · rw [hitems 3 (by decide)]; unfold expectedItemsFor; simp [show t < 512 by omega, show t / 128 = 3 by omega]
  · rw [hitems 4 (by decide)]; unfold expectedItemsFor
    have ht512 : t = 512 := beq_iff_eq.mp h4; subst ht512; rfl
  · rw [hitems 5 (by decide)]; unfold expectedItemsFor
    simp [show ¬(t < 512) by omega, show t ≠ 512 by intro h; subst h; simp at h4, h5]
  · rw [hitems 6 (by decide)]; unfold expectedItemsFor
    have ht544 : t = 544 := beq_iff_eq.mp h6; subst ht544; rfl
  · rw [hitems 7 (by decide)]; unfold expectedItemsFor
    have hne : t % 32 ≠ 0 := by
      have hne544 : t ≠ 544 := fun h => by subst h; simp at h6
      omega
    simp [show ¬(t < 512) by omega, show t ≠ 512 by omega, show ¬(t < 544) by omega, hne,
      show (t - 512) / 32 = 1 by omega]
  · rw [hitems 8 (by decide)]; unfold expectedItemsFor
    have ht576 : t = 576 := beq_iff_eq.mp h8; subst ht576; rfl
  · rw [hitems 9 (by decide)]; unfold expectedItemsFor
    have hne : t % 32 ≠ 0 := by
      have hne576 : t ≠ 576 := fun h => by subst h; simp at h8
      omega
    simp [show ¬(t < 512) by omega, show t ≠ 512 by omega, show ¬(t < 544) by omega, hne,
      show (t - 512) / 32 = 2 by omega]
  · rw [hitems 10 (by decide)]; unfold expectedItemsFor
    have ht608 : t = 608 := beq_iff_eq.mp h10; subst ht608; rfl
  · rw [hitems 11 (by decide)]; unfold expectedItemsFor
    have hne : t % 32 ≠ 0 := by
      have hne608 : t ≠ 608 := fun h => by subst h; simp at h10
      omega
    simp [show ¬(t < 512) by omega, show t ≠ 512 by omega, show ¬(t < 544) by omega, hne,
      show (t - 512) / 32 = 3 by omega]

private theorem eval_math_body {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {t g k : ℕ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hcidX : cid.x = s.val)
    (ht : t < 512) (hg : g = t / 128)
    (hk : k < schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)))
    (hTlt : schedTrips (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
      (toNat0 (i.schedule_meta s.succ 0)) (toNat0 (i.schedule_meta s.succ 1)) < 2 ^ 31) :
    let qCh := schedQCh (schedSplitsOf (ctxLenOf i))
      (toNat0 (i.schedule_meta s.castSucc 0)) (toNat0 (i.schedule_meta s.castSucc 1))
    let res := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t
      (rvThreadEnv rv L cid t) M₀ [(0, k)] (mathBodyItems (56320 + 28672 * g) g)
    res.1.flatMap rawActProj = (mathIter qCh g (t / 32) k).map (·.1) ∧
    res.2 = [] ∧
    (∀ x ∈ res.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  change k < T at hk
  change T < 2 ^ 31 at hTlt
  set env := rvThreadEnv rv L cid t
  set envI := iterListEnv env [(0, k)]
  have hb := dlf_sched_bounds F hSafe s
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hpos_sp : ∀ q, 1 ≤ splits q := fun q => by unfold splits schedSplitsOf; omega
  have hpos_k : (schedPos splits sq ssp k).1 < sz.B ∧
      (schedPos splits sq ssp k).2 < splits (schedPos splits sq ssp k).1 ∧
      ((schedPos splits sq ssp k).1 < eq ∨ (schedPos splits sq ssp k).1 = eq ∧ (schedPos splits sq ssp k).2 < esp) :=
    (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
  have hp0 : envI (.param 0 .w32) = some (.int sz.B) := by
    simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp16 : envI (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp48 : envI (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
    simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
  have hcx : envI (.sreg .ctaidX) = some (.int s.val) := by
    simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
  have hiter : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
  have hst := stepSiteFolds_343 (env := envI) (tidZ := 0) F hSafe hp0 hp16 hp48 hcx k hk
  set onC := DlfSummary.evalCarried summary.carriedFolds envI M₀
  have hcarried : ∀ c idx,
      DlfSummary.evalValWith onC true envI M₀ (.app2 (.carried 343 c idx) (.const 0) (.var (.iter 0))) =
      ((DlfSummary.stepSiteFolds folds343Spec envI M₀ 343 0 k).lookup (c, idx)).join := by
    intro c idx
    simp only [DlfSummary.evalValWith, hiter, Option.bind_some, onC, DlfSummary.evalCarried,
      summary_folds_343, show ¬((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    rfl
  have hc1010 : DlfSummary.evalValWith onC true envI M₀
      (.app2 (.carried 343 3 1010) (.const 0) (.var (.iter 0))) =
      some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := (hcarried 3 1010).trans hst.1
  have hc1011 : DlfSummary.evalValWith onC true envI M₀ t11 = some (.int (schedPos splits sq ssp k).1) :=
    (hcarried 3 1011).trans hst.2.1
  have hc1015 : DlfSummary.evalValWith onC true envI M₀ t14 = some (.int (qCount qCh k : ℕ)) :=
    (hcarried 3 1015).trans hst.2.2.1
  have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      have hk' : k' < schedTrips splits sq ssp eq esp := by change k' + 1 < schedTrips splits sq ssp eq esp at hk; omega
      have hpk' := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (Nat.le_of_lt hk')).2.2.2.2.1 hk'
      exact Nat.le_of_lt hpk'.1
  have hprev_iff_qCh : (prevQOf splits sz.B sq ssp k = (schedPos splits sq ssp k).1) ↔ qCh k = false := by
    cases k with
    | zero =>
      simp only [prevQOf, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]; exact Nat.ne_of_gt hb.1
    | succ k' =>
      simp only [prevQOf, qCh, schedQCh, decide_eq_false_iff_not, not_not]
  have ht12 : DlfSummary.evalValWith onC true envI M₀ t12 = some (.int (if qCh k = false then 1 else 0)) := by
    unfold t12; rw [evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by omega)]; simp [hprev_iff_qCh]
  have ht13 : DlfSummary.evalValWith onC true envI M₀ t13 = some (.int (if qCh k then 1 else 0)) := by
    unfold t13
    have hn := evW_pnot (p := !qCh k) (by simpa [Bool.not_eq_true'] using ht12)
    simpa using hn
  have hm_lt : qCount qCh k < 2 ^ 31 := by
    have hqc := (schedQCount_eq splits sq ssp k).2
    have h1 := hpos_k.1
    change qCount qCh k = (if qCh k then _ else _) at hqc
    cases hq : qCh k <;> simp only [hq, Bool.false_eq_true, ↓reduceIte] at hqc <;> omega
  have ht15 : DlfSummary.evalValWith onC true envI M₀ t15 =
      some (.int (if qCh k && decide (0 < qCount qCh k) then 1 else 0)) := by
    unfold t15
    have h0 := evW_setp_eq (w := .w32) hc1015 (evW_const 0) hm_lt (by decide)
    have hn0 := evW_pnot (p := decide (qCount qCh k = 0)) (by simpa using h0)
    have ha := evW_pand ht13 hn0
    rw [ha]; congr 2; cases qCh k <;> by_cases hm0 : 0 < qCount qCh k <;> simp [hm0, show (qCount qCh k = 0) ↔ ¬(0 < qCount qCh k) by omega]
  obtain ⟨ht35, ht36⟩ := evW_mod3_shl3 hc1015 hm_lt
  have ht37 : DlfSummary.evalValWith onC true envI M₀ t37 =
      some (.int (if qCh k && decide (qCount qCh k % 3 = 0) then 1 else 0)) := by
    unfold t37
    have he := evW_setp_eq (w := .w64) ht36 (evW_const 0) (by omega) (by decide)
    have ha := evW_pand ht13 (p := qCh k) (q := decide (qCount qCh k % 3 = 0))
      (by rw [he]; congr 2; by_cases h : qCount qCh k % 3 = 0 <;> simp [h, show (qCount qCh k % 3) * 8 = 0 ↔ qCount qCh k % 3 = 0 by omega])
    exact ha
  have ht46 : DlfSummary.evalValWith onC true envI M₀ t46 =
      some (.int (if qCh k && decide (qCount qCh k % 3 = 1) then 1 else 0)) := by
    unfold t46
    have he := evW_setp_eq (w := .w64) ht36 (evW_const 8) (by omega) (by decide)
    have ha := evW_pand ht13 (p := qCh k) (q := decide (qCount qCh k % 3 = 1))
      (by rw [he]; congr 2; by_cases h : qCount qCh k % 3 = 1 <;> simp [h, show (qCount qCh k % 3) * 8 = 8 ↔ qCount qCh k % 3 = 1 by omega])
    exact ha
  have ht49 : DlfSummary.evalValWith onC true envI M₀ t49 =
      some (.int (if qCh k && decide (qCount qCh k % 3 = 2) then 1 else 0)) := by
    unfold t49
    have he := evW_setp_eq (w := .w64) ht36 (evW_const 16) (by omega) (by decide)
    have ha := evW_pand ht13 (p := qCh k) (q := decide (qCount qCh k % 3 = 2))
      (by rw [he]; congr 2; by_cases h : qCount qCh k % 3 = 2 <;> simp [h, show (qCount qCh k % 3) * 8 = 16 ↔ qCount qCh k % 3 = 2 by omega])
    exact ha
  have ht38 : DlfSummary.evalValWith onC true envI M₀ t38 = some (.int ((qCount qCh k / 3) % 2 : ℕ)) :=
    evW_and1_u32 ht35 (by omega)
  have ht19_28_31 :
      DlfSummary.evalValWith onC true envI M₀ t19 =
        some (.int (if qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 0) then 1 else 0)) ∧
      DlfSummary.evalValWith onC true envI M₀ t28 =
        some (.int (if qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 1) then 1 else 0)) ∧
      DlfSummary.evalValWith onC true envI M₀ t31 =
        some (.int (if qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 2) then 1 else 0)) := by
    by_cases hm0 : 0 < qCount qCh k
    · have ht16 := evW_sub1_u32 hc1015 hm0 (by omega)
      obtain ⟨_, ht18⟩ := evW_mod3_shl3 ht16 (by omega)
      change DlfSummary.evalValWith onC true envI M₀ t18 = some (.int (((qCount qCh k - 1) % 3) * 8 : ℕ)) at ht18
      refine ⟨?_, ?_, ?_⟩
      · unfold t19; have he := evW_setp_eq (w := .w64) ht18 (evW_const 0) (by omega) (by decide)
        exact evW_pand ht15 (by rw [he]; congr 2; by_cases h : (qCount qCh k - 1) % 3 = 0 <;> simp [h, show ((qCount qCh k - 1) % 3) * 8 = 0 ↔ (qCount qCh k - 1) % 3 = 0 by omega])
      · unfold t28; have he := evW_setp_eq (w := .w64) ht18 (evW_const 8) (by omega) (by decide)
        exact evW_pand ht15 (by rw [he]; congr 2; by_cases h : (qCount qCh k - 1) % 3 = 1 <;> simp [h, show ((qCount qCh k - 1) % 3) * 8 = 8 ↔ (qCount qCh k - 1) % 3 = 1 by omega])
      · unfold t31; have he := evW_setp_eq (w := .w64) ht18 (evW_const 16) (by omega) (by decide)
        exact evW_pand ht15 (by rw [he]; congr 2; by_cases h : (qCount qCh k - 1) % 3 = 2 <;> simp [h, show ((qCount qCh k - 1) % 3) * 8 = 16 ↔ (qCount qCh k - 1) % 3 = 2 by omega])
    · have hzm : qCount qCh k = 0 := by omega
      have ht15_0 : DlfSummary.evalValWith onC true envI M₀ t15 = some (.int (if false then 1 else 0)) := by
        simpa [hm0] using ht15
      have ht16_val : DlfSummary.evalValWith onC true envI M₀ t16 = some (.int (4294967295 : ℕ)) := by
        unfold t16
        have h0 : DlfSummary.evalValWith onC true envI M₀ t14 = some (.int (0 : ℕ)) := by
          simpa [hzm] using hc1015
        simpa using evW_add_u32 (bas := .s) h0 (evW_const 4294967295) (by decide)
      have hm_w := evW_mulWide_u32 ht16_val (evW_const 2863311531) (by decide) (by decide)
      have hm_shr := evW_shr_u64 hm_w (by decide : 33 < 64) (by decide)
      have hm_cvt := evW_cvtData_u64_u32 hm_shr (by decide)
      have ht17_val : DlfSummary.evalValWith onC true envI M₀ t17 = some (.int (4294967295 : ℕ)) := by
        unfold t17
        simpa using evW_mulLo_u32 (bas := .s) hm_cvt (evW_const 3) (by decide)
      have ht18_sub := evW_sub_u32 (bas := .s) ht16_val ht17_val (by decide) (by decide)
      have ht18_val : DlfSummary.evalValWith onC true envI M₀ t18 = some (.int (0 : ℕ)) := by
        unfold t18; simpa using evW_shl_u32 ht18_sub (by decide : 3 < 32) (by decide)
      refine ⟨?_, ?_, ?_⟩
      · unfold t19
        have he := evW_setp_eq (w := .w64) ht18_val (evW_const 0) (by decide) (by decide)
        simpa [hm0] using evW_pand ht15_0 (p := false) (q := true) (by simpa using he)
      · unfold t28
        have he := evW_setp_eq (w := .w64) ht18_val (evW_const 8) (by decide) (by decide)
        simpa [hm0] using evW_pand ht15_0 (p := false) (q := false) (by simpa using he)
      · unfold t31
        have he := evW_setp_eq (w := .w64) ht18_val (evW_const 16) (by decide) (by decide)
        simpa [hm0] using evW_pand ht15_0 (p := false) (q := false) (by simpa using he)
  obtain ⟨_, _, ht55, ht62, ht65, ht56, _⟩ := evW_t52_56_107 (onC := onC) (allowR := true) (M₀ := M₀) hiter (by omega)
  obtain ⟨ht68, ht69⟩ := evW_t68_t69 (onC := onC) (allowR := true) (M₀ := M₀) hiter (by omega)
  have e19 := evalIntExt_of_evW ht19_28_31.1
  have e28 := evalIntExt_of_evW ht19_28_31.2.1
  have e31 := evalIntExt_of_evW ht19_28_31.2.2
  have e37 := evalIntExt_of_evW ht37
  have e46 := evalIntExt_of_evW ht46
  have e49 := evalIntExt_of_evW ht49
  have e38 := evalIntExt_of_evW ht38
  have e55 := evalIntExt_of_evW ht55
  have e62 := evalIntExt_of_evW ht62
  have e65 := evalIntExt_of_evW ht65
  have e56 := evalIntExt_of_evW ht56
  have e68 := evalIntExt_of_evW ht68
  have e69 := evalIntExt_of_evW ht69
  have ec1 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
  have hparQ : ((((qCount qCh k / 3) % 2 : ℕ) : ℤ) % 2).toNat = parNat ((qCount qCh k / 3 : ℕ) : ℤ) := by
    unfold parNat; omega
  have hparK : ((((k / 3) % 2 : ℕ) : ℤ) % 2).toNat = parNat ((k / 3 : ℕ) : ℤ) := by
    unfold parNat; omega
  have hmodK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hmodQ : qCount qCh k % 3 = 0 ∨ qCount qCh k % 3 = 1 ∨ qCount qCh k % 3 = 2 := by omega
  have hmodQm : (qCount qCh k - 1) % 3 = 0 ∨ (qCount qCh k - 1) % 3 = 1 ∨ (qCount qCh k - 1) % 3 = 2 := by omega
  dsimp only
  dsimp only [mathBodyItems]
  change _ ∧ _ ∧ _
  simp only [evalItemsExtRV, show iterListEnv (rvThreadEnv rv L cid t) [(0, k)] = envI from rfl,
    show iterListEnv env [(0, k)] = envI from rfl,
    e19, e28, e31, e37, e46, e49, e38, e55, e62, e65, e56, e68, e69, ec1,
    Option.getD_some, Int.toNat_natCast, show max 1 (Int.toNat 1) = 1 by decide,
    ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, apply_ite Prod.fst, apply_ite Prod.snd,
    List.nil_append, List.append_nil, hparQ, hparK]
  have hqRel : ∀ tl,
      (if (some (if (qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 0)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId 27672) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t27).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if (qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 1)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId 27680) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t30).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if (qCh k && decide (0 < qCount qCh k) && decide ((qCount qCh k - 1) % 3 = 2)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId 27688) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t33).getD 0, false)]).flatMap rawActProj ++ tl)) =
      (if qCh k && decide (0 < qCount qCh k) then [(.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1)] else []) ++ tl := by
    intro tl; cases hq : qCh k <;> by_cases hm : 0 < qCount qCh k
    · simp [hm]
    · simp [hm]
    · rcases hmodQm with h | h | h <;> simp [hm, h, oQEmpty, rawActProj]
    · simp [hm]
  have hqWait : ∀ tl,
      (if (some (if (qCh k && decide (qCount qCh k % 3 = 0)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId 27648) (parNat ((qCount qCh k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t45).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if (qCh k && decide (qCount qCh k % 3 = 1)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId 27656) (parNat ((qCount qCh k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t48).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if (qCh k && decide (qCount qCh k % 3 = 2)) = true then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId 27664) (parNat ((qCount qCh k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t51).getD 0, false)]).flatMap rawActProj ++ tl)) =
      (if qCh k then [(.waitParity (oQFull (qCount qCh k % 3)) (parNat ((qCount qCh k / 3 : ℕ) : ℤ)))] else []) ++ tl := by
    intro tl; cases hq : qCh k
    · simp
    · rcases hmodQ with h | h | h <;> simp [h, oQFull, rawActProj]
  have hkvWait : ∀ tl,
      (if (some (if k % 3 = 0 then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId (56320 + 28672 * g)) (parNat ((k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t61).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if k % 3 = 1 then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId (56320 + 28672 * g + 8)) (parNat ((k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t64).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if k % 3 = 2 then (1 : ℤ) else 0) != some 1) = true then [] else [(.waitParity (mbarObjId (56320 + 28672 * g + 16)) (parNat ((k / 3 : ℕ) : ℤ)), (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t67).getD 0, false)]).flatMap rawActProj ++ tl)) =
      [.waitParity (oKVFull g (k % 3)) (parNat ((k / 3 : ℕ) : ℤ))] ++ tl := by
    intro tl; rcases hmodK with h | h | h <;> simp [h, oKVFull, rawActProj]
  have hkvRel : ∀ tl,
      (if (some (if k % 3 = 0 then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId (56320 + 28672 * g + 24)) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t60).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if k % 3 = 1 then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId (56320 + 28672 * g + 32)) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t63).getD 0, false)]).flatMap rawActProj ++
      ((if (some (if k % 3 = 2 then (1 : ℤ) else 0) != some 1) = true then [] else [(.contrib (mbarObjId (56320 + 28672 * g + 40)) 1, (DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t66).getD 0, false)]).flatMap rawActProj ++ tl)) =
      [.contrib (oKVEmpty g (k % 3)) 1] ++ tl := by
    intro tl; rcases hmodK with h | h | h <;> (simp [h, oKVEmpty, rawActProj]; try (congr 1; omega))
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.flatMap_append, List.append_nil, List.nil_append, List.append_assoc, mathIter,
      mkWarpSync, oWg, oWarp, List.map_append, List.map_cons, List.map_nil]
    rw [hqRel]
    congr 1
    · split_ifs <;> rfl
    rw [hqWait]
    congr 1
    · split_ifs <;> rfl
    rw [hkvWait]
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, rawActProj,
      List.cons.injEq, true_and]
    rw [hkvRel]
    simp [rawActProj, oWarp]
  · simp [ite_self]
  · intro x hx hsym
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact False.elim (mem_if_sym_false h hsym)
      | (subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩)
      | (subst h; simp at hsym)

private theorem eval_tma_q_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {cid : Dim3} {s : Fin sz.S} {t k : ℕ}
    (F : DlfPreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hcidX : cid.x = s.val)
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
    let envI := iterListEnv (rvThreadEnv rv L cid t) [(0, k)]
    let ev := DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀
    ev t79 = some (if prefQ qCh T k then 1 else 0) ∧
    ev t83 = some (if prefQ qCh T k && decide (m' % 3 = 0) then 1 else 0) ∧
    ev t95 = some (if prefQ qCh T k && decide (m' % 3 = 1) then 1 else 0) ∧
    ev t98 = some (if prefQ qCh T k && decide (m' % 3 = 2) then 1 else 0) ∧
    (prefQ qCh T k = true → ev t84 = some ((parNat (((m' / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ)) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  change k < T at hk
  set envI := iterListEnv (rvThreadEnv rv L cid t) [(0, k)]
  set onC := DlfSummary.evalCarried summary.carriedFolds envI M₀
  have hb := dlf_sched_bounds F hSafe s
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have heq_lt : eq < 2 ^ 31 := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
  have hpos_sp : ∀ q, 1 ≤ splits q := fun q => by unfold splits schedSplitsOf; omega
  have hpos_k : (schedPos splits sq ssp k).1 < sz.B ∧
      (schedPos splits sq ssp k).2 < splits (schedPos splits sq ssp k).1 ∧
      ((schedPos splits sq ssp k).1 < eq ∨ (schedPos splits sq ssp k).1 = eq ∧ (schedPos splits sq ssp k).2 < esp) :=
    (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k (Nat.le_of_lt hk)).2.2.2.2.1 hk
  have hp0 : envI (.param 0 .w32) = some (.int sz.B) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp16 : envI (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp48 : envI (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
  have hcx : envI (.sreg .ctaidX) = some (.int s.val) := by
    simp [envI, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
  have hiter : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
  have hbase := evW_sched_base (onC := onC) (allowR := true) (env := envI) F hSafe hp16 hp48 hcx
  have hst := stepSiteFolds_183 (env := envI) (tidZ := 0) F hSafe hp0 hp16 hp48 hcx k hk
  have hcarried : ∀ c idx,
      DlfSummary.evalValWith onC true envI M₀ (.app2 (.carried 183 c idx) (.const 0) (.var (.iter 0))) =
      ((DlfSummary.stepSiteFolds folds183Spec envI M₀ 183 0 k).lookup (c, idx)).join := by
    intro c idx
    simp only [DlfSummary.evalValWith, hiter, Option.bind_some, onC, DlfSummary.evalCarried,
      summary_folds_183, show ¬((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    rfl
  have hc1010 : DlfSummary.evalValWith onC true envI M₀ (.app2 (.carried 183 3 1010) (.const 0) (.var (.iter 0))) =
      some (.int (prevQOf splits sz.B sq ssp k : ℕ)) := (hcarried 3 1010).trans hst.1
  have hc1011 : DlfSummary.evalValWith onC true envI M₀ t74 = some (.int (schedPos splits sq ssp k).1) :=
    (hcarried 3 1011).trans hst.2.1
  have hc1031 : DlfSummary.evalValWith onC true envI M₀ t80 = some (.int (1 + prefQCount qCh T k : ℕ)) :=
    (hcarried 3 1031).trans hst.2.2.1
  have hprevQ_le : prevQOf splits sz.B sq ssp k ≤ sz.B := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      have hk' : k' < schedTrips splits sq ssp eq esp := by change k' + 1 < schedTrips splits sq ssp eq esp at hk; omega
      have hpk' := (schedPos_spec hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp k' (Nat.le_of_lt hk')).2.2.2.2.1 hk'
      exact Nat.le_of_lt hpk'.1
  have hprev_iff_qCh : (prevQOf splits sz.B sq ssp k = (schedPos splits sq ssp k).1) ↔ qCh k = false := by
    cases k with
    | zero =>
      simp only [prevQOf, schedPos, qCh, schedQCh, Bool.true_eq_false, iff_false]; exact Nat.ne_of_gt hb.1
    | succ k' =>
      simp only [prevQOf, qCh, schedQCh, decide_eq_false_iff_not, not_not]
  have ht75 : DlfSummary.evalValWith onC true envI M₀ t75 = some (.int (if qCh k = false then 1 else 0)) := by
    unfold t75; rw [evW_setp_eq (w := .w32) hc1010 hc1011 (by omega) (by omega)]; simp [hprev_iff_qCh]
  have ht76 : DlfSummary.evalValWith onC true envI M₀ t76 = some (.int ((schedPos splits sq ssp k).1 + 1 : ℕ)) :=
    evW_add_u32 (bas := .s) hc1011 (evW_const 1) (by omega)
  have ht78 : DlfSummary.evalValWith onC true envI M₀ t78 =
      some (.int (if schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1) then 1 else 0)) :=
    evW_atEnd ht76 hbase.2.1 hbase.2.2.2.2.2.2.2.1 (by omega) heq_lt
  have ht79 : DlfSummary.evalValWith onC true envI M₀ t79 = some (.int (if prefQ qCh T k then 1 else 0)) := by
    unfold t79
    have hn1 := evW_pnot (p := !qCh k) (by simpa [Bool.not_eq_true'] using ht75)
    have hn2 := evW_pnot ht78
    have ha := evW_pand (by simpa using hn1) hn2
    rw [ha]; congr 2
    cases hqk : qCh k
    · simp [prefQ, hqk]
    · have hpf := schedPrefQ_iff hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp hk hqk
      change prefQ qCh T k = !schedAtEnd eq esp ((schedPos splits sq ssp k).1 + 1) at hpf
      simp [hpf]
  have h1p_lt : 1 + prefQCount qCh T k < 2 ^ 31 := by
    have h1 : prefQCount qCh T k ≤ qCount qCh T - 1 := by
      rw [prefQCount_eq_min k (Nat.le_of_lt hk)]; exact Nat.min_le_right _ _
    have hTpos : 0 < schedTrips splits sq ssp eq esp := by change 0 < T; omega
    have h2 := schedQCount_T hb.2.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hpos_sp hTpos
    change qCount qCh T = (if esp = 0 then eq - sq else eq - sq + 1) at h2
    have h3 : eq ≤ sz.B := by rcases hb.2.2.2.1 with h | ⟨h, _⟩ <;> omega
    split_ifs at h2 <;> omega
  obtain ⟨ht81, ht82⟩ := evW_mod3_shl3 hc1031 h1p_lt
  change DlfSummary.evalValWith onC true envI M₀ t82 = some (.int (((1 + prefQCount qCh T k) % 3) * 8 : ℕ)) at ht82
  have hpref_eq : prefQ qCh T k = true → 1 + prefQCount qCh T k = qCount qCh k + 1 := by
    intro hpf
    have hlt : qCount qCh k + 1 < qCount qCh T := by
      unfold prefQ at hpf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpf; exact hpf.2
    rw [prefQCount_eq_min k (Nat.le_of_lt hk)]
    omega
  have ht83 : DlfSummary.evalValWith onC true envI M₀ t83 =
      some (.int (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0) then 1 else 0)) := by
    unfold t83
    have he := evW_setp_eq (w := .w64) ht82 (evW_const 0) (by omega) (by decide)
    have ha := evW_pand ht79 (p := prefQ qCh T k) (q := decide ((1 + prefQCount qCh T k) % 3 = 0))
      (by rw [he]; congr 2; by_cases h : (1 + prefQCount qCh T k) % 3 = 0 <;>
            simp [h, show ((1 + prefQCount qCh T k) % 3) * 8 = 0 ↔ (1 + prefQCount qCh T k) % 3 = 0 by omega])
    rw [ha]; congr 2
    cases hpf : prefQ qCh T k
    · simp
    · simp [hpref_eq hpf]
  have ht95 : DlfSummary.evalValWith onC true envI M₀ t95 =
      some (.int (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1) then 1 else 0)) := by
    unfold t95
    have he := evW_setp_eq (w := .w64) ht82 (evW_const 8) (by omega) (by decide)
    have ha := evW_pand ht79 (p := prefQ qCh T k) (q := decide ((1 + prefQCount qCh T k) % 3 = 1))
      (by rw [he]; congr 2; by_cases h : (1 + prefQCount qCh T k) % 3 = 1 <;>
            simp [h, show ((1 + prefQCount qCh T k) % 3) * 8 = 8 ↔ (1 + prefQCount qCh T k) % 3 = 1 by omega])
    rw [ha]; congr 2
    cases hpf : prefQ qCh T k
    · simp
    · simp [hpref_eq hpf]
  have ht98 : DlfSummary.evalValWith onC true envI M₀ t98 =
      some (.int (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2) then 1 else 0)) := by
    unfold t98
    have he := evW_setp_eq (w := .w64) ht82 (evW_const 16) (by omega) (by decide)
    have ha := evW_pand ht79 (p := prefQ qCh T k) (q := decide ((1 + prefQCount qCh T k) % 3 = 2))
      (by rw [he]; congr 2; by_cases h : (1 + prefQCount qCh T k) % 3 = 2 <;>
            simp [h, show ((1 + prefQCount qCh T k) % 3) * 8 = 16 ↔ (1 + prefQCount qCh T k) % 3 = 2 by omega])
    rw [ha]; congr 2
    cases hpf : prefQ qCh T k
    · simp
    · simp [hpref_eq hpf]
  have ht84 : prefQ qCh T k = true →
      DlfSummary.evalValWith onC true envI M₀ t84 =
        some (.int (parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ)) := by
    intro hpf
    have := evW_not_and1_u32 ht81 (by omega)
    rw [hpref_eq hpf] at this
    exact this
  exact ⟨evalIntExt_of_evW ht79, evalIntExt_of_evW ht83, evalIntExt_of_evW ht95,
    evalIntExt_of_evW ht98, fun hpf => evalIntExt_of_evW (ht84 hpf)⟩

theorem evalIntExt_tmapBytes {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜} {cid : Dim3}
    {t off : ℕ} {iters : List (ℕ × ℕ)} {m : TensorMap} {bytes : ℤ}
    (hm : L.tmaps off = some m)
    (hb : ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = bytes) :
    DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid t) iters) M₀ (.var (.tmapBytes off)) = some bytes := by
  apply evalIntExt_of_evW
  simp only [DlfSummary.evalValWith, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal,
    threadEnv, hm, Option.map_some, Option.some.injEq, Val.int.injEq, hb]

private theorem flatMap_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hka : (k == a)
    · rw [hka] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hka] at h
      have h1 : k = a := beq_iff_eq.mp hka
      have h2 : b = v := Option.some.inj h
      subst h1; subst h2; exact List.mem_cons_self ..

theorem iterListEnv_nil (env : Var → Option (Val 𝕜)) : iterListEnv env [] = env := by
  funext v; cases v <;> rfl

theorem evalCtaThreadRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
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
    ∀ t < 640,
      let res := summary.evalCtaThreadRV L cid M₀ rv t
      res.1.1.map (·.1) = (ctaProgR T qCh t).map (·.1) ∧
      res.2.map (fun cp => cp.map (·.1)) =
        (if t = 512 then tma0Copies T qCh
         else if t = 544 then tmaGCopies T 1
         else if t = 576 then tmaGCopies T 2
         else if t = 608 then tmaGCopies T 3
         else []).map (fun cp => cp.map (·.1)) ∧
      (t = 0 → ∀ p ∈ res.1.2, p.1 % 5 = 4) := by
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta s.castSucc 0)
  set ssp := toNat0 (i.schedule_meta s.castSucc 1)
  set eq := toNat0 (i.schedule_meta s.succ 0)
  set esp := toNat0 (i.schedule_meta s.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  have hb := dlf_sched_bounds F hSafe.2.1 s
  obtain ⟨h343, h183, hTlt⟩ := hSafe.2.2 s
  change T < 2 ^ 31 at hTlt
  have hT0_iff : T = 0 ↔ (sq = eq ∧ ssp = esp) :=
    schedTrips_zero_iff hb.2.2.2.2.2.2 (fun _ => hb.2.1)
  obtain ⟨m64, hm64, hb64⟩ := F.htmap64
  obtain ⟨m192, hm192, hb192⟩ := F.htmap192
  obtain ⟨m320, hm320, hb320⟩ := F.htmap320
  obtain ⟨m448, hm448, hb448⟩ := F.htmap448
  dsimp only
  intro t ht
  have hfind := summary_find_items_eq t ht
  cases hg : summary.groups.find? (fun g => g.threads.contains t) with
  | none => rw [hg] at hfind; cases hfind
  | some grp =>
    rw [hg] at hfind
    have hitems : grp.items = expectedItemsFor t := Option.some.inj hfind
    simp only [DlfSummary.evalCtaThreadRV, hg, hitems]
    set env := rvThreadEnv rv L cid t
    have hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
      simp [env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)) := by
      simp [env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, F.hload_48]
    have hcx : env (.sreg .ctaidX) = some (.int s.val) := by
      simp [env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX]
    have hbase := evW_sched_base (onC := DlfSummary.evalCarried summary.carriedFolds env M₀)
      (allowR := true) (env := env) F hSafe.2.1 hp16 hp48 hcx
    have et7 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t7 =
        some (if 0 < T then 1 else 0) := by
      have := evalIntExt_of_evW hbase.2.2.2.2.2.1
      rw [this]; congr 1
      by_cases hT : 0 < T
      · have hne : ¬(sq = eq ∧ ssp = esp) := fun h => by have := hT0_iff.mpr h; omega
        dsimp only [sq, eq, ssp, esp] at hne; simp [hT, hne]
      · have h0 : T = 0 := by omega
        have he := hT0_iff.mp h0
        dsimp only [sq, eq, ssp, esp] at he; simp [hT, he]
    have et70 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t70 =
        some (if 0 < T then 1 else 0) := by
      have := evalIntExt_of_evW hbase.2.2.2.2.2.2.1
      rw [this]; congr 1
      by_cases hT : 0 < T
      · have hne : ¬(sq = eq ∧ ssp = esp) := fun h => by have := hT0_iff.mpr h; omega
        dsimp only [sq, eq, ssp, esp] at hne; simp [hT, hne]
      · have h0 : T = 0 := by omega
        have he := hT0_iff.mp h0
        dsimp only [sq, eq, ssp, esp] at he; simp [hT, he]
    have et9 : 0 < T → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t9 = some (T : ℤ) := by
      intro hTpos
      apply evalIntExt_of_evW
      exact evW_trips_term (by simp [env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX, h343]; rfl) hTpos hTlt
    have et72 : 0 < T → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t72 = some (T : ℤ) := by
      intro hTpos
      apply evalIntExt_of_evW
      exact evW_trips_term (by simp [env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv, hcidX, h183]; rfl) hTpos hTlt
    have ec1 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.const 1) = some 1 := rfl
    by_cases hmath : t < 512
    · -- Math thread (`t < 512`)
      simp only [expectedItemsFor, hmath, ↓reduceIte, mathGroupItems, ctaProgR, mathProg,
        show t ≠ 512 by omega, show t ≠ 544 by omega, show t ≠ 576 by omega, show t ≠ 608 by omega]
      rw [numberRawActs_map_fst]
      simp only [evalItemsExtRV, iterListEnv_nil, ec1, et7, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
        ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.append_nil]
      by_cases hTpos : 0 < T
      · simp only [hTpos, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et9 hTpos,
          Option.getD_some, Int.toNat_natCast]
        rw [foldl_pair_append_eq_flatMap]
        simp only [List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          rawActProj, List.append_nil, mkWarpSync, mkBar0, oWarp, oBar0, List.map_append,
          List.map_cons, List.map_nil, List.map_flatMap]
        have hbody : ∀ k ∈ List.range T,
            (evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, k)]
              (mathBodyItems (56320 + 28672 * (t / 128)) (t / 128))).1.flatMap rawActProj =
            (mathIter qCh (t / 128) (t / 32) k).map (·.1) := by
          intro k hk
          exact (eval_math_body F hSafe.2.1 hcidX hmath rfl (List.mem_range.mp hk) hTlt).1
        have hcp : ∀ k ∈ List.range T,
            (evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, k)]
              (mathBodyItems (56320 + 28672 * (t / 128)) (t / 128))).2 = [] := by
          intro k hk
          exact (eval_math_body F hSafe.2.1 hcidX hmath rfl (List.mem_range.mp hk) hTlt).2.1
        refine ⟨?_, ?_, ?_⟩
        · rw [flatMap_flatMap_eq]
          simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and]
          exact List.flatMap_congr hbody
        · rw [List.flatMap_eq_nil_iff]; intro k hk; rw [hcp k hk]; rfl
        · intro _ p hp
          apply numberRawActs_cnts_mod5_4 _ _ p hp
          intro x hx hsym
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hx
          rcases hx with h | h | h | (h | h) | ⟨k, hk, hxk⟩
          · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
          · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
          · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
          · subst h; simp at hsym
          · subst h; simp at hsym
          · exact (eval_math_body F hSafe.2.1 hcidX hmath rfl (List.mem_range.mp hk) hTlt).2.2 x hxk hsym
      · have hT0 : T = 0 := by omega
        have hT0' : schedTrips splits sq ssp eq esp = 0 := hT0
        simp only [hTpos, hT0, hT0', lt_irrefl, ↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq,
          show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, List.range_zero, List.flatMap_nil,
          List.append_nil, List.flatMap_cons, rawActProj, mkWarpSync, mkBar0, oWarp, oBar0,
          List.map_append, List.map_cons, List.map_nil]
        refine ⟨rfl, by simp, ?_⟩
        intro _ p hp
        apply numberRawActs_cnts_mod5_4 _ _ p hp
        intro x hx hsym
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | (h | h)
        · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
        · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
        · subst h; exact ⟨warpObjId (t / 32) 0, 1, rfl, by unfold warpObjId; omega⟩
        · subst h; simp at hsym
        · subst h; simp at hsym
    · by_cases ht512 : t = 512
      · -- TMA warp 0 leader (`t = 512`)
        subst ht512
        simp only [expectedItemsFor, hmath, ↓reduceIte, tma0LeaderItems, ctaProgR, tma0Prog, tma0Copies,
          show (512 < 544) by decide, beq_self_eq_true, show (512 : ℕ) ≠ 544 by decide,
          show (512 : ℕ) ≠ 576 by decide, show (512 : ℕ) ≠ 608 by decide]
        rw [numberRawActs_map_fst]
        simp only [evalItemsExtRV, iterListEnv_nil, ec1, et70, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
          ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.append_nil]
        by_cases hTpos : 0 < T
        · have e162 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀
              (.app2 (.zbin .add .int) (.const 165888) (.var .tid)) = some ((165888 + 512 : ℕ) : ℤ) := by
            apply evalIntExt_of_evW
            simp [DlfSummary.evalValWith, Option.bind_eq_bind, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal,
              threadEnv, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
          have e165 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀
              (.app2 (.zbin .add .int) (.const 168960) (.var .tid)) = some ((168960 + 512 : ℕ) : ℤ) := by
            apply evalIntExt_of_evW
            simp [DlfSummary.evalValWith, Option.bind_eq_bind, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal,
              threadEnv, Fn2.evalVal, ZBin.evalInt, ZTy.holds]
          have ebm64 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.var (.tmapBytes 64)) = some 8192 :=
            iterListEnv_nil env ▸ evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := []) hm64 hb64
          have ebm448 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.var (.tmapBytes 448)) = some 256 :=
            iterListEnv_nil env ▸ evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := []) hm448 hb448
          simp only [hTpos, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et72 hTpos,
            e162, e165, ebm64, ebm448, Option.getD_some, Int.toNat_natCast]
          rw [foldl_pair_append_eq_flatMap]
          have hiter_eq : ∀ k ∈ List.range T,
              let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(0, k)]
                tma0LeaderBodyItems
              r.1.flatMap rawActProj = (tma0Iter T qCh true k).map (·.1) ∧
              r.2.map (fun cp => cp.map (·.1)) =
                ((if prefQ qCh T k then
                  let m' := qCount qCh k + 1
                  [ [.waitParity (oCopyQ k) 0, .contrib (oQFull (m' % 3)) 8192],
                    [.waitParity (oCopyW k) 0, .contrib (oQFull (m' % 3)) 256] ]
                  else []) ++
                 [ [.waitParity (oCopyKV 0 k) 0, .contrib (oKVFull 0 (k % 3)) 8192],
                   [.waitParity (oCopyKVS 0 k) 0, .contrib (oKVFull 0 (k % 3)) 256] ]) := by
            intro k hk
            have hkT := List.mem_range.mp hk
            obtain ⟨e79, e83, e95, e98, e84_fn⟩ := eval_tma_q_guards (t := 512) F hSafe.2.1 hcidX hkT
            set envI := iterListEnv env [(0, k)]
            have hiterI : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
            have htidI : envI .tid = some (.int 512) := by
              simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
            obtain ⟨_, _, ht55, ht62, ht65, _, ht107⟩ := evW_t52_56_107 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) hiterI (by omega)
            obtain ⟨ht102, ht106, ht111, ht112⟩ := evW_t102_106_111_112 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) htidI hiterI
            have e55 := evalIntExt_of_evW ht55
            have e62 := evalIntExt_of_evW ht62
            have e65 := evalIntExt_of_evW ht65
            have e107 := evalIntExt_of_evW ht107
            have e102 := evalIntExt_of_evW ht102
            have e106 := evalIntExt_of_evW ht106
            have e111 := evalIntExt_of_evW ht111
            have e112 := evalIntExt_of_evW ht112
            have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
            have ebm64I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 64)) = some 8192 :=
              evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := [(0, k)]) hm64 hb64
            have ebm192I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 192)) = some 8192 :=
              evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := [(0, k)]) hm192 hb192
            have ebm320I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 320)) = some 256 :=
              evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := [(0, k)]) hm320 hb320
            have ebm448I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 448)) = some 256 :=
              evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := 512) (iters := [(0, k)]) hm448 hb448
            have hparK : ((parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 = (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℤ) := by
              unfold parNat; omega
            have hmodK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            have hmodM : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
            change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t79 = some (if prefQ qCh T k then 1 else 0) at e79
            change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t83 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0) then 1 else 0) at e83
            change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t95 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1) then 1 else 0) at e95
            change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t98 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2) then 1 else 0) at e98
            change prefQ qCh T k = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t84 = some ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) at e84_fn
            simp only [tma0LeaderBodyItems, evalItemsExtRV, show iterListEnv env [(0, k)] = envI from rfl,
              e79, e83, e95, e98, e55, e62, e65, e107, e102, e106, e111, e112, ec1I,
              ebm64I, ebm192I, ebm320I, ebm448I, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
              Option.getD_some, Int.toNat_natCast, hparK, tma0Iter, mkWarpSync,
              oWarp, oCopyQ, oCopyW, oCopyKV, oCopyKVS, oQEmpty, oQFull, oKVEmpty, oKVFull]
            cases hpf : prefQ qCh T k
            · rcases hmodK with h | h | h <;>
                simp [hpf, h, rawActProj, Nat.mul_zero, Nat.add_zero]
            · have e84 := e84_fn hpf
              have hparM : ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 =
                  (parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                unfold parNat; omega
              simp only [e84, Option.getD_some, hparM, Int.toNat_natCast]
              rcases hmodM with hm | hm | hm <;> rcases hmodK with h | h | h <;>
                simp [hpf, hm, h, rawActProj, Nat.mul_zero, Nat.add_zero]
          have hTpos' : 0 < schedTrips splits sq ssp eq esp := hTpos
          refine ⟨?_, ?_, fun h => by omega⟩
          · simp only [hTpos', ↓reduceIte, List.nil_append, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, rawActProj, List.append_nil, mkWarpSync, mkBar0, oWarp, oBar0,
              oCopyQ0, oCopyW0, oQFull, List.map_append, List.map_cons, List.map_nil,
              List.map_flatMap, flatMap_flatMap_eq, List.cons_append, List.append_assoc,
              List.cons.injEq, true_and]
            exact ⟨rfl, List.flatMap_congr fun k hk => (hiter_eq k hk).1⟩
          · simp only [hTpos', ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
              List.map_cons, List.map_append, List.map_flatMap, oCopyQ0, oCopyW0, oQFull,
              List.cons.injEq, true_and]
            refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, List.flatMap_congr fun k hk => ?_⟩
            rw [(hiter_eq k hk).2]
            cases hpf : prefQ qCh T k
            · have hpf' : prefQ (schedQCh splits sq ssp) (schedTrips splits sq ssp eq esp) k = false := hpf
              simp [hpf', oQFull]
            · have hpf' : prefQ (schedQCh splits sq ssp) (schedTrips splits sq ssp eq esp) k = true := hpf
              simp [hpf', oQFull]; rfl
        · have hTpos' : ¬(0 < schedTrips splits sq ssp eq esp) := hTpos
          simp only [hTpos, hTpos', ↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq,
            show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, List.nil_append, List.append_nil,
            List.flatMap_cons, List.flatMap_nil, rawActProj, mkWarpSync, mkBar0, oWarp, oBar0,
            List.map_append, List.map_cons, List.map_nil]
          exact ⟨by rfl, by simp, fun h => by omega⟩
      · by_cases ht544 : t < 544
        · -- TMA warp 0 followers (`513 ≤ t < 544`)
          have hne512 : (t == 512) = false := by simp [ht512]
          have hw16 : t / 32 = 16 := by omega
          simp only [expectedItemsFor, hmath, ht512, ht544, ↓reduceIte, tma0FollowerItems, ctaProgR,
            tma0Prog, hne512, show t ≠ 544 by omega, show t ≠ 576 by omega, show t ≠ 608 by omega]
          rw [numberRawActs_map_fst]
          simp only [evalItemsExtRV, iterListEnv_nil, ec1, et70, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
            ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.append_nil, hw16]
          by_cases hTpos : 0 < T
          · simp only [hTpos, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et72 hTpos,
              Option.getD_some, Int.toNat_natCast]
            rw [foldl_pair_append_eq_flatMap]
            have hiter_eq : ∀ k ∈ List.range T,
                let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, k)]
                  tma0FollowerBodyItems
                r.1.flatMap rawActProj = (tma0Iter T qCh false k).map (·.1) ∧ r.2 = [] := by
              intro k hk
              have hkT := List.mem_range.mp hk
              obtain ⟨e79, e83, e95, e98, e84_fn⟩ := eval_tma_q_guards (t := t) F hSafe.2.1 hcidX hkT
              set envI := iterListEnv env [(0, k)]
              have hiterI : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
              obtain ⟨_, _, ht55, ht62, ht65, _, ht107⟩ := evW_t52_56_107 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) hiterI (by omega)
              have e55 := evalIntExt_of_evW ht55
              have e62 := evalIntExt_of_evW ht62
              have e65 := evalIntExt_of_evW ht65
              have e107 := evalIntExt_of_evW ht107
              have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
              have hparK : ((parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 = (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                unfold parNat; omega
              have hmodK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
              have hmodM : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
              change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t79 = some (if prefQ qCh T k then 1 else 0) at e79
              change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t83 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0) then 1 else 0) at e83
              change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t95 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1) then 1 else 0) at e95
              change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t98 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2) then 1 else 0) at e98
              change prefQ qCh T k = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t84 = some ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) at e84_fn
              simp only [tma0FollowerBodyItems, evalItemsExtRV, show iterListEnv env [(0, k)] = envI from rfl,
                e79, e83, e95, e98, e55, e62, e65, e107, ec1I, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
                Option.getD_some, Int.toNat_natCast, hparK, hw16,
                tma0Iter, mkWarpSync, oWarp, oQEmpty, oKVEmpty]
              cases hpf : prefQ qCh T k
              · rcases hmodK with h | h | h <;> simp [hpf, h, rawActProj, Nat.mul_zero, Nat.add_zero]
              · have e84 := e84_fn hpf
                have hparM : ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 =
                    (parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                  unfold parNat; omega
                simp only [e84, Option.getD_some, hparM, Int.toNat_natCast]
                rcases hmodM with hm | hm | hm <;> rcases hmodK with h | h | h <;>
                  simp [hpf, hm, h, rawActProj, Nat.mul_zero, Nat.add_zero]
            refine ⟨?_, ?_, fun h => by omega⟩
            · have hTpos' : 0 < schedTrips splits sq ssp eq esp := hTpos
              simp only [hTpos', ↓reduceIte, List.nil_append, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, rawActProj, List.append_nil, mkWarpSync, mkBar0, oWarp, oBar0,
                List.map_append, List.map_cons, List.map_nil, List.map_flatMap, flatMap_flatMap_eq,
                List.cons_append, List.append_assoc, List.cons.injEq, true_and]
              exact List.flatMap_congr fun k hk => (hiter_eq k hk).1
            · simp only [List.nil_append, List.append_nil, List.map_nil]; rw [List.map_eq_nil_iff, List.flatMap_eq_nil_iff]; exact fun k hk => (hiter_eq k hk).2
          · have hTpos' : ¬(0 < schedTrips splits sq ssp eq esp) := hTpos
            simp only [hTpos, hTpos', ↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq,
              show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, List.nil_append, List.append_nil,
              List.flatMap_cons, List.flatMap_nil, rawActProj, mkWarpSync, mkBar0, oWarp, oBar0,
              List.map_append, List.map_cons, List.map_nil]
            exact ⟨by rfl, by simp, fun h => by omega⟩
        · -- TMA warps `g ∈ {1, 2, 3}` (`544 ≤ t < 640`)
          set g := (t - 512) / 32
          have hg_range : g = 1 ∨ g = 2 ∨ g = 3 := by omega
          have hw_eq : t / 32 = 16 + g := by omega
          by_cases hlead : t % 32 = 0
          · -- TMA warp `g` leader (`t ∈ {544, 576, 608}`)
            have ht_eq : t = 512 + 32 * g := by omega
            have hmod0 : (t % 32 == 0) = true := by simp [hlead]
            have hcp_sel :
                (if t = 512 then tma0Copies T qCh
                 else if t = 544 then tmaGCopies T 1
                 else if t = 576 then tmaGCopies T 2
                 else if t = 608 then tmaGCopies T 3
                 else []) = tmaGCopies T g := by
              rcases hg_range with h | h | h <;> simp [ht_eq, h]
            rw [hcp_sel]
            simp only [expectedItemsFor, hmath, ht512, ht544, hlead, ↓reduceIte, tmaGLeaderItems,
              ctaProgR, tmaGProg, hmod0, tmaGCopies, show (t - 512) / 32 = g from rfl]
            rw [numberRawActs_map_fst]
            simp only [evalItemsExtRV, iterListEnv_nil, ec1, et70, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
              ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.append_nil, hw_eq]
            by_cases hTpos : 0 < T
            · simp only [hTpos, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et72 hTpos,
                Option.getD_some, Int.toNat_natCast]
              rw [foldl_pair_append_eq_flatMap]
              have hiter_eq : ∀ k ∈ List.range T,
                  let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, k)]
                    (tmaGLeaderBodyItems g)
                  r.1.flatMap rawActProj = (tmaGIter T qCh g true k).map (·.1) ∧
                  r.2.map (fun cp => cp.map (·.1)) =
                    [ [.waitParity (oCopyKV g k) 0, .contrib (oKVFull g (k % 3)) 8192],
                      [.waitParity (oCopyKVS g k) 0, .contrib (oKVFull g (k % 3)) 256] ] := by
                intro k hk
                have hkT := List.mem_range.mp hk
                obtain ⟨_, e83, e95, e98, e84_fn⟩ := eval_tma_q_guards (t := t) F hSafe.2.1 hcidX hkT
                set envI := iterListEnv env [(0, k)]
                have hiterI : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
                have htidI : envI .tid = some (.int t) := by
                  simp [envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
                obtain ⟨_, _, ht55, ht62, ht65, _, ht107⟩ := evW_t52_56_107 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) hiterI (by omega)
                obtain ⟨_, _, ht111, ht112⟩ := evW_t102_106_111_112 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) htidI hiterI
                have e55 := evalIntExt_of_evW ht55
                have e62 := evalIntExt_of_evW ht62
                have e65 := evalIntExt_of_evW ht65
                have e107 := evalIntExt_of_evW ht107
                have e111 := evalIntExt_of_evW ht111
                have e112 := evalIntExt_of_evW ht112
                have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
                have ebm192I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 192)) = some 8192 :=
                  evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := t) (iters := [(0, k)]) hm192 hb192
                have ebm320I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 320)) = some 256 :=
                  evalIntExt_tmapBytes (L := L) (M₀ := M₀) (rv := rv) (cid := cid) (t := t) (iters := [(0, k)]) hm320 hb320
                have hparK : ((parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 = (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                  unfold parNat; omega
                have hmodK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
                have hmodM : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
                have hkve0 : 56320 + 28672 * g + 24 = 56344 + 28672 * g := by omega
                have hkve1 : 56320 + 28672 * g + 32 = 56344 + 28672 * g + 8 := by omega
                have hkve2 : 56320 + 28672 * g + 40 = 56344 + 28672 * g + 16 := by omega
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t83 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0) then 1 else 0) at e83
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t95 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1) then 1 else 0) at e95
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t98 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2) then 1 else 0) at e98
                change prefQ qCh T k = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t84 = some ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) at e84_fn
                simp only [tmaGLeaderBodyItems, evalItemsExtRV, show iterListEnv env [(0, k)] = envI from rfl,
                  e83, e95, e98, e55, e62, e65, e107, e111, e112, ec1I, ebm192I, ebm320I,
                  ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11, Option.getD_some,
                  Int.toNat_natCast, hparK, hw_eq, ht_eq, show (512 + 32 * g) / 32 = 16 + g by omega,
                  hkve0, hkve1, hkve2, tmaGIter, mkWarpSync, oWarp, oCopyKV, oCopyKVS, oQEmpty,
                  oKVEmpty, oKVFull]
                cases hpf : prefQ qCh T k
                · rcases hmodK with h | h | h <;> simp [hpf, h, rawActProj]
                · have e84 := e84_fn hpf
                  have hparM : ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 =
                      (parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                    unfold parNat; omega
                  simp only [e84, Option.getD_some, hparM, Int.toNat_natCast]
                  rcases hmodM with hm | hm | hm <;> rcases hmodK with h | h | h <;>
                    simp [hpf, hm, h, rawActProj]
              refine ⟨?_, ?_, fun h => by omega⟩
              · have hTpos' : 0 < schedTrips splits sq ssp eq esp := hTpos
                simp only [hTpos', ↓reduceIte, beq_self_eq_true, List.nil_append, List.flatMap_append,
                  List.flatMap_cons, List.flatMap_nil, rawActProj, List.append_nil, mkWarpSync,
                  mkBar0, oWarp, oBar0, List.map_append, List.map_cons, List.map_nil,
                  List.map_flatMap, flatMap_flatMap_eq, List.cons_append, List.append_assoc,
                  List.cons.injEq, true_and]
                exact List.flatMap_congr fun k hk => (hiter_eq k hk).1
              · simp only [List.nil_append, List.map_flatMap]
                exact List.flatMap_congr fun k hk => (hiter_eq k hk).2
            · have hT0 : T = 0 := by omega
              have hT0' : schedTrips splits sq ssp eq esp = 0 := hT0
              simp only [hTpos, hT0, hT0', ↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq,
                show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, List.range_zero, List.flatMap_nil,
                List.nil_append, List.append_nil, List.flatMap_cons, rawActProj, mkWarpSync, mkBar0,
                oWarp, oBar0, List.map_append, List.map_cons, List.map_nil]
              exact ⟨by rfl, by simp, fun h => by omega⟩
          · -- TMA warp `g` followers (`t % 32 ≠ 0`, `544 ≤ t < 640`)
            have hmod0 : (t % 32 == 0) = false := by simp [hlead]
            have hne544 : t ≠ 544 := by omega
            have hne576 : t ≠ 576 := by omega
            have hne608 : t ≠ 608 := by omega
            simp only [expectedItemsFor, hmath, ht512, ht544, hlead, ↓reduceIte, tmaGFollowerItems,
              ctaProgR, tmaGProg, hmod0, hne544, hne576, hne608, show (t - 512) / 32 = g from rfl]
            rw [numberRawActs_map_fst]
            simp only [evalItemsExtRV, iterListEnv_nil, ec1, et70, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
              ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.nil_append, List.append_nil, hw_eq]
            by_cases hTpos : 0 < T
            · simp only [hTpos, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, et72 hTpos,
                Option.getD_some, Int.toNat_natCast]
              rw [foldl_pair_append_eq_flatMap]
              have hiter_eq : ∀ k ∈ List.range T,
                  let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, k)]
                    (tmaGFollowerBodyItems g)
                  r.1.flatMap rawActProj = (tmaGIter T qCh g false k).map (·.1) ∧ r.2 = [] := by
                intro k hk
                have hkT := List.mem_range.mp hk
                obtain ⟨_, e83, e95, e98, e84_fn⟩ := eval_tma_q_guards (t := t) F hSafe.2.1 hcidX hkT
                set envI := iterListEnv env [(0, k)]
                have hiterI : envI (.iter 0) = some (.int k) := by simp [envI, iterListEnv]
                obtain ⟨_, _, ht55, ht62, ht65, _, ht107⟩ := evW_t52_56_107 (onC := DlfSummary.evalCarried summary.carriedFolds envI M₀) (allowR := true) (M₀ := M₀) hiterI (by omega)
                have e55 := evalIntExt_of_evW ht55
                have e62 := evalIntExt_of_evW ht62
                have e65 := evalIntExt_of_evW ht65
                have e107 := evalIntExt_of_evW ht107
                have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := rfl
                have hparK : ((parNat (((k / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 = (parNat (((k / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                  unfold parNat; omega
                have hmodK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
                have hmodM : (qCount qCh k + 1) % 3 = 0 ∨ (qCount qCh k + 1) % 3 = 1 ∨ (qCount qCh k + 1) % 3 = 2 := by omega
                have hkve0 : 56320 + 28672 * g + 24 = 56344 + 28672 * g := by omega
                have hkve1 : 56320 + 28672 * g + 32 = 56344 + 28672 * g + 8 := by omega
                have hkve2 : 56320 + 28672 * g + 40 = 56344 + 28672 * g + 16 := by omega
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t83 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 0) then 1 else 0) at e83
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t95 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 1) then 1 else 0) at e95
                change DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t98 = some (if prefQ qCh T k && decide ((qCount qCh k + 1) % 3 = 2) then 1 else 0) at e98
                change prefQ qCh T k = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ t84 = some ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) at e84_fn
                simp only [tmaGFollowerBodyItems, evalItemsExtRV, show iterListEnv env [(0, k)] = envI from rfl,
                  e83, e95, e98, e55, e62, e65, e107, ec1I, ifwb_0, ifwb_1, ifwb_9, ifwb_10, ifwb_11,
                  Option.getD_some, Int.toNat_natCast, hparK, hw_eq,
                  hkve0, hkve1, hkve2, tmaGIter, mkWarpSync, oWarp, oQEmpty, oKVEmpty]
                cases hpf : prefQ qCh T k
                · rcases hmodK with h | h | h <;> simp [hpf, h, rawActProj]
                · have e84 := e84_fn hpf
                  have hparM : ((parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℕ) : ℤ) % 2 =
                      (parNat ((((qCount qCh k + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) := by
                    unfold parNat; omega
                  simp only [e84, Option.getD_some, hparM, Int.toNat_natCast]
                  rcases hmodM with hm | hm | hm <;> rcases hmodK with h | h | h <;>
                    simp [hpf, hm, h, rawActProj]
              refine ⟨?_, ?_, fun h => by omega⟩
              · have hTpos' : 0 < schedTrips splits sq ssp eq esp := hTpos
                simp only [hTpos', ↓reduceIte, List.nil_append, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, rawActProj, List.append_nil, mkWarpSync, mkBar0, oWarp, oBar0,
                  List.map_append, List.map_cons, List.map_nil, List.map_flatMap, flatMap_flatMap_eq,
                  List.cons_append, List.append_assoc, List.cons.injEq, true_and]
                exact List.flatMap_congr fun k hk => (hiter_eq k hk).1
              · simp only [List.nil_append, List.append_nil, List.map_nil]; rw [List.map_eq_nil_iff, List.flatMap_eq_nil_iff]; exact fun k hk => (hiter_eq k hk).2
            · have hT0 : T = 0 := by omega
              have hT0' : schedTrips splits sq ssp eq esp = 0 := hT0
              simp only [hTpos, hT0, hT0', ↓reduceIte, bne_iff_ne, ne_eq, Option.some.injEq,
                show (0 : ℤ) ≠ 1 by decide, not_false_eq_true, List.range_zero, List.flatMap_nil,
                List.nil_append, List.append_nil, List.flatMap_cons, rawActProj, mkWarpSync, mkBar0,
                oWarp, oBar0, List.map_append, List.map_cons, List.map_nil]
              exact ⟨by rfl, by simp, fun h => by omega⟩

theorem flatMap_range640_copies {α : Type} (c512 c544 c576 c608 : List α) :
    (List.range 640).flatMap (fun t =>
      if t = 512 then c512
      else if t = 544 then c544
      else if t = 576 then c576
      else if t = 608 then c608
      else []) =
    c512 ++ c544 ++ c576 ++ c608 := by
  have hsplit : ∀ a b : ℕ,
      (List.range (a + b)).flatMap (fun t =>
        if t = 512 then c512 else if t = 544 then c544 else if t = 576 then c576 else if t = 608 then c608 else []) =
      (List.range a).flatMap (fun t =>
        if t = 512 then c512 else if t = 544 then c544 else if t = 576 then c576 else if t = 608 then c608 else []) ++
      (List.range b).flatMap (fun j =>
        let t := a + j
        if t = 512 then c512 else if t = 544 then c544 else if t = 576 then c576 else if t = 608 then c608 else []) := by
    intro a b; rw [List.range_add, List.flatMap_append, List.flatMap_map]
  have hzero : ∀ a b : ℕ,
      (∀ j < b, a + j ≠ 512 ∧ a + j ≠ 544 ∧ a + j ≠ 576 ∧ a + j ≠ 608) →
      (List.range b).flatMap (fun j =>
        let t := a + j
        if t = 512 then c512 else if t = 544 then c544 else if t = 576 then c576 else if t = 608 then c608 else []) = [] := by
    intro a b hall
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hall j (List.mem_range.mp hj)
    simp [h1, h2, h3, h4]
  have h640 : (640 : ℕ) = 512 + 1 + 31 + 1 + 31 + 1 + 31 + 1 + 31 := rfl
  rw [h640]
  repeat rw [hsplit]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Nat.add_zero, ↓reduceIte,
    show (544 : ℕ) ≠ 512 by decide,
    show (576 : ℕ) ≠ 512 by decide, show (576 : ℕ) ≠ 544 by decide,
    show (608 : ℕ) ≠ 512 by decide, show (608 : ℕ) ≠ 544 by decide, show (608 : ℕ) ≠ 576 by decide]
  rw [show (List.range 512).flatMap (fun t =>
        if t = 512 then c512 else if t = 544 then c544 else if t = 576 then c576 else if t = 608 then c608 else []) = [] by
        simpa using hzero 0 512 (fun j hj => by omega),
      hzero 513 31 (fun j hj => by omega),
      hzero 545 31 (fun j hj => by omega),
      hzero 577 31 (fun j hj => by omega),
      hzero 609 31 (fun j hj => by omega)]
  simp [List.append_assoc]

private theorem summary_objects_need_eq (o : Nat) :
    match summary.objects.find? (·.objId == o) with
    | some ob =>
      ob.periodicNeeds = [] ∧ ob.roundNeeds = [] ∧
      ∃ c : ℕ, ob.need = .const (OfNat.ofNat c) ∧ 0 < c ∧ c = mqaNeed o 0
    | none =>
      o ≠ oBar0 ∧
      (∀ s < 3, o ≠ oQFull s ∧ o ≠ oQEmpty s) ∧
      (∀ g < 4, ∀ s < 3, o ≠ oKVFull g s ∧ o ≠ oKVEmpty g s) := by
  by_cases h : o ∈ ([138360, 138400, 138440, 138240, 138280, 138320,
      281600, 281640, 281680, 281720, 281760, 281800,
      424960, 425000, 425040, 425080, 425120, 425160,
      568320, 568360, 568400, 568440, 568480, 568520,
      711680, 711720, 711760, 711800, 711840, 711880, 1] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, _, rfl, by decide, by decide⟩
  · have hnone : summary.objects.find? (·.objId == o) = none := by
      rw [List.find?_eq_none]
      intro ob hob
      simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hob
      rcases hob with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        (simp only [beq_iff_eq]; intro heq; exact h (by simp [heq]))
    rw [hnone]
    refine ⟨fun heq => by subst heq; exact h (by decide), ?_, ?_⟩
    · intro s hs
      interval_cases s <;>
        exact ⟨fun heq => by subst heq; exact h (by decide), fun heq => by subst heq; exact h (by decide)⟩
    · intro g hg s hs
      interval_cases g <;> interval_cases s <;>
        exact ⟨fun heq => by subst heq; exact h (by decide), fun heq => by subst heq; exact h (by decide)⟩

/-! ## 7. Master DLF & Termination Certificate -/

/-- Exact `mqaPlan`-transported 6-condition certification for `sm90_fp8_paged_mqa_logits`
(`0fe5864333`) over `summary.syncModelRV L cid M₀ rv`, exposing the explicit transported
`SyncPlan` so downstream DRF certificates share the exact same certified plan. -/
theorem paged_mqa_dlf_plan_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜} {cid : Dim3}
    (hSafe : SafePagedMqaDlfRun L M₀ sz i rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (_hSpec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z) :
    let F := extract_dlf_pre_facts hL hM hSafe.1 hpre
    let sm : Fin sz.S := ⟨cid.x, F.hgx ▸ hcid.1⟩
    let splits := schedSplitsOf (ctxLenOf i)
    let sq := toNat0 (i.schedule_meta sm.castSucc 0)
    let ssp := toNat0 (i.schedule_meta sm.castSucc 1)
    let eq := toNat0 (i.schedule_meta sm.succ 0)
    let esp := toNat0 (i.schedule_meta sm.succ 1)
    let T := schedTrips splits sq ssp eq esp
    let qCh := schedQCh splits sq ssp
    ∃ hT_size : summary.numSyncThreadsRV L cid M₀ rv = (allThreadsR T qCh).size,
      let P : SyncPlan (summary.numSyncThreadsRV L cid M₀ rv) :=
        { num := fun e => (mqaPlan T qCh).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
          phases := (mqaPlan T qCh).phases }
      let M := summary.syncModelRV L cid M₀ rv
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧
      M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  have F := extract_dlf_pre_facts hL hM hSafe.1 hpre
  have hcidX_lt : cid.x < sz.S := F.hgx ▸ hcid.1
  let sm : Fin sz.S := ⟨cid.x, hcidX_lt⟩
  set splits := schedSplitsOf (ctxLenOf i)
  set sq := toNat0 (i.schedule_meta sm.castSucc 0)
  set ssp := toNat0 (i.schedule_meta sm.castSucc 1)
  set eq := toNat0 (i.schedule_meta sm.succ 0)
  set esp := toNat0 (i.schedule_meta sm.succ 1)
  set T := schedTrips splits sq ssp eq esp
  set qCh := schedQCh splits sq ssp
  have hmatch := evalCtaThreadRV_match (s := sm) F hSafe rfl
  set ths := summary.allEvaluatedThreadsRV L cid M₀ rv
  set ths2 := allThreadsR T qCh
  have hmap_eq : ths.toList.map (fun xs => xs.map (·.1)) = ths2.toList.map (fun xs => xs.map (·.1)) := by
    have hntid : summary.ntid = 640 := rfl
    dsimp only [ths, DlfSummary.allEvaluatedThreadsRV, ths2, allThreadsR]
    simp only [List.toList_toArray, List.map_append, List.map_map, List.map_flatMap, hntid]
    congr 1
    · apply List.map_congr_left
      intro t ht
      exact (hmatch t (List.mem_range.mp ht)).1
    · have hflat : ((List.range 640).map (summary.evalCtaThreadRV L cid M₀ rv)).flatMap
          (fun x => x.2.map (fun xs => xs.map (·.1))) =
          (List.range 640).flatMap (fun t =>
            (if t = 512 then tma0Copies T qCh
             else if t = 544 then tmaGCopies T 1
             else if t = 576 then tmaGCopies T 2
             else if t = 608 then tmaGCopies T 3
             else []).map (fun cp => cp.map (·.1))) := by
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro t ht
        exact (hmatch t (List.mem_range.mp ht)).2.1
      rw [hflat]
      have hpull : (List.range 640).flatMap (fun t =>
            (if t = 512 then tma0Copies T qCh
             else if t = 544 then tmaGCopies T 1
             else if t = 576 then tmaGCopies T 2
             else if t = 608 then tmaGCopies T 3
             else []).map (fun cp => cp.map (·.1))) =
          (List.range 640).flatMap (fun t =>
            if t = 512 then (tma0Copies T qCh).map (fun cp => cp.map (·.1))
            else if t = 544 then (tmaGCopies T 1).map (fun cp => cp.map (·.1))
            else if t = 576 then (tmaGCopies T 2).map (fun cp => cp.map (·.1))
            else if t = 608 then (tmaGCopies T 3).map (fun cp => cp.map (·.1))
            else []) := by
        apply List.flatMap_congr; intro t _; split_ifs <;> rfl
      rw [hpull, flatMap_range640_copies]
  have hT_size : summary.numSyncThreadsRV L cid M₀ rv = ths2.size := by
    unfold DlfSummary.numSyncThreadsRV
    have hlen := congrArg List.length hmap_eq
    simpa [Array.length_toList] using hlen
  have hprog : ∀ t : Fin (summary.numSyncThreadsRV L cid M₀ rv),
      (summary.syncModelRV L cid M₀ rv).prog t = (mqaModel T qCh).prog ⟨t.1, hT_size ▸ t.2⟩ := by
    intro t
    have hi : t.1 < (ths.toList.map (fun xs => xs.map (·.1))).length := by
      simpa [ths, DlfSummary.numSyncThreadsRV] using t.2
    have hget := congrArg (fun l => l[t.1]?) hmap_eq
    simp only [List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem (show t.1 < ths.size from t.2),
      Array.getElem?_eq_getElem (show t.1 < ths2.size from hT_size ▸ t.2),
      Option.map_some, Option.some.injEq] at hget
    exact hget
  have hcond2 := mqaModel_conditions T qCh (fun _ => rfl)
  have hneed_pos : ∀ o J, 0 < (summary.syncModelRV L cid M₀ rv).need o J := by
    intro o J
    unfold DlfSummary.syncModelRV
    dsimp only
    by_cases h4 : (o % 5 == 4) = true
    · simp [h4]
    · simp only [h4, ↓reduceIte]
      cases (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o with
      | some c => dsimp only; split_ifs <;> omega
      | none =>
        cases summary.objects.find? (·.objId == o) with
        | some ob =>
          dsimp only
          split_ifs <;> first | omega | exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
        | none => dsimp only; split_ifs <;> omega
  have hhasContrib_of_ex : ∀ o, (∃ e, (mqaModel T qCh).contribObj? e = some o) →
      DlfSummary.hasContribTo ths o = true := by
    intro o ⟨e, he⟩
    have ha := SyncModel.contribObj?_eq.mp he
    obtain ⟨amt, hact⟩ := ha
    have hsz : ths.size = ths2.size := hT_size
    have hlt2 : e.1.1 < ths.size := by rw [hsz]; exact e.1.2
    have hact1 : ((ths[e.1.1]'hlt2).map (·.1))[e.2]? = some (.contrib o amt) := by
      rw [SyncModel.actAt, SyncModel.act] at hact
      have hpe := hprog ⟨e.1.1, hlt2⟩
      dsimp only [DlfSummary.syncModelRV] at hpe
      rw [← hpe] at hact
      exact hact
    rw [List.getElem?_map] at hact1
    cases hget : (ths[e.1.1]'hlt2)[e.2]? with
    | none => rw [hget] at hact1; cases hact1
    | some p =>
      rw [hget] at hact1
      have hp1 : p.1 = .contrib o amt := Option.some.inj hact1
      unfold DlfSummary.hasContribTo
      rw [Array.any_iff_exists]
      refine ⟨e.1.1, hlt2, Nat.zero_le _, hlt2, ?_⟩
      rw [List.any_eq_true]
      exact ⟨p, List.mem_of_getElem? hget, by simp [hp1]⟩
  have hneed_eq : ∀ o J,
      (∃ e, (mqaModel T qCh).contribObj? e = some o) ∨ J < (mqaPlan T qCh).phases o →
      (summary.syncModelRV L cid M₀ rv).need o J = (mqaModel T qCh).need o J := by
    intro o J hused
    have hex : ∃ e, (mqaModel T qCh).contribObj? e = some o := by
      rcases hused with h | hJ
      · exact h
      · have hsum := hcond2.1.sum o J hJ
        have hpos : 0 < (mqaModel T qCh).need o J := mqaNeed_pos o J
        rw [← hsum] at hpos
        by_contra hno
        have hzero : ∑ e ∈ (mqaModel T qCh).events.filter
            (fun e => (mqaModel T qCh).contribObj? e = some o ∧ (mqaPlan T qCh).num e = J),
            (mqaModel T qCh).amount e = 0 := by
          apply Finset.sum_eq_zero; intro e he
          exact absurd ⟨e, (Finset.mem_filter.mp he).2.1⟩ hno
        omega
    unfold DlfSummary.syncModelRV mqaModel
    dsimp only
    by_cases h4 : o % 5 = 4
    · have h4b : (o % 5 == 4) = true := by simp [h4]
      simp only [h4b, ↓reduceIte]
      have hne1 : (o == oBar0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; unfold oBar0 barObjId at h4; omega
      simp [mqaNeed, hne1, h4b]
    · have h4b : (o % 5 == 4) = false := by simp [h4]
      simp only [h4b, ↓reduceIte]
      have hsym0 : (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o = none := by
        cases hl : (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o with
        | none => rfl
        | some c =>
          have hmem : (o, c) ∈ (summary.evalCtaThreadRV L cid M₀ rv 0).1.2 :=
            mem_of_lookup_eq_some hl
          exact absurd ((hmatch 0 (by decide)).2.2 rfl (o, c) hmem) h4
      rw [hsym0]
      have hobj := summary_objects_need_eq o
      cases hfo : summary.objects.find? (·.objId == o) with
      | some ob =>
        rw [hfo] at hobj
        obtain ⟨hper, hrnd, c, hneed_c, hc_pos, hc_eq⟩ := hobj
        dsimp only
        rw [hper, hrnd]
        simp only [List.isEmpty_nil, ↓reduceIte, List.lookup_nil, Option.getD_none, hneed_c]
        have hevc : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
            (rvThreadEnv rv L cid 0) M₀ (.const (OfNat.ofNat c)) = some (c : ℤ) := rfl
        rw [hevc]
        simp only [Option.getD_some, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte,
          max_eq_right (Nat.succ_le_of_lt hc_pos)]
        exact hc_eq
      | none =>
        rw [hfo] at hobj
        obtain ⟨hneBar, hneQ, hneKV⟩ := hobj
        dsimp only
        have hdyn : summary.hasDynamicObjects = true := rfl
        have hcon : DlfSummary.hasContribTo (summary.allEvaluatedThreadsRV L cid M₀ rv) o = true :=
          hhasContrib_of_ex o hex
        simp only [hdyn, hcon, Bool.and_self, ↓reduceIte]
        have hneBarB : (o == oBar0) = false := by simp [hneBar]
        have hneQB : (o == oQFull 0 || o == oQFull 1 || o == oQFull 2) = false := by
          simp [(hneQ 0 (by decide)).1, (hneQ 1 (by decide)).1, (hneQ 2 (by decide)).1]
        have hneQEB : (o == oQEmpty 0 || o == oQEmpty 1 || o == oQEmpty 2) = false := by
          simp [(hneQ 0 (by decide)).2, (hneQ 1 (by decide)).2, (hneQ 2 (by decide)).2]
        have hneKVB : (List.range 4).any (fun g => o == oKVFull g 0 || o == oKVFull g 1 || o == oKVFull g 2) = false := by
          rw [List.any_eq_false]; intro g hg
          have hg4 := List.mem_range.mp hg
          simp [(hneKV g hg4 0 (by decide)).1, (hneKV g hg4 1 (by decide)).1, (hneKV g hg4 2 (by decide)).1]
        have hneKVEB : (List.range 4).any (fun g => o == oKVEmpty g 0 || o == oKVEmpty g 1 || o == oKVEmpty g 2) = false := by
          rw [List.any_eq_false]; intro g hg
          have hg4 := List.mem_range.mp hg
          simp [(hneKV g hg4 0 (by decide)).2, (hneKV g hg4 1 (by decide)).2, (hneKV g hg4 2 (by decide)).2]
        unfold mqaNeed
        simp only [hneBarB, h4b, hneQB, hneQEB, hneKVB, hneKVEB, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : o % 5 = 3
        · simp [h3]
        · by_cases h2 : o % 5 = 2 <;> simp [h3, h2]
  exact ⟨hT_size, syncModel_conditions_transport_prog hT_size hprog hneed_pos hneed_eq hcond2⟩

/-- Exact 6-condition certification for `sm90_fp8_paged_mqa_logits` (`0fe5864333`) over the
`RunVal`-evaluated PTX synchronization model `summary.syncModelRV L cid M₀ rv`. -/
theorem paged_mqa_dlf_conditions :
    summary.AllCtasConditionsHoldRV (memSpec (𝕜 := 𝕜)) params binding SafePagedMqaDlfRun := by
  intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre _hcuts hcid
  obtain ⟨_, hcond⟩ := paged_mqa_dlf_plan_match hSafe hL hM hSpec hpre hcid
  exact ⟨_, hcond⟩

/-- Master standalone, release-clean Deadlock-Freedom & Termination certificate for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`) over the exact `RunVal`-evaluated PTX synchronization
model `summary.syncModelRV` (with genuine runtime `Var.ctaTrips` and 32-lane warp barriers). -/
theorem paged_mqa_dlf_cert :
    summary.AllCtasDeadlockFreeRV (memSpec (𝕜 := 𝕜)) params binding SafePagedMqaDlfRun :=
  DlfSummary.allCtasDeadlockFreeRV_of_conditions paged_mqa_dlf_conditions

end Certificate

#print axioms paged_mqa_dlf_cert

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DLF

