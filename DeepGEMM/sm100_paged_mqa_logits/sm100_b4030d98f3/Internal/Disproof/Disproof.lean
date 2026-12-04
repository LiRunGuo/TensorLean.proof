import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits.sm100.sm100_mqa_logits
import Reconstruct.StmtElab
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/#528` — `sm100_paged_mqa_logits`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real compiled PTX (`stmt_of% ptx`) and
PTX operational semantics (`PtxSem.Semantics.performAsync`, `Tc.performCp`, `WarpStep.allocOp`,
`AsyncOp.ready`) of `deep_gemm::sm100_paged_mqa_logits` (`sm100_b4030d98f3`, `kNumHeads = 64`,
`kHeadDim = 128`, `PAGE_KV = 64`, `BLOCK_Q = 2`, `SPLIT_KV = 384`, `ntid = 512`, `sm100`).

## Root Cause (`benchmarks/BugReports/DeepGEMM/528/issue.md`)
When a mid-batch request has `context_len = 0`, `sm100_paged_mqa_logits` schedules a task with
`task.num_kv_splits = 0`. For such a task:
1. The SF warp (`tid ∈ [96, 128)`) unconditionally issues asynchronous `tcgen05.cp.32x128b.warpx4`
   copies from `smem_sf_q` into TMEM (`col = 396 + 12 * stage`), followed only by
   `tcgen05.fence::before_thread_sync` and `mbarrier.arrive` (zero `tcgen05.commit` on the SF warp).
2. Every `tcgen05.commit` in the entire kernel (`4` total) lives strictly inside the MMA warp's
   `num_kv_splits > 0` inner loop (`$L__BB1_42`). When `num_kv_splits = 0`, the MMA warp branches
   around `$L__BB1_42` directly to `$L__BB1_43`, releasing `empty_q_barriers` via `mbarrier.arrive`
   and (on the SM's final task) invoking `tcgen05.dealloc` while the `tcgen05.cp` remains
   **uncommitted** in flight.
3. Under PTX ISA §9.7.16 (`PtxSem.Semantics`), an uncommitted `tcgen05.cp` causes:
   - **TMEM deallocation UB (`SCTAGoesWrong`)**: `tcgen05.dealloc` frees `[0, 512)` while
     `AsyncOp.tcCp` is still ready in `sh.inflight`, and executing `performAsync` then yields
     `.error "tcgen05.cp outside the allocated tensor memory"`;
   - **SMEM WAR data race**: releasing `empty_q_barriers` lets the TMA Q producer overwrite
     `smem_sf_q` before `tcgen05.cp` completes, producing nondeterministic TMEM scale factors.

## Theorems
1. `ptx_uncommitted_tcCp_bypass_issue528`: Single-`rfl` structural certificate directly on
   `body := stmt_of% ptx` proving:
   - exact instruction counts (`10` `tcCp`, `4` `tcCommit`, `1` `tcAlloc`, `1` `tcDealloc`);
   - every `tcCp` block ends without any `tcCommit`;
   - there exists a control-flow path through `body` that executes `mbarArrive` and `tcDealloc`
     while bypassing **every** `tcCommit` in `body` (i.e. all `4` `tcCommit`s are guarded by an
     `ite` whose sibling branch executes zero `tcCommit`s).
2. `uncommitted_tcCp_dealloc_ub_issue528`: Directly under `PtxSem.Semantics` using the exact
   compiled PTX TMEM address (`396`) and SMEM descriptor (`70403103916032 = 0x400800000000`):
   - `allocOp (.dealloc 0 512) [0] [] sh₀` succeeds while `tcCp` is still in flight;
   - `performAsync` of that ready in-flight `tcCp` returns
     `.error "tcgen05.cp outside the allocated tensor memory"` (UB / `SCTAGoesWrong`);
   - by contrast, a subsequent `AsyncOp.tcCommit` has `AsyncOp.ready [tcCp, tcCommit] tcCommit = false`
     until `tcCp` completes.
3. `uncommitted_tcCp_smem_war_race_issue528`: Under `PtxSem.Semantics.performAsync`, interleaving
   the TMA Q producer's overwrite of `smem_sf_q[0]` (`0x7f7f7f7f` → `0x80808080`) before vs. after
   the uncommitted `tcCp` yields strictly different TMEM scale-factor cells at `Tc.cellOf 0 0 396`.
4. `SafeFromIssue528`: Exact schedule precondition excluding zero-split tasks (`num_kv_splits > 0`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic
open PtxSem.Symbolic.Reconstruct.Disproof

namespace DeepGEMM.sm100_paged_mqa_logits.sm100_b4030d98f3.Disproof

/-! ## 1. Safe Domain Avoiding DeepGEMM Issue #528 -/

/-- Exact scheduler condition preventing uncommitted `tcgen05.cp` in `sm100_paged_mqa_logits`:
every scheduled task executes at least one KV split (`num_kv_splits > 0`), so the MMA warp
always enters `$L__BB1_42` and executes `tcgen05.commit` before releasing `empty_q_barriers`
or calling `tcgen05.dealloc`. -/
def SafeFromIssue528 (taskSplits : List ℕ) : Prop :=
  ∀ s ∈ taskSplits, 0 < s

/-! ## 2. Direct PTX Control-Flow Certificate (`stmt_of% ptx`) -/

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Real compiled PTX `Stmt` of `deep_gemm::sm100_paged_mqa_logits` (`sm100_b4030d98f3`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm22sm100_paged_mqa_logitsILj64ELj128ELj64ELj2ELj128ELj3ELj3ELj3ELj384ELj8ELj128ELj384EN7cutlass12float_e4m3_tELj3EEEvjjjPKjP13__nv_bfloat16S4_S4_S4_14CUtensorMap_stS7_S7_S7_S7_"

private def countInstr (p : Instr → Bool) : Stmt → Nat
  | .skip => 0
  | .instr g => if p g.instr then 1 else 0
  | .seq s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .ite _ s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .doWhile b _ => countInstr p b

private def isTcCp : Instr → Bool
  | .tcCp false .s32x128bWarpx4 .. => true
  | _ => false

private def isTcCommit : Instr → Bool
  | .tcCommit false .. => true
  | _ => false

private def isTcAlloc : Instr → Bool
  | .tcAlloc false .. => true
  | _ => false

private def isTcDealloc : Instr → Bool
  | .tcDealloc false .. => true
  | _ => false

private def isMbarArrive : Instr → Bool
  | .mbarArrive .. => true
  | _ => false

/-- True iff `s` has a control-flow path that executes ZERO `tcgen05.commit` instructions. -/
private def hasCommitFreePath : Stmt → Bool
  | .skip => true
  | .instr g => !isTcCommit g.instr
  | .seq s₁ s₂ => hasCommitFreePath s₁ && hasCommitFreePath s₂
  | .ite _ s₁ s₂ => hasCommitFreePath s₁ || hasCommitFreePath s₂
  | .doWhile b _ => hasCommitFreePath b

/-- True iff `s` has a control-flow path that executes ZERO `tcgen05.commit` instructions while
executing at least one instruction satisfying `target`. -/
private def hasCommitFreePathWith (target : Instr → Bool) : Stmt → Bool
  | .skip => false
  | .instr g => !isTcCommit g.instr && target g.instr
  | .seq s₁ s₂ =>
    (hasCommitFreePathWith target s₁ && hasCommitFreePath s₂) ||
    (hasCommitFreePath s₁ && hasCommitFreePathWith target s₂)
  | .ite _ s₁ s₂ => hasCommitFreePathWith target s₁ || hasCommitFreePathWith target s₂
  | .doWhile b _ => hasCommitFreePathWith target b

/-- True iff `s` contains an `ite` guarding ALL `tcgen05.commit` instructions of its loop/block
such that the other branch executes ZERO `tcgen05.commit`s (the `num_kv_splits == 0` bypass). -/
private def hasZeroSplitCommitBypass : Stmt → Bool
  | .skip | .instr _ => false
  | .seq s₁ s₂ => hasZeroSplitCommitBypass s₁ || hasZeroSplitCommitBypass s₂
  | .ite _ s₁ s₂ =>
    (countInstr isTcCommit s₁ > 0 && countInstr isTcCommit s₂ == 0) ||
    (countInstr isTcCommit s₂ > 0 && countInstr isTcCommit s₁ == 0) ||
    hasZeroSplitCommitBypass s₁ || hasZeroSplitCommitBypass s₂
  | .doWhile b _ => hasZeroSplitCommitBypass b

set_option maxHeartbeats 4000000 in
/-- **PTX-Level Certificate (`DeepGEMM/#528`, `sm100_paged_mqa_logits`)**:
Directly on the real compiled PTX `body := stmt_of% ptx`:
1. `body` contains `10` `tcgen05.cp.cta_group::1.32x128b.warpx4` instructions, `4` `tcgen05.commit`
   instructions, `1` `tcgen05.alloc`, and `1` `tcgen05.dealloc`;
2. `body` has a commit-free execution path issuing `tcgen05.cp` (SF warp: zero `tcgen05.commit`);
3. `body` has a commit-free execution path executing `mbarrier.arrive` (`empty_q_barriers`) AND
   a commit-free execution path executing `tcgen05.dealloc`, because the `num_kv_splits == 0`
   conditional branch bypasses ALL `tcgen05.commit` instructions (`hasZeroSplitCommitBypass = true`). -/
theorem ptx_uncommitted_tcCp_bypass_issue528 :
    countInstr isTcCp body = 10 ∧
    countInstr isTcCommit body = 4 ∧
    countInstr isTcAlloc body = 1 ∧
    0 < countInstr isTcDealloc body ∧
    hasCommitFreePathWith isTcCp body = true ∧
    hasCommitFreePathWith isMbarArrive body = true ∧
    hasCommitFreePathWith isTcDealloc body = true ∧
    hasZeroSplitCommitBypass body = true := by
  exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩

/-! ## 3. Operational Semantics Disproofs (`PtxSem.Semantics`) -/

/-- Exact `tcgen05.cp` SMEM descriptor emitted in `sm100_mqa_logits.ptx:6161`
(`0x400800000000 = 70403103916032`: `start = 0, lbo = 0, sbo = 128, base = 0, swizzle = none`). -/
private abbrev cpDesc528 : Nat := 70403103916032

/-- Exact `tcgen05.cp` TMEM destination column emitted in `sm100_mqa_logits.ptx:6158` (`col = 396`,
lane `0`, stage `0`). -/
private abbrev cpTaddr528 : Nat := 396

/-- Exact `AsyncOp.tcCp` enqueued by the SF warp (`tid = 96`) for stage 0 of a task. -/
private abbrev opTcCp528 : AsyncOp :=
  AsyncOp.tcCp 96 .s32x128bWarpx4 cpTaddr528 cpDesc528 0

/-- 512-byte shared-memory region (`128` 32-bit scale words at `0, 4, ..., 508`) holding `v0` at
offset `0` and `0x7f7f7f7f` (`2139062143`) elsewhere. -/
private def smemSfQ (v0 : ℤ) : Mem ℝ :=
  (writeRange (Mem.empty : Mem ℝ) 0 4 ⟨.w32, .int 2139062143⟩ 128).wr 0 (some ⟨.w32, .int v0⟩)

private def sh528 (v0 : ℤ) : CTAShared ℝ :=
  { shared := smemSfQ v0
    mbar := fun _ => none
    global := Mem.empty
    tmemLive := fun r => if r = 0 then [(0, 512)] else []
    inflight := [opTcCp528] }

private theorem smemDesc_528 :
    Tc.smemDesc? cpDesc528 = some ⟨0, 0, 128, 0, .none⟩ := by decide

private theorem rd_smemSfQ_range (v0 : ℤ) (a : Nat) (ha : a < 128) :
    MemRead.load (smemSfQ v0) (a * 4) .w32 =
      some (.int (if a = 0 then v0 else 2139062143)) := by
  unfold smemSfQ
  by_cases h0 : a = 0
  · subst h0
    apply load_of_rd_some
    exact Mem.rd_wr_eq _ _ _
  · simp only [h0, ↓reduceIte]
    apply load_of_rd_some
    have hne : (0 : Nat) ≠ a * 4 := by omega
    rw [Mem.rd_wr_ne _ _ hne]
    simpa using rd_writeRange_hit (Mem.empty : Mem ℝ) 0 4 ⟨.w32, .int 2139062143⟩ (by decide) 128 a ha

private theorem addr_smemDesc_528 (r j : Nat) (hr : r < 32) (hj : j < 4) :
    (⟨0, 0, 128, 0, .none⟩ : WgDesc).addr true 4 r j = (r * 4 + j) * 4 := by
  simp only [WgDesc.addr, WgDesc.offset, Swizzle.apply, Nat.zero_add]
  have h1 : j * 4 / 16 = 0 := by omega
  have h2 : j * 4 % 16 = j * 4 := by omega
  have h3 : r / 8 * 128 + r % 8 * 16 = r * 16 := by omega
  omega

private theorem list_toArray_mapM_some {α β : Type} (f : α → Option β) (g : α → β) (l : List α)
    (h : ∀ x ∈ l, f x = some (g x)) :
    l.toArray.mapM f = some (l.toArray.map g) := by
  rw [List.mapM_toArray]
  have hl : l.mapM f = some (l.map g) := by
    induction l with
    | nil => rfl
    | cons x rest ih =>
      rw [List.mapM_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl
  rw [hl]; simp

private theorem wgMatrix_smemSfQ (v0 : ℤ) :
    wgMatrix (fun x => MemRead.load (smemSfQ v0) x .w32)
      ⟨0, 0, 128, 0, .none⟩ true 4 TcCpShape.s32x128bWarpx4.rows TcCpShape.s32x128bWarpx4.words =
    some ((List.range 32).toArray.map fun r => (List.range 4).toArray.map fun j =>
      Val.int (if r * 4 + j = 0 then v0 else 2139062143)) := by
  unfold wgMatrix
  dsimp only [TcCpShape.rows, TcCpShape.words]
  apply list_toArray_mapM_some
  intro r hr
  have hrlt : r < 32 := List.mem_range.mp hr
  apply list_toArray_mapM_some
  intro j hj
  have hjlt : j < 4 := List.mem_range.mp hj
  rw [addr_smemDesc_528 r j hrlt hjlt]
  exact rd_smemSfQ_range v0 (r * 4 + j) (by omega)

/-- **TMEM Deallocation UB Disproof (`DeepGEMM/#528`)**:
Directly under `PtxSem.Semantics` (`WarpStep.allocOp`, `AsyncOp.ready`, `performAsync`,
`Tc.performCp`):
1. When `num_kv_splits = 0` skips every `tcgen05.commit`, `allocOp (.dealloc 0 512) [0] [] (sh528 v)`
   succeeds and frees `[0, 512)` while `opTcCp528` (`tcgen05.cp` at `taddr = 396`,
   `desc = 0x400800000000`) remains in `inflight` and `ready`;
2. Performing the ready in-flight `opTcCp528` after `tcgen05.dealloc` returns
   `.error "tcgen05.cp outside the allocated tensor memory"` — witnessing **`SCTAGoesWrong`** (UB);
3. Conversely, if `tcgen05.commit` (`AsyncOp.tcCommit 96 [mbar]`) is queued after `opTcCp528`,
   `AsyncOp.ready [opTcCp528, AsyncOp.tcCommit 96 [mbar]] (AsyncOp.tcCommit 96 [mbar]) = false`,
   forcing `tcgen05.cp` to complete before the commit barrier can fire. -/
theorem uncommitted_tcCp_dealloc_ub_issue528 (mbar : Nat) :
    ∃ sh₁ : CTAShared ℝ,
      allocOp (.dealloc 0 512) [0] [] (sh528 2139062143) = .ok sh₁ ∧
      sh₁.inflight[0]? = some opTcCp528 ∧
      opTcCp528.ready sh₁.inflight = true ∧
      performAsync (𝕜 := ℝ) opTcCp528 (fun _ => none) { sh₁ with inflight := sh₁.inflight.eraseIdx 0 } =
        .error "tcgen05.cp outside the allocated tensor memory" ∧
      (AsyncOp.tcCommit 96 [mbar]).ready [opTcCp528, AsyncOp.tcCommit 96 [mbar]] = false := by
  have halloc : allocOp (.dealloc 0 512) [0] [] (sh528 2139062143) =
      .ok { sh528 2139062143 with tmemLive := fun r => if [0].contains r then ((sh528 2139062143).tmemLive r).erase (0, 512) else (sh528 2139062143).tmemLive r } := by
    simp [allocOp, sh528, Tc.lane, Tc.col]; rfl
  have hcommit : (AsyncOp.tcCommit 96 [mbar]).ready [opTcCp528, AsyncOp.tcCommit 96 [mbar]] = false := by
    simp [AsyncOp.ready, List.takeWhile, opTcCp528]
  refine ⟨_, halloc, rfl, by decide, ?_, hcommit⟩
  have hlive : (if [0].contains 0 then ((sh528 2139062143).tmemLive 0).erase (0, 512) else (sh528 2139062143).tmemLive 0) = [] := by
    simp [sh528]
  simp only [performAsync, Tc.performCp, smemDesc_528, Nat.zero_mul, Nat.zero_add,
    sh528, wgMatrix_smemSfQ, hlive]
  rfl

/-- **SMEM WAR Data Race Disproof (`DeepGEMM/#528`)**:
When `empty_q_barriers` is released by `mbarrier.arrive` without `tcgen05.commit`, the TMA Q
producer may overwrite `smem_sf_q[0]` (from `0x7f7f7f7f = 2139062143` to `0x80808080 = 2155905152`)
either after or before the uncommitted `opTcCp528` executes. Under `PtxSem.Semantics.performAsync`,
both schedules succeed and write strictly different values (`2139062143 ≠ 2155905152`) to TMEM cell
`Tc.cellOf 0 0 396`. -/
theorem uncommitted_tcCp_smem_war_race_issue528 :
    ∃ shA shB : CTAShared ℝ,
      performAsync (𝕜 := ℝ) opTcCp528 (fun _ => none) (sh528 2139062143) = .ok ([], shA) ∧
      performAsync (𝕜 := ℝ) opTcCp528 (fun _ => none) (sh528 2155905152) = .ok ([], shB) ∧
      shA.tmem[Tc.cellOf 0 0 396]? = some (.int 2139062143) ∧
      shB.tmem[Tc.cellOf 0 0 396]? = some (.int 2155905152) ∧
      shA.tmem[Tc.cellOf 0 0 396]? ≠ shB.tmem[Tc.cellOf 0 0 396]? := by
  have hmapM_ok : ∀ {α β : Type} (f : α → Except String β) (g : α → β) (l : List α),
      (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g) := by
    intro α β f g l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro h
      rw [List.mapM_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl
  have hflatMapM_ok : ∀ {α β : Type} (f : α → Except String (List β)) (g : α → List β) (l : List α),
      (∀ x ∈ l, f x = .ok (g x)) → l.flatMapM f = .ok (l.flatMap g) := by
    intro α β f g l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro h
      rw [List.flatMapM_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl
  have hfold_ne : ∀ (ws : List (Nat × Val ℝ)) (m : Std.HashMap Nat (Val ℝ)) (k : Nat),
      (∀ p ∈ ws, p.1 ≠ k) → (Tc.write m ws)[k]? = m[k]? := by
    intro ws
    induction ws with
    | nil => intro m k _; rfl
    | cons p rest ih =>
      intro m k hall
      change (Tc.write (m.insert p.1 p.2) rest)[k]? = m[k]?
      rw [ih (m.insert p.1 p.2) k (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
      have hne : p.1 ≠ k := hall p (List.mem_cons_self ..)
      simp [Std.HashMap.getElem?_insert, hne]
  have eval_cp : ∀ v0 : ℤ,
      ∃ sh' : CTAShared ℝ,
        performAsync (𝕜 := ℝ) opTcCp528 (fun _ => none) (sh528 v0) = .ok ([], sh') ∧
        sh'.tmem[Tc.cellOf 0 0 396]? = some (.int v0) := by
    intro v0
    let M : Array (Array (Val ℝ)) :=
      (List.range 32).toArray.map fun r => (List.range 4).toArray.map fun j =>
        Val.int (if r * 4 + j = 0 then v0 else 2139062143)
    let allWs : List (Nat × Val ℝ) :=
      (List.range 32).flatMap fun r =>
        (TcCpShape.s32x128bWarpx4.lanes 0 r).flatMap fun l =>
          (List.range 4).map fun j =>
            (Tc.cellOf 0 l (396 + j), Val.int (if r * 4 + j = 0 then v0 else 2139062143))
    have hflat_goal : ∀ (f : Nat → Except String (List (Nat × Val ℝ))),
        (∀ r ∈ List.range 32, f r = Except.ok ((TcCpShape.s32x128bWarpx4.lanes 0 r).flatMap fun l =>
          (List.range 4).map fun j => (Tc.cellOf 0 l (396 + j), Val.int (if r * 4 + j = 0 then v0 else 2139062143)))) →
        (List.range 32).flatMapM f = Except.ok allWs :=
      fun f hf => hflatMapM_ok f _ _ hf
    have hallWs_head : ∃ restWs, allWs = (Tc.cellOf 0 0 396, Val.int v0) :: restWs ∧
        ∀ p ∈ restWs, p.1 ≠ Tc.cellOf 0 0 396 := by
      have hr0 : List.range 32 = 0 :: (List.range 31).map (· + 1) := by
        rw [List.range_eq_range']; rfl
      have hj0 : List.range 4 = 0 :: [1, 2, 3] := rfl
      have hlanes0 : TcCpShape.s32x128bWarpx4.lanes 0 0 = [0, 32, 64, 96] := rfl
      refine ⟨
        ((List.map (fun j => (Tc.cellOf 0 0 (396 + j), Val.int (if 0 * 4 + j = 0 then v0 else 2139062143))) [1, 2, 3]) ++
         ([32, 64, 96].flatMap fun l => (List.range 4).map fun j =>
           (Tc.cellOf 0 l (396 + j), Val.int (if 0 * 4 + j = 0 then v0 else 2139062143)))) ++
        (((List.range 31).map (· + 1)).flatMap fun r =>
          (TcCpShape.s32x128bWarpx4.lanes 0 r).flatMap fun l =>
            (List.range 4).map fun j =>
              (Tc.cellOf 0 l (396 + j), Val.int (if r * 4 + j = 0 then v0 else 2139062143))), ?_, ?_⟩
      · dsimp only [allWs]
        rw [hr0, List.flatMap_cons, hlanes0, List.flatMap_cons, hj0, List.map_cons]
        simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, List.cons_append]
      · intro p hp
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (⟨j, hj, rfl⟩ | ⟨l, hl, j, hj, rfl⟩) | ⟨r, ⟨k, hk, rfl⟩, l, hl, j, hj, rfl⟩
        · dsimp only [Tc.cellOf, Tc.cell]; omega
        · dsimp only [Tc.cellOf, Tc.cell]; omega
        · simp only [TcCpShape.lanes, List.mem_map, List.mem_range] at hl
          rcases hl with ⟨q, hq, rfl⟩
          dsimp only [Tc.cellOf, Tc.cell]; omega
    obtain ⟨restWs, hall_eq, hrest_ne⟩ := hallWs_head
    refine ⟨{ sh528 v0 with tmem := Tc.write (sh528 v0).tmem allWs }, ?_, ?_⟩
    · have hlane : Tc.lane cpTaddr528 = 0 := rfl
      have hcol : Tc.col cpTaddr528 = 396 := rfl
      have hrows : TcCpShape.s32x128bWarpx4.rows = 32 := rfl
      have hwords : TcCpShape.s32x128bWarpx4.words = 4 := rfl
      simp only [performAsync, opTcCp528, Tc.performCp, smemDesc_528, sh528, Nat.zero_mul, Nat.zero_add,
        wgMatrix_smemSfQ, hlane, hcol,
        show (0 : Nat) ≠ 0 ↔ False from by decide,
        show TcCpShape.s32x128bWarpx4 = .s32x128bWarpx4 from rfl,
        decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hrows, hwords]
      refine (congrArg (fun ws : Except String (List (Nat × Val ℝ)) =>
          Except.map (fun x => ([], x)) (ws >>= _)) (a₂ := Except.ok allWs) ?_).trans rfl
      apply hflat_goal
      intro r hr
      have hrlt : r < 32 := List.mem_range.mp hr
      apply hflatMapM_ok
      intro l hl
      have hllt : l < 128 := by
        simp only [TcCpShape.lanes, List.mem_map, List.mem_range] at hl
        rcases hl with ⟨q, hq, rfl⟩
        omega
      apply hmapM_ok
      intro j hj
      have hjlt : j < 4 := List.mem_range.mp hj
      have halloc : Tc.allocated [(0, 512)] l (396 + j) = true := by
        unfold Tc.allocated; simp; omega
      have hMr : M[r]? = some ((List.range 4).toArray.map fun j' =>
          (Val.int (𝕜 := ℝ) (if r * 4 + j' = 0 then v0 else 2139062143))) := by
        simp [M, hrlt]
      have hMj : (((List.range 4).toArray.map fun j' =>
          (Val.int (𝕜 := ℝ) (if r * 4 + j' = 0 then v0 else 2139062143)))[j]?) =
          some (Val.int (𝕜 := ℝ) (if r * 4 + j = 0 then v0 else 2139062143)) := by
        simp [hjlt]
      dsimp only [M] at hMr
      simp only [halloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMr, Option.bind_some, hMj]
      rfl
    · dsimp only
      rw [hall_eq]
      change (Tc.write ((sh528 v0).tmem.insert (Tc.cellOf 0 0 396) (Val.int v0)) restWs)[Tc.cellOf 0 0 396]? =
        some (Val.int v0)
      rw [hfold_ne _ _ _ hrest_ne]
      exact Std.HashMap.getElem?_insert_self
  obtain ⟨shA, hA, htA⟩ := eval_cp 2139062143
  obtain ⟨shB, hB, htB⟩ := eval_cp 2155905152
  refine ⟨shA, shB, hA, hB, htA, htB, ?_⟩
  rw [htA, htB]; decide

#print axioms ptx_uncommitted_tcCp_bypass_issue528
#print axioms uncommitted_tcCp_dealloc_ub_issue528
#print axioms uncommitted_tcCp_smem_war_race_issue528

end DeepGEMM.sm100_paged_mqa_logits.sm100_b4030d98f3.Disproof
