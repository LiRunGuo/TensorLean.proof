import FA3.FlashAttnFwdSm90.b1c44e7c77.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA3/#3014` & `FA3/#3136`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs grounded directly in the real PTX-emitted 384-thread `StructuralSummary` for
`FlashAttnFwdSm90` (`b1c44e7c77`, `bf16`, `hdim=128`, `tile128x128`, `Varlen=true`,
`AppendKV=true`, `SingleTileScheduler`, `sm90`).

1. **`not_writes_land_rotary_oob_issue3014` (`FA3/#3014`)**:
   In `CollectiveMainloopFwdSm90::store_K_new` (non-interleaved rotary path, `is_rotary_interleaved = 0`,
   `rotary_dim > 0`), PTX `W[115]` (`site 1750`, `state.k` store) computes the destination column as
   `col_dst = (if col < rotary_dim / 2 then 0 else rotary_dim / 2) + col` (`t926` / `t933`), while
   its guard (`t1453` / `t55`) checks only `col < headdim` instead of `col_dst < headdim`.
   For `headdim = 64` (`param[100] = 64`), `rotary_dim = 64` (`param[340] = rotary_dim / 2 = 32`),
   `is_rotary_interleaved = 0` (`param[368] = 0`), `seqlen_q = 1`, `seqlen_k = 0`, `seqlen_k_new = 1`,
   `ptr_K = 4096` (1-row `k_cache` occupying `[4096, 4224)`):
   CTA `⟨0, 0, 0⟩`, consumer thread `tid = 132` (`col = 32 < 64`), `iter = 0 < trips = 1`
   enters the AppendKV loop (`t38 = 1`, `t476 = 1`, `t477 = 1`), fires `W[115]` with `guard = 1`,
   and writes out-of-bounds column `t933 = 64 ≥ 64` at byte address `4224 = 4096 + 64 * 2`
   (past the end of the `[1, 1, 64]` `k_cache` row `[4096, 4224)`).

2. **`not_append_kv_varlen_zero_seqlen_q_issue3136` (`FA3/#3136`)**:
   In `FlashAttnFwdSm90` with `Varlen = true` and `AppendKV = true`, `SingleTileScheduler` checks
   `m_block * 128 < seqlen_q` (`t8`) **before** executing `CollectiveMainloop::store_K_new` /
   `store_V_new`. When a varlen batch element has `seqlen_q = 0` (`cu_seqlens_q = [0, 0]` at
   `param[2040] = 1024`) while `seqlen_k_new = 4 > 0` (`param[184] = 4`), `t8` evaluates to `-1`,
   so the shared AppendKV loop entry predicate `t38` evaluates to `0` for **every** thread
   `t < 384` in CTA `⟨0, 0, 0⟩`. Since all 256 `state.k` and `state.v` writes (`view ∈ {1, 2}`)
   in `summary.writes` live strictly inside loop `site 550` with `entry := t38`, **zero**
   AppendKV writes execute (`∀ w ∈ summary.writes, w.elem.view ∈ [1, 2] → ∀ t < 384, ∀ iter,
   ¬ LoopSummary.InIteration w.loop (cutThreadEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ t) M_3136 iter`),
   silently dropping all `k_new`/`v_new` tokens!
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open FA_3.FlashAttnFwdSm90.b1c44e7c77.Disproof

namespace FA_3.FlashAttnFwdSm90.b1c44e7c77.Disproof

/-! ## 1. Counterexample for `FA3/#3014` (Non-Interleaved Rotary `k_cache` OOB Write at `W[115]`, site `1750`) -/

private def paramList3014 : List (Addr × Cell ℝ) := [
  (88,   ⟨.w64, .int 4096⟩),  -- mainloop.ptr_K = 4096 (1-row bf16 k_cache [4096, 4224))
  (96,   ⟨.w32, .int 0⟩),     -- mainloop.shape_K[0] = seqlen_k = 0
  (100,  ⟨.w32, .int 64⟩),    -- mainloop.shape_K[1] = headdim = 64
  (112,  ⟨.w64, .int 64⟩),    -- mainloop.stride_K[0] = 64
  (120,  ⟨.w64, .int 64⟩),    -- mainloop.stride_K[2] = 64
  (128,  ⟨.w64, .int 64⟩),    -- mainloop.stride_K[3] = 64
  (184,  ⟨.w32, .int 1⟩),     -- mainloop.shape_K_new[0] = seqlen_k_new = 1
  (340,  ⟨.w32, .int 32⟩),    -- mainloop.rotary_dim / 2 = 32 (rotary_dim = 64)
  (368,  ⟨.w8,  .int 0⟩),     -- mainloop.is_rotary_interleaved = 0 (non-interleaved!)
  (376,  ⟨.w64, .int 0⟩),     -- mainloop.ptr_pagetable = nullptr
  (388,  ⟨.w32, .int 0⟩),     -- mainloop.shape_pagetable[1] = 0
  (424,  ⟨.w32, .int 1⟩),     -- mainloop.qhead_per_khead_divmod.divisor = 1
  (428,  ⟨.w32, .int 0⟩),     -- mainloop.qhead_per_khead_divmod.multiplier = 0
  (432,  ⟨.w32, .int 0⟩),     -- mainloop.qhead_per_khead_divmod.shift_right = 0
  (1528, ⟨.w64, .int 0⟩),     -- mainloop.kv_batch_idx = nullptr
  (1544, ⟨.w64, .int 0⟩),     -- mainloop.cu_seqlens_k = nullptr
  (1552, ⟨.w64, .int 0⟩),     -- mainloop.cu_seqlens_k_new = nullptr
  (1568, ⟨.w64, .int 0⟩),     -- mainloop.seqused_k = nullptr
  (1576, ⟨.w64, .int 0⟩),     -- mainloop.leftpad_k = nullptr
  (2020, ⟨.w32, .int 1⟩),     -- scheduler.seqlen = seqlen_q = 1
  (2040, ⟨.w64, .int 0⟩),     -- scheduler.cu_seqlens = nullptr
  (2048, ⟨.w64, .int 0⟩)      -- scheduler.seqused = nullptr
]

private def paramMem3014 : Mem ℝ := writeParams paramList3014

private theorem rd_paramMem3014 (a : Addr) :
    paramMem3014.rd a = paramList3014.lookup a :=
  rd_writeParams_lookup paramList3014 a

private def memCellsZero : List (Addr × Cell ℝ) := [
  (0, ⟨.w32, .int 0⟩),  -- dummy cell for dead null-guarded `selp` branches
  (4, ⟨.w32, .int 0⟩)
]

private def M_3014 : Mem ℝ := writeParams memCellsZero

private theorem rd_M_3014 (a : Addr) :
    M_3014.rd a = memCellsZero.lookup a :=
  rd_writeParams_lookup memCellsZero a

private def L_3014 : Launch ℝ := {
  param := paramMem3014
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨384, 1, 1⟩
}

private def env3014Params : List (Nat × Width × ℤ) := [
  (88,   .w64, 4096),
  (96,   .w32, 0),
  (100,  .w32, 64),
  (112,  .w64, 64),
  (120,  .w64, 64),
  (128,  .w64, 64),
  (184,  .w32, 1),
  (340,  .w32, 32),
  (368,  .w8,  0),
  (376,  .w64, 0),
  (388,  .w32, 0),
  (424,  .w32, 1),
  (428,  .w32, 0),
  (432,  .w32, 0),
  (1528, .w64, 0),
  (1544, .w64, 0),
  (1552, .w64, 0),
  (1568, .w64, 0),
  (1576, .w64, 0),
  (2020, .w32, 1),
  (2040, .w64, 0),
  (2048, .w64, 0)
]

private def envZeroCells : List (ℤ × Width × ℤ) := [
  (0, .w32, 0),
  (4, .w32, 0)
]

private theorem evalInt_3014 {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnvGrid L_3014.nctaid ⟨0, 0, 0⟩ 132 (some 0) env3014Params envZeroCells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 (summary.writes[115]'(by decide)).loop 0) M_3014 u = some z :=
  evalInt_of_mkConcreteEnvGrid_cells
    (fun z' hz' => by cases hz'; rfl)
    (by
      intro p hp
      simp [env3014Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3014 _).trans rfl)))
    (by
      intro c hc
      simp [envZeroCells] at hc
      rcases hc with h | h <;> (subst h; exact ⟨by decide, load_of_rd_some ((rd_M_3014 _).trans rfl)⟩))
    hnoInit hev

/-- Formal disproof for `FA3/#3014` on real 384-thread PTX `FlashAttnFwdSm90` (`b1c44e7c77`):
With `headdim = 64`, `rotary_dim = 64` (`param[340] = 32`), `is_rotary_interleaved = 0`,
`seqlen_q = 1`, `seqlen_k = 0`, `seqlen_k_new = 1`, `ptr_K = 4096` (row 0 occupies `[4096, 4224)`),
CTA `⟨0, 0, 0⟩`, consumer thread `tid = 132`, `iter = 0 < trips = 1` enters the AppendKV loop
(`t38 = 1`, `t476 = 1`, `t477 = 1`), executes `W[115]` (`site 1750`, `state.k` non-interleaved
rotary store) with `guard = 1`, and writes out-of-bounds column `t933 = 64 ≥ 64` at byte address
`4224 = 4096 + 64 * 2 ≥ 4096 + 1 * 64 * 2`. -/
theorem not_writes_land_rotary_oob_issue3014 :
    let w := summary.writes[115]'(by decide)
    w.site = 1750 ∧
    w.elem.view = 1 ∧
    InGrid L_3014 summary.ntid ⟨0, 0, 0⟩ 132 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 t38 ∧
    evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 t476 = some 1 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 t477 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 w.guard ∧
    evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 t933 = some 64 ∧
    evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 w.loop 0) M_3014 w.addr = some 4224 ∧
    (4224 : ℤ) ≥ 4096 + 1 * 64 * 2 := by
  refine ⟨rfl, rfl, ?_, ?_, evalInt_3014 rfl rfl, ?_, ?_, evalInt_3014 rfl rfl, evalInt_3014 rfl rfl, by decide⟩
  · have hnt : summary.ntid = 384 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have h : evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 (summary.writes[115]'(by decide)).loop 0)
        M_3014 t38 = some 1 := evalInt_3014 rfl rfl
    rw [holdsIn_iff_evalInt h]
  · have h : evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 (summary.writes[115]'(by decide)).loop 0)
        M_3014 t477 = some 1 := evalInt_3014 rfl rfl
    rw [holdsIn_iff_evalInt h]
  · have h : evalInt (cutIterEnv zeroCutVal L_3014 ⟨0, 0, 0⟩ 132 (summary.writes[115]'(by decide)).loop 0)
        M_3014 (summary.writes[115]'(by decide)).guard = some 1 := evalInt_3014 rfl rfl
    rw [holdsIn_iff_evalInt h]

/-! ## 2. Counterexample for `FA3/#3136` (Varlen `seqlen_q = 0` Early Exit Skips ALL 256 AppendKV Writes) -/

private def paramList3136 : List (Addr × Cell ℝ) := [
  (96,   ⟨.w32, .int 0⟩),     -- mainloop.shape_K[0] = seqlen_k = 0
  (184,  ⟨.w32, .int 4⟩),     -- mainloop.shape_K_new[0] = seqlen_k_new = 4 > 0!
  (376,  ⟨.w64, .int 0⟩),     -- mainloop.ptr_pagetable = nullptr
  (388,  ⟨.w32, .int 0⟩),     -- mainloop.shape_pagetable[1] = 0
  (1544, ⟨.w64, .int 0⟩),     -- mainloop.cu_seqlens_k = nullptr
  (1552, ⟨.w64, .int 0⟩),     -- mainloop.cu_seqlens_k_new = nullptr
  (1568, ⟨.w64, .int 0⟩),     -- mainloop.seqused_k = nullptr
  (1576, ⟨.w64, .int 0⟩),     -- mainloop.leftpad_k = nullptr
  (2020, ⟨.w32, .int 0⟩),     -- scheduler.seqlen = 0
  (2040, ⟨.w64, .int 1024⟩),  -- scheduler.cu_seqlens = 1024 (varlen cu_seqlens_q = [0, 0]!)
  (2048, ⟨.w64, .int 0⟩)      -- scheduler.seqused = nullptr
]

private def paramMem3136 : Mem ℝ := writeParams paramList3136

private theorem rd_paramMem3136 (a : Addr) :
    paramMem3136.rd a = paramList3136.lookup a :=
  rd_writeParams_lookup paramList3136 a

private def memCells3136 : List (Addr × Cell ℝ) := [
  (0,    ⟨.w32, .int 0⟩),
  (4,    ⟨.w32, .int 0⟩),
  (1024, ⟨.w32, .int 0⟩),  -- cu_seqlens_q[0] = 0
  (1028, ⟨.w32, .int 0⟩)   -- cu_seqlens_q[1] = 0 -> seqlen_q = 0!
]

private def M_3136 : Mem ℝ := writeParams memCells3136

private theorem rd_M_3136 (a : Addr) :
    M_3136.rd a = memCells3136.lookup a :=
  rd_writeParams_lookup memCells3136 a

private def L_3136 : Launch ℝ := {
  param := paramMem3136
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨384, 1, 1⟩
}

private def env3136Params : List (Nat × Width × ℤ) := [
  (96,   .w32, 0),
  (184,  .w32, 4),
  (376,  .w64, 0),
  (388,  .w32, 0),
  (1544, .w64, 0),
  (1552, .w64, 0),
  (1568, .w64, 0),
  (1576, .w64, 0),
  (2020, .w32, 0),
  (2040, .w64, 1024),
  (2048, .w64, 0)
]

private def env3136Cells : List (ℤ × Width × ℤ) := [
  (0,    .w32, 0),
  (4,    .w32, 0),
  (1024, .w32, 0),
  (1028, .w32, 0)
]

/-- Pure integer / launch-only term check (no `tid`, no `iter`, no float/read calls),
matching `t38` so `evalInt` is invariant across all threads `t` and loop iterations `iter`. -/
private def isPureIntNoTid : SymTerm → Bool
  | .const _ => true
  | .var (.param _ _) => true
  | .var (.sreg .ctaidX) | .var (.sreg .ctaidY) | .var (.sreg .ctaidZ)
  | .var (.sreg .nctaidX) | .var (.sreg .nctaidY) | .var (.sreg .nctaidZ) => true
  | .var _ | .unknown => false
  | .app1 (.initCell .w32) a => isPureIntNoTid a
  | .app1 (.iun _ _) a | .app1 (.cvt _ _ _ _ _) a | .app1 .pnot a => isPureIntNoTid a
  | .app1 _ _ => false
  | .app2 (.ibin _ _) a b | .app2 (.shl _) a b | .app2 (.shr _) a b
  | .app2 (.mulWide _) a b | .app2 (.setp _ _) a b | .app2 (.pbin _) a b =>
      isPureIntNoTid a && isPureIntNoTid b
  | .app2 _ _ _ => false
  | .app3 .selp a b c => isPureIntNoTid a && isPureIntNoTid b && isPureIntNoTid c
  | .app3 _ _ _ _ => false

private theorem evalVal_indep_tid_iter (e1 e2 : Var → Option (Val ℝ)) (M : Mem ℝ)
    (heq_p : ∀ off w, e1 (.param off w) = e2 (.param off w))
    (heq_s : ∀ s, (s = .ctaidX ∨ s = .ctaidY ∨ s = .ctaidZ ∨ s = .nctaidX ∨ s = .nctaidY ∨ s = .nctaidZ) →
      e1 (.sreg s) = e2 (.sreg s)) :
    ∀ u, isPureIntNoTid u = true → u.evalVal e1 M = u.evalVal e2 M
  | .const _, _ => rfl
  | .unknown, h => by simp [isPureIntNoTid] at h
  | .var v, h => by
      cases v with
      | param off w => exact heq_p off w
      | sreg s =>
        cases s with
        | ctaidX | ctaidY | ctaidZ | nctaidX | nctaidY | nctaidZ => exact heq_s _ (by simp)
        | _ => cases h
      | _ => simp [isPureIntNoTid] at h
  | .app1 f a, h => by
      cases f with
      | initCell w =>
        cases w with
        | w32 =>
          simp only [isPureIntNoTid] at h
          have iha := evalVal_indep_tid_iter e1 e2 M heq_p heq_s a h
          simp [SymTerm.evalVal, iha]
        | w8 | w16 | w64 | w128 => simp [isPureIntNoTid] at h
      | iun _ _ | cvt _ _ _ _ _ | pnot =>
        simp only [isPureIntNoTid] at h
        have iha := evalVal_indep_tid_iter e1 e2 M heq_p heq_s a h
        simp [SymTerm.evalVal, iha]
      | _ => simp [isPureIntNoTid] at h
  | .app2 f a b, h => by
      cases f with
      | ibin _ _ | shl _ | shr _ | mulWide _ | setp _ _ | pbin _ =>
        simp only [isPureIntNoTid, Bool.and_eq_true] at h
        have iha := evalVal_indep_tid_iter e1 e2 M heq_p heq_s a h.1
        have ihb := evalVal_indep_tid_iter e1 e2 M heq_p heq_s b h.2
        simp only [SymTerm.evalVal, iha, ihb, Option.bind_eq_bind]
        congr 1; funext x; congr 1; funext y
        cases x <;> cases y <;> rfl
      | _ => simp [isPureIntNoTid] at h
  | .app3 f a b c, h => by
      cases f with
      | selp =>
        simp only [isPureIntNoTid, Bool.and_eq_true] at h
        have iha := evalVal_indep_tid_iter e1 e2 M heq_p heq_s a h.1.1
        have ihb := evalVal_indep_tid_iter e1 e2 M heq_p heq_s b h.1.2
        have ihc := evalVal_indep_tid_iter e1 e2 M heq_p heq_s c h.2
        simp [SymTerm.evalVal, iha, ihb, ihc]
      | _ => simp [isPureIntNoTid] at h

private theorem t38_eval_zero_3136 (env : Var → Option (Val ℝ))
    (heq_p : ∀ off w, env (.param off w) = cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ 0 none 0 (.param off w))
    (heq_s : ∀ s, (s = .ctaidX ∨ s = .ctaidY ∨ s = .ctaidZ ∨ s = .nctaidX ∨ s = .nctaidY ∨ s = .nctaidZ) →
      env (.sreg s) = cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ 0 none 0 (.sreg s)) :
    evalInt env M_3136 t38 = some 0 := by
  have h0 : evalInt (cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ 0 none 0) M_3136 t38 = some 0 := by
    have hev : t38.eval (mkConcreteEnvGrid L_3136.nctaid ⟨0, 0, 0⟩ 0 none env3136Params env3136Cells) = some 0 := rfl
    exact evalInt_of_mkConcreteEnvGrid_cells
      (fun _ h => by cases h)
      (by
        intro p hp
        simp [env3136Params] at hp
        rcases hp with h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; exact load_of_rd_some ((rd_paramMem3136 _).trans rfl)))
      (by
        intro c hc
        simp [env3136Cells] at hc
        rcases hc with h | h | h | h <;>
          (subst h; exact ⟨by decide, load_of_rd_some ((rd_M_3136 _).trans rfl)⟩))
      rfl hev
  have hind : t38.evalVal env M_3136 =
      t38.evalVal (cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ 0 none 0) M_3136 :=
    evalVal_indep_tid_iter env _ M_3136 heq_p heq_s t38 (by decide)
  unfold evalInt at h0 ⊢
  rw [hind, h0]

private def extractGuardRoot (g : SymTerm) : Option SymTerm :=
  match g with
  | .app2 (.pbin .and) (.app2 (.pbin .and) e _) _ => some e
  | _ => none

private theorem not_holdsIn_of_extractGuardRoot_zero {env : Var → Option (Val ℝ)} {M : Mem ℝ}
    {g e : SymTerm} (hex : extractGuardRoot g = some e) (hz : evalInt env M e = some 0) :
    ¬ HoldsIn env M g := by
  cases g with
  | app2 f a b =>
    cases f with
    | pbin op =>
      cases op with
      | and =>
        cases a with
        | app2 f2 a2 b2 =>
          cases f2 with
          | pbin op2 =>
            cases op2 with
            | and =>
              simp only [extractGuardRoot, Option.some.injEq] at hex
              subst hex
              intro hhold
              unfold HoldsIn at hhold
              unfold evalInt at hz
              simp only [SymTerm.evalVal, Option.bind_eq_bind] at hhold
              cases hev : a2.evalVal env M with
              | none => simp [hev] at hz
              | some ve =>
                rw [hev] at hz
                cases ve with
                | int z =>
                  simp only [Option.some.injEq] at hz
                  subst hz
                  cases hb2 : b2.evalVal env M with
                  | none => simp [hev, hb2] at hhold
                  | some vb2 =>
                    cases hb2_eq : Fn2.evalVal env M (.pbin .and) (.int 0) vb2 with
                    | none => simp [hev, hb2, hb2_eq] at hhold
                    | some v1 =>
                      have hv1 : v1 = .int 0 ∨ False := by
                        cases vb2 with
                        | int z2 =>
                          simp [Fn2.evalVal, Fn2.isData, Fn2.eval] at hb2_eq
                          exact Or.inl hb2_eq.symm
                        | num _ _ =>
                          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
                            Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
                            RegFile.get, RegFile.set, PtxSem.Semantics.upd] at hb2_eq
                          exact Or.inl hb2_eq.symm
                        | pair _ _ =>
                          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
                            Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
                            RegFile.get, RegFile.set, PtxSem.Semantics.upd] at hb2_eq
                          exact Or.inl hb2_eq.symm
                      rcases hv1 with rfl | hfalse
                      · cases hb : b.evalVal env M with
                        | none => simp [hev, hb2, hb2_eq, hb] at hhold
                        | some vb =>
                          cases hbf : Fn2.evalVal env M (.pbin .and) (.int 0) vb with
                          | none => simp [hev, hb2, hb2_eq, hb, hbf] at hhold
                          | some v2 =>
                            have hv2 : v2 = .int 0 := by
                              cases vb with
                              | int zb =>
                                simp [Fn2.evalVal, Fn2.isData, Fn2.eval] at hbf
                                exact hbf.symm
                              | num _ _ =>
                                simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
                                  Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
                                  RegFile.get, RegFile.set, PtxSem.Semantics.upd] at hbf
                                exact hbf.symm
                              | pair _ _ =>
                                simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread,
                                  Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
                                  RegFile.get, RegFile.set, PtxSem.Semantics.upd] at hbf
                                exact hbf.symm
                            subst hv2
                            simp [hev, hb2, hb2_eq, hb, hbf] at hhold
                      · exact hfalse.elim
                | num _ _ => simp at hz
                | pair _ _ => simp at hz
            | or | xor => simp [extractGuardRoot] at hex
          | _ => simp [extractGuardRoot] at hex
        | _ => simp [extractGuardRoot] at hex
      | or | xor => simp [extractGuardRoot] at hex
    | _ => simp [extractGuardRoot] at hex
  | _ => simp [extractGuardRoot] at hex

/-- Every one of the 256 `state.k` (`view = 1`) and `state.v` (`view = 2`) writes in the real
384-thread PTX `summary.writes` has loop entry `t38` and guard rooted at `((t38 && _) && _)`. -/
private theorem all_kv_writes_have_entry_and_guard_t38 :
    (summary.writes.filter fun w => w.elem.view == 1 || w.elem.view == 2).map
      (fun w => (w.loop.map (·.entry), extractGuardRoot w.guard)) =
      List.replicate 256 (some t38, some t38) := rfl

/-- Formal disproof for `FA3/#3136` on real 384-thread PTX `FlashAttnFwdSm90` (`b1c44e7c77`):
When `Varlen = true` and `AppendKV = true`, for a batch item with `seqlen_q = 0`
(`cu_seqlens_q = [0, 0]`) and `seqlen_k_new = 4 > 0`, the shared AppendKV loop entry guard `t38`
evaluates to `0` for every thread `t` and iteration `iter` in CTA `⟨0, 0, 0⟩`. Consequently, for
**every one** of the 256 `state.k`/`state.v` AppendKV writes (`view ∈ {1, 2}`):
1. Its loop entry guard does not hold (`¬ HoldsIn ... lp.entry`); and
2. Its write guard does not hold (`¬ HoldsIn ... w.guard`),
so **zero** `k_new`/`v_new` tokens are ever written to `k_cache`/`v_cache`. -/
theorem not_append_kv_varlen_zero_seqlen_q_issue3136 :
    (summary.writes.filter fun w => w.elem.view == 1 || w.elem.view == 2).length = 256 ∧
    ∀ w ∈ summary.writes, (w.elem.view = 1 ∨ w.elem.view = 2) →
      ∀ (t iter : Nat),
        (∀ lp, w.loop = some lp →
          ¬ HoldsIn (cutThreadEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ t) M_3136 lp.entry) ∧
        ¬ HoldsIn (cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ t w.loop iter) M_3136 w.guard := by
  have hrep := all_kv_writes_have_entry_and_guard_t38
  have hlen : (summary.writes.filter fun w => w.elem.view == 1 || w.elem.view == 2).length = 256 := by
    have := congrArg List.length hrep
    simpa using this
  refine ⟨hlen, fun w hw hv t iter => ?_⟩
  have hmem_filt : w ∈ summary.writes.filter (fun w => w.elem.view == 1 || w.elem.view == 2) := by
    rw [List.mem_filter]
    refine ⟨hw, ?_⟩
    rcases hv with h1 | h2
    · simp [h1]
    · simp [h2]
  have hpair_mem : (w.loop.map (·.entry), extractGuardRoot w.guard) ∈
      List.replicate 256 (some t38, some t38) := by
    rw [← hrep]
    exact List.mem_map_of_mem hmem_filt
  have hpair_eq := List.eq_of_mem_replicate hpair_mem
  have hlp_eq : w.loop.map (·.entry) = some t38 := congrArg Prod.fst hpair_eq
  have hgd_eq : extractGuardRoot w.guard = some t38 := congrArg Prod.snd hpair_eq
  have hz_th : evalInt (cutThreadEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ t) M_3136 t38 = some 0 :=
    t38_eval_zero_3136 _ (fun _ _ => rfl) fun s hs => by
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hz_it : evalInt (cutIterEnv zeroCutVal L_3136 ⟨0, 0, 0⟩ t w.loop iter) M_3136 t38 = some 0 :=
    t38_eval_zero_3136 _ (fun _ _ => by cases w.loop <;> rfl) fun s hs => by
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases w.loop <;> rfl
  refine ⟨?_, not_holdsIn_of_extractGuardRoot_zero hgd_eq hz_it⟩
  intro lp hlp
  rw [hlp] at hlp_eq
  simp only [Option.map_some, Option.some.injEq] at hlp_eq
  rw [hlp_eq]
  intro hhold
  rw [holdsIn_iff_evalInt hz_th] at hhold
  exact absurd hhold (by decide)

end FA_3.FlashAttnFwdSm90.b1c44e7c77.Disproof

#print axioms FA_3.FlashAttnFwdSm90.b1c44e7c77.Disproof.not_writes_land_rotary_oob_issue3014
#print axioms FA_3.FlashAttnFwdSm90.b1c44e7c77.Disproof.not_append_kv_varlen_zero_seqlen_q_issue3136
