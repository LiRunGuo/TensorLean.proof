import FA2.flash_fwd_kernel.sm90_27a4c5e5e2.Internal.Disproof.Summary
import Reconstruct.Disproof
import PtxSem.Symbolic.ValueEval

/-!
# Standalone, Release-Clean Disproof (`FA2/#3001` — Causal + ALiBi Positive `+slope * col` Bias Shift in `softmax_lse`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero `native_decide`)
formal disproof grounded directly in the real PTX-emitted `Numerics/Summary.lean` for
`flash_fwd_kernel` (`27a4c5e5e2`, `bf16`, `hdim=64`, `bm64_bn32`, `causal=true`, `alibi=true`, `sm90`).

## Root Cause (`alibi.h:35-44`, Issue #3001)
When `Is_causal = true` and `Has_alibi = true`, FlashAttention-2 computes the ALiBi bias on
unmasked positions as `+alibi_slope * col` (via `ffma.ftz.f32 (alibi_slope / scale_softmax) (float col) qk_dot`)
instead of the documented ALiBi formula `-alibi_slope * |(row + seqlen_k - seqlen_q) - col|`.
While adding the row-constant `+alibi_slope * (row + seqlen_k - seqlen_q)` cancels in softmax
probabilities `P = softmax(S)`, it does **not** cancel in `softmax_lse`:
`LSE(S + c) = LSE(S) + c`, shifting `output.softmax_lse` (`w_12`, site 2048) by
`+alibi_slope * (row + seqlen_k - seqlen_q)`.

On the real PTX-emitted `Summary.lean` (`27a4c5e5e2`):
- `t_46429`: address of `alibi_slopes[bidb, bidh]` (`param[448] + ((param[456] * bidb + bidh) << 2)`)
- `t_46430`: `selp (param[448] == 0) 0 (fdiv.approx.ftz.f32 (initCell t_46429) (param[216]))`
  (`alibi_slope / scale_softmax`)
- `t_119925`: column index `col` (`= 31` for `tid = 0`, `seqlen_q = 1`, `seqlen_k = 32`, single K-tile)
- `t_119904`: causal column limit `col_limit` (`= 32` for `row = 0`, `seqlen_q = 1`, `seqlen_k = 32`)
- `t_119927`: `selp (t_119925 < t_119904) (ffma.ftz.f32 t_46430 (cvt.f32.s32 t_119925) t_117763) (-inf)`
- `w_12` (`site := 2048`, `output.softmax_lse`): active (`guard = 1`), single-tile branch (`t_18003 = 1`,
  `t_4105 = 1`), writes `ffma.ftz.f32 scale_softmax t_119930 (mul.ftz.f32 (lg2.approx.ftz.f32 t_122748) ln2)`.

At the aligned causal diagonal `(row = 0, col = 31 = row + seqlen_k - seqlen_q)` with `Q·K^T = 0`,
`scale_softmax = scale ≠ 0`, `alibi_slope = slope > 0`:
- Standard ALiBi requires score bias `-slope * |31 - 31| = 0` (so `score = 0`).
- Real PTX `t_119927` evaluates to `(slope / scale) * 31`, which after multiplying by `scale`
  gives **`+31 * slope > 0`** (an exact `+31 * slope` shift, strictly violating the documented
  ALiBi specification and shifting `w_12.ptxValue` by `+31 * slope`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Disproof
open FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof.Num

namespace FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof

/-- Integer parameter + special-register table for the concrete causal+ALiBi witness:
`seqlen_q = 1`, `seqlen_k = 32`, `seqlen_knew = 0`, `cu_seqlens_q/k = 0`, `leftpad_k = 0`,
`seqused_k = 0`, `knew_ptr = 0`, `window_size_right = 0`, `is_seqlens_k_cumulative = 1`,
`alibi_slopes_ptr = 65536`, `alibi_slopes_batch_stride = 1`, `ctaid = (0,0,0)`, `tid = 0`. -/
private def env3001Ints : List (Nat × Width × ℤ) := [
  (180, .w32, 1),      -- seqlen_q = 1
  (184, .w32, 32),     -- seqlen_k = 32
  (188, .w32, 0),      -- seqlen_knew = 0
  (224, .w64, 0),      -- cu_seqlens_q = nullptr
  (232, .w64, 0),      -- cu_seqlens_k = nullptr
  (240, .w64, 0),      -- leftpad_k = nullptr
  (248, .w64, 0),      -- seqused_k = nullptr
  (264, .w64, 0),      -- knew_ptr = nullptr
  (392, .w32, 0),      -- window_size_right = 0 (causal)
  (442, .w8,  1),      -- is_seqlens_k_cumulative = 1
  (448, .w64, 65536),  -- alibi_slopes_ptr = 65536
  (456, .w64, 1)       -- alibi_slopes_batch_stride = 1
]

/-- Environment for `evalVal` combining the concrete integer launch parameters and
`scale_softmax` (`param 216`). -/
private def env3001 (scale : ℝ) : Var → Option (Val ℝ)
  | .param 216 .w32 => some (.num .fp32 (scale : ExtReal ℝ))
  | .param off w => (env3001Ints.find? fun e => e.1 == off && e.2.1 == w).map (fun e => .int e.2.2)
  | .sreg .ctaidX => some (.int 0)
  | .sreg .ctaidY => some (.int 0)
  | .sreg .ctaidZ => some (.int 0)
  | .tid => some (.int 0)
  | .iter 0 => some (.int 0)
  | _ => none

/-- Initial global memory holding `alibi_slopes[0, 0] = slope` at address `65536`, plus `0` at
addresses `0` and `4` (unused null-guarded `selp` branches). -/
private def mem3001 (slope : ℝ) : Mem ℝ :=
  (((Mem.empty : Mem ℝ).wr 0 (some ⟨.w32, .int 0⟩)).wr 4 (some ⟨.w32, .int 0⟩)).wr 65536
    (some ⟨.w32, .num .fp32 (slope : ExtReal ℝ)⟩)

private theorem mem3001_load_0 (slope : ℝ) :
    (mem3001 slope).load 0 .w32 = some (.int 0) := by
  have h1 : (mem3001 slope).rd 0 = some ⟨.w32, .int 0⟩ := by
    unfold mem3001
    rw [Mem.rd_wr_ne _ _ (by decide), Mem.rd_wr_ne _ _ (by decide), Mem.rd_wr_eq]
  exact load_of_rd_some h1

private theorem mem3001_load_4 (slope : ℝ) :
    (mem3001 slope).load 4 .w32 = some (.int 0) := by
  have h1 : (mem3001 slope).rd 4 = some ⟨.w32, .int 0⟩ := by
    unfold mem3001
    rw [Mem.rd_wr_ne _ _ (by decide), Mem.rd_wr_eq]
  exact load_of_rd_some h1

private theorem mem3001_load_65536 (slope : ℝ) :
    (mem3001 slope).load 65536 .w32 = some (.num .fp32 (slope : ExtReal ℝ)) := by
  have h1 : (mem3001 slope).rd 65536 = some ⟨.w32, .num .fp32 (slope : ExtReal ℝ)⟩ := by
    unfold mem3001
    rw [Mem.rd_wr_eq]
  exact load_of_rd_some h1

/-- Pure integer evaluator helper with concrete memory loads at `0` and `4`. -/
private def evalIntMem0 : SymTerm → Option ℤ
  | .const z => some z
  | .var (.param off w) =>
      (env3001Ints.find? fun e => e.1 == off && e.2.1 == w).map (·.2.2)
  | .var (.sreg .ctaidX) => some 0
  | .var (.sreg .ctaidY) => some 0
  | .var (.sreg .ctaidZ) => some 0
  | .var .tid => some 0
  | .var (.iter 0) => some 0
  | .app1 (.initCell .w32) a => do
      let z ← evalIntMem0 a
      if z == 0 || z == 4 then some 0 else none
  | .app1 f a =>
      match f with
      | .iun _ _ | .popc _ | .cvt _ _ _ _ _ | .lo _ | .hi _ | .pnot => do
          let za ← evalIntMem0 a
          f.eval za
      | _ => none
  | .app2 f a b =>
      match f with
      | .ibin _ _ | .shl _ | .shr _ | .mulWide _ | .setp _ _ | .pbin _ | .pack _ | .addx2 _ => do
          let za ← evalIntMem0 a
          let zb ← evalIntMem0 b
          f.eval za zb
      | _ => none
  | .app3 .selp a b c => do
      let za ← evalIntMem0 a
      let zb ← evalIntMem0 b
      let zc ← evalIntMem0 c
      some (if za == 1 then zb else zc)
  | _ => none

private theorem evalVal_of_evalIntMem0_gen (env : Var → Option (Val ℝ)) (slope : ℝ)
    (henv_int : ∀ off w z,
      (env3001Ints.find? fun e => e.1 == off && e.2.1 == w) = some (off, w, z) →
      env (.param off w) = some (.int z))
    (henv_cx : env (.sreg .ctaidX) = some (.int 0))
    (henv_cy : env (.sreg .ctaidY) = some (.int 0))
    (henv_cz : env (.sreg .ctaidZ) = some (.int 0))
    (henv_tid : env .tid = some (.int 0))
    (henv_iter0 : env (.iter 0) = some (.int 0)) :
    ∀ (u : SymTerm) (z : ℤ), evalIntMem0 u = some z →
      u.evalVal env (mem3001 slope) = some (.int z)
  | .const c, z, h => by
      simp only [evalIntMem0, Option.some.injEq] at h
      subst h; rfl
  | .var v, z, h => by
      cases v with
      | param off w =>
        simp only [evalIntMem0] at h
        cases hfind : env3001Ints.find? (fun e => e.1 == off && e.2.1 == w) with
        | none => simp [hfind] at h
        | some e =>
          simp only [hfind, Option.map_some, Option.some.injEq] at h
          rcases e with ⟨eoff, ew, ez⟩
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          rcases hpred with ⟨rfl, rfl⟩
          subst h
          exact henv_int eoff ew ez hfind
      | sreg s =>
        cases s <;> simp [evalIntMem0] at h
        · subst h; exact henv_cx
        · subst h; exact henv_cy
        · subst h; exact henv_cz
      | tid =>
        simp [evalIntMem0] at h; subst h; exact henv_tid
      | iter n =>
        cases n with
        | zero => simp [evalIntMem0] at h; subst h; exact henv_iter0
        | succ m => simp [evalIntMem0] at h
      | _ => simp [evalIntMem0] at h
  | .app1 f a, z, h => by
      cases f with
      | initCell w =>
        cases w with
        | w32 =>
          simp only [evalIntMem0, Option.bind_eq_bind] at h
          cases ha : evalIntMem0 a with
          | none => simp [ha] at h
          | some za =>
            simp only [ha, Option.bind_some] at h
            have hva := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 a za ha
            by_cases h0 : za = 0
            · subst h0
              simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [SymTerm.evalVal, hva, Fn1.evalVal, mem3001_load_0]
            · by_cases h4 : za = 4
              · subst h4
                simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp [SymTerm.evalVal, hva, Fn1.evalVal, mem3001_load_4]
              · have hb : (za == 0 || za == 4) = false := by simp [beq_iff_eq, h0, h4]
                simp [hb] at h
        | w8 | w16 | w64 | w128 => simp [evalIntMem0] at h
      | iun _ _ | popc _ | cvt _ _ _ _ _ | lo _ | hi _ | pnot =>
        simp only [evalIntMem0, Option.bind_eq_bind] at h
        cases ha : evalIntMem0 a with
        | none => simp [ha] at h
        | some za =>
          simp only [ha, Option.bind_some] at h
          have hva := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 a za ha
          simp [SymTerm.evalVal, hva, Fn1.evalVal, Fn1.isData, h]
      | _ => simp [evalIntMem0] at h
  | .app2 f a b, z, h => by
      cases f with
      | ibin _ _ | shl _ | shr _ | mulWide _ | setp _ _ | pbin _ | pack _ | addx2 _ =>
        simp only [evalIntMem0, Option.bind_eq_bind] at h
        cases ha : evalIntMem0 a with
        | none => simp [ha] at h
        | some za =>
          cases hb : evalIntMem0 b with
          | none => simp [ha, hb] at h
          | some zb =>
            simp only [ha, hb, Option.bind_some] at h
            have hva := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 a za ha
            have hvb := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 b zb hb
            simp [SymTerm.evalVal, hva, hvb, Fn2.evalVal, Fn2.isData, h]
      | _ => simp [evalIntMem0] at h
  | .app3 f a b c, z, h => by
      cases f with
      | selp =>
        simp only [evalIntMem0, Option.bind_eq_bind] at h
        cases ha : evalIntMem0 a with
        | none => simp [ha] at h
        | some za =>
          cases hb : evalIntMem0 b with
          | none => simp [ha, hb] at h
          | some zb =>
            cases hc : evalIntMem0 c with
            | none => simp [ha, hb, hc] at h
            | some zc =>
              simp only [ha, hb, hc, Option.bind_some, Option.some.injEq] at h
              have hva := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 a za ha
              have hvb := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 b zb hb
              have hvc := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0 c zc hc
              by_cases h1 : za = 1
              · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h; subst h
                simp [SymTerm.evalVal, hva, hvb]
              · have hne : (za == 1) = false := by simp [beq_iff_eq, h1]
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; subst h
                simp [SymTerm.evalVal, hva, hvc, h1]
      | _ => simp [evalIntMem0] at h

private theorem env3001_int (scale : ℝ) : ∀ off w z,
    (env3001Ints.find? fun e => e.1 == off && e.2.1 == w) = some (off, w, z) →
    env3001 scale (.param off w) = some (.int z) := by
  intro off w z hfind
  have hne : ¬ (off = 216 ∧ w = .w32) := by
    intro ⟨h1, h2⟩; subst h1; subst h2; simp [env3001Ints] at hfind
  have hne' : off ≠ 216 ∨ w ≠ .w32 := by tauto
  rcases hne' with hne1 | hne2
  · simp [env3001, hne1, hfind]
  · cases w <;> simp_all [env3001]

private theorem evalVal_of_evalIntMem0 (scale slope : ℝ) (u : SymTerm) (z : ℤ)
    (h : evalIntMem0 u = some z) :
    u.evalVal (env3001 scale) (mem3001 slope) = some (.int z) :=
  evalVal_of_evalIntMem0_gen (env3001 scale) slope (env3001_int scale) rfl rfl rfl rfl rfl u z h

/-- On the real PTX-emitted `Summary.lean` (`27a4c5e5e2`), at `seqlen_q = 1, seqlen_k = 32,
window_size_right = 0, ctaid = (0,0,0), tid = 0`:
- `t_46429` (address of `alibi_slopes[0, 0]`) evaluates to `65536`;
- `t_119925` (column index `col`) evaluates to `31` (the aligned causal diagonal `row + L_k - L_q`);
- `t_119904` (causal column limit) evaluates to `32`;
- `w_12.guard` (`output.softmax_lse` store, site `2048`) evaluates to `1` (active);
- `t_18003` and `t_4105` both evaluate to `1`, selecting the single-tile `t_119930` branch of `w_12.ptxValue`. -/
theorem real_ptx_indices_and_w12_active_issue3001 (scale slope : ℝ) :
    t_46429.evalVal (env3001 scale) (mem3001 slope) = some (.int 65536) ∧
    t_119925.evalVal (env3001 scale) (mem3001 slope) = some (.int 31) ∧
    t_119904.evalVal (env3001 scale) (mem3001 slope) = some (.int 32) ∧
    w_12.guard.evalVal (env3001 scale) (mem3001 slope) = some (.int 1) ∧
    t_18003.evalVal (env3001 scale) (mem3001 slope) = some (.int 1) ∧
    t_4105.evalVal (env3001 scale) (mem3001 slope) = some (.int 1) := by
  refine ⟨
    evalVal_of_evalIntMem0 scale slope t_46429 65536 (by decide),
    evalVal_of_evalIntMem0 scale slope t_119925 31 (by decide),
    evalVal_of_evalIntMem0 scale slope t_119904 32 (by decide),
    evalVal_of_evalIntMem0 scale slope w_12.guard 1 (by decide),
    evalVal_of_evalIntMem0 scale slope t_18003 1 (by decide),
    evalVal_of_evalIntMem0 scale slope t_4105 1 (by decide)⟩

private theorem eval_fdiv_slope_scale (env : Var → Option (Val ℝ)) (M : Mem ℝ)
    (a b : SymTerm) (slope scale : ℝ) (hscale : scale ≠ 0)
    (ha : a.evalVal env M = some (.num .fp32 (slope : ExtReal ℝ)))
    (hb : b.evalVal env M = some (.num .fp32 (scale : ExtReal ℝ))) :
    (SymTerm.app2 (Fn2.fbin .div { rnd := none, ftz := true, sat := false, approx := true, full := false } .f32) a b).evalVal env M =
      some (.num .fp32 ((slope / scale : ℝ) : ExtReal ℝ)) := by
  rw [SymTerm.evalVal, ha, hb]
  simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
    PtxSem.Semantics.upd, FP.exactLanes, FP.elem, FP.ofVal, FP.bin, FP.div, FP.scalar,
    FTy.packed, FTy.fmt, FTy.width, withSome, hscale]

private theorem eval_ffma_f32_zero (env : Var → Option (Val ℝ)) (M : Mem ℝ)
    (a b c : SymTerm) (x y : ℝ)
    (ha : a.evalVal env M = some (.num .fp32 (x : ExtReal ℝ)))
    (hb : b.evalVal env M = some (.num .fp32 (y : ExtReal ℝ)))
    (hc : c.evalVal env M = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) :
    (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } .f32)
        a b c).evalVal env M =
      some (.num .fp32 ((x * y : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, ha, hb, hc, Option.bind_eq_bind, Option.bind_some]
  simp [Fn3.evalVal, Fn3.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
    PtxSem.Semantics.upd, FP.exactLanes, FP.elem, FP.ofVal, FP.fma, FP.mul, FP.add, FP.scalar,
    FTy.packed, FTy.fmt, FTy.width, withSome]

/-- On the real PTX-emitted `t_46430`, with `alibi_slopes_ptr = 65536 ≠ 0`,
`alibi_slopes[0, 0] = slope`, and `scale_softmax = scale ≠ 0`,
`t_46430` evaluates to `slope / scale`. -/
theorem t_46430_eval_eq_slope_div_scale (scale slope : ℝ) (hscale : scale ≠ 0) :
    t_46430.evalVal (env3001 scale) (mem3001 slope) =
      some (.num .fp32 ((slope / scale : ℝ) : ExtReal ℝ)) := by
  have haddr : t_46429.evalVal (env3001 scale) (mem3001 slope) = some (.int 65536) :=
    evalVal_of_evalIntMem0 scale slope t_46429 65536 (by decide)
  have hcell : (SymTerm.app1 (Fn1.initCell .w32) t_46429).evalVal (env3001 scale) (mem3001 slope) =
      some (.num .fp32 (slope : ExtReal ℝ)) := by
    rw [SymTerm.evalVal, haddr]; simp [Fn1.evalVal, mem3001_load_65536]
  have hsc : (SymTerm.var (Var.param 216 .w32)).evalVal (env3001 scale) (mem3001 slope) =
      some (.num .fp32 (scale : ExtReal ℝ)) := rfl
  have hdiv := eval_fdiv_slope_scale (env3001 scale) (mem3001 slope) _ _ slope scale hscale hcell hsc
  have hcond : (SymTerm.app2 (Fn2.setp .eq { basic := .s, width := .w64 })
        (SymTerm.var (Var.param 448 .w64)) (SymTerm.const 0)).evalVal
        (env3001 scale) (mem3001 slope) = some (.int 0) :=
    evalVal_of_evalIntMem0 scale slope _ 0 (by decide)
  rw [t_46430, SymTerm.evalVal, hcond]
  simpa using hdiv

/-- **Disproof of `FA2/#3001` (`causal=true, alibi=true` adds `+alibi_slope * col` instead of
`-alibi_slope * |(row + L_k - L_q) - col|`, shifting `softmax_lse` by `+alibi_slope * (row + L_k - L_q)`)**:
Directly on the real PTX-emitted `t_119927` (`selp (t_119925 < t_119904) (ffma.ftz.f32 t_46430 t_119926 t_117763) (-inf)`)
of `flash_fwd_kernel` (`27a4c5e5e2`), for any environment agreeing with `env3001 scale` on launch/sreg
variables where the `Q·K^T` dot product `t_117763` evaluates to `0`, at the aligned causal diagonal
`(row = 0, col = 31 = row + seqlen_k - seqlen_q)`:
1. Standard ALiBi requires score bias `-slope * |31 - 31| = 0` (hence scaled score `0`).
2. Real PTX `t_119927` evaluates to `(slope / scale) * 31`, which after multiplying by `scale`
   produces `+31 * slope > 0` for every `slope > 0` (strictly non-zero shift `+31 * slope`). -/
theorem t_119927_positive_col_bias_issue3001
    (env : Var → Option (Val ℝ)) (scale slope : ℝ)
    (hscale : scale ≠ 0) (hslope : 0 < slope)
    (henv_int : ∀ off w z,
      (env3001Ints.find? fun e => e.1 == off && e.2.1 == w) = some (off, w, z) →
      env (.param off w) = some (.int z))
    (henv_scale : env (.param 216 .w32) = some (.num .fp32 (scale : ExtReal ℝ)))
    (henv_cx : env (.sreg .ctaidX) = some (.int 0))
    (henv_cy : env (.sreg .ctaidY) = some (.int 0))
    (henv_cz : env (.sreg .ctaidZ) = some (.int 0))
    (henv_tid : env .tid = some (.int 0))
    (henv_iter0 : env (.iter 0) = some (.int 0))
    (hqk : t_117763.evalVal env (mem3001 slope) = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) :
    t_119927.evalVal env (mem3001 slope) =
      some (.num .fp32 (((slope / scale) * 31 : ℝ) : ExtReal ℝ)) ∧
    scale * ((slope / scale) * 31) = 31 * slope ∧
    (0 : ℝ) < 31 * slope := by
  have hlift := evalVal_of_evalIntMem0_gen env slope henv_int henv_cx henv_cy henv_cz henv_tid henv_iter0
  have hcol : t_119925.evalVal env (mem3001 slope) = some (.int 31) :=
    hlift t_119925 31 (by decide)
  have hlt : (SymTerm.app2 (Fn2.setp .lt { basic := .s, width := .w32 }) t_119925 t_119904).evalVal
      env (mem3001 slope) = some (.int 1) :=
    hlift _ 1 (by decide)
  have haddr : t_46429.evalVal env (mem3001 slope) = some (.int 65536) :=
    hlift t_46429 65536 (by decide)
  have hcond46430 : (SymTerm.app2 (Fn2.setp .eq { basic := .s, width := .w64 })
      (SymTerm.var (Var.param 448 .w64)) (SymTerm.const 0)).evalVal
      env (mem3001 slope) = some (.int 0) :=
    hlift _ 0 (by decide)
  have hcell : (SymTerm.app1 (Fn1.initCell .w32) t_46429).evalVal env (mem3001 slope) =
      some (.num .fp32 (slope : ExtReal ℝ)) := by
    rw [SymTerm.evalVal, haddr]; simp [Fn1.evalVal, mem3001_load_65536]
  have hsc : (SymTerm.var (Var.param 216 .w32)).evalVal env (mem3001 slope) =
      some (.num .fp32 (scale : ExtReal ℝ)) := henv_scale
  have hdiv := eval_fdiv_slope_scale env (mem3001 slope) _ (SymTerm.var (Var.param 216 .w32)) slope scale hscale hcell hsc
  have h46430 : t_46430.evalVal env (mem3001 slope) =
      some (.num .fp32 ((slope / scale : ℝ) : ExtReal ℝ)) := by
    rw [t_46430, SymTerm.evalVal, hcond46430]
    simpa using hdiv
  have h119926 : t_119926.evalVal env (mem3001 slope) =
      some (.num .fp32 ((31 : ℝ) : ExtReal ℝ)) := by
    rw [t_119926, SymTerm.evalVal, hcol]
    simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
      PtxSem.Semantics.upd, Val.chop, Width.halves, Val.bits?, CTy.width, CTy.ity, ITy.widen,
      Width.bits, toSigned, FTy.fmt, FTy.packed, withSome]
  have hfma : (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } .f32)
        t_46430 t_119926 t_117763).evalVal env (mem3001 slope) =
      some (.num .fp32 (((slope / scale) * 31 : ℝ) : ExtReal ℝ)) :=
    eval_ffma_f32_zero env (mem3001 slope) t_46430 t_119926 t_117763 (slope / scale) 31 h46430 h119926 hqk
  refine ⟨?_, ?_, ?_⟩
  · rw [t_119927, SymTerm.evalVal, hlt]
    simpa using hfma
  · field_simp [hscale]
  · linarith

end FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof

#print axioms FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof.real_ptx_indices_and_w12_active_issue3001
#print axioms FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof.t_46430_eval_eq_slope_div_scale
#print axioms FA_2.flash_fwd_kernel.«27a4c5e5e2».Disproof.t_119927_positive_col_bias_issue3001
