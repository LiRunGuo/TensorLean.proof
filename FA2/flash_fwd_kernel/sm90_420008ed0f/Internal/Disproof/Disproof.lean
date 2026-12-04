import FA2.flash_fwd_kernel.sm90_420008ed0f.Internal.Numerics.Summary
import PtxSem.Symbolic.ValueEval

/-!
# Standalone, Release-Clean Disproof (`FA2/#3191` — Masked `-inf * scale_softmax_log2` NaN / `+inf`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero `native_decide`)
formal disproof grounded directly in the real PTX-emitted `Numerics/Summary.lean` for
`flash_fwd_kernel` (`420008ed0f`, `bf16`, `hdim=128`, `sm90`).

## Root Cause (`softmax.h:158`)
In `flash_fwd_kernel`, masked key positions are filled with `-inf` (`0xFF800000 = 4286578688`)
in the real PTX term `t_19299`:
```lean
t_19299 = SymTerm.app3 Fn3.selp (dagTerm exactDag 796912) t_19298 (SymTerm.const 4286578688)
```
and subsequently multiplied by `params.scale_softmax_log2` (`Var.param 220 Width.w32`) via
`mul.ftz.f32` in the real PTX term `t_19968`, subtracted from rowmax `t_19965` in `t_19969`,
and exponentiated via `ex2.approx.ftz.f32` in `t_19970`:
1. **`scale_softmax_log2 = 0` (`softmax_scale = 0.0`, or any subnormal flushed to `0` by `.ftz`)**:
   Under PTX operational semantics (`PtxSem.Semantics.FP.mul`), `(-inf) * 0` produces IEEE NaN
   (`none`), so `t_19968.evalVal env M₀ = none`, `t_19969.evalVal env M₀ = none`, and
   `t_19970.evalVal env M₀ = none` — poisoning the entire row's attention output and LSE with NaN.
2. **`scale_softmax_log2 < 0` (e.g., `softmax_scale = -1.0`)**:
   `(-inf) * (-c) = +inf`, so `t_19968.evalVal env M₀ = some (.num .fp32 ⊤)` — inverting the mask
   from `-inf` to `+inf` and causing `ex2.approx.ftz.f32` (`t_19970`) to produce `+inf` (instead
   of `0`) whenever `t_19965` is finite.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.Numerics
open FA_2.flash_fwd_kernel.«420008ed0f».Numerics

namespace FA_2.flash_fwd_kernel.«420008ed0f».Disproof

/-- `FP.ofBits .fp32 4286578688 = some ⊥` (`0xFF800000 = -inf` in IEEE-754 binary32). -/
private theorem ofBits_negInf :
    FP.ofBits (𝕜 := ℝ) .fp32 4286578688 = some (⊥ : ExtReal ℝ) := by
  have hnf : Spec.Numerics.FloatFormat.fp32.nonFinite = Spec.Numerics.NonFinite.ieee := rfl
  have hbits : (4286578688 : ℤ) % 2 ^ FloatBits.width Spec.Numerics.FloatFormat.fp32 =
      ↑(FP.negInf Spec.Numerics.FloatFormat.fp32) := by decide
  simp [FP.ofBits, hnf, hbits]

/-- On the real PTX-emitted `t_19299` (`selp mask t_19298 0xFF800000`), whenever the mask predicate
`dagTerm exactDag 796912` evaluates to `0` (masked key position), `t_19299` evaluates to the
exact IEEE-754 `-inf` bit pattern `4286578688` (`0xFF800000`). -/
theorem t_19299_masked_eq_negInf (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (hmask : (dagTerm exactDag 796912).evalVal env M₀ = some (.int 0)) :
    t_19299.evalVal env M₀ = some (.int 4286578688) := by
  simp [t_19299, SymTerm.evalVal, hmask]

/-- **Disproof of `FA2/#3191` (`softmax_scale = 0.0` → NaN / UB)**:
Directly on the real PTX-emitted `t_19968` (`mul.ftz.f32`), `t_19969` (`sub.ftz.f32`), and
`t_19970` (`ex2.approx.ftz.f32`) from `FA-2/flash_fwd_kernel/420008ed0f/Numerics/Summary.lean`,
whenever a key position is masked (`dagTerm exactDag 796912` evaluates to `0`) and
`params.scale_softmax_log2` (`Var.param 220 Width.w32`) is `0`, `(-inf) * 0` yields NaN (`none`)
and propagates `none` through `sub.ftz.f32` and `ex2.approx.ftz.f32`. -/
theorem not_defined_zero_scale_issue3191 (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (hmask : (dagTerm exactDag 796912).evalVal env M₀ = some (.int 0))
    (hscale : env (Var.param 220 Width.w32) = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) :
    t_19968.evalVal env M₀ = none ∧
    t_19969.evalVal env M₀ = none ∧
    t_19970.evalVal env M₀ = none := by
  have h19299 := t_19299_masked_eq_negInf env M₀ hmask
  have h19968 : t_19968.evalVal env M₀ = none := by
    simp only [t_19968, SymTerm.evalVal, h19299, hscale, Option.bind_eq_bind, Option.bind_some]
    simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, RegFile.get, FP.exactLanes, FP.elem, FP.ofVal, ofBits_negInf,
      FP.bin, FP.mul, FP.scalar, FTy.packed, FTy.fmt, FTy.width, withSome]
  refine ⟨h19968, ?_, ?_⟩
  · simp [t_19969, SymTerm.evalVal, h19968]
  · simp [t_19970, SymTerm.evalVal, t_19969, h19968]

/-- **Disproof of `FA2/#3191` (`softmax_scale < 0` → masked `-inf` flips to `+inf`)**:
Directly on the real PTX-emitted `t_19968`, `t_19969`, and `t_19970`, when a key position is masked
and `params.scale_softmax_log2` is negative (`c < 0`), `t_19968` evaluates to `+inf` (`⊤`) instead
of `-inf`, and for any finite row-max `t_19965 = some (.num .fp32 m)`, `t_19970` (`ex2.approx.ftz.f32`)
evaluates to `+inf` (`⊤`) instead of `0`. -/
theorem masked_flips_posInf_neg_scale_issue3191 (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (c m : ℝ) (hc : c < 0)
    (hmask : (dagTerm exactDag 796912).evalVal env M₀ = some (.int 0))
    (hscale : env (Var.param 220 Width.w32) = some (.num .fp32 (c : ExtReal ℝ)))
    (hmax : t_19965.evalVal env M₀ = some (.num .fp32 (m : ExtReal ℝ))) :
    t_19968.evalVal env M₀ = some (.num .fp32 (⊤ : ExtReal ℝ)) ∧
    t_19970.evalVal env M₀ = some (.num .fp32 (⊤ : ExtReal ℝ)) := by
  have hc0 : c ≠ 0 := ne_of_lt hc
  have hnotpos : ¬ (0 < c) := not_lt.mpr (le_of_lt hc)
  have h19299 := t_19299_masked_eq_negInf env M₀ hmask
  have h19968 : t_19968.evalVal env M₀ = some (.num .fp32 (⊤ : ExtReal ℝ)) := by
    simp only [t_19968, SymTerm.evalVal, h19299, hscale, Option.bind_eq_bind, Option.bind_some]
    simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
      PtxSem.Semantics.upd, FP.exactLanes, FP.elem, FP.ofVal, ofBits_negInf, FP.bin, FP.mul,
      FP.inf, FP.scalar, FTy.packed, FTy.fmt, FTy.width, withSome, hc0, hnotpos]
  have h19969 : t_19969.evalVal env M₀ = some (.num .fp32 (⊤ : ExtReal ℝ)) := by
    simp only [t_19969, SymTerm.evalVal, h19968, hmax, Option.bind_eq_bind, Option.bind_some]
    simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
      PtxSem.Semantics.upd, FP.exactLanes, FP.elem, FP.ofVal, FP.bin, FP.sub, FP.add, FP.neg,
      FP.scalar, FTy.packed, FTy.fmt, FTy.width, withSome]
  have h19970 : t_19970.evalVal env M₀ = some (.num .fp32 (⊤ : ExtReal ℝ)) := by
    simp only [t_19970, SymTerm.evalVal, h19969, Option.bind_eq_bind, Option.bind_some]
    simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set,
      PtxSem.Semantics.upd, FP.exactLanes, FP.elem, FP.ofVal, FP.un, FP.scalar, FTy.packed,
      FTy.fmt, FTy.width, withSome]
  exact ⟨h19968, h19970⟩

#print axioms t_19299_masked_eq_negInf
#print axioms not_defined_zero_scale_issue3191
#print axioms masked_flips_posInf_neg_scale_issue3191

end FA_2.flash_fwd_kernel.«420008ed0f».Disproof
