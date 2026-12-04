import DeepGEMM.transpose_fp32.sm90_46ff26940f.Internal.DRF.Summary
import Reconstruct.SummaryTactic

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) and
`PTXGraph.spokernel_ptx_drf_sc_end_to_end` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm14transpose_fp32ILj512ELj64ELj32ELj128ELj33EEEvPKfPfj

namespace DeepGEMM.transpose_fp32.«46ff26940f».DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

/-! ### Intra-CTA Shared-Memory Data-Race-Freedom

`summary.sharedAccesses` has 9 entries:
- `0..3`: writes in epoch 0 (`doneTopEpoch = 0`), with loop `iters = [(0, t6)]` where `t6 = 1`
  unconditionally for all `t < 512`, and byte addresses `((t / 8) * 33 + (t % 8) * 4) * 4 + 4 * i`
  for `i ∈ {0, 1, 2, 3}` (4 bytes each), which are pairwise disjoint mod `2^32`.
- `4..8`: reads in epoch 1 (`startTopEpoch = 1`), strictly ordered after epoch 0 by `bar.sync 0`. -/

private theorem evalVal_int_of_evalInt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {x : SymTerm} {z : ℤ}
    (h : evalInt env M₀ x = some z) : x.evalVal env M₀ = some (.int z) := by
  unfold evalInt at h
  cases hx : x.evalVal env M₀ with
  | none => simp [hx] at h
  | some v =>
    cases v with
    | int w => simp [hx] at h; rw [h]
    | num _ _ => simp [hx] at h
    | pair _ _ => simp [hx] at h

private theorem evalInt_app1_eq {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn1} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hf : Fn1.evalVal M₀ f (.int za) = some (.int z)) :
    evalInt env M₀ (.app1 f a) = some z := by
  simp [evalInt, SymTerm.evalVal, evalVal_int_of_evalInt ha, hf]

private theorem evalInt_app2_eq {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn2} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : Fn2.evalVal env M₀ f (.int za) (.int zb) = some (.int z)) :
    evalInt env M₀ (.app2 f a b) = some z := by
  simp [evalInt, SymTerm.evalVal, evalVal_int_of_evalInt ha, evalVal_int_of_evalInt hb, hf]

private theorem evalInt_trips_eq_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : Nat} {p16 cx : ℤ}
    (ht : t < 512)
    (htid : env .tid = some (.int (t : ℤ)))
    (hp16 : env (.param 16 .w32) = some (.int p16))
    (hcx  : env (.sreg .ctaidX) = some (.int cx))
    {n : ℤ}
    (heval : evalInt env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
          (.app2 (.ibin .div ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.ibin .sub ⟨.s, .w64⟩)
                (.app1 (.cvt false .w32 false .w64 .w64)
                  (.app2 (.shl ⟨.b, .w32⟩)
                    (.app2 (.ibin .min ⟨.u, .w32⟩)
                      (.app2 (.ibin .sub ⟨.s, .w32⟩)
                        (.var (.param 16 .w32))
                        (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
                      (.const 64))
                    (.const 3)))
                (.app1 (.cvt false .w32 false .w64 .w64)
                  (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512))))
              (.const 511))
            (.const 512)))
        (.const 1)) = some n) :
    n = 1 := by
  have hp16_e : evalInt env M₀ (.var (.param 16 .w32)) = some p16 := by simp [evalInt, SymTerm.evalVal, hp16]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cx := by simp [evalInt, SymTerm.evalVal, hcx]
  have ht0_e : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)) =
      some ((cx * 2 ^ 6) % 2 ^ 32) := evalInt_shl32 (bas := .b) (k := 6) (by decide) hcx_e
  have hsub := evalInt_sub32 (bas := .s) hp16_e ht0_e
  set zsub : ℤ := (p16 - cx * 2 ^ 6 % 2 ^ 32) % 2 ^ 32
  have hsub_nn : 0 ≤ zsub := Int.emod_nonneg _ (by norm_num)
  have hsub_lt : zsub < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have ht1_0 := evalInt_min_u32 hsub (evalInt_const env M₀ 64)
  set v1 : ℤ := min zsub 64
  have hv1_lo : 0 ≤ v1 := le_min hsub_nn (by norm_num)
  have hv1_hi : v1 ≤ 64 := min_le_right _ _
  have ht1 : evalInt env M₀
      (.app2 (.ibin .min ⟨.u, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.var (.param 16 .w32))
          (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
        (.const 64)) = some v1 := by
    rw [ht1_0, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht2 : evalInt env M₀
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .min ⟨.u, .w32⟩)
          (.app2 (.ibin .sub ⟨.s, .w32⟩)
            (.var (.param 16 .w32))
            (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
          (.const 64))
        (.const 3)) = some ((v1 * 2 ^ 3) % 2 ^ 32) := evalInt_shl32 (bas := .b) (k := 3) (by decide) ht1
  have ht2' : evalInt env M₀
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .min ⟨.u, .w32⟩)
          (.app2 (.ibin .sub ⟨.s, .w32⟩)
            (.var (.param 16 .w32))
            (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
          (.const 64))
        (.const 3)) = some (v1 * 8) := by
    rw [ht2, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcvt2 := evalInt_cvt_u32_u64 ht2' (by omega) (by omega)
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have ht5 := evalInt_add32 (bas := .s) htid_e (evalInt_const env M₀ 512)
  have ht5' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512)) = some ((t : ℤ) + 512) := by
    rw [ht5, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcvt5 := evalInt_cvt_u32_u64 ht5' (by omega) (by omega)
  have hdiff := evalInt_sub64 (bas := .s) hcvt2 hcvt5
  have hnum := evalInt_add64 (bas := .s) hdiff (evalInt_const env M₀ 511)
  set d : ℤ := v1 * 8 - (t : ℤ) - 1
  have hd_lo : -512 ≤ d := by dsimp [d]; omega
  have hd_hi : d ≤ 511 := by dsimp [d]; omega
  have hnum' : evalInt env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .sub ⟨.s, .w64⟩)
          (.app1 (.cvt false .w32 false .w64 .w64)
            (.app2 (.shl ⟨.b, .w32⟩)
              (.app2 (.ibin .min ⟨.u, .w32⟩)
                (.app2 (.ibin .sub ⟨.s, .w32⟩)
                  (.var (.param 16 .w32))
                  (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
                (.const 64))
              (.const 3)))
          (.app1 (.cvt false .w32 false .w64 .w64)
            (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512))))
        (.const 511)) = some (d % 2 ^ 64) := by
    rw [hnum, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; dsimp [d]; omega
  have hdiv : evalInt env M₀
      (.app2 (.ibin .div ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .sub ⟨.s, .w64⟩)
            (.app1 (.cvt false .w32 false .w64 .w64)
              (.app2 (.shl ⟨.b, .w32⟩)
                (.app2 (.ibin .min ⟨.u, .w32⟩)
                  (.app2 (.ibin .sub ⟨.s, .w32⟩)
                    (.var (.param 16 .w32))
                    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
                  (.const 64))
                (.const 3)))
            (.app1 (.cvt false .w32 false .w64 .w64)
              (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512))))
          (.const 511))
        (.const 512)) = some (d.tdiv 512 % 2 ^ 64) :=
    evalInt_app2_eq hnum' (evalInt_const env M₀ 512) (by
      change Option.map Val.int (Fn2.eval (.ibin .div ⟨.s, .w64⟩) (d % 2 ^ 64) 512) = _
      have hds : toSigned .w64 (d % 2 ^ 64) = d := by
        simp only [toSigned, Width.bits, Int.emod_emod]
        by_cases hnn : 0 ≤ d
        · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
        · have hm : d % 2 ^ 64 = d + 2 ^ 64 := by
            have h1 := Int.add_mul_emod_self_left d (2 ^ 64) 1
            rw [mul_one] at h1
            rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hm]; split_ifs <;> omega
      have h512s : toSigned .w64 512 = 512 := by decide
      simp only [Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hds, h512s, Width.bits]
      simp [show ¬((512 : ℤ) = 0 ∨ True ∧ d = -(2 ^ 63 : ℤ) ∧ (512 : ℤ) = -1) by omega])
  have hq_range : d.tdiv 512 = -1 ∨ d.tdiv 512 = 0 := by
    by_cases hneg : d = -512
    · left; rw [hneg]; decide
    · right
      by_cases hnn : 0 ≤ d
      · rw [Int.tdiv_eq_ediv_of_nonneg hnn]; omega
      · have hpos : 0 ≤ -d := by omega
        have hlt : -d < 512 := by omega
        have h1 : (-d).tdiv 512 = 0 := by rw [Int.tdiv_eq_ediv_of_nonneg hpos]; omega
        have h2 := Int.neg_tdiv d 512
        omega
  have hmax : evalInt env M₀
      (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
        (.app2 (.ibin .div ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .sub ⟨.s, .w64⟩)
              (.app1 (.cvt false .w32 false .w64 .w64)
                (.app2 (.shl ⟨.b, .w32⟩)
                  (.app2 (.ibin .min ⟨.u, .w32⟩)
                    (.app2 (.ibin .sub ⟨.s, .w32⟩)
                      (.var (.param 16 .w32))
                      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)))
                    (.const 64))
                  (.const 3)))
              (.app1 (.cvt false .w32 false .w64 .w64)
                (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512))))
            (.const 511))
          (.const 512))) = some 0 :=
    evalInt_app2_eq (evalInt_const env M₀ 0) hdiv (by
      change Option.map Val.int (Fn2.eval (.ibin .max ⟨.s, .w64⟩) 0 (d.tdiv 512 % 2 ^ 64)) = some (.int 0)
      rcases hq_range with hq | hq <;> (rw [hq]; decide))
  have htot := evalInt_add64 (bas := .s) hmax (evalInt_const env M₀ 1)
  rw [htot, Option.some.injEq] at heval
  omega

private theorem evalInt_t4_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (ht : t < 512) (htid : env .tid = some (.int (t : ℤ))) (hit0 : env (.iter 0) = some (.int 0)) :
    evalInt env M₀
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app2 (.shl ⟨.b, .w32⟩)
            (.app3 (.madLo ⟨.s, .w32⟩)
              (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3))
              (.const 33)
              (.app2 (.mulWide ⟨.u, .w16⟩)
                (.app2 (.ibin .and ⟨.b, .w16⟩)
                  (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid))
                  (.const 7))
                (.const 4)))
            (.const 2))
          (.const 8))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 8448))) =
      some ((((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) * 4 + 8) := by
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some 0 := by simp [evalInt, SymTerm.evalVal, hit0]
  have hshr0 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) =
      some (((t : ℤ) / 2 ^ 3) % 2 ^ 32) := evalInt_shr32_u (k := 3) (by decide) htid_e
  have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) = some ((t / 8 : Nat) : ℤ) := by
    rw [hshr0, Option.some.injEq]; omega
  have hcvt16 : evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) = some (t : ℤ) :=
    evalInt_app1_eq htid_e (by
      change Option.map Val.int (Fn1.eval (.cvt false .w32 false .w16 .w16) (t : ℤ)) = some (.int (t : ℤ))
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)])
  have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩)
      (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7)) = some ((t % 8 : Nat) : ℤ) :=
    evalInt_app2_eq hcvt16 (evalInt_const env M₀ 7) (by
      change Option.map Val.int (Fn2.eval (.ibin .and ⟨.b, .w16⟩) (t : ℤ) 7) = some (.int ((t % 8 : Nat) : ℤ))
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hne : ¬ (Basic.b = Basic.s) := by decide
      have h7 : ((7 : ℤ) % 2 ^ 16).toNat = 7 := by decide
      have htm : (t : ℤ) % 2 ^ 16 = (t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      simp only [hne, ↓reduceIte, h7, htm]
      rw [Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod t 3]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hmulw : evalInt env M₀ (.app2 (.mulWide ⟨.u, .w16⟩)
      (.app2 (.ibin .and ⟨.b, .w16⟩)
        (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7))
      (.const 4)) = some (((t % 8 : Nat) : ℤ) * 4) :=
    evalInt_app2_eq hand (evalInt_const env M₀ 4) (by
      change Option.map Val.int (Fn2.eval (.mulWide ⟨.u, .w16⟩) ((t % 8 : Nat) : ℤ) 4) = _
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl]
      have hne : ¬ (Basic.u = Basic.s) := by decide
      have hnw : ¬ (Width.w16 = Width.w64) := by decide
      simp only [hne, hnw, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hmad0 := evalInt_madLo32 (bas := .s) hshr (evalInt_const env M₀ 33) hmulw
  have hmad : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3))
      (.const 33)
      (.app2 (.mulWide ⟨.u, .w16⟩)
        (.app2 (.ibin .and ⟨.b, .w16⟩)
          (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7))
        (.const 4))) = some (((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) := by
    rw [hmad0, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hshl2_0 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3))
        (.const 33)
        (.app2 (.mulWide ⟨.u, .w16⟩)
          (.app2 (.ibin .and ⟨.b, .w16⟩)
            (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7))
          (.const 4)))
      (.const 2)) = some (((((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) * 2 ^ 2) % 2 ^ 32) :=
    evalInt_shl32 (bas := .b) (k := 2) (by decide) hmad
  have hshl2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3))
        (.const 33)
        (.app2 (.mulWide ⟨.u, .w16⟩)
          (.app2 (.ibin .and ⟨.b, .w16⟩)
            (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7))
          (.const 4)))
      (.const 2)) = some ((((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) * 4) := by
    rw [hshl2_0, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hadd8_0 := evalInt_add32 (bas := .s) hshl2 (evalInt_const env M₀ 8)
  have hadd8 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app3 (.madLo ⟨.s, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3))
          (.const 33)
          (.app2 (.mulWide ⟨.u, .w16⟩)
            (.app2 (.ibin .and ⟨.b, .w16⟩)
              (.app1 (.cvt false .w32 false .w16 .w16) (.var .tid)) (.const 7))
            (.const 4)))
        (.const 2))
      (.const 8)) = some ((((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) * 4 + 8) := by
    rw [hadd8_0, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hmul0 := evalInt_mulLo32 (bas := .s) hit0_e (evalInt_const env M₀ 8448)
  have htot := evalInt_add32 (bas := .s) hadd8 hmul0
  rw [htot, Option.some.injEq]; omega

private theorem param16_int_of_pre {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {inp : (memSpec (𝕜 := ℝ)).In sz}
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s inp M₀) :
    ∃ z : ℤ, L.param.load 16 .w32 = some (.int z) := by
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec,
    CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  have hmn := hLow.2.1
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hmn
  cases h : MemRead.intAt? L.param 16 .w32 with
  | none => simp [h] at hmn
  | some z =>
    unfold MemRead.intAt? at h
    cases hl : L.param.load 16 .w32 with
    | none => simp [hl] at h
    | some v => cases v with
      | int w => exact ⟨w, rfl⟩
      | num _ _ => simp [hl] at h
      | pair _ _ => simp [hl] at h

private theorem write_occ_info {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {p16 : ℤ} (hp16_load : L.param.load 16 .w32 = some (.int p16))
    {i t p : Nat} {iters : List (Nat × Nat)} {a : SharedAccessSummary}
    (hi : i < 4) (ha : summary.sharedAccesses[i]? = some a)
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    t < 512 ∧ p = 0 ∧ iters = [(0, 0)] ∧ a.bytes = 4 ∧
    ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
      addr = (((t / 8 : Nat) : ℤ) * 33 + ((t % 8 : Nat) : ℤ) * 4) * 4 + (i : ℤ) * 4 := by
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl <;>
  · simp only [summary, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha
    subst ha
    obtain ⟨ht, hp, ⟨hmap, hvalid⟩, _⟩ := hocc
    have ht' : t < 512 := ht
    have hp0 : p = 0 := by dsimp at hp; omega
    rcases iters with _ | ⟨⟨d, k⟩, rest⟩
    · simp at hmap
    · rcases rest with _ | ⟨_, _⟩
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
        subst hmap
        obtain ⟨n, hn, hkn⟩ := hvalid 0 _ k List.mem_cons_self List.mem_cons_self
        have htid : (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) .tid = some (.int (t : ℤ)) := by
          simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv]
        have hp16 : (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) (.param 16 .w32) = some (.int p16) := by
          simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv, hp16_load]
        have hcx : (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv]
        have hn1 : n = 1 := evalInt_trips_eq_one ht' htid hp16 hcx hn
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨ht', hp0, rfl, rfl, ?_⟩
        intro addr haddr
        have htid' : (accessValEnv cuts L cid t p [(0, 0)]) .tid = some (.int (t : ℤ)) := by
          simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
        have hit0' : (accessValEnv cuts L cid t p [(0, 0)]) (.iter 0) = some (.int 0) := by
          simp [accessValEnv]
        have ht4 := evalInt_t4_zero (M₀ := M₀) ht' htid' hit0'
        dsimp only at haddr
        · first
          | (have hsum := evalInt_add32 (bas := .b) ht4 (evalInt_const _ _ (-8))
             have heq := Eq.trans haddr.symm hsum
             injection heq with h; rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
             rw [h]; simp only [Nat.cast_zero]; ring)
          | (have hsum := evalInt_add32 (bas := .b) ht4 (evalInt_const _ _ (-4))
             have heq := Eq.trans haddr.symm hsum
             injection heq with h; rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
             rw [h]; simp only [Nat.cast_one]; ring)
          | (have hsum := evalInt_add32 (bas := .b) ht4 (evalInt_const _ _ 4)
             have heq := Eq.trans haddr.symm hsum
             injection heq with h; rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
             rw [h]; simp only [Nat.cast_ofNat]; ring)
          | (have heq := Eq.trans haddr.symm ht4
             injection heq)
      · simp at hmap

/-- Intra-CTA shared-memory Data-Race-Freedom across all 9×9 pairs of `summary.sharedAccesses`. -/
theorem shared_drf :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) := by
  intro i hi j hj
  have hi' : i < 9 := hi
  have hj' : j < 9 := hj
  unfold DrfSummary.SharedPairSafe
  by_cases hi4 : i < 4
  · by_cases hj4 : j < 4
    · -- Both `i, j ∈ {0, 1, 2, 3}`: pairwise byte-disjoint in `[0, 8444)`
      cases ha₁ : summary.sharedAccesses[i]? with
      | none => trivial
      | some a₁ =>
        cases ha₂ : summary.sharedAccesses[j]? with
        | none => trivial
        | some a₂ =>
          intro _ L M₀ sz s inp cuts cid _ _ _ _ hpre _ _ t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
          obtain ⟨p16, hp16_load⟩ := param16_int_of_pre hpre
          obtain ⟨ht₁, hp₁, hit₁, hb₁, haddr₁⟩ := write_occ_info hp16_load hi4 ha₁ hocc₁
          obtain ⟨ht₂, hp₂, hit₂, hb₂, haddr₂⟩ := write_occ_info hp16_load hj4 ha₂ hocc₂
          right
          intro addr₁ addr₂ hev₁ hev₂
          left
          have ha1_eq := haddr₁ addr₁ hev₁
          have ha2_eq := haddr₂ addr₂ hev₂
          rw [hb₁, hb₂]
          have hne_pair : i ≠ j ∨ t₁ ≠ t₂ := by
            by_contra hall
            push Not at hall
            exact hne (by simp [hall.1, hall.2, hp₁, hp₂, hit₁, hit₂])
          have hidx_ne : (t₁ / 8) * 33 + (t₁ % 8) * 4 + i ≠ (t₂ / 8) * 33 + (t₂ % 8) * 4 + j := by
            omega
          exact disjointMod_of_nonoverlap (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
    · -- `i < 4` (epoch 0) and `4 ≤ j < 9` (epoch 1): separated by `bar.sync 0`
      have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj_c : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hi_c with rfl | rfl | rfl | rfl <;>
      rcases hj_c with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [summary, List.getElem?_cons_zero, List.getElem?_cons_succ]
        intro _ L M₀ sz s inp cuts cid _ _ _ _ _ _ _ t₁ p₁ it₁ t₂ p₂ it₂ _ _ _
        exact Or.inl (Or.inl (Or.inl (by decide)))
  · by_cases hj4 : j < 4
    · -- `4 ≤ i < 9` (epoch 1) and `j < 4` (epoch 0): separated by `bar.sync 0`
      have hi_c : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      have hj_c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi_c with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj_c with rfl | rfl | rfl | rfl <;>
      · simp only [summary, List.getElem?_cons_zero, List.getElem?_cons_succ]
        intro _ L M₀ sz s inp cuts cid _ _ _ _ _ _ _ t₁ p₁ it₁ t₂ p₂ it₂ _ _ _
        exact Or.inl (Or.inl (Or.inr (Or.inl (by decide))))
    · -- Both `4 ≤ i, j < 9`: both are reads (`write = false`)
      have hi_c : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      have hj_c : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hi_c with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj_c with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [summary, List.getElem?_cons_zero, List.getElem?_cons_succ]
        intro hw; simp at hw

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesAligned summary.structuralView = true := by decide

private theorem hnobuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o ∈ layout.outputs, ∀ (L : Launch 𝕜),
        o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  intro sz layout hlay o ho L
  dsimp only [MemSpec.of, memSpec, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32_spec] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  rcases List.mem_cons.mp ho with rfl | ho
  · rfl
  · exact False.elim (List.not_mem_nil ho)

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ => True) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32_spec]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_aligned_noBuffer hlayout (hnobuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom & Sequential-Consistency (`DRF-SC`) theorem. -/
theorem drf_holds :
    summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end DeepGEMM.transpose_fp32.«46ff26940f».DRF
