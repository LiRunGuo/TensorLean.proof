import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.Cuts

/-! Write-landing and read-landing proofs for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.TermEquiv
open FA_3.FlashAttnFwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (FwdState BatchFwdIn)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section WritesProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_of_evalInt' {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x : SymTerm} {z : ℤ}
    (h : evalInt env M x = some z) : x.evalVal env M = some (.int z) := by
  cases hx : x.evalVal env M with
  | none => simp [evalInt, hx] at h
  | some v => cases v <;> simp [evalInt, hx] at h; subst h; rfl

private theorem pbin_and_holds' {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M a ∧ HoldsIn env M b :=
  holdsIn_pbin_and_elim h

private theorem toSigned_w32_id' {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w64_id' {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) :
    toSigned .w64 x = x := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w32_nn {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_id' h0 h1

private theorem toSigned_w64_nn {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) :
    toSigned .w64 (x % 2 ^ 64) = x := by
  rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w64_id' h0 h1

private theorem tmod_eq_emod_nn {a b : ℤ} (ha : 0 ≤ a) : a.tmod b = a % b := by
  rw [Int.tmod_eq_emod]; simp [ha]

/-- All 24 reads in `8a3789d9a6` have `lift := .memory`, so `read_events_land` is immediate. -/
theorem read_events_land : summary.IterNestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts _ _ _ _ _ _ r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hlen : i < 34 := hi
  interval_cases i <;> trivial

/-- Reflective `tid`-only lemmas for the 6 thread-partition guards and LSE row arithmetic (`t < 384`). -/
theorem eval_t34 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t34.evalVal env M₀ = some (.int (if t = 128 then 1 else 0)) :=
  evalVal_tid_of_check (x := t34) (f := fun tid => if tid = 128 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t76 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t76.evalVal env M₀ = some (.int (if 128 < t ∧ t < 256 then 1 else 0)) :=
  evalVal_tid_of_check (x := t76) (f := fun tid => if 128 < tid ∧ tid < 256 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t108 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t108.evalVal env M₀ = some (.int (if t = 256 then 1 else 0)) :=
  evalVal_tid_of_check (x := t108) (f := fun tid => if tid = 256 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t113 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t113.evalVal env M₀ = some (.int (if 256 < t ∧ t < 352 then 1 else 0)) :=
  evalVal_tid_of_check (x := t113) (f := fun tid => if 256 < tid ∧ tid < 352 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t138 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t138.evalVal env M₀ = some (.int (if t = 352 then 1 else 0)) :=
  evalVal_tid_of_check (x := t138) (f := fun tid => if tid = 352 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t139 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t139.evalVal env M₀ = some (.int (if 352 < t ∧ t < 384 then 1 else 0)) :=
  evalVal_tid_of_check (x := t139) (f := fun tid => if 352 < tid ∧ tid < 384 then 1 else 0) htid ht (by decide) (by decide)

theorem eval_t4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht : t < 384) :
    t4.evalVal env M₀ = some (.int (if t % 4 ≠ 0 then 1 else 0)) :=
  evalVal_tid_of_check (x := t4) (f := fun tid => if tid % 4 ≠ 0 then 1 else 0) htid ht (by decide) (by decide)

private theorem eval_t10_t13 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t10
      (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) t13 (SymTerm.const 6))).evalVal env M₀ =
      some (.int (lseRowOfThread t false)) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t)
    (x := SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t10
      (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) t13 (SymTerm.const 6)))
    (f := fun tid => if 128 ≤ tid then lseRowOfThread tid false else
      (evalTidOnly tid (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t10
        (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) t13 (SymTerm.const 6)))).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

private theorem eval_t44 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    t44.evalVal env M₀ = some (.int (((t : ℤ) - 128) % 128 / 4)) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t) (x := t44)
    (f := fun tid => if 128 ≤ tid then ((tid : ℤ) - 128) % 128 / 4 else (evalTidOnly tid t44).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

private theorem eval_t45 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    t45.evalVal env M₀ = some (.int (((t : ℤ) - 128) % 128 / 32 * 16)) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t) (x := t45)
    (f := fun tid => if 128 ≤ tid then ((tid : ℤ) - 128) % 128 / 32 * 16 else (evalTidOnly tid t45).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

private theorem eval_t47 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    t47.evalVal env M₀ = some (.int (((t : ℤ) - 128) / 128 * 64)) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t) (x := t47)
    (f := fun tid => if 128 ≤ tid then ((tid : ℤ) - 128) / 128 * 64 else (evalTidOnly tid t47).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

private theorem eval_t51 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    t51.evalVal env M₀ = some (.int 0) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t) (x := t51)
    (f := fun tid => if 128 ≤ tid then 0 else (evalTidOnly tid t51).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

private theorem eval_t52 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : env .tid = some (.int t)) (ht0 : 128 ≤ t) (ht : t < 384) :
    t52.evalVal env M₀ = some (.int (((t : ℤ) - 128) % 128 / 4 / 8 * 8)) := by
  have h := evalVal_tid_of_check (env := env) (M₀ := M₀) (ntid := 384) (t := t) (x := t52)
    (f := fun tid => if 128 ≤ tid then ((tid : ℤ) - 128) % 128 / 4 / 8 * 8 else (evalTidOnly tid t52).getD 0)
    htid ht (by decide) (by decide)
  simpa [ht0] using h

/-- Shared persistent loop `some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }`
satisfies `TripsCounted`. -/
theorem persistent_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t : Nat}
    (hg : InGrid L 384 cid t) :
    LoopSummary.TripsCounted (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 })
      (cutThreadEnv cuts L cid t) M₀ := by
  intro ht0
  have hcid_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hg.1; have := ctx.htotal_sm; have := ctx.htotal_r; omega
  have hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int cid.x) := rfl
  have hgx : cutThreadEnv cuts L cid t (.sreg .nctaidX) = some (.int L.nctaid.x) := by
    simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have hp2276 : cutThreadEnv cuts L cid t (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]
  have he := eval_t0_iff ctx hcx hp2276 hcid_lt31
  dsimp only [HoldsIn] at ht0
  simp only [evalInt, ht0, Option.bind_some, Option.some.injEq] at he
  have hcid_lt : (cid.x : ℤ) < paramInt L 2276 .w32 := by split_ifs at he with hlt; exact hlt; omega
  exact (eval_persistent_loop_terms ctx hcx hgx hp2276 hcid_lt).2

/-- Decode `InIteration` + `HoldsIn env M₀ t0` for the shared persistent loop (`depth = 0`). -/
theorem decode_persistent_iter {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t)
    (hiter : LoopSummary.InIteration (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 })
      (cutThreadEnv cuts L cid t) M₀ iter)
    {env : Var → Option (Val 𝕜)}
    (hcx : env (.sreg .ctaidX) = some (.int cid.x))
    (hp2276 : env (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)))
    (ht0 : HoldsIn env M₀ t0) :
    (cid.x : ℤ) < paramInt L 2276 .w32 ∧
    iter < 2 ^ 64 ∧
    (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 ∧
    0 < paramInt L 2280 .w32 ∧
    0 < paramInt L 2292 .w32 ∧
    0 < paramInt L 20 .w32 := by
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hsm := ctx.htotal_sm
  have hcid_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hg.1; omega
  have he := eval_t0_iff ctx hcx hp2276 hcid_lt31
  dsimp only [HoldsIn] at ht0
  simp only [evalInt, ht0, Option.bind_some, Option.some.injEq] at he
  have hcid_lt : (cid.x : ℤ) < paramInt L 2276 .w32 := by split_ifs at he with hlt; exact hlt; omega
  obtain ⟨n, hn, hit_lt⟩ := hiter
  have hcx_th : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int cid.x) := rfl
  have hgx_th : cutThreadEnv cuts L cid t (.sreg .nctaidX) = some (.int L.nctaid.x) := by
    simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have hp2276_th : cutThreadEnv cuts L cid t (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]
  have ⟨ht57_ev, _⟩ := eval_persistent_loop_terms ctx hcx_th hgx_th hp2276_th hcid_lt
  rw [ht57_ev, Option.some.injEq] at hn; subst hn
  have hq_nn : 0 ≤ (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
    Int.ediv_nonneg (by omega) (by omega)
  have hprod_le : (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) ≤
      paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    have h1 := Int.emod_add_mul_ediv (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (L.nctaid.x : ℤ)
    have h2 := Int.emod_nonneg (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (by omega : (L.nctaid.x : ℤ) ≠ 0)
    linarith
  have hq_le : (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) ≤ paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    nlinarith
  have hit64 : iter < 2 ^ 64 := by omega
  have hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 := by
    have : (iter : ℤ) * (L.nctaid.x : ℤ) ≤
        ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) * (L.nctaid.x : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have htot_eq := ctx.htotal_eq
  have hmb_pos : 0 < paramInt L 2280 .w32 := by
    by_contra h; have h0 : paramInt L 2280 .w32 = 0 := by have := ctx.hm_block_r; omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have hhd_pos : 0 < paramInt L 2292 .w32 := by
    by_contra h; have h0 : paramInt L 2292 .w32 = 0 := by have := ctx.hhead_r; omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have hB_pos : 0 < paramInt L 20 .w32 := by
    by_contra h; have h0 : paramInt L 20 .w32 = 0 := by have := ctx.hB_r; omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  exact ⟨hcid_lt, hit64, hlin_lt, hmb_pos, hhd_pos, hB_pos⟩

/-- Shared LSE evaluation (for both lo `hi = false` and hi `hi = true` writes). -/
theorem lse_core_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (ht0 : 128 ≤ t) (hit64 : iter < 2 ^ 64)
    (hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32)
    (hmb_pos : 0 < paramInt L 2280 .w32) (hhd_pos : 0 < paramInt L 2292 .w32)
    (hB_pos : 0 < paramInt L 20 .w32) :
    let env := cutIter0Env cuts L cid t iter
    let lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
    let M : ℤ := paramInt L 2280 .w32
    let H : ℤ := paramInt L 2292 .w32
    let b : ℤ := lin / M / H
    let h : ℤ := lin / M % H
    let m : ℤ := lin % M
    let row0 : ℤ := m * 128 + lseRowOfThread t false
    0 ≤ b ∧ b < (sz.B : ℤ) ∧
    0 ≤ h ∧ h < (sz.Hk * sz.G : ℤ) ∧
    0 ≤ m ∧ m < M ∧
    0 ≤ row0 ∧ row0 < 2 ^ 31 ∧
    t17.evalVal env M₀ = some (.int m) ∧
    t35.evalVal env M₀ = some (.int b) ∧
    t37.evalVal env M₀ = some (.int h) ∧
    t19.evalVal env M₀ = some (.int row0) ∧
    t41.evalVal env M₀ = some (.int b) ∧
    t42.evalVal env M₀ = some (.int h) ∧
    t53.evalVal env M₀ = some (.int row0) ∧
    t70.evalVal env M₀ = some (.int (row0 + 8)) ∧
    (∃ r1800 r1808, MemRead.intAt? L.param 1800 .w64 = some r1800 ∧
      MemRead.intAt? L.param 1808 .w64 = some r1808 ∧
      evalInt env M₀ t40 = some ((paramInt L 1792 .w64 + (row0 + h * signedBits .w64 r1800 + b * signedBits .w64 r1808) * 4) % 2 ^ 64) ∧
      evalInt env M₀ t68 = some ((paramInt L 1792 .w64 + ((row0 + 8) + h * signedBits .w64 r1800 + b * signedBits .w64 r1808) * 4) % 2 ^ 64)) := by
  set env := cutIter0Env cuts L cid t iter
  set G : ℤ := (L.nctaid.x : ℤ)
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * G
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  set B : ℤ := paramInt L 20 .w32
  have hG_pos : 0 < G := by dsimp only [G]; exact_mod_cast ctx.hgx_pos
  have hlin0 : 0 ≤ lin := by
    have : 0 ≤ (iter : ℤ) * G := mul_nonneg (Int.natCast_nonneg iter) (by omega)
    omega
  have hdec := persistent_tile_decode hmb_pos hhd_pos hlin0 (by rw [← ctx.htotal_eq]; exact hlin_lt)
  obtain ⟨hm0, hm_lt, hh0, hh_lt, hb0, hb_lt, _⟩ := hdec
  have hB_eq := ctx.hB_eq
  have hH_eq := ctx.hH_eq
  have hmb := ctx.hm_block_r
  have hhd := ctx.hhead_r
  have hB_r := ctx.hB_r
  have hm_eq := ctx.hm_block
  have hsq_nn := ctx.hseqq_nn
  have hsq_31 := ctx.hseqq_lt31
  have hrow_r := lseRowOfThread_range (t := (t : ℤ)) (hi := false) (by omega) (by have := hg.2.2.2; omega)
  have hm128_r : 0 ≤ lin % M * 128 ∧ lin % M * 128 < 2 ^ 31 := by
    have : lin % M ≤ M - 1 := by omega
    have h1 : (M - 1) * 128 ≤ paramInt L 1608 .w32 - 1 := by
      have : paramInt L 1608 .w32 ≥ 1 := by omega
      omega
    omega
  have hrow0_r : 0 ≤ lin % M * 128 + lseRowOfThread t false ∧ lin % M * 128 + lseRowOfThread t false < 2 ^ 31 := by
    omega
  have ⟨ht17, ht35, ht37⟩ := cut_vals_at_iter ctx hcuts hg hit64 hlin_lt
  change t17.evalVal env M₀ = some (.int (lin % M)) at ht17
  change t35.evalVal env M₀ = some (.int (lin / M / H)) at ht35
  change t37.evalVal env M₀ = some (.int (lin / M % H)) at ht37
  have htid : env .tid = some (.int t) := rfl
  have ht18 : t18.evalVal env M₀ = some (.int (lin % M * 128)) := by
    dsimp only [t18, SymTerm.evalVal]
    rw [ht17]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, Width.bits, Option.map_some]
    have hm7 : min (Int.toNat 7) 32 = 7 := rfl
    rw [hm7, show lin % M * 2 ^ 7 = lin % M * 128 by ring, Int.emod_eq_of_lt hm128_r.1 (by omega)]
  have ht19 : t19.evalVal env M₀ = some (.int (lin % M * 128 + lseRowOfThread t false)) := by
    dsimp only [t19, SymTerm.evalVal]
    have hsub := eval_t10_t13 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
    dsimp only [SymTerm.evalVal] at hsub
    rw [hsub, ht18]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id' hrow_r.1 (by omega), toSigned_w32_id' hm128_r.1 hm128_r.2]
    rw [add_comm, Int.emod_eq_of_lt hrow0_r.1 (by omega)]
  have ht41 : t41.evalVal env M₀ = some (.int (lin / M / H)) := by
    dsimp only [t41, SymTerm.evalVal]
    rw [ht35]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn hb0 (by omega), Int.emod_eq_of_lt hb0 (by omega : lin / M / H < 2 ^ 64)]
  have ht42 : t42.evalVal env M₀ = some (.int (lin / M % H)) := by
    dsimp only [t42, SymTerm.evalVal]
    rw [ht37]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn hh0 (by omega), Int.emod_eq_of_lt hh0 (by omega : lin / M % H < 2 ^ 64)]
  have ht48 : t48.evalVal env M₀ = some (.int (lin % M * 128)) := by
    dsimp only [t48, SymTerm.evalVal]
    rw [ht17]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn2.eval, IBin.eval,
      ITy.read, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some, Width.bits, Int.emod_emod,
      toSigned_w32_nn hm0 (by omega), toSigned_w64_nn hm0 (by omega),
      toSigned_w64_id' (by omega : 0 ≤ (128 : ℤ)) (by omega)]
    rw [Int.emod_eq_of_lt hm128_r.1 (by omega : lin % M * 128 < 2 ^ 64)]
  have he44 := eval_t44 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
  have he45 := eval_t45 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
  have he47 := eval_t47 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
  have he51 := eval_t51 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
  have he52 := eval_t52 (env := env) (M₀ := M₀) htid ht0 hg.2.2.2
  have hlse_arith :
      ((t : ℤ) - 128) % 128 / 4 + ((t : ℤ) - 128) % 128 / 32 * 16 + ((t : ℤ) - 128) / 128 * 64 - 0 -
        ((t : ℤ) - 128) % 128 / 4 / 8 * 8 = lseRowOfThread t false := by
    unfold lseRowOfThread; simp only [Bool.false_eq_true, ite_false]; omega
  have ht_lt : t < 384 := hg.2.2.2
  have m44 : EvalMod 64 env M₀ t44 (((t : ℤ) - 128) % 128 / 4) :=
    EvalMod.of_evalInt (by simp [evalInt, he44]) (by omega) (by omega)
  have m45 : EvalMod 64 env M₀ t45 (((t : ℤ) - 128) % 128 / 32 * 16) :=
    EvalMod.of_evalInt (by simp [evalInt, he45]) (by omega) (by omega)
  have m47 : EvalMod 64 env M₀ t47 (((t : ℤ) - 128) / 128 * 64) :=
    EvalMod.of_evalInt (by simp [evalInt, he47]) (by omega) (by omega)
  have m48 : EvalMod 64 env M₀ t48 (lin % M * 128) :=
    EvalMod.of_evalInt (by simp [evalInt, ht48]) hm128_r.1 (by omega)
  have m51 : EvalMod 64 env M₀ t51 0 :=
    EvalMod.of_evalInt (by simp [evalInt, he51]) (by omega) (by omega)
  have m52 : EvalMod 64 env M₀ t52 (((t : ℤ) - 128) % 128 / 4 / 8 * 8) :=
    EvalMod.of_evalInt (by simp [evalInt, he52]) (by omega) (by omega)
  have ht53 : t53.evalVal env M₀ = some (.int (lin % M * 128 + lseRowOfThread t false)) := by
    have hm53 : EvalMod 64 env M₀ t53 (lin % M * 128 + lseRowOfThread t false) := by
      have m49 : EvalMod 64 env M₀ t49 ((((t : ℤ) - 128) % 128 / 4 + ((t : ℤ) - 128) % 128 / 32 * 16 + ((t : ℤ) - 128) / 128 * 64) + lin % M * 128) :=
        (((m44.add m45).add m47).add m48)
      exact ((m49.sub m51).sub m52).congr_eq (by linarith)
    exact evalVal_of_evalInt' (hm53.to_evalInt hrow0_r.1 (by omega))
  have ht70 : t70.evalVal env M₀ = some (.int (lin % M * 128 + lseRowOfThread t false + 8)) := by
    have hm70 : EvalMod 64 env M₀ t70 (lin % M * 128 + lseRowOfThread t false + 8) := by
      have m8 : EvalMod 64 env M₀ (.const 8) 8 := EvalMod.const 64 env M₀ (by omega) (by omega)
      have m69 : EvalMod 64 env M₀ t69 (8 + ((t : ℤ) - 128) % 128 / 4 + ((t : ℤ) - 128) % 128 / 32 * 16 + ((t : ℤ) - 128) / 128 * 64) :=
        (((m8.add m44).add m45).add m47)
      exact (((m69.add m48).sub m51).sub m52).congr_eq (by linarith)
    exact evalVal_of_evalInt' (hm70.to_evalInt (by omega) (by omega))
  obtain ⟨r1800, hr1800, hs1800⟩ := ctx.hint_1800
  obtain ⟨r1808, hr1808, hs1808⟩ := ctx.hint_1808
  have hs1840_mod : signedBits .w64 (paramInt L 1840 .w64) % 2 ^ 64 = paramInt L 1840 .w64 % 2 ^ 64 := by
    have := ctx.hp1840_rng; simp only [signedBits, Width.bits] at this ⊢; split_ifs <;> omega
  have hs1848_mod : signedBits .w64 (paramInt L 1848 .w64) % 2 ^ 64 = paramInt L 1848 .w64 % 2 ^ 64 := by
    have := ctx.hp1848_rng; simp only [signedBits, Width.bits] at this ⊢; split_ifs <;> omega
  have hm40 : EvalMod 64 env M₀ t40
      (paramInt L 1792 .w64 + ((lin % M * 128 + lseRowOfThread t false) +
        (lin / M % H) * signedBits .w64 r1800 + (lin / M / H) * signedBits .w64 r1808) * 4) := by
    have h1792 := ctx.hp1792_rng; have h1840 := ctx.hp1840_rng; have h1848 := ctx.hp1848_rng
    have m1792 : EvalMod 64 env M₀ (.var (.param 1792 .w64)) (paramInt L 1792 .w64) :=
      EvalMod.of_evalInt (by simp [evalInt, SymTerm.evalVal, env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1792])
        h1792.1 (by simpa [Width.bits] using h1792.2)
    have m1840 : EvalMod 64 env M₀ (.var (.param 1840 .w64)) (signedBits .w64 r1800) := by
      have h0 : EvalMod 64 env M₀ (.var (.param 1840 .w64)) (paramInt L 1840 .w64) :=
        EvalMod.of_evalInt (by simp [evalInt, SymTerm.evalVal, env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1840])
          h1840.1 (by simpa [Width.bits] using h1840.2)
      exact h0.congr (by rw [hs1800, hs1840_mod])
    have m1848 : EvalMod 64 env M₀ (.var (.param 1848 .w64)) (signedBits .w64 r1808) := by
      have h0 : EvalMod 64 env M₀ (.var (.param 1848 .w64)) (paramInt L 1848 .w64) :=
        EvalMod.of_evalInt (by simp [evalInt, SymTerm.evalVal, env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1848])
          h1848.1 (by simpa [Width.bits] using h1848.2)
      exact h0.congr (by rw [hs1808, hs1848_mod])
    have mb_cvt : EvalMod 64 env M₀ t36 (lin / M / H) :=
      EvalMod.of_evalInt (by
        dsimp only [t36, evalInt, SymTerm.evalVal]; rw [ht35]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
          ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
          Width.bits, Int.emod_emod,
          toSigned_w32_nn hb0 (by omega), Int.emod_eq_of_lt hb0 (by omega : lin / M / H < 2 ^ 64)])
        hb0 (by omega)
    have mh_cvt : EvalMod 64 env M₀ (.app1 (.cvt true .w32 true .w64 .w64) t37) (lin / M % H) :=
      EvalMod.of_evalInt (by
        dsimp only [evalInt, SymTerm.evalVal]; rw [ht37]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
          ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
          Width.bits, Int.emod_emod,
          toSigned_w32_nn hh0 (by omega), Int.emod_eq_of_lt hh0 (by omega : lin / M % H < 2 ^ 64)])
        hh0 (by omega)
    have mr_cvt : EvalMod 64 env M₀ (.app1 (.cvt true .w32 true .w64 .w64) t19) (lin % M * 128 + lseRowOfThread t false) :=
      EvalMod.of_evalInt (by
        dsimp only [evalInt, SymTerm.evalVal]; rw [ht19]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
          ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
          Width.bits, Int.emod_emod,
          toSigned_w32_nn hrow0_r.1 hrow0_r.2, Int.emod_eq_of_lt hrow0_r.1 (by omega : lin % M * 128 + lseRowOfThread t false < 2 ^ 64)])
        hrow0_r.1 (by omega)
    have m38 : EvalMod 64 env M₀ t38 (signedBits .w64 r1808 * (lin / M / H) + signedBits .w64 r1800 * (lin / M % H)) :=
      (m1848.mulLo mb_cvt).add (m1840.mulLo mh_cvt)
    have m39 : EvalMod 64 env M₀ t39 ((signedBits .w64 r1808 * (lin / M / H) + signedBits .w64 r1800 * (lin / M % H) +
        (lin % M * 128 + lseRowOfThread t false)) * 2 ^ 2) :=
      EvalMod.shl_const (k := 2) (by decide) (m38.add mr_cvt)
    exact (m1792.add m39).congr_eq (by ring)
  have hm68 : EvalMod 64 env M₀ t68
      (paramInt L 1792 .w64 + ((lin % M * 128 + lseRowOfThread t false + 8) +
        (lin / M % H) * signedBits .w64 r1800 + (lin / M / H) * signedBits .w64 r1808) * 4) :=
    (hm40.add (EvalMod.const 64 env M₀ (z := 32) (by omega) (by omega))).congr_eq (by ring)
  exact ⟨hb0, by omega, hh0, by omega, hm0, hm_lt, hrow0_r.1, hrow0_r.2,
    ht17, ht35, ht37, ht19, ht41, ht42, ht53, ht70,
    ⟨r1800, r1808, hr1800, hr1808, hm40, hm68⟩⟩

/-- Generic landing proof for all 6 even LSE writes (`writes[0,2,4,6,8,10]`, `guard = t20 && g_k`). -/
private theorem lse_write_lo_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    {i_in : BatchFwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.Ro sz.R2 sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {w : WriteEventSummary} {gk : SymTerm}
    (hguard : w.guard = SymTerm.app2 (Fn2.pbin PBin.and) t20 gk)
    (haddr : w.addr = t40) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (helem : w.elem = { view := 4, indices := [t41, SymTerm.const 0, t42, t53] })
    (hloop : w.loop = some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 })
    (hbox : w.boxElems = none)
    (hgk_ge : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t →
      HoldsIn (cutIter0Env cuts L cid t iter) M₀ gk → 128 ≤ t) :
    summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro cid t hg
  rw [hloop]
  refine ⟨persistent_loop_trips ctx hg, ?_⟩
  intro iter hiter box _ hgd layout hlay
  have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter w.boxElems box =
      cutIter0Env cuts L cid t iter := by
    rw [hbox]; funext v; cases v with
    | iter d => cases d <;> rfl
    | _ => rfl
  rw [henv_eq, hguard] at hgd
  obtain ⟨ht20, hgk⟩ := pbin_and_holds' hgd
  have ht128 := hgk_ge cid t iter hg hgk
  obtain ⟨ht0_h, hnot_or⟩ := pbin_and_holds' ht20
  have ⟨_, hit64, hlin_lt, hmb_pos, hhd_pos, hB_pos⟩ := decode_persistent_iter ctx hg hiter
    (env := cutIter0Env cuts L cid t iter) rfl
    (by simp [cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]) ht0_h
  have ⟨hb0, hb_lt, hh0, hh_lt, hm0, hm_lt, hrow0, hrow31,
      _, _, _, ht19, ht41, ht42, ht53, _, ⟨r1800, r1808, hr1800, hr1808, ha40, _⟩⟩ :=
    lse_core_eval ctx hcuts hg ht128 hit64 hlin_lt hmb_pos hhd_pos hB_pos
  set env := cutIter0Env cuts L cid t iter
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  set b : ℤ := lin / M / H
  set h : ℤ := lin / M % H
  set row0 : ℤ := lin % M * 128 + lseRowOfThread t false
  -- Decode `row0 < paramInt L 1608 .w32` from `hnot_or`
  have hrow_lt : row0 < paramInt L 1608 .w32 := by
    have htid : env .tid = some (.int t) := rfl
    have he4 := eval_t4 (env := env) (M₀ := M₀) htid hg.2.2.2
    have hp1608 : env (.param 1608 .w32) = some (.int (paramInt L 1608 .w32)) := by
      simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1608]
    dsimp only [HoldsIn, SymTerm.evalVal] at hnot_or
    rw [he4, ht19, hp1608] at hnot_or
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, ITy.read, Cmp.eval, Fn1.evalVal, Fn1.isData, Fn1.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq, Width.bits,
      toSigned_w32_id' hrow0 hrow31, toSigned_w32_id' ctx.hseqq_nn ctx.hseqq_lt31] at hnot_or
    by_cases hge : paramInt L 1608 .w32 ≤ row0
    · simp [hge] at hnot_or
    · omega
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  rw [helem, haddr, hbytes, hspan, henv_eq]
  refine ⟨_, rfl, _, rfl, [b, 0, h, row0], ?_, _, ha40, by omega, rfl, Or.inl ?_⟩
  · simp [ViewElem.indicesAt, evalInt, ht41, ht42, ht53, SymTerm.evalVal]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hsq_b : (sz.seqlen_q ⟨b.toNat, by omega⟩ : ℤ) = paramInt L 1608 .w32 := ctx.hseqq_eq ⟨b.toNat, by omega⟩
    have hns := ctx.hnsplits_1 ⟨b.toNat, by omega⟩
    refine ⟨?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, bumpLast, add_zero, Spec.Shape.InShape]
      refine ⟨by omega, by omega, by omega, by omega, trivial⟩
    · intro e he_eq
      dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he_eq ⊢
      rcases e with ⟨eb, es, eh, ei, ⟨⟩⟩
      simp only [Spec.Shape.Index.toInts, bumpLast, add_zero, List.cons.injEq, and_true] at he_eq
      obtain ⟨heb, hes, heh, hei⟩ := he_eq
      dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, cast_eq, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at]
      simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq,
        Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨paramInt L 1792 .w64 + ((ei.val : ℤ) + (eh.val : ℤ) * signedBits .w64 r1800 + (eb.val : ℤ) * signedBits .w64 r1808) * 4,
        .float .fp32, .w32, eval_lse_place ctx hr1800 hr1808, rfl, rfl, ?_, Or.inl trivial⟩
      rw [heb, heh, hei]; simp

/-- Generic landing proof for all 6 odd LSE writes (`writes[1,3,5,7,9,11]`, `guard = t67 && g_k`). -/
private theorem lse_write_hi_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    {i_in : BatchFwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.Ro sz.R2 sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {w : WriteEventSummary} {gk : SymTerm}
    (hguard : w.guard = SymTerm.app2 (Fn2.pbin PBin.and) t67 gk)
    (haddr : w.addr = t68) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (helem : w.elem = { view := 4, indices := [t41, SymTerm.const 0, t42, t70] })
    (hloop : w.loop = some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 })
    (hbox : w.boxElems = none)
    (hgk_ge : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t →
      HoldsIn (cutIter0Env cuts L cid t iter) M₀ gk → 128 ≤ t) :
    summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro cid t hg
  rw [hloop]
  refine ⟨persistent_loop_trips ctx hg, ?_⟩
  intro iter hiter box _ hgd layout hlay
  have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter w.boxElems box =
      cutIter0Env cuts L cid t iter := by
    rw [hbox]; funext v; cases v with
    | iter d => cases d <;> rfl
    | _ => rfl
  rw [henv_eq, hguard] at hgd
  obtain ⟨ht67, hgk⟩ := pbin_and_holds' hgd
  have ht128 := hgk_ge cid t iter hg hgk
  obtain ⟨ht0_h, hnot_or⟩ := pbin_and_holds' ht67
  have ⟨_, hit64, hlin_lt, hmb_pos, hhd_pos, hB_pos⟩ := decode_persistent_iter ctx hg hiter
    (env := cutIter0Env cuts L cid t iter) rfl
    (by simp [cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]) ht0_h
  have ⟨hb0, hb_lt, hh0, hh_lt, hm0, hm_lt, hrow0, hrow31,
      _, _, _, ht19, ht41, ht42, _, ht70, ⟨r1800, r1808, hr1800, hr1808, _, ha68⟩⟩ :=
    lse_core_eval ctx hcuts hg ht128 hit64 hlin_lt hmb_pos hhd_pos hB_pos
  set env := cutIter0Env cuts L cid t iter
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  set b : ℤ := lin / M / H
  set h : ℤ := lin / M % H
  set row0 : ℤ := lin % M * 128 + lseRowOfThread t false
  have hrow1_lt31 : row0 + 8 < 2 ^ 31 := by
    have hlt128 : lseRowOfThread t false + 8 < 128 := by
      have : lseRowOfThread t false + 8 = lseRowOfThread t true := by
        unfold lseRowOfThread; simp only [Bool.false_eq_true, ite_false, ite_true]; ring
      rw [this]
      have ht_lt : t < 384 := hg.2.2.2
      exact (lseRowOfThread_range (t := (t : ℤ)) (hi := true) (by omega) (by omega)).2
    have hm_eq := ctx.hm_block
    have hsq_31 := ctx.hseqq_lt31
    have h1 : lin % M * 128 + 127 < 2 ^ 31 := by omega
    omega
  have hrow1_lt : row0 + 8 < paramInt L 1608 .w32 := by
    have htid : env .tid = some (.int t) := rfl
    have he4 := eval_t4 (env := env) (M₀ := M₀) htid hg.2.2.2
    have hp1608 : env (.param 1608 .w32) = some (.int (paramInt L 1608 .w32)) := by
      simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1608]
    dsimp only [t66, HoldsIn, SymTerm.evalVal] at hnot_or
    rw [he4, ht19, hp1608] at hnot_or
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn1.evalVal, Fn1.isData,
      Fn1.eval, Option.map_some, Option.some.injEq, Val.int.injEq, Width.bits,
      toSigned_w32_id' hrow0 hrow31, toSigned_w32_id' (by omega : 0 ≤ (8 : ℤ)) (by omega),
      toSigned_w32_nn (by omega : 0 ≤ row0 + 8) hrow1_lt31,
      toSigned_w32_id' ctx.hseqq_nn ctx.hseqq_lt31] at hnot_or
    by_cases hge : paramInt L 1608 .w32 ≤ row0 + 8
    · simp [hge] at hnot_or
    · omega
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  rw [helem, haddr, hbytes, hspan, henv_eq]
  refine ⟨_, rfl, _, rfl, [b, 0, h, row0 + 8], ?_, _, ha68, by omega, rfl, Or.inl ?_⟩
  · simp [ViewElem.indicesAt, evalInt, ht41, ht42, ht70, SymTerm.evalVal]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hsq_b : (sz.seqlen_q ⟨b.toNat, by omega⟩ : ℤ) = paramInt L 1608 .w32 := ctx.hseqq_eq ⟨b.toNat, by omega⟩
    have hns := ctx.hnsplits_1 ⟨b.toNat, by omega⟩
    refine ⟨?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, bumpLast, add_zero, Spec.Shape.InShape]
      refine ⟨by omega, by omega, by omega, by omega, trivial⟩
    · intro e he_eq
      dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he_eq ⊢
      rcases e with ⟨eb, es, eh, ei, ⟨⟩⟩
      simp only [Spec.Shape.Index.toInts, bumpLast, add_zero, List.cons.injEq, and_true] at he_eq
      obtain ⟨heb, hes, heh, hei⟩ := he_eq
      dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, cast_eq, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at]
      simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq,
        Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      refine ⟨paramInt L 1792 .w64 + ((ei.val : ℤ) + (eh.val : ℤ) * signedBits .w64 r1800 + (eb.val : ℤ) * signedBits .w64 r1808) * 4,
        .float .fp32, .w32, eval_lse_place ctx hr1800 hr1808, rfl, rfl, ?_, Or.inl trivial⟩
      rw [heb, heh, hei]; simp

/-- TMA O write landing (handles both `writes[12]` with `dBase = 0` and `writes[13]` with `dBase = 64`). -/
private theorem tma_o_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    {i_in : BatchFwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.Ro sz.R2 sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    (hi : Bool) :
    summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts
      (if hi then summary.writes[13] else summary.writes[12]) := by
  intro cid t hg
  have hloop : (if hi then summary.writes[13] else summary.writes[12]).loop =
      some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 } := by
    cases hi <;> rfl
  rw [hloop]
  refine ⟨persistent_loop_trips ctx hg, ?_⟩
  intro iter hiter box hbox hgd layout hlay
  have hbox_lt : box < 8192 := by
    cases hi <;> exact hbox
  set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter (some 8192) box
  have henv_w : cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter
      (if hi then summary.writes[13] else summary.writes[12]).boxElems box = env := by
    cases hi <;> rfl
  rw [henv_w] at hgd ⊢
  have ht0_h : HoldsIn env M₀ t0 := by
    cases hi
    · exact (pbin_and_holds' hgd).1
    · exact (pbin_and_holds' hgd).1
  have hcx : env (.sreg .ctaidX) = some (.int cid.x) := rfl
  have hp2276 : env (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, ctx.hload_2276]
  have ⟨_, hit64, hlin_lt, hmb_pos, hhd_pos, hB_pos⟩ := decode_persistent_iter ctx hg hiter hcx hp2276 ht0_h
  have ⟨ht17_0, ht35_0, ht37_0⟩ := cut_vals_at_iter ctx hcuts hg hit64 hlin_lt
  have hagree_nonbox : ∀ v, v ≠ Var.boxElem → env v = cutIter0Env cuts L cid t iter v := by
    intro v hv
    cases v with
    | boxElem => exact absurd rfl hv
    | iter d => cases d <;> rfl
    | _ => rfl
  have ht15_eq : t15.evalVal env M₀ = t15.evalVal (cutIter0Env cuts L cid t iter) M₀ := by
    have hz : env (.sreg .ctaidZ) = some (.int cid.z) := rfl
    have hy : env (.sreg .ctaidY) = some (.int cid.y) := rfl
    have hx : env (.sreg .ctaidX) = some (.int cid.x) := rfl
    have hz0 : cutIter0Env cuts L cid t iter (.sreg .ctaidZ) = some (.int cid.z) := rfl
    have hy0 : cutIter0Env cuts L cid t iter (.sreg .ctaidY) = some (.int cid.y) := rfl
    have hx0 : cutIter0Env cuts L cid t iter (.sreg .ctaidX) = some (.int cid.x) := rfl
    dsimp only [t15, t14, SymTerm.evalVal]
    rw [hx, hy, hz, hx0, hy0, hz0]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
  have ht16_eq : t16.evalVal env M₀ = t16.evalVal (cutIter0Env cuts L cid t iter) M₀ := by
    have hi0 : env (.iter 0) = some (.int iter) := rfl
    have hi0' : cutIter0Env cuts L cid t iter (.iter 0) = some (.int iter) := rfl
    dsimp only [t16, SymTerm.evalVal]
    rw [hi0, hi0']
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, ZBin.evalInt, ZTy.holds,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false, Option.map_some]
  have cut_eq : ∀ (site : Nat) (w : Width),
      (SymTerm.app2 (.cutValue site w) t15 t16).evalVal env M₀ =
      (SymTerm.app2 (.cutValue site w) t15 t16).evalVal (cutIter0Env cuts L cid t iter) M₀ := by
    intro site w
    dsimp only [SymTerm.evalVal]
    rw [ht15_eq, ht16_eq]
    cases t15.evalVal (cutIter0Env cuts L cid t iter) M₀ with
    | none => rfl
    | some va =>
      cases t16.evalVal (cutIter0Env cuts L cid t iter) M₀ with
      | none => rfl
      | some vb =>
        cases va with
        | int a =>
          cases vb with
          | int b' =>
            simp only [Option.bind_some, Fn2.evalVal]
            exact hagree_nonbox (.cutAt site a b') Var.noConfusion
          | _ => rfl
        | _ => rfl
  have ht17 : t17.evalVal env M₀ = some (.int (((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) % paramInt L 2280 .w32)) :=
    (cut_eq 2886 .w32).trans ht17_0
  have ht35 : t35.evalVal env M₀ = some (.int (((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) / paramInt L 2280 .w32 / paramInt L 2292 .w32)) :=
    (cut_eq 300 .w32).trans ht35_0
  have ht37 : t37.evalVal env M₀ = some (.int (((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) / paramInt L 2280 .w32 % paramInt L 2292 .w32)) :=
    (cut_eq 302 .w32).trans ht37_0
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  set b : ℤ := lin / M / H
  set h : ℤ := lin / M % H
  set m : ℤ := lin % M
  set c0_lo : ℤ := (box : ℤ) % 64
  set c1 : ℤ := m * 128 + (box : ℤ) / 64
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have hlin0 : 0 ≤ lin := by
    have : 0 ≤ (iter : ℤ) * (L.nctaid.x : ℤ) := mul_nonneg (Int.natCast_nonneg iter) (by omega)
    omega
  obtain ⟨hm0_raw, hm_lt_raw, hh0_raw, hh_lt_raw, hb0_raw, hb_lt_raw, _⟩ :=
    persistent_tile_decode hmb_pos hhd_pos hlin0 (by rw [← ctx.htotal_eq]; exact hlin_lt)
  have hm0 : 0 ≤ m := hm0_raw
  have hm_lt : m < M := hm_lt_raw
  have hh0 : 0 ≤ h := hh0_raw
  have hh_lt : h < H := hh_lt_raw
  have hb0 : 0 ≤ b := hb0_raw
  have hb_lt : b < paramInt L 20 .w32 := hb_lt_raw
  have hB_eq := ctx.hB_eq; have hH_eq := ctx.hH_eq; have hmb := ctx.hm_block_r
  have hhd := ctx.hhead_r; have hB_r := ctx.hB_r; have hm_eq := ctx.hm_block
  have hsq_nn := ctx.hseqq_nn; have hsq_31 := ctx.hseqq_lt31
  have hc1_r : 0 ≤ c1 ∧ c1 < 2 ^ 31 := by omega
  have hbox_ev : env .boxElem = some (.int box) := rfl
  obtain ⟨mO, s0, s1, s2, s3, pO, st0, st2, st3, st4, htm, hpO, hst0, hst2, hst3, hst4,
    hbase_eq, hs0_eq, hs1_eq, hs2_eq, hs3_eq⟩ := ctx.htmaO
  -- Evaluate TMA coordinates `t164, t166, t167, t169, t170, t172, t173, t175, t177, t178, t181, t183, t185, t188, t202, t204`
  have ht164 : t164.evalVal env M₀ = some (.int c0_lo) := by
    dsimp only [t164, SymTerm.evalVal]; rw [hbox_ev]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (64 : ℤ) ≠ 0 by decide,
      tmod_eq_emod_nn (by omega : 0 ≤ (box : ℤ)),
      Int.emod_eq_of_lt (by omega : 0 ≤ (box : ℤ) % 64) (by omega : (box : ℤ) % 64 < 2 ^ 32)]
    rfl
  have ht166 : t166.evalVal env M₀ = some (.int ((box : ℤ) / 64)) := by
    dsimp only [t166, SymTerm.evalVal]; rw [hbox_ev]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (64 : ℤ) ≠ 0 by decide,
      Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (box : ℤ)),
      Int.emod_eq_of_lt (by omega : 0 ≤ (box : ℤ) / 64) (by omega : (box : ℤ) / 64 < 2 ^ 32)]
  have ht18 : t18.evalVal env M₀ = some (.int (m * 128)) := by
    dsimp only [t18, SymTerm.evalVal]; rw [ht17]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, Width.bits, Option.map_some]
    have hm7 : min (Int.toNat 7) 32 = 7 := rfl
    rw [hm7, show m * 2 ^ 7 = m * 128 by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht167 : t167.evalVal env M₀ = some (.int c1) := by
    dsimp only [t167, SymTerm.evalVal]; rw [ht18, ht166]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (128 : ℤ) ≠ 0 by decide,
      tmod_eq_emod_nn (by omega : 0 ≤ (box : ℤ) / 64),
      Int.emod_eq_of_lt (by omega : 0 ≤ (box : ℤ) / 64) (by omega : (box : ℤ) / 64 < 128),
      Int.emod_eq_of_lt (by omega : 0 ≤ (box : ℤ) / 64) (by omega : (box : ℤ) / 64 < 2 ^ 32),
      toSigned_w32_id' (by omega : 0 ≤ m * 128) (by omega),
      toSigned_w32_id' (by omega : 0 ≤ (box : ℤ) / 64) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ m * 128 + (box : ℤ) / 64) (by omega : m * 128 + (box : ℤ) / 64 < 2 ^ 32)]
    rfl
  have ht169 : t169.evalVal env M₀ = some (.int 0) := by
    dsimp only [t169, SymTerm.evalVal]; rw [ht166]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (128 : ℤ) ≠ 0 by decide,
      Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (box : ℤ) / 64),
      Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (box : ℤ) / 64) (by omega : (box : ℤ) / 64 < 128)]; rfl
  have ht170 : t170.evalVal env M₀ = some (.int h) := by
    dsimp only [t170, SymTerm.evalVal]; rw [ht37, ht169]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (1 : ℤ) ≠ 0 by decide, show Int.tmod 0 1 = 0 by decide, Int.zero_emod,
      toSigned_w32_id' hh0 (by omega), toSigned_w32_id' (by omega : 0 ≤ (0 : ℤ)) (by omega),
      add_zero, Int.emod_eq_of_lt hh0 (by omega : h < 2 ^ 32)]
  have ht172 : t172.evalVal env M₀ = some (.int 0) := by
    dsimp only [t172, SymTerm.evalVal]; rw [ht169]
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits]
  have ht173 : t173.evalVal env M₀ = some (.int b) := by
    dsimp only [t173, SymTerm.evalVal]; rw [ht35, ht172]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, Width.bits, show (1 : ℤ) ≠ 0 by decide, show Int.tmod 0 1 = 0 by decide, Int.zero_emod,
      toSigned_w32_id' hb0 (by omega), toSigned_w32_id' (by omega : 0 ≤ (0 : ℤ)) (by omega),
      add_zero, Int.emod_eq_of_lt hb0 (by omega : b < 2 ^ 32)]
  have ht175 : t175.evalVal env M₀ = some (.int 0) := by
    dsimp only [t175, SymTerm.evalVal]; rw [ht172]
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits]
  have ht177 : t177.evalVal env M₀ = some (.int c0_lo) := by
    dsimp only [t177, SymTerm.evalVal]; rw [ht164]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn (by omega : 0 ≤ c0_lo) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ c0_lo) (by omega : c0_lo < 2 ^ 64)]
  have ht178 : t178.evalVal env M₀ = some (.int c1) := by
    dsimp only [t178, SymTerm.evalVal]; rw [ht167]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn hc1_r.1 hc1_r.2, Int.emod_eq_of_lt hc1_r.1 (by omega : c1 < 2 ^ 64)]
  have ht181 : t181.evalVal env M₀ = some (.int h) := by
    dsimp only [t181, SymTerm.evalVal]; rw [ht170]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn hh0 (by omega), Int.emod_eq_of_lt hh0 (by omega : h < 2 ^ 64)]
  have ht183 : t183.evalVal env M₀ = some (.int b) := by
    dsimp only [t183, SymTerm.evalVal]; rw [ht173]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn hb0 (by omega), Int.emod_eq_of_lt hb0 (by omega : b < 2 ^ 64)]
  have ht185 : t185.evalVal env M₀ = some (.int 0) := by
    dsimp only [t185, SymTerm.evalVal]; rw [ht175]
    simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits]
  have ht188 : t188.evalVal env M₀ = some (.int 0) := by
    have hp1656 : env (.param 1656 .w64) = some (.int (paramInt L 1656 .w64)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, ctx.hload_1656]
    dsimp only [t188, SymTerm.evalVal]; rw [ht185, hp1656]
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
  have ht202 : t202.evalVal env M₀ = some (.int (64 + c0_lo)) := by
    dsimp only [t202, SymTerm.evalVal]; rw [ht164]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id' (by omega : 0 ≤ (64 : ℤ)) (by omega),
      toSigned_w32_id' (by omega : 0 ≤ c0_lo) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ 64 + c0_lo) (by omega : 64 + c0_lo < 2 ^ 32)]
  have ht204 : t204.evalVal env M₀ = some (.int (64 + c0_lo)) := by
    dsimp only [t204, SymTerm.evalVal]; rw [ht202]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nn (by omega : 0 ≤ 64 + c0_lo) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ 64 + c0_lo) (by omega : 64 + c0_lo < 2 ^ 64)]
  -- TMA descriptor evaluations
  have hbase_ev := htm.eval_base (env := env) (by rfl) M₀
  have hd0_ev : env (.tmapDim 1984 0) = some (.int (sz.Dv : ℤ)) := evalVal_of_evalInt' (htm.eval_dim0 (env := env) (by rfl) M₀)
  have hd1_ev : env (.tmapDim 1984 1) = some (.int ((paramInt L 1608 .w32).toNat : ℤ)) := evalVal_of_evalInt' (htm.eval_dim1 (env := env) (by rfl) M₀)
  have hs1_ev : env (.tmapStride 1984 1) = some (.int (s0 : ℤ)) := evalVal_of_evalInt' (htm.eval_stride1 (env := env) (by rfl) M₀)
  have hs2_ev : env (.tmapStride 1984 2) = some (.int (s1 : ℤ)) := evalVal_of_evalInt' (htm.eval_stride2 (env := env) (by rfl) M₀)
  have hs3_ev : env (.tmapStride 1984 3) = some (.int (s2 : ℤ)) := evalVal_of_evalInt' (htm.eval_stride3 (env := env) (by rfl) M₀)
  have hs4_ev : env (.tmapStride 1984 4) = some (.int (s3 : ℤ)) := evalVal_of_evalInt' (htm.eval_stride4 (env := env) (by rfl) M₀)
  -- Extract bounds `c1 < seqlen_q` and `c0 < Dv` from guard
  have hc1_lt : c1 < paramInt L 1608 .w32 := by
    have ht168 : HoldsIn env M₀ t168 := by
      cases hi
      · exact (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' hgd).2).1).1).1).2
      · exact (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' hgd).2).1).1).1).2
    have hlt := (pbin_and_holds' ht168).2
    dsimp only [HoldsIn, SymTerm.evalVal] at hlt
    rw [ht167, hd1_ev] at hlt
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Option.map_some,
      Option.some.injEq, Val.int.injEq, Width.bits] at hlt
    split_ifs at hlt with h
    · have := of_decide_eq_true h; omega
    · simp at hlt
  have hc0_lt : (if hi then 64 + c0_lo else c0_lo) < (sz.Dv : ℤ) := by
    cases hi
    · have hlt := (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' hgd).2).1).1).1).1).2
      dsimp only [HoldsIn, SymTerm.evalVal] at hlt
      rw [ht164, hd0_ev] at hlt
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Option.map_some,
        Option.some.injEq, Val.int.injEq, Width.bits] at hlt
      simpa using hlt
    · have hlt := (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' (pbin_and_holds' hgd).2).1).1).1).1).2
      dsimp only [HoldsIn, SymTerm.evalVal] at hlt
      rw [ht202, hd0_ev] at hlt
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Option.map_some,
        Option.some.injEq, Val.int.injEq, Width.bits] at hlt
      simpa using hlt
  -- Evaluate TMA address terms
  have hm_s1 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 1984 1)) (SymTerm.const 2)) (SymTerm.const 2))
      ((s0 : ℤ) / 2 * 2) := by
    have hs0 := htm.hs0
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapStride 1984 1)) (SymTerm.const 2)) = some ((s0 : ℤ) / 2) := by
      dsimp only [evalInt, SymTerm.evalVal]; rw [hs1_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (2 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (s0 : ℤ)),
        Int.emod_eq_of_lt (by omega : 0 ≤ (s0 : ℤ) / 2) (by omega : (s0 : ℤ) / 2 < 2 ^ 64)]
    exact EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) hdiv (by omega) (by omega))
      (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
  have hm_s2 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 1984 2)) (SymTerm.const 2)) (SymTerm.const 2))
      ((s1 : ℤ) / 2 * 2) := by
    have hs1 := htm.hs1
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapStride 1984 2)) (SymTerm.const 2)) = some ((s1 : ℤ) / 2) := by
      dsimp only [evalInt, SymTerm.evalVal]; rw [hs2_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (2 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (s1 : ℤ)),
        Int.emod_eq_of_lt (by omega : 0 ≤ (s1 : ℤ) / 2) (by omega : (s1 : ℤ) / 2 < 2 ^ 64)]
    exact EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) hdiv (by omega) (by omega))
      (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
  have hm_s3 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 1984 3)) (SymTerm.const 2)) (SymTerm.const 2))
      ((s2 : ℤ) / 2 * 2) := by
    have hs2 := htm.hs2
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapStride 1984 3)) (SymTerm.const 2)) = some ((s2 : ℤ) / 2) := by
      dsimp only [evalInt, SymTerm.evalVal]; rw [hs3_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (2 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (s2 : ℤ)),
        Int.emod_eq_of_lt (by omega : 0 ≤ (s2 : ℤ) / 2) (by omega : (s2 : ℤ) / 2 < 2 ^ 64)]
    exact EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) hdiv (by omega) (by omega))
      (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
  have hm_s4 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 1984 4)) (SymTerm.const 2)) (SymTerm.const 2))
      ((s3 : ℤ) / 2 * 2) := by
    have hs3 := htm.hs3
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapStride 1984 4)) (SymTerm.const 2)) = some ((s3 : ℤ) / 2) := by
      dsimp only [evalInt, SymTerm.evalVal]; rw [hs4_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (2 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (s3 : ℤ)),
        Int.emod_eq_of_lt (by omega : 0 ≤ (s3 : ℤ) / 2) (by omega : (s3 : ℤ) / 2 < 2 ^ 64)]
    exact EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) hdiv (by omega) (by omega))
      (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
  have hm_base : EvalMod 64 env M₀ (.var (.tmapBase 1984)) (mO.base : ℤ) :=
    EvalMod.of_evalInt (w := 64) hbase_ev (by omega) (by exact_mod_cast htm.hbase)
  have hm179 : EvalMod 64 env M₀ t179 (c1 * ((s0 : ℤ) / 2 * 2)) :=
    EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht178]) hc1_r.1 (by omega)) hm_s1
  have hm182 : EvalMod 64 env M₀ t182 (h * ((s1 : ℤ) / 2 * 2)) :=
    EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht181]) hh0 (by omega)) hm_s2
  have hm184 : EvalMod 64 env M₀ t184 (b * ((s2 : ℤ) / 2 * 2)) :=
    EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht183]) hb0 (by omega)) hm_s3
  have hm186 : EvalMod 64 env M₀ t186 (0 * ((s3 : ℤ) / 2 * 2)) :=
    EvalMod.mulLo (t := { basic := .u, width := .w64 })
      (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht185]) (by omega) (by omega)) hm_s4
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  set c0 : ℤ := if hi then 64 + c0_lo else c0_lo
  have haddr_ev : evalInt env M₀ (if hi then summary.writes[13] else summary.writes[12]).addr =
      some ((pO + (b * signedBits .w64 st3 + c1 * signedBits .w64 st0 + h * signedBits .w64 st2 + c0) * 2) % 2 ^ 64) := by
    have hmod_eq := mod64_tma5_zero4_addr 2 (mO.base : ℤ) c0 c1 h b s0 s1 s2 s3
      (by have := htm.hs0m; omega) (by have := htm.hs1m; omega) (by have := htm.hs2m; omega)
    rw [hbase_eq, hs0_eq, hs1_eq, hs2_eq] at hmod_eq
    cases hi
    · have hm_c0 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 }) t177 (SymTerm.const 2)) (c0_lo * 2) :=
        EvalMod.mulLo (t := { basic := .u, width := .w64 })
          (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht177]) (by omega) (by omega))
          (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
      have hm_all : EvalMod 64 env M₀ summary.writes[12].addr _ :=
        EvalMod.add (t := { basic := .u, width := .w64 })
          (EvalMod.add (t := { basic := .u, width := .w64 })
            (EvalMod.add (t := { basic := .u, width := .w64 })
              (EvalMod.add (t := { basic := .u, width := .w64 })
                (EvalMod.add (t := { basic := .u, width := .w64 }) hm_base hm_c0) hm179) hm182) hm184) hm186
      unfold EvalMod at hm_all
      rw [hbase_eq, hs0_eq, hs1_eq, hs2_eq] at hm_all
      simp only [c0, ite_false] at hmod_eq ⊢
      rw [← hmod_eq]; exact hm_all
    · have hm_c0 : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 }) t204 (SymTerm.const 2)) ((64 + c0_lo) * 2) :=
        EvalMod.mulLo (t := { basic := .u, width := .w64 })
          (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht204]) (by omega) (by omega))
          (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega))
      have hm_all : EvalMod 64 env M₀ summary.writes[13].addr _ :=
        EvalMod.add (t := { basic := .u, width := .w64 })
          (EvalMod.add (t := { basic := .u, width := .w64 })
            (EvalMod.add (t := { basic := .u, width := .w64 })
              (EvalMod.add (t := { basic := .u, width := .w64 })
                (EvalMod.add (t := { basic := .u, width := .w64 }) hm_base hm_c0) hm179) hm182) hm184) hm186
      unfold EvalMod at hm_all
      rw [hbase_eq, hs0_eq, hs1_eq, hs2_eq] at hm_all
      simp only [c0, ite_true] at hmod_eq ⊢
      rw [← hmod_eq]; exact hm_all
  have hidx_ev : (if hi then summary.writes[13] else summary.writes[12]).elem.indicesAt env M₀ =
      some [b, 0, h, c1, c0] := by
    have h0_ev : evalInt env M₀ (.const 0) = some 0 := rfl
    have h183_i : evalInt env M₀ t183 = some b := by simp [evalInt, ht183]
    have h181_i : evalInt env M₀ t181 = some h := by simp [evalInt, ht181]
    have h178_i : evalInt env M₀ t178 = some c1 := by simp [evalInt, ht178]
    cases hi
    · have hsum : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t177 t188) = some c0_lo := by
        have hm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t177 t188) (c0_lo + 0) :=
          EvalMod.add (t := { basic := .s, width := .w64 })
            (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht177]) (by omega) (by omega))
            (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht188]) (by omega) (by omega))
        simpa using hm.to_evalInt (by omega) (by omega)
      simp [summary, ViewElem.indicesAt, h183_i, h181_i, h178_i, h0_ev, hsum, c0]
    · have hsum : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t204 t188) = some (64 + c0_lo) := by
        have hm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t204 t188) ((64 + c0_lo) + 0) :=
          EvalMod.add (t := { basic := .s, width := .w64 })
            (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht204]) (by omega) (by omega))
            (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht188]) (by omega) (by omega))
        simpa using hm.to_evalInt (by omega) (by omega)
      simp [summary, ViewElem.indicesAt, h183_i, h181_i, h178_i, h0_ev, hsum, c0]
  have hview_eq : (if hi then summary.writes[13] else summary.writes[12]).elem.view = 3 := by cases hi <;> rfl
  have hspan_eq : (if hi then summary.writes[13] else summary.writes[12]).span = 1 := by cases hi <;> rfl
  have hbytes_eq : (if hi then summary.writes[13] else summary.writes[12]).bytes = 2 := by cases hi <;> rfl
  rw [hview_eq, hspan_eq, hbytes_eq]
  refine ⟨_, rfl, _, rfl, [b, 0, h, c1, c0], hidx_ev, _, haddr_ev, by omega, rfl, Or.inl ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hsq_b : (sz.seqlen_q ⟨b.toNat, by omega⟩ : ℤ) = paramInt L 1608 .w32 := ctx.hseqq_eq ⟨b.toNat, by omega⟩
  have hns := ctx.hnsplits_1 ⟨b.toNat, by omega⟩
  have hc0_nn : 0 ≤ c0 := by cases hi <;> dsimp only [c0] <;> omega
  refine ⟨?_, ?_⟩
  · dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, bumpLast, add_zero, Spec.Shape.InShape]
    refine ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
  · intro e he_eq
    dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he_eq ⊢
    rcases e with ⟨eb, es, eh, ei, ee, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, bumpLast, add_zero, List.cons.injEq, and_true] at he_eq
    obtain ⟨heb, hes, heh, hei, hee⟩ := he_eq
    dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, cast_eq, Spec.Shape.getElem_eq_at,
      GetElem.getElem, Spec.Shape.at]
    simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq,
      Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    refine ⟨pO + ((eb.val : ℤ) * signedBits .w64 st3 + (ei.val : ℤ) * signedBits .w64 st0 + (eh.val : ℤ) * signedBits .w64 st2 + (ee.val : ℤ)) * 2,
      .float .bf16, .w16, eval_oaccum_place ctx hpO hst0 hst2 hst3, rfl, rfl, ?_, Or.inl trivial⟩
    rw [heb, heh, hei, hee]; simp

theorem writes_land : summary.IterBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  change Sizes at sz
  have ctx := extract_fwd_ctx hL hT hM hSp hpre
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
  have hlen : idx < 14 := hidx
  have hge34 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t34 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t34 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  have hge76 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t76 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t76 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  have hge108 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t108 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t108 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  have hge113 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t113 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t113 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  have hge138 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t138 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t138 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  have hge139 : ∀ (cid : Dim3) (t iter : Nat), InGrid L 384 cid t → HoldsIn (cutIter0Env cuts L cid t iter) M₀ t139 → 128 ≤ t := by
    intro cid t iter hg h; rw [HoldsIn, eval_t139 rfl hg.2.2.2] at h; split_ifs at h <;> simp at h; omega
  interval_cases idx
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge34
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge34
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge76
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge76
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge108
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge108
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge113
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge113
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge138
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge138
  · exact lse_write_lo_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge139
  · exact lse_write_hi_lands ctx hcuts rfl rfl rfl rfl rfl rfl rfl hge139
  · exact tma_o_write_lands ctx hcuts false
  · exact tma_o_write_lands ctx hcuts true

end WritesProofs

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
