import FA3.FlashAttnBwdSm90.e671f468a0.Internal.Structural.Core

/-! Disjointness and output-coverage proofs for `FA-3/FlashAttnBwdSm90` (`e671f468a0`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnBwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.e671f468a0.Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem dqAccumView_alloc_eq {L : Launch 𝕜} {sz : Sizes} :
    (dqAccumView (𝕜 := 𝕜) sz).allocation (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = none := rfl

private theorem nat_and_536870896_ow (x : ℕ) (hx : x < 256) :
    (x &&& 536870896 : ℕ) = (x / 16) * 16 := by
  have h : ∀ y : Fin 256, (y.val &&& 536870896 : ℕ) = (y.val / 16) * 16 := by decide
  exact h ⟨x, hx⟩

private theorem sz_grp_tid_ge128_ow {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t : ℕ}
    (ht_lt : t < 384) {iter box : ℕ} {grp : SymTerm}
    (hgrp : grp = t199 ∨ grp = t514 ∨ grp = t691 ∨ grp = t888 ∨ grp = t1105)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none iter none box) M₀ grp) :
    128 ≤ t := by
  set env := cutIterBoxEnv cuts L cid t none iter none box
  have h175 : HoldsIn env M₀ t195 := by
    rcases hgrp with rfl | rfl | rfl | rfl | rfl
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
  have hnot23 : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot t27) := (holdsIn_pbin_and_elim h175).2
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have ht19 : evalInt env M₀ t23 = some ((t : ℤ) / 32) := by
    have : evalInt env M₀ t23 = some (((t : ℤ) % 2 ^ 32) / 2 ^ 5) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht22 : evalInt env M₀ t26 = some (((t : ℤ) / 32) * 32) := by
    have : evalInt env M₀ t26 = some ((((t : ℤ) / 32) * 2 ^ 5) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have hshr : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) t26 (.const 7)) =
      some ((t : ℤ) / 128) := by
    have h := evalInt_shr_u_exact (w := .w32) (k := 7) (by decide) ht22 (by omega) (by simp only [Width.bits]; omega)
    simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; omega
  have ht23 : evalInt env M₀ t27 = some (if (t : ℤ) / 128 = 0 then 1 else 0) := by
    have hm := EvalMod.of_evalInt (w := 32) hshr (by omega) (by omega)
    simpa [t27, Cmp.eval] using evalInt_setp_s_range (c := .eq) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have hv := evalInt_pnot_ite ht23
  rw [holdsIn_ite_iff hv] at hnot23
  omega

private theorem sz_tid_eval_ow {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t iter box : ℕ}
    (ht_lo : 128 ≤ t) (ht_hi : t < 384) :
    let env := cutIterBoxEnv cuts L cid t none iter none box
    let r0 : ℤ := ((t : ℤ) - 128) / 16
    let col : ℤ := ((t : ℤ) - 128) % 16 * 8
    evalInt env M₀ t185 = some ((t : ℤ) - 128) ∧
    evalInt env M₀ t186 = some ((t : ℤ) - 128) ∧
    evalInt env M₀ t187 = some (r0 * 16) ∧
    evalInt env M₀ t188 = some col ∧
    evalInt env M₀ t189 = some r0 ∧
    evalInt env M₀ t201 = some col ∧
    evalInt env M₀ t251 = some col ∧
    evalInt env M₀ t209 = some r0 ∧
    evalInt env M₀ t213 = some col ∧
    evalInt env M₀ t238 = some (col + 4) := by
  intro env r0 col
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have ht166 : evalInt env M₀ t185 = some ((t : ℤ) - 128) := by
    have : evalInt env M₀ t185 = some (((t : ℤ) + 4294967168) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht167 : evalInt env M₀ t186 = some ((t : ℤ) - 128) := by
    have hs1 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t185 (.const 31)) = some 0 := by
      have h := evalInt_shr_s (w := .w32) (k := 31) (by decide)
        (EvalMod.of_evalInt (w := 32) ht166 (by omega) (by omega))
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      unfold EvalMod at h
      simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
    have hs2 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t185 (.const 31)) (.const 28)) = some 0 := by
      have h := evalInt_shr_u_exact (w := .w32) (k := 28) (by decide) hs1 (by omega) (by simp only [Width.bits]; omega)
      simp only [Nat.cast_ofNat] at h; rw [h]; congr 1
    have : evalInt env M₀ t186 = some (((t : ℤ) - 128 + 0) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht168 : evalInt env M₀ t187 = some (r0 * 16) := by
    rw [t187, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht167, evalVal_of_evalInt (evalInt_const env M₀ 536870896)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval,
      bitsOf, Width.bits, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    have hmod1 : ((t : ℤ) - 128) % 2 ^ 32 = ((t - 128 : ℕ) : ℤ) := by omega
    have hmod2 : (536870896 : ℤ) % 2 ^ 32 = (536870896 : ℕ) := rfl
    rw [hmod1, hmod2, Int.toNat_natCast, Int.toNat_natCast]
    have hand := nat_and_536870896_ow (t - 128) (by omega)
    rw [hand]; dsimp only [r0]; omega
  have ht169 : evalInt env M₀ t188 = some col := by
    have : evalInt env M₀ t188 = some (((((t : ℤ) - 128) - r0 * 16) % 2 ^ 32 * 2 ^ 3) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  have ht170 : evalInt env M₀ t189 = some r0 := by structural_eval_dag
  have hcol_rng : 0 ≤ col ∧ col < 128 := by dsimp only [col]; omega
  have hr0_rng : 0 ≤ r0 ∧ r0 < 16 := by dsimp only [r0]; omega
  have ht181 : evalInt env M₀ t201 = some col := by structural_eval_dag
  have ht229 : evalInt env M₀ t251 = some col := by structural_eval_dag
  have ht187 : evalInt env M₀ t209 = some r0 := by
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.s, width := Width.w32 }) t185 (.const 16)) = some r0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht166, evalVal_of_evalInt (evalInt_const env M₀ 16)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, ITy.read, IBin.eval,
        Width.bits, toSigned_w32_of_lt (by omega : (t : ℤ) - 128 < 2 ^ 31),
        toSigned_w32_of_lt (by omega : (16 : ℤ) < 2 ^ 31),
        show (16 : ℤ) ≠ 0 by omega, show (16 : ℤ) ≠ -1 by omega, and_false, or_self,
        ite_true, ite_false, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      dsimp only [r0]; omega
    exact evalInt_cvt_s32_s64_of_lt hdiv (by omega) (by omega)
  have ht191 : evalInt env M₀ t213 = some col := by
    have : evalInt env M₀ t213 = some (((((t : ℤ) * 8) - 1024) - (r0 * 16) * 8) % 2 ^ 64) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  have ht215 : evalInt env M₀ t238 = some (col + 4) := by
    have : evalInt env M₀ t238 = some (((((t : ℤ) * 8) - 1020) - (r0 * 16) * 8) % 2 ^ 64) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  exact ⟨ht166, ht167, ht168, ht169, ht170, ht181, ht229, ht187, ht191, ht215⟩

private theorem write_all_props :
    ∀ n (hn : n < summary.writes.length),
      (summary.writes[n].span = 1 ∧ (summary.writes[n].elem.view = 0 ∨ summary.writes[n].elem.view = 5) ∧ summary.writes[n].bytes = 4) ∨
      (summary.writes[n].span = 4 ∧ summary.writes[n].bytes = 8 ∧
        (summary.writes[n].elem.view = 3 ∨ summary.writes[n].elem.view = 4) ∧
        summary.writes[n].loop = none ∧ summary.writes[n].boxElems = none ∧
        ∃ (baseG grpG rowIdx : SymTerm) (isHi : Bool),
          summary.writes[n].guard = SymTerm.app2 (Fn2.pbin PBin.and) baseG grpG ∧
          (grpG = t199 ∨ grpG = t514 ∨ grpG = t691 ∨ grpG = t888 ∨ grpG = t1105) ∧
          (∃ g2, baseG = SymTerm.app2 (Fn2.pbin PBin.and) t184 g2) ∧
          summary.writes[n].elem.indices = [t40, rowIdx, t41, if isHi then t238 else t213] ∧
          (rowIdx = t210 ∨ rowIdx = t259 ∨ rowIdx = t290 ∨ rowIdx = t321 ∨
           rowIdx = t352 ∨ rowIdx = t383 ∨ rowIdx = t414 ∨ rowIdx = t445)) ∨
      (summary.writes[n].span = 1 ∧ summary.writes[n].bytes = 2 ∧
        (summary.writes[n].elem.view = 3 ∨ summary.writes[n].elem.view = 4) ∧
        summary.writes[n].loop = none ∧ summary.writes[n].boxElems = some 8192 ∧
        (∃ g2, summary.writes[n].guard = SymTerm.app2 (Fn2.pbin PBin.and) t1298 g2) ∧
        summary.writes[n].elem.indices[1]? = some t1317) := by
  intro n
  match n with
  | 0 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 1 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 2 => intro _; exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
  | 3 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 4 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 5 => intro _; exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
  | 6 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 7 => intro _; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | 8 => intro _; exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
  | 9 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t199, t210, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 10 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t199, t210, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 11 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t199, t259, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 12 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t199, t259, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 13 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t199, t290, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 14 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t199, t290, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 15 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t199, t321, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 16 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t199, t321, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 17 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t199, t352, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 18 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t199, t352, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 19 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t199, t383, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 20 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t199, t383, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 21 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t199, t414, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 22 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t199, t414, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 23 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t199, t445, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 24 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t199, t445, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 25 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t199, t210, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 26 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t199, t210, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 27 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t199, t259, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 28 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t199, t259, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 29 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t199, t290, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 30 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t199, t290, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 31 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t199, t321, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 32 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t199, t321, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 33 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t199, t352, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 34 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t199, t352, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 35 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t199, t383, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 36 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t199, t383, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 37 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t199, t414, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 38 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t199, t414, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 39 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t199, t445, false, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 40 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t199, t445, true, rfl, Or.inl rfl, ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 41 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t514, t210, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 42 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t514, t210, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 43 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t514, t259, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 44 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t514, t259, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 45 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t514, t290, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 46 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t514, t290, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 47 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t514, t321, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 48 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t514, t321, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 49 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t514, t352, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 50 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t514, t352, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 51 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t514, t383, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 52 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t514, t383, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 53 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t514, t414, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 54 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t514, t414, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 55 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t514, t445, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 56 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t514, t445, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 57 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t514, t210, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 58 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t514, t210, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 59 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t514, t259, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 60 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t514, t259, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 61 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t514, t290, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 62 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t514, t290, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 63 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t514, t321, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 64 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t514, t321, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 65 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t514, t352, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 66 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t514, t352, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 67 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t514, t383, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 68 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t514, t383, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 69 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t514, t414, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 70 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t514, t414, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 71 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t514, t445, false, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 72 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t514, t445, true, rfl, Or.inr (Or.inl rfl), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 73 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t691, t210, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 74 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t691, t210, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 75 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t691, t259, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 76 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t691, t259, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 77 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t691, t290, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 78 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t691, t290, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 79 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t691, t321, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 80 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t691, t321, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 81 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t691, t352, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 82 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t691, t352, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 83 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t691, t383, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 84 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t691, t383, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 85 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t691, t414, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 86 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t691, t414, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 87 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t691, t445, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 88 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t691, t445, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 89 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t691, t210, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 90 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t691, t210, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 91 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t691, t259, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 92 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t691, t259, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 93 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t691, t290, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 94 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t691, t290, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 95 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t691, t321, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 96 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t691, t321, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 97 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t691, t352, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 98 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t691, t352, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 99 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t691, t383, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 100 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t691, t383, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 101 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t691, t414, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 102 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t691, t414, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 103 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t691, t445, false, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 104 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t691, t445, true, rfl, Or.inr (Or.inr (Or.inl rfl)), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 105 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t888, t210, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 106 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t888, t210, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 107 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t888, t259, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 108 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t888, t259, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 109 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t888, t290, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 110 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t888, t290, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 111 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t888, t321, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 112 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t888, t321, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 113 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t888, t352, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 114 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t888, t352, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 115 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t888, t383, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 116 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t888, t383, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 117 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t888, t414, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 118 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t888, t414, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 119 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t888, t445, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 120 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t888, t445, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 121 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t888, t210, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 122 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t888, t210, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 123 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t888, t259, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 124 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t888, t259, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 125 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t888, t290, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 126 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t888, t290, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 127 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t888, t321, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 128 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t888, t321, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 129 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t888, t352, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 130 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t888, t352, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 131 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t888, t383, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 132 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t888, t383, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 133 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t888, t414, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 134 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t888, t414, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 135 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t888, t445, false, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 136 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t888, t445, true, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 137 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t1105, t210, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 138 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t194, t1105, t210, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 139 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t1105, t259, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 140 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t254, t1105, t259, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 141 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t1105, t290, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 142 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t285, t1105, t290, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 143 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t1105, t321, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 144 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t316, t1105, t321, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 145 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t1105, t352, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 146 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t347, t1105, t352, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 147 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t1105, t383, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 148 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t378, t1105, t383, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 149 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t1105, t414, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 150 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t409, t1105, t414, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 151 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t1105, t445, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 152 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl, rfl, rfl, t440, t1105, t445, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 153 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t1105, t210, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 154 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t471, t1105, t210, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inl (rfl)⟩)
  | 155 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t1105, t259, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 156 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t477, t1105, t259, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inl (rfl))⟩)
  | 157 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t1105, t290, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 158 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t482, t1105, t290, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inl (rfl)))⟩)
  | 159 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t1105, t321, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 160 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t487, t1105, t321, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inl (rfl))))⟩)
  | 161 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t1105, t352, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 162 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t492, t1105, t352, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))⟩)
  | 163 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t1105, t383, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 164 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t497, t1105, t383, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))⟩)
  | 165 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t1105, t414, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 166 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t502, t1105, t414, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))⟩)
  | 167 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t1105, t445, false, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 168 => intro _; exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, rfl, t507, t1105, t445, true, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨_, rfl⟩, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))⟩)
  | 169 => intro _; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩)
  | 170 => intro _; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩)
  | 171 => intro _; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩)
  | 172 => intro _; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩)
  | _ + 173 => intro hn; have hlen : summary.writes.length = 173 := rfl; omega
private theorem sz_idx_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {w : WriteEventSummary} {cid : Dim3} {t iter box : ℕ} {idx : List ℤ}
    (hgrid : InGrid L summary.ntid cid t)
    {baseG grpG rowIdx : SymTerm} {isHi : Bool}
    (hloop : w.loop = none) (hbox : w.boxElems = none)
    (hgd_eq : w.guard = SymTerm.app2 (Fn2.pbin PBin.and) baseG grpG)
    (hgrp : grpG = t199 ∨ grpG = t514 ∨ grpG = t691 ∨ grpG = t888 ∨ grpG = t1105)
    (hbase : ∃ g2, baseG = SymTerm.app2 (Fn2.pbin PBin.and) t184 g2)
    (hind : w.elem.indices = [t40, rowIdx, t41, if isHi then t238 else t213])
    (hrow : rowIdx = t210 ∨ rowIdx = t259 ∨ rowIdx = t290 ∨ rowIdx = t321 ∨
            rowIdx = t352 ∨ rowIdx = t383 ∨ rowIdx = t414 ∨ rowIdx = t445)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard)
    (hi : w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx) :
    ∃ b j g d nb, idx = [b, j, g, d] ∧ d % 4 = 0 ∧ j / 128 = nb ∧
      (sz.NM : ℤ) ≤ max 0 ((nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) := by
  rw [hloop, hbox] at hgd hi
  rw [hgd_eq] at hgd
  have ht_lt : t < 384 := by have := hgrid.2.2.2; rw [show summary.ntid = 384 from rfl] at this; omega
  have ht_lo : 128 ≤ t := sz_grp_tid_ge128_ow ht_lt hgrp (holdsIn_pbin_and_elim hgd).2
  have S := extract_lpt_sched C hL hgrid hcuts
  have E := eval_lpt_core (t := t) C S none iter none box
  obtain ⟨g2, rfl⟩ := hbase
  have hm_ge : (sz.NM : ℤ) ≤ max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) := by rw [← E.hmMin_eq]; exact E.ht184_imp (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
  obtain ⟨_, _, _, _, _, _, _, ht187, ht191, ht215⟩ := sz_tid_eval_ow (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) (iter := iter) (box := box) ht_lo ht_lt
  set env := cutIterBoxEnv cuts L cid t none iter none box
  set r0 : ℤ := ((t : ℤ) - 128) / 16
  set col : ℤ := ((t : ℤ) - 128) % 16 * 8
  have hr0_rng : 0 ≤ r0 ∧ r0 < 16 := by dsimp only [r0]; omega
  have hcol_rng : 0 ≤ col ∧ col < 128 := by dsimp only [col]; omega
  have ht207 := E.ht207; have ht208 := E.ht208; have hnb_eq := S.hnb_eq; have hnbRaw_rng := S.hnbRaw_rng
  have hnb_rng := S.hnb_rng
  have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hrow_ev : ∃ rOff : ℤ, 0 ≤ rOff ∧ rOff ≤ 112 ∧ evalInt env M₀ rowIdx = some (S.nb * 128 + r0 + rOff) := by
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t210 (S.nb * 128 + r0 + 0) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨16, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t259 (S.nb * 128 + r0 + 16) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨32, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t290 (S.nb * 128 + r0 + 32) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨48, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t321 (S.nb * 128 + r0 + 48) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨64, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t352 (S.nb * 128 + r0 + 64) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨80, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t383 (S.nb * 128 + r0 + 80) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨96, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t414 (S.nb * 128 + r0 + 96) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact ⟨112, by omega, by omega, by
        have hm : EvalMod 64 env M₀ t445 (S.nb * 128 + r0 + 112) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [hm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
  obtain ⟨rOff, hrOff0, hrOff_le, hrow_eq⟩ := hrow_ev
  unfold ViewElem.indicesAt at hi
  rw [hind] at hi
  cases isHi
  · simp only [Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, E.ht39, hrow_eq, E.ht40, ht191,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hi
    subst hi
    exact ⟨S.b, S.nb * 128 + r0 + rOff, S.h, col, S.nb, rfl, by dsimp only [col]; omega, by omega, hm_ge⟩
  · simp only [ite_true, List.mapM_cons, List.mapM_nil, E.ht39, hrow_eq, E.ht40, ht215,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hi
    subst hi
    exact ⟨S.b, S.nb * 128 + r0 + rOff, S.h, col + 4, S.nb, rfl, by dsimp only [col]; omega, by omega, hm_ge⟩

private theorem tma_idx_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {w : WriteEventSummary} {cid : Dim3} {t iter box : ℕ} {idx : List ℤ}
    (hgrid : InGrid L summary.ntid cid t) (hbox_in : InBox w.boxElems box)
    (hloop : w.loop = none) (hbox : w.boxElems = some 8192)
    (hgd_eq : ∃ g2, w.guard = SymTerm.app2 (Fn2.pbin PBin.and) t1298 g2)
    (hi1 : w.elem.indices[1]? = some t1317)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard)
    (hi : w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx) :
    ∃ j nb, idx[1]? = some j ∧ j / 128 = nb ∧
      max 0 ((nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) < (sz.NM : ℤ) := by
  rw [hloop, hbox] at hgd hi; rw [hbox] at hbox_in
  have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox_in; omega
  obtain ⟨g2, hg2⟩ := hgd_eq; rw [hg2] at hgd
  have S := extract_lpt_sched C hL hgrid hcuts
  have E := eval_lpt_core (t := t) C S none iter (some 8192) box
  have hm_lt : max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) < (sz.NM : ℤ) := by rw [← E.hmMin_eq]; exact E.ht183_imp (holdsIn_pbin_and_elim hgd).1
  set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
  have ht194 := E.ht194
  have hnb_rng := S.hnb_rng; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have ht1173 : evalInt env M₀ t1317 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
  unfold ViewElem.indicesAt at hi
  cases hl : w.elem.indices with
  | nil => rw [hl] at hi1; cases hi1
  | cons a rest =>
    cases rest with
    | nil => rw [hl] at hi1; cases hi1
    | cons b rest' =>
      rw [hl] at hi1 hi
      change some b = some t1317 at hi1
      injection hi1 with hi1
      subst hi1
      simp only [List.mapM_cons, ht1173, Option.bind_eq_bind] at hi
      cases ha : evalInt env M₀ a with
      | none => simp [ha] at hi
      | some va =>
        simp only [ha, Option.bind_some] at hi
        cases hr : rest'.mapM (evalInt env M₀) with
        | none => simp [hr] at hi
        | some vr =>
          simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at hi
          subst hi
          exact ⟨S.nb * 128 + (box : ℤ) / 64 % 128, S.nb, rfl, by omega, hm_lt⟩

theorem one_writer : summary.IterBoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.iterBoxOneWriter_of_elems_pre (memSpec (𝕜 := 𝕜)) ?_ ?_
  · intro n₁ n₂ h₁ h₂ _hle L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho hview
      cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
    change Sizes at sz
    have C := extract_bwd_ctx hL hT hM hSp hpre
    have hp1 := write_all_props n₁ h₁
    have hp2 := write_all_props n₂ h₂
    rcases hp1 with ⟨hs1, hv1, hby1⟩ | ⟨hs1, hby1, hv1, hl1, hbx1, bG1, gG1, rI1, isHi1, hgd1, hgrp1, hba1, hind1, hrow1⟩ | ⟨hs1, hby1, hv1, hl1, hbx1, hgd1, hi1'⟩
    · rcases hp2 with ⟨hs2, hv2, hby2⟩ | ⟨hs2, hby2, hv2, _⟩ | ⟨hs2, hby2, hv2, _⟩
      · have hk10 : k₁ = 0 := by omega
        have hk20 : k₂ = 0 := by omega
        subst hk10; subst hk20
        rw [bumpLast_zero, bumpLast_zero] at he
        exact ⟨he.symm, hs2.trans hs1.symm, hby2.trans hby1.symm⟩
      · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
      · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
    · rcases hp2 with ⟨hs2, hv2, hby2⟩ | ⟨hs2, hby2, hv2, hl2, hbx2, bG2, gG2, rI2, isHi2, hgd2, hgrp2, hba2, hind2, hrow2⟩ | ⟨hs2, hby2, hv2, hl2, hbx2, hgd2, hi2'⟩
      · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
      · obtain ⟨b1, j1, g1, d1, nb1, rfl, hd1, _, _⟩ := sz_idx_facts C hL hcuts hg hl1 hbx1 hgd1 hgrp1 hba1 hind1 hrow1 hg₁ hi₁
        obtain ⟨b2, j2, g2, d2, nb2, rfl, hd2, _, _⟩ := sz_idx_facts C hL hcuts hg' hl2 hbx2 hgd2 hgrp2 hba2 hind2 hrow2 hg₂ hi₂
        change [b1, j1, g1, d1 + (k₁ : ℤ)] = [b2, j2, g2, d2 + (k₂ : ℤ)] at he
        simp only [List.cons.injEq, and_true] at he
        have hb_eq : b1 = b2 := he.1; have hj_eq : j1 = j2 := he.2.1; have hg_eq : g1 = g2 := he.2.2.1; have hd_eq : d1 + (k₁ : ℤ) = d2 + (k₂ : ℤ) := he.2.2.2
        have hd_same : d1 = d2 := by omega
        subst hb_eq; subst hj_eq; subst hg_eq; subst hd_same
        exact ⟨rfl, hs2.trans hs1.symm, hby2.trans hby1.symm⟩
      · obtain ⟨b1, j1, g1, d1, nb1, rfl, _, hnb1, hm1⟩ := sz_idx_facts C hL hcuts hg hl1 hbx1 hgd1 hgrp1 hba1 hind1 hrow1 hg₁ hi₁
        obtain ⟨j2, nb2, hj2, hnb2, hm2⟩ := tma_idx_facts C hL hcuts hg' hb₂ hl2 hbx2 hgd2 hi2' hg₂ hi₂
        have hk20 : k₂ = 0 := by omega
        subst hk20; rw [bumpLast_zero] at he
        have hbl : bumpLast [b1, j1, g1, d1] k₁ = [b1, j1, g1, d1 + (k₁ : ℤ)] := rfl
        rw [hbl] at he
        rw [← he] at hj2
        change some j1 = some j2 at hj2
        injection hj2 with hj2
        subst hj2
        have hnb_eq : nb1 = nb2 := by omega
        subst hnb_eq; omega
    · rcases hp2 with ⟨hs2, hv2, hby2⟩ | ⟨hs2, hby2, hv2, hl2, hbx2, bG2, gG2, rI2, isHi2, hgd2, hgrp2, hba2, hind2, hrow2⟩ | ⟨hs2, hby2, hv2, hl2, hbx2, hgd2, hi2'⟩
      · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
      · obtain ⟨j1, nb1, hj1, hnb1, hm1⟩ := tma_idx_facts C hL hcuts hg hb₁ hl1 hbx1 hgd1 hi1' hg₁ hi₁
        obtain ⟨b2, j2, g2, d2, nb2, rfl, _, hnb2, hm2⟩ := sz_idx_facts C hL hcuts hg' hl2 hbx2 hgd2 hgrp2 hba2 hind2 hrow2 hg₂ hi₂
        have hk10 : k₁ = 0 := by omega
        subst hk10; rw [bumpLast_zero] at he
        have hbl : bumpLast [b2, j2, g2, d2] k₂ = [b2, j2, g2, d2 + (k₂ : ℤ)] := rfl
        rw [hbl] at he
        rw [he] at hj1
        change some j2 = some j1 at hj1
        injection hj1 with hj1
        subst hj1
        have hnb_eq : nb1 = nb2 := by omega
        subst hnb_eq; omega
      · have hk10 : k₁ = 0 := by omega
        have hk20 : k₂ = 0 := by omega
        subst hk10; subst hk20
        rw [bumpLast_zero, bumpLast_zero] at he
        exact ⟨he.symm, hs2.trans hs1.symm, hby2.trans hby1.symm⟩
  · intro n₁ n₂ h₁ h₂ _hle L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts hplaced layout hlay o₁ ho₁ o₂ ho₂
      cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
    change Sizes at sz
    have C := extract_bwd_ctx hL hT hM hSp hpre
    have hwl := hplaced.2.2.2
    have hnoBuf_of_view : ∀ {v : ℕ} {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))},
        (v = 5 ∨ v = 4 ∨ v = 3) → layout.outputs[v]? = some o → o.hasBuffer binding params L = false := by
      intro v o hv ho
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
      rcases Option.some.inj hlay with rfl
      rcases hv with rfl | rfl | rfl <;>
        simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_zero, List.getElem?_cons_succ] at ho <;>
        rcases Option.some.inj ho with rfl <;>
        simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance,
          Spec.TensorLayout.of, Spec.TensorLayout.buffer, Spec.TensorLayout.allocation, String.reduceAppend, reduceBindingIsSome]
    have hp1 := write_all_props n₁ h₁
    have hp2 := write_all_props n₂ h₂
    rcases hp1 with ⟨_, hv1, hb1_4⟩ | ⟨_, _, hv1, _⟩ | ⟨_, _, hv1, _⟩
    · rcases hp2 with ⟨_, hv2, hb2_4⟩ | ⟨_, _, hv2, _⟩ | ⟨_, _, hv2, _⟩
      · have hmod4 : ∀ {n : ℕ} (hn_len : n < summary.writes.length),
            summary.writes[n].elem.view = 0 → summary.writes[n].bytes = 4 →
            ∀ {c' t' it' bx' a'},
              InGrid L summary.ntid c' t' →
              LoopSummary.InIteration summary.writes[n].loop (cutThreadEnv cuts L c' t') M₀ it' →
              InBox summary.writes[n].boxElems bx' →
              HoldsIn (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].guard →
              evalInt (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].addr = some a' →
              0 ≤ a' ∧ a' % 4 = paramInt L 64 .w64 % 4 := by
          intro n hn_len hview0 hbytes c' t' it' bx' a' hgr' hit' hbx' hgd' ha'
          obtain ⟨_, hl⟩ := hwl summary.writes[n] (List.getElem_mem hn_len) c' t' hgr'
          obtain ⟨o', ho', fl', hfl', _, _, s', hs', hsp', _, hcase⟩ := hl it' hit' bx' hbx' hgd' layout hlay
          rw [ha', Option.some.injEq] at hs'; subst hs'
          rw [hview0] at ho'
          have ho0 : layout.outputs[0]? = some (dqAccumView (𝕜 := 𝕜) sz) := bwd_layout_outputs_0_eq hlay
          have ho'_eq : dqAccumView (𝕜 := 𝕜) sz = o' := Option.some.inj (ho0.symm.trans ho')
          subst ho'_eq
          rcases hcase with hsh | ⟨_, hpd⟩
          · obtain ⟨e, he⟩ := (hsh 0 hsp').1.exists_toInts
            obtain ⟨p, tar, wt, hev, hwt, _, hsa, _⟩ := (hsh 0 hsp').2 e he
            have hcell : (dqAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e p wt :=
              ⟨fl', hfl', tar, hev, hwt⟩
            obtain ⟨eb, eh, ei, ed, _, hp_eq⟩ := dqAccumView_cellAt_eq C hcell
            simp only [Nat.cast_zero, zero_mul, sub_zero] at hsa
            rw [hsa, hp_eq]
            exact ⟨Int.emod_nonneg _ (by positivity), by omega⟩
          · obtain ⟨_, p, wt, hbc, _, hsa, _, _⟩ := hpd 0 hsp'
            simp only [Nat.cast_zero, zero_mul, sub_zero] at hsa
            rcases hbc with ⟨name, hname, base, tar, hsrc, hwt, dims, _, coords, _, hp_eq⟩ | ⟨_, _, _, halloc, _⟩
            · rw [dqAccumView_buffer_eq, Option.some.injEq] at hname; subst hname
              dsimp only [MemSpec.of, memSpec] at hsrc
              have hbase := dq_accum_srcVar C
              rw [hbase, Option.some.injEq] at hsrc; injection hsrc with hb_eq htar_eq; subst hb_eq; subst htar_eq
              simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt; subst hwt
              rw [hsa, hp_eq]; simp only [Width.bytes]
              exact ⟨Int.emod_nonneg _ (by positivity), by omega⟩
            · rw [dqAccumView_alloc_eq] at halloc; cases halloc
        rcases hv1 with hv1 | hv1
        · rcases hv2 with hv2 | hv2
          · obtain ⟨ha1_nn, ha1_m4⟩ := hmod4 h₁ hv1 hb1_4 hg hit₁ hb₁ hg₁ ha₁
            obtain ⟨ha2_nn, ha2_m4⟩ := hmod4 h₂ hv2 hb2_4 hg' hit₂ hb₂ hg₂ ha₂
            rw [hb1_4, hb2_4] at hmeet ⊢
            exact ⟨aligned4_overlap_eq ha1_nn ha2_nn ha1_m4 ha2_m4 hmeet, rfl⟩
          · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₂)) ho₂ (hnoBuf_of_view (Or.inl hv2) ho₂) hg' hit₂ hb₂ hg₂ hi₂ hpad₂)
        · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₁)) ho₁ (hnoBuf_of_view (Or.inl hv1) ho₁) hg hit₁ hb₁ hg₁ hi₁ hpad₁)
      · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₂)) ho₂ (hnoBuf_of_view (Or.inr hv2.symm) ho₂) hg' hit₂ hb₂ hg₂ hi₂ hpad₂)
      · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₂)) ho₂ (hnoBuf_of_view (Or.inr hv2.symm) ho₂) hg' hit₂ hb₂ hg₂ hi₂ hpad₂)
    · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₁)) ho₁ (hnoBuf_of_view (Or.inr hv1.symm) ho₁) hg hit₁ hb₁ hg₁ hi₁ hpad₁)
    · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₁)) ho₁ (hnoBuf_of_view (Or.inr hv1.symm) ho₁) hg hit₁ hb₁ hg₁ hi₁ hpad₁)

private theorem isAtomicAccumView_0 : summary.isAtomicAccumView 0 = true := by
  unfold StructuralSummary.isAtomicAccumView
  dsimp only [summary, StructuralSummary.writes, List.filter, WriteEventSummary.elem, ViewElem.view,
    WriteEventSummary.atomic, beq_iff_eq, List.isEmpty, List.all]
  rfl

private theorem lpt_scheduler_inv {B H NN L2m L2M q L2r b h nb : ℤ}
    (hB : 0 < B) (hH : 0 < H) (hNN : 0 < NN)
    (hL2m : 1 ≤ L2m) (hL2M : L2M = L2m * NN)
    (hq : q = (H * B) / L2m)
    (hL2r : L2r = if (H * B) % L2m = 0 then 1 else (H * B) % L2m)
    (hb : 0 ≤ b ∧ b < B) (hh : 0 ≤ h ∧ h < H) (hnb : 0 ≤ nb ∧ nb < NN) :
    ∃ x : ℤ, 0 ≤ x ∧ x < NN * H * B ∧
      let sec := x / L2M
      let rem := x % L2M
      let d := if sec < q then L2m else L2r
      rem / d = nb ∧ (sec * L2m + rem % d) / H = b ∧ (sec * L2m + rem % d) % H = h := by
  set bh : ℤ := b * H + h
  have hbh_nn : 0 ≤ bh := by nlinarith
  have hbh_lt : bh < H * B := by nlinarith
  set sec0 : ℤ := bh / L2m
  set r0 : ℤ := bh % L2m
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg bh (by omega)
  have hr0_lt : r0 < L2m := Int.emod_lt_of_pos bh (by omega)
  have hsec0_nn : 0 ≤ sec0 := Int.ediv_nonneg hbh_nn (by omega)
  have hsec0_le : sec0 ≤ q := by rw [hq]; exact Int.ediv_le_ediv (by omega) (by omega)
  have hbh_dec : sec0 * L2m + r0 = bh := by
    have := Int.mul_ediv_add_emod bh L2m; linarith
  have hHB_dec : q * L2m + (H * B) % L2m = H * B := by
    rw [hq]; have := Int.mul_ediv_add_emod (H * B) L2m; linarith
  have hL2M_pos : 0 < L2M := by rw [hL2M]; nlinarith
  set d0 : ℤ := if sec0 < q then L2m else L2r
  have hd0_pos : 0 < d0 := by
    dsimp only [d0]; split_ifs with hlt
    · omega
    · rw [hL2r]; split_ifs
      · omega
      · have := Int.emod_nonneg (H * B) (by omega : L2m ≠ 0); omega
  have hr0_lt_d0 : r0 < d0 := by
    dsimp only [d0]; split_ifs with hlt
    · exact hr0_lt
    · have hsec_eq : sec0 = q := by omega
      have hm_pos : 0 < (H * B) % L2m := by nlinarith
      rw [hL2r, if_neg (by omega)]; nlinarith
  have hd0_le : d0 ≤ L2m := by
    dsimp only [d0]; split_ifs
    · omega
    · rw [hL2r]; split_ifs
      · omega
      · have := Int.emod_lt_of_pos (H * B) (by omega : 0 < L2m); omega
  set rem0 : ℤ := nb * d0 + r0
  have hrem0_nn : 0 ≤ rem0 := by nlinarith
  have hrem0_lt_nd : rem0 < NN * d0 := by nlinarith
  have hrem0_lt : rem0 < L2M := by rw [hL2M]; nlinarith
  set x : ℤ := sec0 * L2M + rem0
  have hx_nn : 0 ≤ x := by nlinarith
  have hx_lt : x < NN * H * B := by
    dsimp only [x]
    by_cases hlt : sec0 < q
    · have : (sec0 + 1) * L2M ≤ q * L2M := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hq_le : q * L2m ≤ H * B := by rw [hq]; have := Int.mul_ediv_add_emod (H * B) L2m; have := Int.emod_nonneg (H * B) (by omega : L2m ≠ 0); nlinarith
      have : q * L2M ≤ H * B * NN := by rw [hL2M]; nlinarith
      nlinarith
    · have hsec_eq : sec0 = q := by omega
      have hm_pos : 0 < (H * B) % L2m := by nlinarith
      have hd0_eq : d0 = (H * B) % L2m := by dsimp only [d0]; rw [if_neg hlt, hL2r, if_neg (by omega)]
      rw [hsec_eq, hL2M]; nlinarith
  have hx_div : x / L2M = sec0 := by
    dsimp only [x]; rw [mul_comm sec0 L2M, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hrem0_nn hrem0_lt]; omega
  have hx_mod : x % L2M = rem0 := by
    dsimp only [x]; rw [mul_comm sec0 L2M, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrem0_nn hrem0_lt]
  have hr_div : rem0 / d0 = nb := by
    dsimp only [rem0]; rw [mul_comm nb d0, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hr0_nn hr0_lt_d0]; omega
  have hr_mod : rem0 % d0 = r0 := by
    dsimp only [rem0]; rw [mul_comm nb d0, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0_nn hr0_lt_d0]
  have hbh_b : bh / H = b := by
    dsimp only [bh]; rw [mul_comm b H, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hh.1 hh.2]; omega
  have hbh_h : bh % H = h := by
    dsimp only [bh]; rw [mul_comm b H, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hh.1 hh.2]
  exact ⟨x, hx_nn, hx_lt, by dsimp only; rw [hx_div, hx_mod]; exact ⟨hr_div, by rw [hr_mod, hbh_dec, hbh_b], by rw [hr_mod, hbh_dec, hbh_h]⟩⟩

private theorem sz_grp_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t : ℕ}
    (ht_lo : 128 ≤ t) (ht_hi : t < 384) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    (t < 160 → evalInt env M₀ t199 = some 1) ∧
    (160 ≤ t → t < 256 → evalInt env M₀ t514 = some 1) ∧
    (256 ≤ t → t < 288 → evalInt env M₀ t691 = some 1) ∧
    (288 ≤ t → t < 352 → evalInt env M₀ t888 = some 1) ∧
    (352 ≤ t → evalInt env M₀ t1105 = some 1) := by
  intro env
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have ht19 : evalInt env M₀ t23 = some ((t : ℤ) / 32) := by
    have : evalInt env M₀ t23 = some (((t : ℤ) % 2 ^ 32) / 2 ^ 5) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht22 : evalInt env M₀ t26 = some (((t : ℤ) / 32) * 32) := by
    have : evalInt env M₀ t26 = some ((((t : ℤ) / 32) * 2 ^ 5) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht19_ne0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) t23 (.const 0)) = some 1 := by
    have hm := EvalMod.of_evalInt (w := 32) ht19 (by omega) (by omega)
    simpa [Cmp.eval, show (t : ℤ) / 32 ≠ 0 by omega] using evalInt_setp_s_range (c := .ne) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have ht19_eq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t23 (.const 0)) = some 0 := by
    have hm := EvalMod.of_evalInt (w := 32) ht19 (by omega) (by omega)
    simpa [Cmp.eval, show ¬ ((t : ℤ) / 32 = 0) by omega] using evalInt_setp_s_range (c := .eq) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have ht17_ex : ∃ v17 : ℤ, evalInt env M₀ t21 = some v17 ∧ (v17 = 0 ∨ v17 = 1) := by
    have hand : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (.var .tid) (.const 31)) = some ((t : ℤ) % 32) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt htid, evalVal_of_evalInt (evalInt_const env M₀ 31)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      have h1 : (t : ℤ) % 2 ^ 32 = (t : ℕ) := by omega
      have h2 : (31 : ℤ) % 2 ^ 32 = (31 : ℕ) := rfl
      rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
      have ha : (t &&& 31 : ℕ) = t % 32 := Nat.and_two_pow_sub_one_eq_mod t 5
      rw [ha]; omega
    have hcm : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (.var .tid) (.const 31)) (.const 0)) =
        some (if (t : ℤ) % 32 = 0 then 1 else 0) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hand, evalVal_of_evalInt (evalInt_const env M₀ 0)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      simp only [decide_eq_true_eq]
    by_cases h0 : (t : ℤ) % 32 = 0
    · rw [if_pos h0] at hcm; exact ⟨1, evalInt_selp_true hcm (evalInt_const env M₀ 1), Or.inr rfl⟩
    · rw [if_neg h0] at hcm; exact ⟨0, evalInt_selp_false hcm (evalInt_const env M₀ 0), Or.inl rfl⟩
  obtain ⟨v17, ht17, hv17⟩ := ht17_ex
  have ht20 : evalInt env M₀ t24 = some 0 := by
    have hne : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) t21 (.const 0)) = some (if v17 ≠ 0 then 1 else 0) := by
      have hm := EvalMod.of_evalInt (w := 32) ht17 (by rcases hv17 with rfl | rfl <;> omega) (by rcases hv17 with rfl | rfl <;> omega)
      simpa [Cmp.eval] using evalInt_setp_s_range (c := .ne) (w := .w32) hm (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
        (by simp [Width.bits]; rcases hv17 with rfl | rfl <;> omega) (by simp [Width.bits]; rcases hv17 with rfl | rfl <;> omega) (by simp [Width.bits]) (by simp [Width.bits])
    rw [t24]
    have h := evalInt_pbin_and hne ht19_eq0
    rw [h]; congr 1; rcases hv17 with rfl | rfl <;> rfl
  have ht21 : evalInt env M₀ t25 = some 1 := by
    have hnot : evalInt env M₀ (SymTerm.app1 Fn1.pnot t24) = some 1 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht20]; rfl
    exact evalInt_pbin_and_one hnot ht19_ne0
  have ht23 : evalInt env M₀ t27 = some 0 := by
    have hshr : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) t26 (.const 7)) = some ((t : ℤ) / 128) := by
      have h := evalInt_shr_u_exact (w := .w32) (k := 7) (by decide) ht22 (by omega) (by simp only [Width.bits]; omega)
      simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; omega
    have hm := EvalMod.of_evalInt (w := 32) hshr (by omega) (by omega)
    simpa [t27, Cmp.eval, show ¬ ((t : ℤ) / 128 = 0) by omega] using evalInt_setp_s_range (c := .eq) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have ht175 : evalInt env M₀ t195 = some 1 := by
    have hnot : evalInt env M₀ (SymTerm.app1 Fn1.pnot t27) = some 1 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht23]; rfl
    exact evalInt_pbin_and_one ht21 hnot
  have ht24 : evalInt env M₀ t28 = some (((t : ℤ) / 32) % 4) := by
    rw [t28, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht19, evalVal_of_evalInt (evalInt_const env M₀ 3)]
    simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    have h1 : (t : ℤ) / 32 % 2 ^ 32 = ((t / 32 : ℕ) : ℤ) := by omega
    have h2 : (3 : ℤ) % 2 ^ 32 = (3 : ℕ) := rfl
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    have ha : (t / 32 &&& 3 : ℕ) = (t / 32) % 4 := Nat.and_two_pow_sub_one_eq_mod (t / 32) 2
    rw [ha]; omega
  have ht176 : evalInt env M₀ t196 = some (if ((t : ℤ) / 32) % 4 ≠ 0 then 1 else 0) := by
    have hm := EvalMod.of_evalInt (w := 32) ht24 (by omega) (by omega)
    simpa [t196, Cmp.eval] using evalInt_setp_s_range (c := .ne) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have ht178 : evalInt env M₀ t198 = some ((t : ℤ) / 128 + 9) := by
    have : evalInt env M₀ t198 = some ((((t : ℤ) % 2 ^ 32) / 2 ^ 7 + 9) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht505 : evalInt env M₀ t513 = some ((t : ℤ) / 128) := by
    have : evalInt env M₀ t513 = some (((t : ℤ) % 2 ^ 32) / 128 % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h160
    have h176_0 : evalInt env M₀ t196 = some 0 := by rw [ht176]; simp [show ¬ (((t : ℤ) / 32) % 4 ≠ 0) by omega]
    have h177 : evalInt env M₀ t197 = some 1 := evalInt_pbin_and_one ht175 (by rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h176_0]; rfl)
    have heq10 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 }) t198 (.const 10)) = some 1 := by
      have hm := EvalMod.of_evalInt (w := 64) ht178 (by omega) (by omega)
      have h10 : (t : ℤ) / 128 + 9 = 10 := by omega
      rw [h10] at hm
      simpa using evalInt_setp_eq_mod (bas := .b) (w := .w64) hm (EvalMod.const 64 env M₀ (z := 10) (by omega) (by omega)) (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    exact evalInt_pbin_and_one h177 heq10
  · intro h160 h256
    have h176_1 : evalInt env M₀ t196 = some 1 := by rw [ht176]; simp [show ((t : ℤ) / 32) % 4 ≠ 0 by omega]
    have h504 : evalInt env M₀ t512 = some 1 := evalInt_pbin_and_one ht175 h176_1
    have heq1 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 }) t513 (.const 1)) = some 1 := by
      have hm := EvalMod.of_evalInt (w := 64) ht505 (by omega) (by omega)
      have h1 : (t : ℤ) / 128 = 1 := by omega
      rw [h1] at hm
      simpa using evalInt_setp_eq_mod (bas := .b) (w := .w64) hm (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega)) (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    exact evalInt_pbin_and_one h504 heq1
  · intro h256 h288
    have h176_0 : evalInt env M₀ t196 = some 0 := by rw [ht176]; simp [show ¬ (((t : ℤ) / 32) % 4 ≠ 0) by omega]
    have h177 : evalInt env M₀ t197 = some 1 := evalInt_pbin_and_one ht175 (by rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h176_0]; rfl)
    have heq11 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 }) t198 (.const 11)) = some 1 := by
      have hm := EvalMod.of_evalInt (w := 64) ht178 (by omega) (by omega)
      have h11 : (t : ℤ) / 128 + 9 = 11 := by omega
      rw [h11] at hm
      simpa using evalInt_setp_eq_mod (bas := .b) (w := .w64) hm (EvalMod.const 64 env M₀ (z := 11) (by omega) (by omega)) (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    exact evalInt_pbin_and_one h177 heq11
  · intro h288 h352
    have h176_1 : evalInt env M₀ t196 = some 1 := by rw [ht176]; simp [show ((t : ℤ) / 32) % 4 ≠ 0 by omega]
    have h504 : evalInt env M₀ t512 = some 1 := evalInt_pbin_and_one ht175 h176_1
    have heq2 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 }) t513 (.const 2)) = some 1 := by
      have hm := EvalMod.of_evalInt (w := 64) ht505 (by omega) (by omega)
      have h2 : (t : ℤ) / 128 = 2 := by omega
      rw [h2] at hm
      simpa using evalInt_setp_eq_mod (bas := .b) (w := .w64) hm (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega)) (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    have h804 : evalInt env M₀ t884 = some 1 := evalInt_pbin_and_one h504 heq2
    have h805 : evalInt env M₀ t885 = some (((t : ℤ) / 32) * 32 - 128) := by
      have : evalInt env M₀ t885 = some ((((t : ℤ) / 32) * 32 + 4294967168) % 2 ^ 32) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h806 : evalInt env M₀ t886 = some (((t : ℤ) / 32) * 32 - 128) := by
      have hs1 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t885 (.const 31)) = some 0 := by
        have h := evalInt_shr_s (w := .w32) (k := 31) (by decide)
          (EvalMod.of_evalInt (w := 32) h805 (by omega) (by omega))
          (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        unfold EvalMod at h; simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
      have hs2 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t885 (.const 31)) (.const 27)) = some 0 := by
        have h := evalInt_shr_u_exact (w := .w32) (k := 27) (by decide) hs1 (by omega) (by simp only [Width.bits]; omega)
        simp only [Nat.cast_ofNat] at h; rw [h]; congr 1
      have : evalInt env M₀ t886 = some ((((t : ℤ) / 32) * 32 - 128 + 0) % 2 ^ 32) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hshr5 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t886 (.const 5)) = some ((t : ℤ) / 32 - 4) := by
      have h := evalInt_shr_s (w := .w32) (k := 5) (by decide)
        (EvalMod.of_evalInt (w := 32) h806 (by omega) (by omega))
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      unfold EvalMod at h; simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
    have h807 : evalInt env M₀ t887 = some 1 := by
      have hm := EvalMod.of_evalInt (w := 32) hshr5 (by omega) (by omega)
      simpa [t887, Cmp.eval, show (t : ℤ) / 32 - 4 ≠ 7 by omega] using evalInt_setp_s_range (c := .ne) (w := .w32) hm
        (EvalMod.const 32 env M₀ (z := 7) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    exact evalInt_pbin_and_one h804 h807
  · intro h352
    have h176_1 : evalInt env M₀ t196 = some 1 := by rw [ht176]; simp [show ((t : ℤ) / 32) % 4 ≠ 0 by omega]
    have h504 : evalInt env M₀ t512 = some 1 := evalInt_pbin_and_one ht175 h176_1
    have heq2 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 }) t513 (.const 2)) = some 1 := by
      have hm := EvalMod.of_evalInt (w := 64) ht505 (by omega) (by omega)
      have h2 : (t : ℤ) / 128 = 2 := by omega
      rw [h2] at hm
      simpa using evalInt_setp_eq_mod (bas := .b) (w := .w64) hm (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega)) (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    have h804 : evalInt env M₀ t884 = some 1 := evalInt_pbin_and_one h504 heq2
    have h805 : evalInt env M₀ t885 = some (((t : ℤ) / 32) * 32 - 128) := by
      have : evalInt env M₀ t885 = some ((((t : ℤ) / 32) * 32 + 4294967168) % 2 ^ 32) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h806 : evalInt env M₀ t886 = some (((t : ℤ) / 32) * 32 - 128) := by
      have hs1 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t885 (.const 31)) = some 0 := by
        have h := evalInt_shr_s (w := .w32) (k := 31) (by decide)
          (EvalMod.of_evalInt (w := 32) h805 (by omega) (by omega))
          (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        unfold EvalMod at h; simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
      have hs2 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t885 (.const 31)) (.const 27)) = some 0 := by
        have h := evalInt_shr_u_exact (w := .w32) (k := 27) (by decide) hs1 (by omega) (by simp only [Width.bits]; omega)
        simp only [Nat.cast_ofNat] at h; rw [h]; congr 1
      have : evalInt env M₀ t886 = some ((((t : ℤ) / 32) * 32 - 128 + 0) % 2 ^ 32) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hshr5 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t886 (.const 5)) = some ((t : ℤ) / 32 - 4) := by
      have h := evalInt_shr_s (w := .w32) (k := 5) (by decide)
        (EvalMod.of_evalInt (w := 32) h806 (by omega) (by omega))
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      unfold EvalMod at h; simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
    have h807 : evalInt env M₀ t887 = some 0 := by
      have hm := EvalMod.of_evalInt (w := 32) hshr5 (by omega) (by omega)
      simpa [t887, Cmp.eval, show ¬ ((t : ℤ) / 32 - 4 ≠ 7) by omega] using evalInt_setp_s_range (c := .ne) (w := .w32) hm
        (EvalMod.const 32 env M₀ (z := 7) (by omega) (by omega)) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    have hnot : evalInt env M₀ (SymTerm.app1 Fn1.pnot t887) = some 1 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h807]; rfl
    exact evalInt_pbin_and_one h804 hnot

private def szGrp (g : Fin 5) : SymTerm :=
  match g with | ⟨0, _⟩ => t199 | ⟨1, _⟩ => t514 | ⟨2, _⟩ => t691 | ⟨3, _⟩ => t888 | ⟨4, _⟩ => t1105

private def szBaseG (isV : Bool) (r : Fin 8) : SymTerm :=
  match isV, r with
  | false, ⟨0, _⟩ => t194 | false, ⟨1, _⟩ => t254 | false, ⟨2, _⟩ => t285 | false, ⟨3, _⟩ => t316
  | false, ⟨4, _⟩ => t347 | false, ⟨5, _⟩ => t378 | false, ⟨6, _⟩ => t409 | false, ⟨7, _⟩ => t440
  | true,  ⟨0, _⟩ => t471 | true,  ⟨1, _⟩ => t477 | true,  ⟨2, _⟩ => t482 | true,  ⟨3, _⟩ => t487
  | true,  ⟨4, _⟩ => t492 | true,  ⟨5, _⟩ => t497 | true,  ⟨6, _⟩ => t502 | true,  ⟨7, _⟩ => t507

private def szRowIdx (r : Fin 8) : SymTerm :=
  match r with | ⟨0, _⟩ => t210 | ⟨1, _⟩ => t259 | ⟨2, _⟩ => t290 | ⟨3, _⟩ => t321
               | ⟨4, _⟩ => t352 | ⟨5, _⟩ => t383 | ⟨6, _⟩ => t414 | ⟨7, _⟩ => t445

private theorem sz_mem_writes (g : Fin 5) (isV : Bool) (r : Fin 8) (isHi : Bool) :
    ∃ w ∈ summary.writes,
      w.elem.view = (if isV then 4 else 3) ∧
      w.loop = none ∧ w.boxElems = none ∧ w.span = 4 ∧
      w.guard = SymTerm.app2 (Fn2.pbin PBin.and) (szBaseG isV r) (szGrp g) ∧
      w.elem.indices = [t40, szRowIdx r, t41, if isHi then t238 else t213] := by
  match g, isV, r, isHi with
  | ⟨0, _⟩, false, ⟨0, _⟩, false => exact ⟨summary.writes[9], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨0, _⟩, true => exact ⟨summary.writes[10], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨1, _⟩, false => exact ⟨summary.writes[11], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨1, _⟩, true => exact ⟨summary.writes[12], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨2, _⟩, false => exact ⟨summary.writes[13], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨2, _⟩, true => exact ⟨summary.writes[14], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨3, _⟩, false => exact ⟨summary.writes[15], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨3, _⟩, true => exact ⟨summary.writes[16], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨4, _⟩, false => exact ⟨summary.writes[17], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨4, _⟩, true => exact ⟨summary.writes[18], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨5, _⟩, false => exact ⟨summary.writes[19], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨5, _⟩, true => exact ⟨summary.writes[20], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨6, _⟩, false => exact ⟨summary.writes[21], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨6, _⟩, true => exact ⟨summary.writes[22], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨7, _⟩, false => exact ⟨summary.writes[23], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, false, ⟨7, _⟩, true => exact ⟨summary.writes[24], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨0, _⟩, false => exact ⟨summary.writes[25], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨0, _⟩, true => exact ⟨summary.writes[26], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨1, _⟩, false => exact ⟨summary.writes[27], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨1, _⟩, true => exact ⟨summary.writes[28], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨2, _⟩, false => exact ⟨summary.writes[29], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨2, _⟩, true => exact ⟨summary.writes[30], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨3, _⟩, false => exact ⟨summary.writes[31], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨3, _⟩, true => exact ⟨summary.writes[32], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨4, _⟩, false => exact ⟨summary.writes[33], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨4, _⟩, true => exact ⟨summary.writes[34], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨5, _⟩, false => exact ⟨summary.writes[35], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨5, _⟩, true => exact ⟨summary.writes[36], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨6, _⟩, false => exact ⟨summary.writes[37], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨6, _⟩, true => exact ⟨summary.writes[38], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨7, _⟩, false => exact ⟨summary.writes[39], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨0, _⟩, true, ⟨7, _⟩, true => exact ⟨summary.writes[40], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨0, _⟩, false => exact ⟨summary.writes[41], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨0, _⟩, true => exact ⟨summary.writes[42], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨1, _⟩, false => exact ⟨summary.writes[43], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨1, _⟩, true => exact ⟨summary.writes[44], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨2, _⟩, false => exact ⟨summary.writes[45], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨2, _⟩, true => exact ⟨summary.writes[46], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨3, _⟩, false => exact ⟨summary.writes[47], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨3, _⟩, true => exact ⟨summary.writes[48], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨4, _⟩, false => exact ⟨summary.writes[49], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨4, _⟩, true => exact ⟨summary.writes[50], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨5, _⟩, false => exact ⟨summary.writes[51], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨5, _⟩, true => exact ⟨summary.writes[52], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨6, _⟩, false => exact ⟨summary.writes[53], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨6, _⟩, true => exact ⟨summary.writes[54], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨7, _⟩, false => exact ⟨summary.writes[55], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, false, ⟨7, _⟩, true => exact ⟨summary.writes[56], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨0, _⟩, false => exact ⟨summary.writes[57], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨0, _⟩, true => exact ⟨summary.writes[58], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨1, _⟩, false => exact ⟨summary.writes[59], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨1, _⟩, true => exact ⟨summary.writes[60], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨2, _⟩, false => exact ⟨summary.writes[61], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨2, _⟩, true => exact ⟨summary.writes[62], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨3, _⟩, false => exact ⟨summary.writes[63], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨3, _⟩, true => exact ⟨summary.writes[64], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨4, _⟩, false => exact ⟨summary.writes[65], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨4, _⟩, true => exact ⟨summary.writes[66], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨5, _⟩, false => exact ⟨summary.writes[67], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨5, _⟩, true => exact ⟨summary.writes[68], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨6, _⟩, false => exact ⟨summary.writes[69], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨6, _⟩, true => exact ⟨summary.writes[70], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨7, _⟩, false => exact ⟨summary.writes[71], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, true, ⟨7, _⟩, true => exact ⟨summary.writes[72], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨0, _⟩, false => exact ⟨summary.writes[73], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨0, _⟩, true => exact ⟨summary.writes[74], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨1, _⟩, false => exact ⟨summary.writes[75], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨1, _⟩, true => exact ⟨summary.writes[76], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨2, _⟩, false => exact ⟨summary.writes[77], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨2, _⟩, true => exact ⟨summary.writes[78], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨3, _⟩, false => exact ⟨summary.writes[79], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨3, _⟩, true => exact ⟨summary.writes[80], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨4, _⟩, false => exact ⟨summary.writes[81], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨4, _⟩, true => exact ⟨summary.writes[82], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨5, _⟩, false => exact ⟨summary.writes[83], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨5, _⟩, true => exact ⟨summary.writes[84], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨6, _⟩, false => exact ⟨summary.writes[85], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨6, _⟩, true => exact ⟨summary.writes[86], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨7, _⟩, false => exact ⟨summary.writes[87], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, false, ⟨7, _⟩, true => exact ⟨summary.writes[88], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨0, _⟩, false => exact ⟨summary.writes[89], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨0, _⟩, true => exact ⟨summary.writes[90], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨1, _⟩, false => exact ⟨summary.writes[91], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨1, _⟩, true => exact ⟨summary.writes[92], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨2, _⟩, false => exact ⟨summary.writes[93], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨2, _⟩, true => exact ⟨summary.writes[94], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨3, _⟩, false => exact ⟨summary.writes[95], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨3, _⟩, true => exact ⟨summary.writes[96], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨4, _⟩, false => exact ⟨summary.writes[97], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨4, _⟩, true => exact ⟨summary.writes[98], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨5, _⟩, false => exact ⟨summary.writes[99], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨5, _⟩, true => exact ⟨summary.writes[100], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨6, _⟩, false => exact ⟨summary.writes[101], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨6, _⟩, true => exact ⟨summary.writes[102], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨7, _⟩, false => exact ⟨summary.writes[103], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩, true, ⟨7, _⟩, true => exact ⟨summary.writes[104], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨0, _⟩, false => exact ⟨summary.writes[105], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨0, _⟩, true => exact ⟨summary.writes[106], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨1, _⟩, false => exact ⟨summary.writes[107], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨1, _⟩, true => exact ⟨summary.writes[108], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨2, _⟩, false => exact ⟨summary.writes[109], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨2, _⟩, true => exact ⟨summary.writes[110], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨3, _⟩, false => exact ⟨summary.writes[111], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨3, _⟩, true => exact ⟨summary.writes[112], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨4, _⟩, false => exact ⟨summary.writes[113], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨4, _⟩, true => exact ⟨summary.writes[114], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨5, _⟩, false => exact ⟨summary.writes[115], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨5, _⟩, true => exact ⟨summary.writes[116], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨6, _⟩, false => exact ⟨summary.writes[117], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨6, _⟩, true => exact ⟨summary.writes[118], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨7, _⟩, false => exact ⟨summary.writes[119], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, false, ⟨7, _⟩, true => exact ⟨summary.writes[120], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨0, _⟩, false => exact ⟨summary.writes[121], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨0, _⟩, true => exact ⟨summary.writes[122], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨1, _⟩, false => exact ⟨summary.writes[123], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨1, _⟩, true => exact ⟨summary.writes[124], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨2, _⟩, false => exact ⟨summary.writes[125], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨2, _⟩, true => exact ⟨summary.writes[126], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨3, _⟩, false => exact ⟨summary.writes[127], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨3, _⟩, true => exact ⟨summary.writes[128], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨4, _⟩, false => exact ⟨summary.writes[129], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨4, _⟩, true => exact ⟨summary.writes[130], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨5, _⟩, false => exact ⟨summary.writes[131], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨5, _⟩, true => exact ⟨summary.writes[132], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨6, _⟩, false => exact ⟨summary.writes[133], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨6, _⟩, true => exact ⟨summary.writes[134], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨7, _⟩, false => exact ⟨summary.writes[135], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨3, _⟩, true, ⟨7, _⟩, true => exact ⟨summary.writes[136], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨0, _⟩, false => exact ⟨summary.writes[137], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨0, _⟩, true => exact ⟨summary.writes[138], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨1, _⟩, false => exact ⟨summary.writes[139], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨1, _⟩, true => exact ⟨summary.writes[140], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨2, _⟩, false => exact ⟨summary.writes[141], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨2, _⟩, true => exact ⟨summary.writes[142], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨3, _⟩, false => exact ⟨summary.writes[143], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨3, _⟩, true => exact ⟨summary.writes[144], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨4, _⟩, false => exact ⟨summary.writes[145], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨4, _⟩, true => exact ⟨summary.writes[146], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨5, _⟩, false => exact ⟨summary.writes[147], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨5, _⟩, true => exact ⟨summary.writes[148], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨6, _⟩, false => exact ⟨summary.writes[149], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨6, _⟩, true => exact ⟨summary.writes[150], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨7, _⟩, false => exact ⟨summary.writes[151], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, false, ⟨7, _⟩, true => exact ⟨summary.writes[152], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨0, _⟩, false => exact ⟨summary.writes[153], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨0, _⟩, true => exact ⟨summary.writes[154], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨1, _⟩, false => exact ⟨summary.writes[155], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨1, _⟩, true => exact ⟨summary.writes[156], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨2, _⟩, false => exact ⟨summary.writes[157], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨2, _⟩, true => exact ⟨summary.writes[158], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨3, _⟩, false => exact ⟨summary.writes[159], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨3, _⟩, true => exact ⟨summary.writes[160], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨4, _⟩, false => exact ⟨summary.writes[161], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨4, _⟩, true => exact ⟨summary.writes[162], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨5, _⟩, false => exact ⟨summary.writes[163], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨5, _⟩, true => exact ⟨summary.writes[164], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨6, _⟩, false => exact ⟨summary.writes[165], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨6, _⟩, true => exact ⟨summary.writes[166], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨7, _⟩, false => exact ⟨summary.writes[167], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ⟨4, _⟩, true, ⟨7, _⟩, true => exact ⟨summary.writes[168], List.getElem_mem (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sz_elem_covered {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    (isV : Bool) {eb ej eg ed : ℕ}
    (heb : eb < sz.B) (hej : ej < sz.seqlen_k ⟨0, C.hB_pos⟩) (heg : eg < sz.Hk)
    (hed : ed < if isV then sz.Dv else sz.D)
    {cid : Dim3} (hgrid_c : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (hS : ∀ t (ht : t < 384), let S := extract_lpt_sched C hL ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht⟩ hcuts; S.nb = (ej : ℤ) / 128 ∧ S.b = (eb : ℤ) ∧ S.h = (eg : ℤ))
    (hm_ge : (sz.NM : ℤ) ≤ max 0 (((ej : ℤ) / 128 * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)) :
    ∃ w ∈ summary.writes, w.elem.view = (if isV then 4 else 3) ∧
      ∃ cid' t iter box,
        InGrid L summary.ntid cid' t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀ w.guard ∧
        runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span < w.span ∧
        (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀).map
          (bumpLast · (runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span)) = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
  have hD_le := C.hD_le; have hDv_le := C.hDv_le; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hed128 : ed < 128 := by cases isV <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hed <;> omega
  set t : ℕ := 128 + ((ej % 128) % 16) * 16 + ed / 8
  have ht_lo : 128 ≤ t := by dsimp only [t]; omega
  have ht_hi : t < 384 := by dsimp only [t]; omega
  have hgrid : InGrid L summary.ntid cid t := ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht_hi⟩
  set g : Fin 5 := if t < 160 then ⟨0, by decide⟩ else if t < 256 then ⟨1, by decide⟩ else if t < 288 then ⟨2, by decide⟩ else if t < 352 then ⟨3, by decide⟩ else ⟨4, by decide⟩
  set r : Fin 8 := ⟨(ej % 128) / 16, by omega⟩
  set isHi : Bool := decide (4 ≤ ed % 8)
  obtain ⟨w, hw_mem, hw_view, hw_loop, hw_box, hw_span, hw_gd, hw_ind⟩ := sz_mem_writes g isV r isHi
  refine ⟨w, hw_mem, hw_view, cid, t, 0, 0, hgrid, by rw [hw_loop]; rfl, by rw [hw_box]; rfl, ?_, by rw [hw_span]; simp [runPos]; omega, ?_⟩
  · rw [hw_loop, hw_box, hw_gd]
    set env := cutIterBoxEnv cuts L cid t none 0 none 0
    have hgrp_h : evalInt env M₀ (szGrp g) = some 1 := by
      have hgs := sz_grp_holds (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) ht_lo ht_hi
      dsimp only [g, szGrp]
      split_ifs with h1 h2 h3 h4
      · exact hgs.1 h1
      · exact hgs.2.1 (by omega) h2
      · exact hgs.2.2.1 (by omega) h3
      · exact hgs.2.2.2.1 (by omega) h4
      · exact hgs.2.2.2.2 (by omega)
    set S := extract_lpt_sched C hL hgrid hcuts
    obtain ⟨hSnb, hSb, hSh⟩ := hS t ht_hi
    change S.nb = (ej : ℤ) / 128 at hSnb
    change S.b = (eb : ℤ) at hSb
    change S.h = (eg : ℤ) at hSh
    have E := eval_lpt_core (t := t) C S none 0 none 0
    have hm_ge' : (sz.NM : ℤ) ≤ E.mMin := by rw [E.hmMin_eq, hSnb]; exact hm_ge
    have ht165 : evalInt env M₀ t184 = some 1 := by
      have ht13 := E.ht15_ev
      rw [if_pos hm_ge'] at ht13
      have h164 : evalInt env M₀ t183 = some 1 := evalInt_selp_true ht13 (evalInt_const env M₀ 1)
      exact evalInt_pbin_and_one E.ht3 h164
    obtain ⟨_, _, _, ht169, ht170, _, ht229, _, _, _⟩ := sz_tid_eval_ow (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) (iter := 0) (box := 0) ht_lo ht_hi
    set r0 : ℤ := ((t : ℤ) - 128) / 16
    set col : ℤ := ((t : ℤ) - 128) % 16 * 8
    have hr0_eq : r0 = ((ej % 128) % 16 : ℕ) := by dsimp only [r0, t]; omega
    have hcol_eq : col = ((ed / 8 : ℕ) : ℤ) * 8 := by dsimp only [col, t]; omega
    have hp1096 : evalInt env M₀ (.var (.param 1096 .w32)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1096, C.hp1096_eq]
    have hp1100 : evalInt env M₀ (.var (.param 1100 .w32)) = some (sz.D : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1148 : evalInt env M₀ (.var (.param 1148 .w32)) = some (sz.Dv : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1148, C.hp1148_eq]
    have ht194 := E.ht194
    have hnb_rng := S.hnb_rng
    have ht171 : evalInt env M₀ t191 = some (S.nb * 128) := by structural_eval_dag
    have ht172 : evalInt env M₀ t192 = some ((sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) := by
      have := S.hnb_rng
      have : evalInt env M₀ t192 = some (((sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) % 2 ^ 32) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hbase_h : evalInt env M₀ (szBaseG isV r) = some 1 := by
      have hmk : ∀ {gCol gRow : SymTerm},
          evalInt env M₀ gCol = some 0 → evalInt env M₀ gRow = some 0 →
          evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.and) t184 (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) gCol gRow))) = some 1 := by
        intro gCol gRow hc hr'
        have hor : evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.or) gCol gRow) = some 0 := by
          rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hc, evalVal_of_evalInt hr']; rfl
        have hnt : evalInt env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) gCol gRow)) = some 1 := by
          rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hor]; rfl
        exact evalInt_pbin_and_one ht165 hnt
      have hrow_ge0 : ∀ (k : ℤ), 0 ≤ k → k ≤ 112 → r0 + k < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 →
          (if k = 0 then evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t189 t192)
           else evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 })
             (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const k)) t192)) = some 0 := by
        intro k hk0 hk112 hlt
        split_ifs with hk
        · subst hk
          have hm1 := EvalMod.of_evalInt (w := 32) ht170 (by omega) (by omega)
          have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
          simpa [Cmp.eval, show ¬ (r0 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) by omega] using
            evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2 (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        · have hadd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const k)) = some (r0 + k) := by
            have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const k)) = some ((r0 + k) % 2 ^ 32) := by structural_eval_dag
            rw [this]; congr 1; omega
          have hm1 := EvalMod.of_evalInt (w := 32) hadd (by omega) (by omega)
          have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
          simpa [Cmp.eval, show ¬ (r0 + k ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) by omega] using
            evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2 (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      cases isV
      · simp only [Bool.false_eq_true, ite_false] at hed
        have hc0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t188 (.var (.param 1100 .w32))) = some 0 := by
          have hm1 := EvalMod.of_evalInt (w := 32) ht169 (by omega) (by omega)
          have hm2 := EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)
          simpa [Cmp.eval, show ¬ (col ≥ (sz.D : ℤ)) by omega] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2 (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        have hc1 : evalInt env M₀ t252 = some 0 := by
          have hm1 := EvalMod.of_evalInt (w := 32) ht229 (by omega) (by omega)
          have hm2 := EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)
          simpa [t252, Cmp.eval, show ¬ (col ≥ (sz.D : ℤ)) by omega] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2 (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        set rv : ℕ := (ej % 128) / 16
        have hrv_lt : rv < 8 := by omega
        have hr_eq : r = ⟨rv, hrv_lt⟩ := rfl
        rw [hr_eq]
        interval_cases hrv_v : rv
        · exact hmk hc0 (by have h := hrow_ge0 0 (by omega) (by omega) (by omega); simp only [ite_true] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 16 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 32 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 48 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 64 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 80 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 96 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 112 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
      · simp only [ite_true] at hed
        have hc1 : evalInt env M₀ t470 = some 0 := by
          have hm1 := EvalMod.of_evalInt (w := 32) ht229 (by omega) (by omega)
          have hm2 := EvalMod.of_evalInt (w := 32) hp1148 (by omega) (by omega)
          simpa [t470, Cmp.eval, show ¬ (col ≥ (sz.Dv : ℤ)) by omega] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2 (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        set rv : ℕ := (ej % 128) / 16
        have hrv_lt : rv < 8 := by omega
        have hr_eq : r = ⟨rv, hrv_lt⟩ := rfl
        rw [hr_eq]
        interval_cases hrv_v : rv
        · exact hmk hc1 (by have h := hrow_ge0 0 (by omega) (by omega) (by omega); simp only [ite_true] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 16 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 32 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 48 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 64 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 80 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 96 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
        · exact hmk hc1 (by have h := hrow_ge0 112 (by omega) (by omega) (by omega); rw [if_neg (by omega)] at h; exact h)
    exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hbase_h hgrp_h)).mpr rfl
  · rw [hw_loop, hw_box, hw_span]
    set env := cutIterBoxEnv cuts L cid t none 0 none 0
    set S := extract_lpt_sched C hL hgrid hcuts
    obtain ⟨hSnb, hSb, hSh⟩ := hS t ht_hi
    change S.nb = (ej : ℤ) / 128 at hSnb
    change S.b = (eb : ℤ) at hSb
    change S.h = (eg : ℤ) at hSh
    have E := eval_lpt_core (t := t) C S none 0 none 0
    obtain ⟨_, _, _, _, _, _, _, ht187, ht191, ht215⟩ := sz_tid_eval_ow (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) (iter := 0) (box := 0) ht_lo ht_hi
    set r0 : ℤ := ((t : ℤ) - 128) / 16
    set col : ℤ := ((t : ℤ) - 128) % 16 * 8
    have hr0_eq : r0 = ((ej % 128) % 16 : ℕ) := by dsimp only [r0, t]; omega
    have hcol_eq : col = ((ed / 8 : ℕ) : ℤ) * 8 := by dsimp only [col, t]; omega
    have ht207 := E.ht207; have ht208 := E.ht208; have hnb_eq := S.hnb_eq; have hnbRaw_rng := S.hnbRaw_rng
    have hnb_rng := S.hnb_rng
    have hr0_rng : 0 ≤ r0 ∧ r0 < 16 := by dsimp only [r0]; omega
    have hrow_ev : evalInt env M₀ (szRowIdx r) = some (ej : ℤ) := by
      set rv : ℕ := (ej % 128) / 16
      have hrv_lt : rv < 8 := by omega
      have hr_eq : r = ⟨rv, hrv_lt⟩ := rfl
      rw [hr_eq]
      interval_cases hrv_v : rv
      · have hm : EvalMod 64 env M₀ t210 (S.nb * 128 + r0 + 0) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t259 (S.nb * 128 + r0 + 16) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t290 (S.nb * 128 + r0 + 32) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t321 (S.nb * 128 + r0 + 48) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t352 (S.nb * 128 + r0 + 64) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t383 (S.nb * 128 + r0 + 80) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t414 (S.nb * 128 + r0 + 96) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : EvalMod 64 env M₀ t445 (S.nb * 128 + r0 + 112) := by
          structural_eval_dag; try (rw [hnb_eq]; ring)
        unfold EvalMod at hm; rw [szRowIdx, hm]; congr 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hidx_at : w.elem.indicesAt env M₀ = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), if isHi then col + 4 else col] := by
      unfold ViewElem.indicesAt; rw [hw_ind]
      have h36 : evalInt env M₀ t40 = some (eb : ℤ) := by rw [E.ht39, hSb]
      have h37 : evalInt env M₀ t41 = some (eg : ℤ) := by rw [E.ht40, hSh]
      change evalInt env M₀ t213 = some col at ht191
      change evalInt env M₀ t238 = some (col + 4) at ht215
      by_cases hhi : isHi = true
      · simp only [hhi, ite_true, List.mapM_cons, List.mapM_nil, h36, hrow_ev, h37, ht215,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · simp only [hhi, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, h36, hrow_ev, h37, ht191,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [hidx_at, Option.map_some, Option.some.injEq]
    have hrp : runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] 4 = ed % 4 := by
      change ((ed : ℤ) % (4 : ℕ)).toNat = ed % 4; omega
    rw [hrp]
    change [(eb : ℤ), (ej : ℤ), (eg : ℤ), (if isHi then col + 4 else col) + ((ed % 4 : ℕ) : ℤ)] = [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)]
    congr 1; congr 1; congr 1; congr 1
    dsimp only [isHi]; by_cases h4 : 4 ≤ ed % 8 <;> simp [h4] <;> omega

private theorem tma_elem_covered {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    (isV : Bool) {m : TensorMap} {s0 s1 s2 : ℕ}
    (htf : TMap4Facts L (if isV then 1408 else 1216) (if isV then sz.Dv else sz.D) (sz.seqlen_k ⟨0, C.hB_pos⟩) sz.Hk sz.B m s0 s1 s2)
    {eb ej eg ed : ℕ}
    (heb : eb < sz.B) (hej : ej < sz.seqlen_k ⟨0, C.hB_pos⟩) (heg : eg < sz.Hk)
    (hed : ed < if isV then sz.Dv else sz.D)
    {cid : Dim3} (hgrid : InGrid L summary.ntid cid 352)
    (hS : let S := extract_lpt_sched C hL hgrid hcuts; S.nb = (ej : ℤ) / 128 ∧ S.b = (eb : ℤ) ∧ S.h = (eg : ℤ))
    (hm_lt : max 0 (((ej : ℤ) / 128 * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) < (sz.NM : ℤ)) :
    ∃ w ∈ summary.writes, w.elem.view = (if isV then 4 else 3) ∧
      ∃ cid' t iter box,
        InGrid L summary.ntid cid' t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀ w.guard ∧
        runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span < w.span ∧
        (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀).map
          (bumpLast · (runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span)) = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
  have hD_le := C.hD_le; have hDv_le := C.hDv_le; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  set S := extract_lpt_sched C hL hgrid hcuts
  obtain ⟨hSnb, hSb, hSh⟩ := hS
  have mk_tma : ∀ (w_idx : ℕ) (hw_lt : w_idx < summary.writes.length) (g1 g2 dTerm : SymTerm) (box : ℕ),
      box < 8192 →
      summary.writes[w_idx].elem.view = (if isV then 4 else 3) →
      summary.writes[w_idx].loop = none → summary.writes[w_idx].boxElems = some 8192 →
      summary.writes[w_idx].span = 1 →
      summary.writes[w_idx].guard = SymTerm.app2 (Fn2.pbin PBin.and) t1298 (SymTerm.app2 (Fn2.pbin PBin.and) g1 g2) →
      summary.writes[w_idx].elem.indices = [t1322, t1317, t1319, dTerm] →
      evalInt (cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box) M₀ dTerm = some (ed : ℤ) →
      (box : ℤ) / 64 % 128 = (ej : ℤ) % 128 →
      evalInt (cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box) M₀ (SymTerm.app2 (Fn2.pbin PBin.and) g1 g2) = some 1 →
      ∃ w ∈ summary.writes, w.elem.view = (if isV then 4 else 3) ∧
        ∃ cid' t iter bx,
          InGrid L summary.ntid cid' t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t) M₀ iter ∧
          InBox w.boxElems bx ∧
          HoldsIn (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems bx) M₀ w.guard ∧
          runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems bx) M₀).map
            (bumpLast · (runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span)) = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
    intro w_idx hw_lt g1 g2 dTerm box hbx hvw hlp hbx_eq hsp hgd_eq hind hd_ev hbx_j hg12
    refine ⟨summary.writes[w_idx], List.getElem_mem hw_lt, hvw, cid, 352, 0, box, hgrid,
      by rw [hlp]; rfl, by rw [hbx_eq]; exact hbx, ?_, by rw [hsp]; simp [runPos], ?_⟩
    · rw [hlp, hbx_eq, hgd_eq]
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have hm_lt' : E.mMin < (sz.NM : ℤ) := by rw [E.hmMin_eq, hSnb]; exact hm_lt
      have ht13 := E.ht15_ev
      rw [if_neg (by omega)] at ht13
      have h164 : evalInt (cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box) M₀ t183 = some 0 :=
        evalInt_selp_false ht13 (evalInt_const _ M₀ 0)
      have h1154 : evalInt (cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box) M₀ t1298 = some 1 :=
        evalInt_pbin_and_one E.ht3 (by rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h164]; rfl)
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one h1154 hg12)).mpr rfl
    · rw [hlp, hbx_eq, hsp]
      set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32
      have ht1173 : evalInt env M₀ t1317 = some (ej : ℤ) := by
        have : evalInt env M₀ t1317 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht1175 : evalInt env M₀ t1319 = some (eg : ℤ) := by
        have : evalInt env M₀ t1319 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSh]
      have ht1178 : evalInt env M₀ t1322 = some (eb : ℤ) := by
        have : evalInt env M₀ t1322 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSb]
      have hidx : summary.writes[w_idx].elem.indicesAt env M₀ = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
        unfold ViewElem.indicesAt; rw [hind]
        simp only [List.mapM_cons, List.mapM_nil, ht1178, ht1173, ht1175, hd_ev, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      simp only [runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, hidx, Option.map_some, bumpLast_zero]
  cases isV
  · simp only [Bool.false_eq_true, ite_false] at htf hed ⊢
    by_cases hd64 : ed < 64
    · set box := (ej % 128) * 64 + ed
      have hbx : box < 8192 := by dsimp only [box]; omega
      set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32
      have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have ht1155 : evalInt env M₀ t1299 = some (ed : ℤ) := by
        have : evalInt env M₀ t1299 = some ((box : ℤ) % 64) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1159 : evalInt env M₀ t1303 = some (ej : ℤ) := by
        have : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1164 : evalInt env M₀ t1308 = some (eg : ℤ) := by
        have : evalInt env M₀ t1308 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSh]
      have ht1168 : evalInt env M₀ t1312 = some (eb : ℤ) := by
        have : evalInt env M₀ t1312 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSb]
      exact mk_tma 171 (by decide) t1355 t1356 t1315 box hbx rfl rfl rfl rfl rfl rfl
        (by structural_eval_dag) (by dsimp only [box]; omega)
        (by show evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.and) t1355 t1356) = some 1
            structural_eval_dag
            simp only [Cmp.eval,
              decide_eq_true (by omega : (0 : ℤ) ≤ ed), decide_eq_true (by omega : (ed : ℤ) < sz.D),
              decide_eq_true (by omega : (0 : ℤ) ≤ ej), decide_eq_true (by omega : (ej : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
              decide_eq_true (by omega : (0 : ℤ) ≤ eg), decide_eq_true (by omega : (eg : ℤ) < sz.Hk),
              decide_eq_true (by omega : (0 : ℤ) ≤ eb), decide_eq_true (by omega : (eb : ℤ) < sz.B),
              if_true, beq_self_eq_true, Bool.and_self])
    · set box := (ej % 128) * 64 + (ed - 64)
      have hbx : box < 8192 := by dsimp only [box]; omega
      set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32
      have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have ht1193 : evalInt env M₀ t1340 = some (ed : ℤ) := by
        have : evalInt env M₀ t1340 = some (64 + (box : ℤ) % 64) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1159 : evalInt env M₀ t1303 = some (ej : ℤ) := by
        have : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1164 : evalInt env M₀ t1308 = some (eg : ℤ) := by
        have : evalInt env M₀ t1308 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSh]
      have ht1168 : evalInt env M₀ t1312 = some (eb : ℤ) := by
        have : evalInt env M₀ t1312 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSb]
      exact mk_tma 172 (by decide) t1361 t1356 t1343 box hbx rfl rfl rfl rfl rfl rfl
        (by structural_eval_dag) (by dsimp only [box]; omega)
        (by show evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.and) t1361 t1356) = some 1
            structural_eval_dag
            simp only [Cmp.eval,
              decide_eq_true (by omega : (0 : ℤ) ≤ ed), decide_eq_true (by omega : (ed : ℤ) < sz.D),
              decide_eq_true (by omega : (0 : ℤ) ≤ ej), decide_eq_true (by omega : (ej : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
              decide_eq_true (by omega : (0 : ℤ) ≤ eg), decide_eq_true (by omega : (eg : ℤ) < sz.Hk),
              decide_eq_true (by omega : (0 : ℤ) ≤ eb), decide_eq_true (by omega : (eb : ℤ) < sz.B),
              if_true, beq_self_eq_true, Bool.and_self])
  · simp only [ite_true] at htf hed ⊢
    by_cases hd64 : ed < 64
    · set box := (ej % 128) * 64 + ed
      have hbx : box < 8192 := by dsimp only [box]; omega
      set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32
      have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have ht1155 : evalInt env M₀ t1299 = some (ed : ℤ) := by
        have : evalInt env M₀ t1299 = some ((box : ℤ) % 64) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1159 : evalInt env M₀ t1303 = some (ej : ℤ) := by
        have : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1164 : evalInt env M₀ t1308 = some (eg : ℤ) := by
        have : evalInt env M₀ t1308 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSh]
      have ht1168 : evalInt env M₀ t1312 = some (eb : ℤ) := by
        have : evalInt env M₀ t1312 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSb]
      exact mk_tma 169 (by decide) t1311 t1314 t1315 box hbx rfl rfl rfl rfl rfl rfl
        (by structural_eval_dag) (by dsimp only [box]; omega)
        (by show evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.and) t1311 t1314) = some 1
            structural_eval_dag
            simp only [Cmp.eval,
              decide_eq_true (by omega : (0 : ℤ) ≤ ed), decide_eq_true (by omega : (ed : ℤ) < sz.Dv),
              decide_eq_true (by omega : (0 : ℤ) ≤ ej), decide_eq_true (by omega : (ej : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
              decide_eq_true (by omega : (0 : ℤ) ≤ eg), decide_eq_true (by omega : (eg : ℤ) < sz.Hk),
              decide_eq_true (by omega : (0 : ℤ) ≤ eb), decide_eq_true (by omega : (eb : ℤ) < sz.B),
              if_true, beq_self_eq_true, Bool.and_self])
    · set box := (ej % 128) * 64 + (ed - 64)
      have hbx : box < 8192 := by dsimp only [box]; omega
      set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
      have E := eval_lpt_core (t := 352) C S none 0 (some 8192) box
      have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32
      have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
      have ht1193 : evalInt env M₀ t1340 = some (ed : ℤ) := by
        have : evalInt env M₀ t1340 = some (64 + (box : ℤ) % 64) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1159 : evalInt env M₀ t1303 = some (ej : ℤ) := by
        have : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
        rw [this]; congr 1; dsimp only [box]; omega
      have ht1164 : evalInt env M₀ t1308 = some (eg : ℤ) := by
        have : evalInt env M₀ t1308 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSh]
      have ht1168 : evalInt env M₀ t1312 = some (eb : ℤ) := by
        have : evalInt env M₀ t1312 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
        rw [this]; simp only [Int.emod_one, add_zero, hSb]
      exact mk_tma 170 (by decide) t1342 t1314 t1343 box hbx rfl rfl rfl rfl rfl rfl
        (by structural_eval_dag) (by dsimp only [box]; omega)
        (by show evalInt env M₀ (SymTerm.app2 (Fn2.pbin PBin.and) t1342 t1314) = some 1
            structural_eval_dag
            simp only [Cmp.eval,
              decide_eq_true (by omega : (0 : ℤ) ≤ ed), decide_eq_true (by omega : (ed : ℤ) < sz.Dv),
              decide_eq_true (by omega : (0 : ℤ) ≤ ej), decide_eq_true (by omega : (ej : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
              decide_eq_true (by omega : (0 : ℤ) ≤ eg), decide_eq_true (by omega : (eg : ℤ) < sz.Hk),
              decide_eq_true (by omega : (0 : ℤ) ≤ eb), decide_eq_true (by omega : (eb : ℤ) < sz.B),
              if_true, beq_self_eq_true, Bool.and_self])

theorem elements_written : summary.IterNestedBoxPresentElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts layout hlay view hview hws idx habs
  change Sizes at sz
  have C := extract_bwd_ctx hL hT hM hSp hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at hview
  rcases k with _ | k
  · rw [isAtomicAccumView_0] at hk; cases hk
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    rcases s_st with ⟨s_dq, s_dk_acc, s_dv_acc, s_dk, s_dv⟩
    cases s_dk_acc with
    | none =>
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx habs
      rcases idx with ⟨eb, eg, ej, ed, ⟨⟩⟩
      change Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = false at habs
      have ht : Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = true := by
        unfold Spec.Lowering.absent Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [ht] at habs; cases habs
    | some _ =>
      have hG_gt1 : 1 < sz.G := hpre.1.1.2.1.mp rfl
      have hG1 := C.hG_eq1; omega
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    rcases s_st with ⟨s_dq, s_dk_acc, s_dv_acc, s_dk, s_dv⟩
    cases s_dv_acc with
    | none =>
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx habs
      rcases idx with ⟨eb, eg, ej, ed, ⟨⟩⟩
      change Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = false at habs
      have ht : Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = true := by
        unfold Spec.Lowering.absent Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [ht] at habs; cases habs
    | some _ =>
      have hG_gt1 : 1 < sz.G := hpre.1.1.2.2.1.mp rfl
      have hG1 := C.hG_eq1; omega
  rcases k with _ | k
  · left
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at idx
    rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdK
    have heb_lt := eb.isLt; have hej_lt := ej.isLt; have heg_lt := eg.isLt; have hed_lt := ed.isLt
    have hsk_b : (sz.seqlen_k eb : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq eb
    have hsk_pos := C.hseqk_pos; have hNN := C.hNN_eq; have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hNN_pos : (0 : ℤ) < sz.NN := by omega
    obtain ⟨x, hx0, hx_lt, hnb_eq, hb_eq, hh_eq⟩ := lpt_scheduler_inv
      (B := (sz.B : ℤ)) (H := (sz.Hk : ℤ)) (NN := (sz.NN : ℤ))
      (L2m := paramInt L 1732 .w32) (L2M := paramInt L 1744 .w32) (q := paramInt L 1768 .w32) (L2r := paramInt L 1756 .w32)
      (b := (eb.val : ℤ)) (h := (eg.val : ℤ)) (nb := (sz.NN : ℤ) - 1 - (ej.val : ℤ) / 128)
      (by omega) (by omega) hNN_pos C.hp1732_pos C.hp1744_eq C.hp1768_eq C.hp1756_eq
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    set cid : Dim3 := ⟨x.toNat, 0, 0⟩
    have hcx_eq : (cid.x : ℤ) = x := by dsimp only [cid]; exact Int.toNat_of_nonneg hx0
    have hgrid_c : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z := by
      refine ⟨?_, by dsimp only [cid]; rw [C.hgy]; omega, by dsimp only [cid]; rw [C.hgz]; omega⟩
      rw [C.hgx]; exact_mod_cast (show (cid.x : ℤ) < ((sz.NN * sz.Hk * sz.B : ℕ) : ℤ) by push_cast; rw [hcx_eq]; exact hx_lt)
    have hS_fn : ∀ t (ht : t < 384), let S := extract_lpt_sched C hL ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht⟩ hcuts;
        S.nb = (ej.val : ℤ) / 128 ∧ S.b = (eb.val : ℤ) ∧ S.h = (eg.val : ℤ) := by
      intro t ht; dsimp only
      set S := extract_lpt_sched C hL ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht⟩ hcuts
      have hs : S.sec = x / paramInt L 1744 .w32 := by rw [S.hsec_eq, hcx_eq]
      have hr : S.rem = x % paramInt L 1744 .w32 := by rw [S.hrem_eq, hcx_eq]
      have hd : S.d = if x / paramInt L 1744 .w32 < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32 := by rw [S.hd_eq, hs]
      have hnb' : S.nb = (ej.val : ℤ) / 128 := by rw [S.hnb_eq, S.hnbRaw_eq, hr, hd, hnb_eq]; omega
      have hbh' : S.bh = (x / paramInt L 1744 .w32) * paramInt L 1732 .w32 + (x % paramInt L 1744 .w32) % (if x / paramInt L 1744 .w32 < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32) := by
        rw [S.hbh_eq, hs, hr, hd]
      exact ⟨hnb', by rw [S.hb_eq, hbh']; exact hb_eq, by rw [S.hh_eq, hbh']; exact hh_eq⟩
    by_cases hm : max 0 (((ej.val : ℤ) / 128 * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) < (sz.NM : ℤ)
    · have hgrid352 : InGrid L summary.ntid cid 352 := ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by decide⟩
      exact tma_elem_covered C hL hcuts false htf heb_lt (by omega) heg_lt hed_lt hgrid352 (hS_fn 352 (by decide)) hm
    · exact sz_elem_covered C hL hcuts false heb_lt (by omega) heg_lt hed_lt hgrid_c hS_fn (by omega)
  rcases k with _ | k
  · left
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at idx
    rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdV
    have heb_lt := eb.isLt; have hej_lt := ej.isLt; have heg_lt := eg.isLt; have hed_lt := ed.isLt
    have hsk_b : (sz.seqlen_k eb : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq eb
    have hsk_pos := C.hseqk_pos; have hNN := C.hNN_eq; have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hNN_pos : (0 : ℤ) < sz.NN := by omega
    obtain ⟨x, hx0, hx_lt, hnb_eq, hb_eq, hh_eq⟩ := lpt_scheduler_inv
      (B := (sz.B : ℤ)) (H := (sz.Hk : ℤ)) (NN := (sz.NN : ℤ))
      (L2m := paramInt L 1732 .w32) (L2M := paramInt L 1744 .w32) (q := paramInt L 1768 .w32) (L2r := paramInt L 1756 .w32)
      (b := (eb.val : ℤ)) (h := (eg.val : ℤ)) (nb := (sz.NN : ℤ) - 1 - (ej.val : ℤ) / 128)
      (by omega) (by omega) hNN_pos C.hp1732_pos C.hp1744_eq C.hp1768_eq C.hp1756_eq
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    set cid : Dim3 := ⟨x.toNat, 0, 0⟩
    have hcx_eq : (cid.x : ℤ) = x := by dsimp only [cid]; exact Int.toNat_of_nonneg hx0
    have hgrid_c : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z := by
      refine ⟨?_, by dsimp only [cid]; rw [C.hgy]; omega, by dsimp only [cid]; rw [C.hgz]; omega⟩
      rw [C.hgx]; exact_mod_cast (show (cid.x : ℤ) < ((sz.NN * sz.Hk * sz.B : ℕ) : ℤ) by push_cast; rw [hcx_eq]; exact hx_lt)
    have hS_fn : ∀ t (ht : t < 384), let S := extract_lpt_sched C hL ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht⟩ hcuts;
        S.nb = (ej.val : ℤ) / 128 ∧ S.b = (eb.val : ℤ) ∧ S.h = (eg.val : ℤ) := by
      intro t ht; dsimp only
      set S := extract_lpt_sched C hL ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by simpa [summary] using ht⟩ hcuts
      have hs : S.sec = x / paramInt L 1744 .w32 := by rw [S.hsec_eq, hcx_eq]
      have hr : S.rem = x % paramInt L 1744 .w32 := by rw [S.hrem_eq, hcx_eq]
      have hd : S.d = if x / paramInt L 1744 .w32 < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32 := by rw [S.hd_eq, hs]
      have hnb' : S.nb = (ej.val : ℤ) / 128 := by rw [S.hnb_eq, S.hnbRaw_eq, hr, hd, hnb_eq]; omega
      have hbh' : S.bh = (x / paramInt L 1744 .w32) * paramInt L 1732 .w32 + (x % paramInt L 1744 .w32) % (if x / paramInt L 1744 .w32 < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32) := by
        rw [S.hbh_eq, hs, hr, hd]
      exact ⟨hnb', by rw [S.hb_eq, hbh']; exact hb_eq, by rw [S.hh_eq, hbh']; exact hh_eq⟩
    by_cases hm : max 0 (((ej.val : ℤ) / 128 * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64) < (sz.NM : ℤ)
    · have hgrid352 : InGrid L summary.ntid cid 352 := ⟨hgrid_c.1, hgrid_c.2.1, hgrid_c.2.2, by decide⟩
      exact tma_elem_covered C hL hcuts true htf heb_lt (by omega) heg_lt hed_lt hgrid352 (hS_fn 352 (by decide)) hm
    · exact sz_elem_covered C hL hcuts true heb_lt (by omega) heg_lt hed_lt hgrid_c hS_fn (by omega)
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview

end StructuralProofs

end FA_3.FlashAttnBwdSm90.e671f468a0.Structural
