import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.Ctx

/-! Cut and dQaccum view lemmas for `FA-3/FlashAttnBwdSm90` (`0b2555204f`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0b2555204f».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.IterCutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts cl hcl
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h1 : ∀ cid t iter, InGrid L summary.ntid cid t → iter < 2 ^ 64 →
      evalInt (cutIter0Env cuts L cid t iter) M₀ t366 = some (sz.NM : ℤ) ∧
      evalInt (cutIter0Env cuts L cid t iter) M₀ t41 = some (sz.NM : ℤ) ∧
      HoldsIn (cutIter0Env cuts L cid t iter) M₀ t368 := by
    intro cid t iter _hgrid _hiter
    set env := cutIter0Env cuts L cid t iter
    have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hmd := magic_div80_exact (n := paramInt L 0 .w32 + 79) (by omega) (by omega)
    dsimp only at hmd
    have ht365 : evalInt env M₀ t365 = some ((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) := by
      have h79 : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 79)) (paramInt L 0 .w32 + 79) := by
        structural_eval_dag
      have hmul := evalInt_mulHi_s32 h79 (EvalMod.const 32 env M₀ (z := 1717986919) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      unfold EvalMod at hmul
      have hmul' : evalInt env M₀ t365 = some (((paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32) := hmul
      rw [hmul']; congr 1
      have h0 : 0 ≤ (paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32 := by omega
      have h1 : (paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Int.emod_eq_of_lt h0 h1]; norm_num
    have ht366 : evalInt env M₀ t366 = some (sz.NM : ℤ) := by
      have h365m : EvalMod 32 env M₀ t365 ((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) := by
        unfold EvalMod; rw [ht365]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hsh1 := evalInt_shr_s (w := .w32) (k := 5) (by decide) h365m (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hsh2 := evalInt_shr_u_exact (w := .w32) (k := 31) (by decide) ht365 (by omega) (by simp [Width.bits]; try omega)
      have hsh2m : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t365) (SymTerm.const (31 : ℕ)))
          (((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) / 2 ^ 31) := by
        unfold EvalMod; rw [hsh2]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hadd := EvalMod.add (t := { basic := Basic.s, width := Width.w32 }) hsh1 hsh2m
      unfold EvalMod at hadd
      have hadd' : evalInt env M₀ t366 = some (((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 5 +
          (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 31) % 2 ^ 32) := hadd
      rw [hadd']; congr 1
      have hmd' : (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 5 +
          (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 31 = (sz.NM : ℤ) := by
        have h1 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
        have h2 : (2 : ℤ) ^ 5 = 32 := by norm_num
        rw [h1] at hmd; rw [h2]; omega
      rw [hmd']; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht368 : HoldsIn env M₀ t368 := by
      have ht367 : evalInt env M₀ t367 = some (sz.NM : ℤ) := by structural_eval_dag
      have h368 : evalInt env M₀ t368 = some 1 := by
        have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t367) = some 1 := by
          simpa [Cmp.eval, show (0 : ℤ) ≤ (sz.NM : ℤ) by omega] using
            evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht367
        have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t367 t41) = some 1 := by
          simpa [Cmp.eval] using evalInt_zcmp (c := .eq) ht367 ht41
        exact evalInt_pbin_and_one hc1 hc2
      exact (holdsIn_iff_evalInt h368).mpr rfl
    exact ⟨ht366, ht41, ht368⟩
  have hcl_common : ∀ {site : Nat} {runs : SymTerm},
      summary.IterCutLineHoldsAt L M₀ cuts
        { site := site, width := .w32, call := t41, runs := runs, rawVals := [t366], rawHolds := [t368] } := by
    intro site runs cid t iter hgrid hiter _hruns
    obtain ⟨h366, h41, h368⟩ := h1 cid t iter hgrid hiter
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      have := C.hseqq_le; have := C.hNM_eq
      exact ⟨(sz.NM : ℤ), h366, by omega, by simp [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl; exact h368
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
  have hH16 : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
  have hB16 : (sz.B : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hNM_pos : 1 ≤ (sz.NM : ℤ) := by omega
  have hNN_pos : 1 ≤ (sz.NN : ℤ) := by omega
  have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast C.hNM_B_H_le
  have hNN_BHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast C.hNN_B_Hk_le
  have hcl_1428 : summary.IterCutLineHoldsAt L M₀ cuts
      { site := 1428, width := .w64, call := t191, runs := t0, rawVals := [t385], rawHolds := [t390] } := by
    intro cid t iter hgrid _hiter _hruns
    set env := cutIter0Env cuts L cid t iter
    have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
    have hG_pos : 0 < sz.G := by
      by_contra h0; have : sz.G = 0 := by omega
      simp [this] at hcy; omega
    have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by
      have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk hG_pos; omega
    have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    have hp1100 : evalInt env M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
    have hp1172 : evalInt env M₀ (.var (.param 1172 .w32)) = some (paramInt L 1172 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1172]
    have hp1176 : evalInt env M₀ (.var (.param 1176 .w32)) = some (paramInt L 1176 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
    have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have ht157 : evalInt env M₀ t157 = some ((cid.y : ℤ) / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 hcy_ev (by omega) C.hG_lt31
        C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s (by omega) (by omega) C.hfd_ep
    have hq_nn : 0 ≤ (cid.y : ℤ) / (sz.G : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hq_lt : (cid.y : ℤ) / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast (show (cid.y : ℤ) < (sz.Hk : ℤ) * (sz.G : ℤ) by push_cast at hcy; exact hcy)
    have ht158 : evalInt env M₀ t158 = some ((cid.y : ℤ) / (sz.G : ℤ)) := by
      have hmod32 : (cid.y : ℤ) / (sz.G : ℤ) % 4294967296 = (cid.y : ℤ) / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
      have hlt31 : ¬ ((2147483648 : ℤ) ≤ (cid.y : ℤ) / (sz.G : ℤ)) := by omega
      have hmod64 : (cid.y : ℤ) / (sz.G : ℤ) % 18446744073709551616 = (cid.y : ℤ) / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
      rw [t158, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht157]
      simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hlt31, hmod64]
    have hBHk_le : (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by nlinarith
    have hprod_lt : (sz.Hk : ℤ) * (cid.z : ℤ) < 2 ^ 31 := by nlinarith
    have hval_lt : (sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ) < (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have ht385 : evalInt env M₀ t385 = some ((sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ)) := by
      have hmulm : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) (.var (.sreg .ctaidZ)))
          ((sz.Hk : ℤ) * (cid.z : ℤ)) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hcz_ev (by omega) (by omega)))
      have hmul : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) (.var (.sreg .ctaidZ))) =
          some ((sz.Hk : ℤ) * (cid.z : ℤ)) := by
        unfold EvalMod at hmulm; rw [hmulm]; congr 1
        exact Int.emod_eq_of_lt (by nlinarith) (by omega)
      have hcvt : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64)
          (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) (.var (.sreg .ctaidZ)))) =
          some ((sz.Hk : ℤ) * (cid.z : ℤ)) := by
        have hmod32 : (sz.Hk : ℤ) * (cid.z : ℤ) % 4294967296 = (sz.Hk : ℤ) * (cid.z : ℤ) := Int.emod_eq_of_lt (by nlinarith) (by omega)
        have hlt31 : ¬ ((2147483648 : ℤ) ≤ (sz.Hk : ℤ) * (cid.z : ℤ)) := by omega
        have hmod64 : (sz.Hk : ℤ) * (cid.z : ℤ) % 18446744073709551616 = (sz.Hk : ℤ) * (cid.z : ℤ) := Int.emod_eq_of_lt (by nlinarith) (by omega)
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hmul]
        simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hlt31, hmod64]
      have hadd := EvalMod.add (t := { basic := .s, width := .w64 })
        (EvalMod.of_evalInt (w := 64) hcvt (by nlinarith) (by omega))
        (EvalMod.of_evalInt (w := 64) ht158 (by omega) (by omega))
      unfold EvalMod at hadd; simp only [Width.bits] at hadd; rw [t385, hadd]; congr 1
      exact Int.emod_eq_of_lt (by nlinarith) (by omega)
    have ht386 : evalInt env M₀ t386 = some ((sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) t385) = some 0 := by
        simpa [Cmp.eval, show ¬ ((9223372036854775808 : ℤ) ≤ (sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) ht385
      exact evalInt_selp_false hcond ht385
    have ht389 : evalInt env M₀ t389 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ), ht385, by nlinarith, by simp [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t386) = some 1 := by
        simpa [Cmp.eval, show (0 : ℤ) ≤ (sz.Hk : ℤ) * (cid.z : ℤ) + (cid.y : ℤ) / (sz.G : ℤ) by nlinarith] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht386
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t386 t389) = some 1 := by
        simpa [Cmp.eval, hval_lt] using evalInt_zcmp (c := .lt) ht386 ht389
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  have hcl_1431 : summary.IterCutLineHoldsAt L M₀ cuts
      { site := 1431, width := .w32, call := t192, runs := t0, rawVals := [t391], rawHolds := [t395] } := by
    intro cid t iter hgrid _hiter _hruns
    set env := cutIter0Env cuts L cid t iter
    have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
    have hG_pos : 0 < sz.G := by
      by_contra h0; have : sz.G = 0 := by omega
      simp [this] at hcy; omega
    have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by
      have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk hG_pos; omega
    have hcx : (cid.x : ℤ) < sz.NN := by have := hgrid.1; rw [C.hgx] at this; omega
    have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
    have hp1100 : evalInt env M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have hval_nn : 0 ≤ (sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hval_le : (sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ) ≤ ((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ) := by
      have h1 : (sz.B : ℤ) * (cid.x : ℤ) ≤ ((sz.NN : ℤ) - 1) * (sz.B : ℤ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by omega)
    have hval_lt31 : (sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ) < 2 ^ 31 := by
      have hBHk_pos : 1 ≤ (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
      nlinarith
    have hmul1 : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1200 .w32)) (.var (.sreg .ctaidX)))
        ((sz.B : ℤ) * (cid.x : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1200 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hcx_ev (by omega) (by omega)))
    have hmul2 : EvalMod 32 env M₀ t391 (((sz.B : ℤ) * (cid.x : ℤ)) * (sz.Hk : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod hmul1)
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)))
    have ht391 : evalInt env M₀ t391 = some ((sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ)) := by
      unfold EvalMod at hmul2; rw [hmul2]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht392 : evalInt env M₀ t392 = some ((sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t391) = some 0 := by
        simpa [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ (sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht391
      exact evalInt_selp_false hcond ht391
    have ht394 : evalInt env M₀ t394 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env M₀ t394 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1
      have hNN' : ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) := by omega
      rw [hNN']
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.B : ℤ) * (cid.x : ℤ) * (sz.Hk : ℤ), ht391, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t392) = some 1 := by
        simpa [Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht392
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t392 t394) = some 1 := by
        simpa [Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht392 ht394
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  change cl ∈ summary.cutLines at hcl; dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcl_common
  · -- site 1589: t93, rawVals = [t369] = cid.y + H * cid.z
    intro cid t iter hgrid _hiter _hruns
    set env := cutIter0Env cuts L cid t iter
    have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
    have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hBH_le : (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by nlinarith
    have hval_lt : (cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) < (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hprod_lt : ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) < 2 ^ 31 := by nlinarith
    have ht369 : evalInt env M₀ t369 = some ((cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) := by
      have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
      have ht18 : evalInt env M₀ t18 = some (cid.y : ℤ) := by structural_eval_dag
      have hmulm : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) (.var (.sreg .ctaidZ)))
          (((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hcz_ev (by omega) (by omega)))
      have hmul : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) (.var (.sreg .ctaidZ))) =
          some (((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) := by
        unfold EvalMod at hmulm; rw [hmulm]; congr 1
        exact Int.emod_eq_of_lt (by nlinarith) (by omega)
      have hcvt : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64)
          (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) (.var (.sreg .ctaidZ)))) =
          some (((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) := by
        have hmod32 : ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) % 4294967296 = ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) := Int.emod_eq_of_lt (by nlinarith) (by omega)
        have hlt31 : ¬ ((2147483648 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) := by omega
        have hmod64 : ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) % 18446744073709551616 = ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) := Int.emod_eq_of_lt (by nlinarith) (by omega)
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hmul]
        simp [-Int.natCast_mul, -Nat.cast_mul, Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hlt31, hmod64]
      have hadd := EvalMod.add (t := { basic := .s, width := .w64 })
        (EvalMod.of_evalInt (w := 64) ht18 (by omega) (by omega))
        (EvalMod.of_evalInt (w := 64) hcvt (by nlinarith) (by omega))
      unfold EvalMod at hadd; simp only [Width.bits] at hadd; rw [t369, hadd]; congr 1
      exact Int.emod_eq_of_lt (by nlinarith) (by omega)
    have ht370 : evalInt env M₀ t370 = some ((cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) t369) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((9223372036854775808 : ℤ) ≤ (cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) ht369
      exact evalInt_selp_false hcond ht369
    have ht373 : evalInt env M₀ t373 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ), ht369, by nlinarith, by simp only [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t370) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show (0 : ℤ) ≤ (cid.y : ℤ) + ((sz.Hk * sz.G : ℕ) : ℤ) * (cid.z : ℤ) by nlinarith] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht370
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t370 t373) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_lt] using evalInt_zcmp (c := .lt) ht370 ht373
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · exact hcl_common
  · -- site 1624: t96, runs = t375, rawVals = [t377] = (H * B) * (iter * 2)
    intro cid t iter hgrid hiter hruns
    set env := cutIter0Env cuts L cid t iter
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by
      have := hgrid.2.1; rw [C.hgy] at this; omega
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hit_var : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env]
    have h375 := holdsIn_pbin_and_elim hruns
    have ht5 := h375.1
    have ht4 := (holdsIn_pbin_and_elim ht5).2
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht3 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m
          (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega))
          (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
      have hv := evalInt_pnot_ite ht3
      dsimp only [t4] at ht4; rw [holdsIn_ite_iff hv] at ht4; omega
    have hNM_ge2 : 2 ≤ (sz.NM : ℤ) := by omega
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := (h1 cid t iter hgrid hiter).2.1
    have ht44 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
      have : evalInt env M₀ t44 = some (((max (sz.NM : ℤ) 1 - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    have ht46 : evalInt env M₀ t46 = some ((sz.NM : ℤ) / 2) := by
      have : evalInt env M₀ t46 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hiter_lt : (iter : ℤ) < (sz.NM : ℤ) / 2 := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim h375.2).2).2
      have hlt_ev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w64 }) (.var (.iter 0)) t46) =
          some (if (iter : ℤ) < (sz.NM : ℤ) / 2 then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_var, evalVal_of_evalInt ht46]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      rw [holdsIn_ite_iff hlt_ev] at hlt_hold; exact hlt_hold
    have h2it_le : 2 * (iter : ℤ) ≤ (sz.NM : ℤ) - 2 := by omega
    have hHB_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := mul_nonneg (by omega) (by omega)
    have hval_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)) := mul_nonneg hHB_nn (by omega)
    have hval_le : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)) ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
      have h1 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * ((sz.NM : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left h2it_le hHB_nn
      linarith
    have hval_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)) < 2 ^ 31 := by
      have hHB_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
      nlinarith
    have h376m : EvalMod 32 env M₀ t376 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have h21m : EvalMod 32 env M₀ t21 ((iter : ℤ) * 2) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hit_var (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.const 32 env M₀ (z := 2) (by omega) (by omega)))
    have h377m : EvalMod 32 env M₀ t377 ((((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * ((iter : ℤ) * 2)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 }) (EvalCong.of_evalMod h376m) (EvalCong.of_evalMod h21m)
    have ht377 : evalInt env M₀ t377 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ))) := by
      unfold EvalMod at h377m; rw [h377m]; congr 1
      rw [show (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * ((iter : ℤ) * 2) = ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)) by ring]
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht378 : evalInt env M₀ t378 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ))) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t377) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ))) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht377
      exact evalInt_selp_false hcond ht377
    have ht379 : evalInt env M₀ t379 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (2 * (iter : ℤ)), ht377, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t378) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht378
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t378 t379) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht378 ht379
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- site 1673: t123, runs = t375, rawVals = [t380] = t96 + (H * B)
    intro cid t iter hgrid hiter _hruns
    set env := cutIter0Env cuts L cid t iter
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by
      have := hgrid.2.1; rw [C.hgy] at this; omega
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := (h1 cid t iter hgrid hiter).2.1
    have ht379 : evalInt env M₀ t379 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    have ht382 : evalInt env M₀ t382 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    have hcf2 : HoldsIn env M₀ (summary.cutFacts[2]'(by decide)) :=
      hcuts _ (List.getElem_mem (by decide)) cid t iter hgrid hiter
    have hcf3 : HoldsIn env M₀ (summary.cutFacts[3]'(by decide)) :=
      hcuts _ (List.getElem_mem (by decide)) cid t iter hgrid hiter
    have ⟨z96, hz96_ev, hz96_0, hz96_le, hz96_lt31⟩ :
        ∃ z96, evalInt env M₀ t96 = some z96 ∧ 0 ≤ z96 ∧ z96 ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) ∧ z96 < 2 ^ 31 := by
      dsimp only [summary, List.getElem_cons_succ, List.getElem_cons_zero] at hcf2 hcf3
      have hcf2' := holdsIn_pbin_and_elim hcf2
      have hcf3' := holdsIn_pbin_and_elim hcf3
      obtain ⟨z96, hz96⟩ : ∃ z96, evalInt env M₀ t96 = some z96 := by
        have hv := hcf2'.1
        cases h : SymTerm.evalVal env M₀ t96 with
        | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
        | some vv => cases vv with
          | int z => exact ⟨z, by simp [evalInt, h]⟩
          | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
      have h0 : 0 ≤ z96 := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz96)).mp hcf2'.1
      have hlt32 : z96 < 4294967296 :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz96 (evalInt_const env M₀ 4294967296))).mp hcf2'.2
      have hs96_ev : evalInt env M₀ t397 = some (if 2147483648 ≤ z96 then z96 - 4294967296 else z96) := by
        have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) hz96
        simp only [Cmp.eval, decide_eq_true_eq] at hc
        split_ifs with hge
        · rw [if_pos hge] at hc
          exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz96 (evalInt_const env M₀ 4294967296))
        · rw [if_neg hge] at hc
          exact evalInt_selp_false hc hz96
      have hs0 : 0 ≤ (if 2147483648 ≤ z96 then z96 - 4294967296 else z96) :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs96_ev)).mp hcf3'.1
      have hsle : (if 2147483648 ≤ z96 then z96 - 4294967296 else z96) ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) hs96_ev ht379)).mp hcf3'.2
      split_ifs at hs0 hsle with hge
      · omega
      · exact ⟨z96, hz96, hs0, hsle, by omega⟩
    have hval_le : z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) ≤ ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
    have hval_lt31 : z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by nlinarith
    have h376m : EvalMod 32 env M₀ t376 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have h380m : EvalMod 32 env M₀ t380 (z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hz96_ev (by omega) (by omega)) h376m
    have ht380 : evalInt env M₀ t380 = some (z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      unfold EvalMod at h380m; rw [h380m]; congr 1
      exact Int.emod_eq_of_lt (by nlinarith) (by omega)
    have ht381 : evalInt env M₀ t381 = some (z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t380) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht380
      exact evalInt_selp_false hcond ht380
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ), ht380, by nlinarith, by simp only [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t381) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show (0 : ℤ) ≤ z96 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) by nlinarith] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht381
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t381 t382) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht381 ht382
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- site 1723: t147, runs = t127, rawVals = [t383] = (H * B) * t129
    intro cid t iter hgrid hiter hruns
    set env := cutIter0Env cuts L cid t iter
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by
      have := hgrid.2.1; rw [C.hgy] at this; omega
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := (h1 cid t iter hgrid hiter).2.1
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht42 : evalInt env M₀ t42 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t42 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht43 : evalInt env M₀ t43 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ t126 := (holdsIn_pbin_and_elim hruns).2
      have h43m : EvalMod 32 env M₀ t43 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht43]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t43 (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) := by
        simpa [Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32) h43m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
          (by omega) (by simp [Width.bits]; omega) (by omega) (by simp [Width.bits])
      have hv := evalInt_pnot_ite heq0
      dsimp only [t126] at hne0; rw [holdsIn_ite_iff hv] at hne0; omega
    have ht129 : evalInt env M₀ t129 = some ((sz.NM : ℤ) - 1) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht3 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m
          (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega))
          (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht3
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]
        exact evalInt_selp_true ht3 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht3
        have ht44 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t44 = some (((max (sz.NM : ℤ) 1 - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        have ht46 : evalInt env M₀ t46 = some ((sz.NM : ℤ) / 2) := by
          have : evalInt env M₀ t46 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
          rw [this]; congr 1; omega
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2)) =
            some ((sz.NM : ℤ) - 1) := by
          have hm : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2))
              (((sz.NM : ℤ) / 2) * 2) :=
            EvalCong.mulLo (t := { basic := .s, width := .w32 })
              (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht46 (by omega) (by omega)))
              (EvalCong.of_evalMod (EvalMod.const 32 env M₀ (z := 2) (by omega) (by omega)))
          unfold EvalMod at hm; rw [hm]; congr 1
          rw [show ((sz.NM : ℤ) / 2) * 2 = (sz.NM : ℤ) - 1 by omega]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        exact evalInt_selp_false ht3 hfb
    have hval_nn : 0 ≤ ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hval_lt31 : ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
      have hHB_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
      nlinarith
    have h376m : EvalMod 32 env M₀ t376 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have h383m : EvalMod 32 env M₀ t383 ((((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * ((sz.NM : ℤ) - 1)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 }) (EvalCong.of_evalMod h376m)
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht129 (by omega) (by omega)))
    have ht383 : evalInt env M₀ t383 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      unfold EvalMod at h383m; rw [h383m]; congr 1
      rw [show (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * ((sz.NM : ℤ) - 1) = ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) by ring]
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht384 : evalInt env M₀ t384 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t383) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht383
      exact evalInt_selp_false hcond ht383
    have ht382 : evalInt env M₀ t382 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ), ht383, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t384) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht384
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t384 t382) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval] using evalInt_zcmp (c := .le) ht384 ht382
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · exact hcl_common
  · exact hcl_1428
  · exact hcl_1431
  · exact hcl_common
  · exact hcl_1428
  · exact hcl_1431
  · exact hcl_common
  · exact hcl_1428
  · exact hcl_1431
  · exact hcl_common
  · exact hcl_1428
  · exact hcl_1431

theorem dq_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "mainloop.mdQaccum" +
        (↑↑h * (Layout.Expr.var "mainloop.stride_dQaccum")[1] +
          ↑↑b * (Layout.Expr.var "mainloop.stride_dQaccum")[2] +
          ↑↑i / Layout.Expr.var "kBlockM" *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑64 / ↑16 * ↑128 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑8 * ↑16 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑8 / ↑2 * ↑4 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑16 / ↑8 * ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) / ↑8 * ↑512 +
          ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") / ↑64 +
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] (Layout.Expr.var "kBlockM") / ↑64 *
              ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d /
                (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
                  (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
                  ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                    (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                      Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")))) *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 64 .w64 +
          ((h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
            ((i.val : ℤ) / 80) * 10240 +
            ((d.val : ℤ) % 64 / 16 * 128 + (d.val : ℤ) % 8 * 16 +
              (i.val : ℤ) % 80 % 8 / 2 * 4 + (d.val : ℤ) % 16 / 8 * 2 +
              (i.val : ℤ) % 80 % 2 + (i.val : ℤ) % 80 / 8 * 512 +
              ((d.val : ℤ) / 64 + 2 * ((i.val : ℤ) % 80 / 80)) * 5120)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_64, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 80),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 10240),
    show ((80 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    show ((128 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  have hi_m80_m80 : ((i.val : ℤ) % 80).tmod 80 = (i.val : ℤ) % 80 := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    hi_m80_m80,
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80 % 8),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 80),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 10240),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dq_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 80 * 128, 1),
            (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L 88 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 96 .w64))] := by
  obtain ⟨r72, hr72, hs72⟩ := Option.map_eq_some_iff.mp C.hshQacc.1
  obtain ⟨r76, hr76, hs76⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.1
  obtain ⟨r80, hr80, hs80⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mainloop.mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr72, hr76, hr80, hs72, hs76, hs80, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def bwdLayout (sz : Sizes) :
    Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz) :=
  ((FlashAttnBwdSm90_spec sz.B sz.Hk sz.G sz.D sz.Dv sz.NM sz.NN sz.seqlen_q sz.seqlen_k).Layout).get (by rfl)

def dqAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dq_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dqAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dqAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dq_accum_buffer_dims C
  dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dqAccumView_buffer_eq {sz : Sizes} :
    (dqAccumView (𝕜 := 𝕜) sz).buffer = some "mainloop.mdQaccum" := rfl

theorem dqAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dqAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dqAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eh : Fin (sz.Hk * sz.G)) (ei : Fin (sz.seqlen_q eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 64 .w64 +
        ((eh.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (ei.val : ℤ) / 80 * 10240 +
         (ed.val : ℤ) % 64 / 16 * 128 +
         (ed.val : ℤ) % 8 * 16 +
         (ei.val : ℤ) % 80 % 8 / 2 * 4 +
         (ed.val : ℤ) % 16 / 8 * 2 +
         (ei.val : ℤ) % 80 % 2 +
         (ei.val : ℤ) % 80 / 8 * 512 +
         ((ed.val : ℤ) / 64 + 2 * ((ei.val : ℤ) % 80 / 80)) * 5120) * 4 := by
  unfold dqAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dq_accum_eval C eb eh ei ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eh, ei, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_layout_outputs_0_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[0]? = some (dqAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay
  rcases Option.some.inj hlay with rfl
  rfl

theorem bwd_other_outputs_ne_dqaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk0 : k' ≠ 0)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "mainloop.mdQaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact absurd rfl hk0
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'


theorem dk_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdKaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dKaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dKaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑d / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1088 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (d.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (d.val : ℤ) % 128 % 2 + (d.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((d.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1088, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dv_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (e : Fin sz.Dv) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdVaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dVaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dVaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑e / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1128 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (e.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (e.val : ℤ) % 128 % 2 + (e.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((e.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1128, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dk_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdKaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1112 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1120 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshKacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdKaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdVaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1152 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1160 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshVacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdVaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def dkAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

def dvAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dk_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdKaccum" = some (.pointer (paramInt L 1088 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1088, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdVaccum" = some (.pointer (paramInt L 1128 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1128, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dkAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dkAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dk_accum_buffer_dims C
  dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dvAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dvAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dv_accum_buffer_dims C
  dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dkAccumView_buffer_eq {sz : Sizes} : (dkAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdKaccum" := rfl
theorem dvAccumView_buffer_eq {sz : Sizes} : (dvAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdVaccum" := rfl

theorem bwd_layout_outputs_1_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[1]? = some (dkAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem bwd_layout_outputs_2_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[2]? = some (dvAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem dkAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dkAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dkAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 1088 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dkAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dk_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem dvAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dvAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dvAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.Dv),
      wo = .w32 ∧
      q = paramInt L 1128 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dvAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dv_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_other_outputs_ne_dkaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk1 : k' ≠ 1)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdKaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

theorem bwd_other_outputs_ne_dvaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk2 : k' ≠ 2)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdVaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk2
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0b2555204f».Structural
