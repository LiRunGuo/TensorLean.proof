import FA3.FlashAttnFwdCombine.e190de16ea.Internal.Structural.Core

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen FA_3.FlashAttnFwdCombine.NonVarlenDriver
open FA_3.FlashAttnFwdCombine.VarlenBase FA_3.FlashAttnFwdCombine.Varlen
open FA_3.FlashAttnFwdCombine.VarlenSlse FA_3.FlashAttnFwdCombine.VarlenDriver
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«e190de16ea».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem vl_choose_cta {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (b : Fin sz.B) (mb cy : ℕ) (hcy_lt : cy < L.nctaid.y)
    (hmb_lt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ)) :
    ∃ cx cz : ℕ, cx < L.nctaid.x ∧ cz < L.nctaid.z ∧
      ctaBidb L rv ⟨cx, cy, cz⟩ = (b : ℤ) ∧
      ctaMBlock L rv ⟨cx, cy, cz⟩ = (mb : ℤ) ∧
      ((paramInt L 288 .w32 = 0 ∧ cx = mb ∧ cz = b.val) ∨
       (paramInt L 288 .w32 = 1 ∧ cz = 0 ∧ rv.cover [141, 143] [(b : ℤ), (mb : ℤ)] = some (cx : ℤ))) := by
  rcases F.halgo_01 with halgo | halgo
  · have hgx := F.hgx_algo0 halgo b; rw [mul_comm] at hgx
    have hcx_lt : mb < L.nctaid.x := by omega
    have hcz_lt : b.val < L.nctaid.z := by rw [F.hgz_algo0 halgo]; exact b.2
    refine ⟨mb, b.val, hcx_lt, hcz_lt, ?_, ?_, Or.inl ⟨halgo, rfl, rfl⟩⟩
    · simp [ctaBidb, halgo]
    · simp [ctaMBlock, halgo]
  · obtain ⟨cx, hcx_lt, hcov, hcy_cuts⟩ := (hSafe.1 halgo).2.1 b mb hmb_lt
    obtain ⟨h141, h143⟩ := hcy_cuts cy hcy_lt
    have hcz_lt : 0 < L.nctaid.z := by rw [F.hgz_algo1 halgo]; decide
    refine ⟨cx, 0, hcx_lt, hcz_lt, ?_, ?_, Or.inr ⟨halgo, rfl, hcov⟩⟩
    · simp [ctaBidb, halgo, h141]
    · simp [ctaMBlock, halgo, h143]

theorem intro_o_guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hns2 : 2 ≤ (sz.numSplits b : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ))
    (isW1 : Bool) (hwarp : if isW1 then 32 ≤ t else t < 32) :
    HoldsInRV rv (threadEnv L cid t) M₀ (if isW1 then t669 else t301) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hcxlt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
  have h24_1 := evalIntRV_vl_t24_intro vlCF F (Or.inl rfl) (by decide) hL.2.2.1
    (fun b' => (hSafe.2.1.1 b').2) hcuts he hg b mb hb hmb hns2 hcxlt
  have h24 : HoldsInRV rv (threadEnv L cid t) M₀ t24 := (holdsInRV_iff_evalIntRV h24_1).mpr rfl
  obtain ⟨b', mb', hb', hmb', _, _, _, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b'' => (hSafe.2.1.1 b'').2) hcuts he hg h24
  have hbb : b' = b := Fin.ext (by omega); subst b'
  have hmm : mb' = mb := by omega
  subst mb'
  have hDv_lt := F.hDv_lt; have hDv_eq := F.hDv_eq
  have hbm_lt := (hSafe.2.1.1 b).2; have hmax_lt := F.hmax_idx_lt b
  have ⟨hd0, hdH, _, _⟩ := div_lt_of_mul_lt hseq0 (by omega) hrow_lt
  cases isW1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwarp ⊢
    have hdiv := eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hrow_lt ht2 ht5 ht14 ht16 ht38
    have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_1
    vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · simp only [↓reduceIte] at hwarp ⊢
    have hdiv := eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hrow_lt ht2 ht5 ht14 ht16 ht38
    have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_1
    vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

theorem eval_o_wr_z {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cz : ℕ) (hcz : (paramInt L 288 .w32 = 0 ∧ cz = b.val) ∨ (paramInt L 288 .w32 = 1 ∧ cz = 0)) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t387 = some (cz : ℤ) := by
  rcases hcz with ⟨halgo, rfl⟩ | ⟨halgo, rfl⟩
  · vl_eval_split_mem L M₀ F b
  · vl_eval_split_mem L M₀ F b

theorem eval_o_wr_y {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv) (dHalf : ℕ)
    (hd : d_f.val % 4 / 2 = dHalf) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (match dHalf with | 0 => t394 | _ => t512) = some ((d_f : ℤ) / 64) := by
  have hDv_lt := F.hDv_lt
  have hrow_i_lt : (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < 2 ^ 31 := by
    have := F.hmax_idx_lt b; have hh : (h_f : ℤ) + 1 ≤ sz.H := by exact_mod_cast h_f.2
    have hi : (i_f : ℤ) < sz.seqlen_q b := by exact_mod_cast i_f.2
    have hsq : (0 : ℤ) ≤ sz.seqlen_q b := Int.natCast_nonneg _
    nlinarith
  rcases F.halgo_01 with halgo | halgo
  · match dHalf with
    | 0 =>
      have hd0 : ((d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) / 128 = (d_f : ℤ) / 64 := by omega
      vl_eval_split_mem L M₀ F b
    | 1 =>
      have hd1 : (-4 + (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) / 128 = (d_f : ℤ) / 64 := by omega
      vl_eval_split_mem L M₀ F b
    | _ + 2 => omega
  · match dHalf with
    | 0 =>
      have hd0 : ((d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) / 128 = (d_f : ℤ) / 64 := by omega
      vl_eval_split_mem L M₀ F b
    | 1 =>
      have hd1 : (-4 + (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) / 128 = (d_f : ℤ) / 64 := by omega
      vl_eval_split_mem L M₀ F b
    | _ + 2 => omega

theorem eval_o_row2_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) :
    ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ)) ∧
    ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < 2 ^ 31) ∧
    ((((i_f : ℤ) * 2 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2) % 2 ^ 64) / 32 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    ((((i_f : ℤ) * 2 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2) % 2 ^ 64) % 32 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 2) ∧
    ((((sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64) / 32 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    ((((sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64) % 32 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 2) ∧
    ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64) / 32 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64) % 32 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 2) := by
  have hmax := F.hmax_idx_lt b
  have hh : (h_f : ℤ) + 1 ≤ sz.H := by exact_mod_cast h_f.2
  have hi : (i_f : ℤ) < sz.seqlen_q b := by exact_mod_cast i_f.2
  have hsq : (0 : ℤ) ≤ sz.seqlen_q b := Int.natCast_nonneg _
  have hrow_lt : (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by nlinarith
  have hrow_i_lt : (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < 2 ^ 31 := by omega
  have hrow2_eq : ((i_f : ℤ) * 2 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2 := by
    rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]; ring
  have hrow2b_eq : ((sz.seqlen_q b : ℤ) * (h_f : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2 := by
    rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]; ring
  have hrow2c_eq : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 2 + (i_f : ℤ) * 2) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2 := by
    rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]; ring
  exact ⟨hrow_lt, hrow_i_lt, by rw [hrow2_eq]; omega, by rw [hrow2_eq]; omega,
    by rw [hrow2b_eq]; omega, by rw [hrow2b_eq]; omega,
    by rw [hrow2c_eq]; omega, by rw [hrow2c_eq]; omega⟩

theorem eval_o_cu_row2_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H)
    (h208 : paramInt L 208 .w64 = 0) :
    ((cuEndOf L M₀ b * (h_f : ℤ) * 2 + (h_f : ℤ) * cuStartOf L M₀ b * -2 + (i_f : ℤ) * 2) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2) ∧
    (((cuEndOf L M₀ b * (h_f : ℤ) * 2 + (h_f : ℤ) * cuStartOf L M₀ b * -2 + (i_f : ℤ) * 2) % 2 ^ 64) / 32 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    (((cuEndOf L M₀ b * (h_f : ℤ) * 2 + (h_f : ℤ) * cuStartOf L M₀ b * -2 + (i_f : ℤ) * 2) % 2 ^ 64) % 32 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 2) := by
  have hrow_i_lt := (eval_o_row2_facts F b i_f h_f).2.1
  have hcd := (F.hseq_mem b).1 h208
  have h1 : cuEndOf L M₀ b * (h_f : ℤ) * 2 + (h_f : ℤ) * cuStartOf L M₀ b * -2 + (i_f : ℤ) * 2 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2 := by nlinarith
  have hcu_row2_eq : (cuEndOf L M₀ b * (h_f : ℤ) * 2 + (h_f : ℤ) * cuStartOf L M₀ b * -2 + (i_f : ℤ) * 2) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 2 := by
    rw [h1, Int.emod_eq_of_lt (by positivity) (by nlinarith)]
  exact ⟨hcu_row2_eq, by rw [hcu_row2_eq]; omega, by rw [hcu_row2_eq]; omega⟩

macro "vl_eval_split_mem_row2" L:ident M:ident F:ident b:ident i_f:ident h_f:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  by_cases h208 : paramInt $L 208 .w64 = 0 <;> by_cases h224 : paramInt $L 224 .w64 = 0
  · have hbm_eq := ($F).hbMem_eq0 $b h224
    have hseq_eq := (($F).hseq_mem $b).1 h208
    obtain ⟨hcu_row2_eq, hcu_row2_div, hcu_row2_mod⟩ := eval_o_cu_row2_facts $F $b $i_f $h_f h208
    vl_eval_rv
  · have hbm_load := (($F).hbMem_eqnz $b h224).1
    have hp224_cap := ($F).hp224_cap h224
    have hseq_eq := (($F).hseq_mem $b).1 h208
    obtain ⟨hcu_row2_eq, hcu_row2_div, hcu_row2_mod⟩ := eval_o_cu_row2_facts $F $b $i_f $h_f h208
    vl_eval_rv
  · have hbm_eq := ($F).hbMem_eq0 $b h224
    have hseq_load := (($F).hseq_mem $b).2 h208 |>.1
    have hp208_cap := ($F).hp208_cap h208
    vl_eval_rv
  · have hbm_load := (($F).hbMem_eqnz $b h224).1
    have hp224_cap := ($F).hp224_cap h224
    have hseq_load := (($F).hseq_mem $b).2 h208 |>.1
    have hp208_cap := ($F).hp208_cap h208
    vl_eval_rv
))

theorem eval_o_row4_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) :
    ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ)) ∧
    ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < 2 ^ 31) ∧
    ((((i_f : ℤ) * 4 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 4) % 2 ^ 64) / 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    ((((i_f : ℤ) * 4 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 4) % 2 ^ 64) % 64 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 4) ∧
    ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 4 + (i_f : ℤ) * 4) % 2 ^ 64) / 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 4 + (i_f : ℤ) * 4) % 2 ^ 64) % 64 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 4) := by
  have hmax := F.hmax_idx_lt b
  have hh : (h_f : ℤ) + 1 ≤ sz.H := by exact_mod_cast h_f.2
  have hi : (i_f : ℤ) < sz.seqlen_q b := by exact_mod_cast i_f.2
  have hsq : (0 : ℤ) ≤ sz.seqlen_q b := Int.natCast_nonneg _
  have hrow_lt : (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by nlinarith
  have hrow_i_lt : (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) < 2 ^ 31 := by omega
  have hrow4_eq : ((i_f : ℤ) * 4 + (sz.seqlen_q b : ℤ) * (h_f : ℤ) * 4) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 4 := by
    rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]; ring
  have hrow4b_eq : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) * 4 + (i_f : ℤ) * 4) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 4 := by
    rw [Int.emod_eq_of_lt (by positivity) (by nlinarith)]; ring
  exact ⟨hrow_lt, hrow_i_lt, by rw [hrow4_eq]; omega, by rw [hrow4_eq]; omega,
    by rw [hrow4b_eq]; omega, by rw [hrow4b_eq]; omega⟩

theorem eval_o_cu_row4_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H)
    (h208 : paramInt L 208 .w64 = 0) :
    ((cuEndOf L M₀ b * (h_f : ℤ) * 4 + (h_f : ℤ) * cuStartOf L M₀ b * -4 + (i_f : ℤ) * 4) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 4) ∧
    (((cuEndOf L M₀ b * (h_f : ℤ) * 4 + (h_f : ℤ) * cuStartOf L M₀ b * -4 + (i_f : ℤ) * 4) % 2 ^ 64) / 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∧
    (((cuEndOf L M₀ b * (h_f : ℤ) * 4 + (h_f : ℤ) * cuStartOf L M₀ b * -4 + (i_f : ℤ) * 4) % 2 ^ 64) % 64 =
      (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 4) := by
  have hrow_i_lt := (eval_o_row4_facts F b i_f h_f).2.1
  have hcd := (F.hseq_mem b).1 h208
  have h1 : cuEndOf L M₀ b * (h_f : ℤ) * 4 + (h_f : ℤ) * cuStartOf L M₀ b * -4 + (i_f : ℤ) * 4 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 4 := by nlinarith
  have hcu_row4_eq : (cuEndOf L M₀ b * (h_f : ℤ) * 4 + (h_f : ℤ) * cuStartOf L M₀ b * -4 + (i_f : ℤ) * 4) % 2 ^ 64 =
      ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) * 4 := by
    rw [h1, Int.emod_eq_of_lt (by positivity) (by nlinarith)]
  exact ⟨hcu_row4_eq, by rw [hcu_row4_eq]; omega, by rw [hcu_row4_eq]; omega⟩

macro "vl_eval_split_mem_row4" L:ident M:ident F:ident b:ident i_f:ident h_f:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  by_cases h208 : paramInt $L 208 .w64 = 0 <;> by_cases h224 : paramInt $L 224 .w64 = 0
  · have hbm_eq := ($F).hbMem_eq0 $b h224
    have hseq_eq := (($F).hseq_mem $b).1 h208
    obtain ⟨hcu_row4_eq, hcu_row4_div, hcu_row4_mod⟩ := eval_o_cu_row4_facts $F $b $i_f $h_f h208
    vl_eval_rv
  · have hbm_load := (($F).hbMem_eqnz $b h224).1
    have hp224_cap := ($F).hp224_cap h224
    have hseq_eq := (($F).hseq_mem $b).1 h208
    obtain ⟨hcu_row4_eq, hcu_row4_div, hcu_row4_mod⟩ := eval_o_cu_row4_facts $F $b $i_f $h_f h208
    vl_eval_rv
  · have hbm_eq := ($F).hbMem_eq0 $b h224
    have hseq_load := (($F).hseq_mem $b).2 h208 |>.1
    have hp208_cap := ($F).hp208_cap h208
    vl_eval_rv
  · have hbm_load := (($F).hbMem_eqnz $b h224).1
    have hp224_cap := ($F).hp224_cap h224
    have hseq_load := (($F).hseq_mem $b).2 h208 |>.1
    have hp208_cap := ($F).hp208_cap h208
    vl_eval_rv
))

theorem eval_o_wr_x_selp {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (tArm : SymTerm)
    (htArm : paramInt L 288 .w32 = 0 → paramInt L 208 .w64 = 0 → paramInt L 224 .w64 = 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ tArm =
        some (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t362 tArm (.app3 .selp t363 (SymTerm.app1 (Fn1.cover [141, 143]) (SymTerm.app2 Fn2.idxCons t132 (SymTerm.app2 Fn2.idxCons (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) t399 (SymTerm.const 32)) (SymTerm.const 0)))) (.app3 .selp t366 tArm (SymTerm.app3 Fn3.selp t369 (SymTerm.const 0) (SymTerm.app3 Fn3.selp t371 t401 t408))))) =
      some (cx : ℤ) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow2_div, hrow2_mod, hrow2b_div, hrow2b_mod, hrow2c_div, hrow2c_mod⟩ := eval_o_row2_facts F b i_f h_f
  rcases hcx with ⟨halgo, hcx_eq⟩ | ⟨halgo, hcov⟩
  · rw [hcx_eq]
    have hB_eq := F.hB_eq; have hB_lt := F.hB_lt
    have hH_eq := F.hH_eq; have hH_lt := F.hH_lt
    have hDv_eq := F.hDv_eq; have hDv_lt := F.hDv_lt; have hDv_mod4 := F.hDv_mod4
    have hp200_ne0 := F.hp200_ne0; have hp200_b := F.hp200_b; have hp200_cap := F.hp200_cap
    have hp208_b := F.hp208_b; have hp224_b := F.hp224_b; have hp216_b := F.hp216_b
    have hbm_b := F.hbMem_b b
    have hcu_m := F.hcu_mem b
    have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
    have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
    have hseq_lt := F.hseq_lt b; have hmax_lt := F.hmax_idx_lt b; have hns_lt := F.hns_lt b
    by_cases h208 : paramInt L 208 .w64 = 0 <;> by_cases h224 : paramInt L 224 .w64 = 0
    · have h361 : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t362 = some 0 := by
        vl_eval_rv
      have h362 : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t363 = some 0 := by
        vl_eval_rv
      have h365 : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t366 = some 1 := by
        vl_eval_rv
      exact evalIntRV_selp_false_int h361 (evalIntRV_selp_false_int h362 (evalIntRV_selp_true_int h365 (htArm halgo h208 h224)))
    · have hbm_load := (F.hbMem_eqnz b h224).1; have hp224_cap := F.hp224_cap h224
      have hseq_eq := (F.hseq_mem b).1 h208
      obtain ⟨hcu_row4_eq, hcu_row4_div, hcu_row4_mod⟩ := eval_o_cu_row2_facts F b i_f h_f h208
      vl_eval_rv
    · have hbm_eq := F.hbMem_eq0 b h224
      have hseq_load := ((F.hseq_mem b).2 h208).1; have hp208_cap := F.hp208_cap h208
      vl_eval_rv
    · have hbm_load := (F.hbMem_eqnz b h224).1; have hp224_cap := F.hp224_cap h224
      have hseq_load := ((F.hseq_mem b).2 h208).1; have hp208_cap := F.hp208_cap h208
      vl_eval_rv
  · vl_eval_split_mem_row2 L M₀ F b i_f h_f

theorem eval_o_wr_xt_case {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (tArm tT : SymTerm)
    (htArm : paramInt L 288 .w32 = 0 → paramInt L 208 .w64 = 0 → paramInt L 224 .w64 = 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ tArm =
        some (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16))
    (htT : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ tT =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4)) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t362 tArm (.app3 .selp t363 (SymTerm.app1 (Fn1.cover [141, 143]) (SymTerm.app2 Fn2.idxCons t132 (SymTerm.app2 Fn2.idxCons (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 }) t399 (SymTerm.const 32)) (SymTerm.const 0)))) (.app3 .selp t366 tArm (SymTerm.app3 Fn3.selp t369 (SymTerm.const 0) (SymTerm.app3 Fn3.selp t371 t401 t408))))) =
      some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ tT =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) :=
  ⟨eval_o_wr_x_selp F b i_f h_f d_f cx hcx tArm htArm, htT⟩

theorem eval_o_wr_selp16 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (a00_0 a00_1 a01 a10 a11 d0 d1 d2 d3 : SymTerm) (z : ℤ)
    (h00_0 : paramInt L 288 .w32 = 0 → paramInt L 208 .w64 = 0 → paramInt L 224 .w64 = 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ a00_0 = some z)
    (h00_1 : paramInt L 288 .w32 = 1 → paramInt L 208 .w64 = 0 → paramInt L 224 .w64 = 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ a00_1 = some z)
    (h01 : paramInt L 208 .w64 = 0 → paramInt L 224 .w64 ≠ 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ a01 = some z)
    (h10 : paramInt L 208 .w64 ≠ 0 → paramInt L 224 .w64 = 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ a10 = some z)
    (h11 : paramInt L 208 .w64 ≠ 0 → paramInt L 224 .w64 ≠ 0 →
      evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ a11 = some z) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t362 a00_0 (.app3 .selp t363 a00_1 (.app3 .selp t366 a00_0
      (.app3 .selp t369 d0 (.app3 .selp t371 a01 (.app3 .selp t373 a01
      (.app3 .selp t375 a01 (.app3 .selp t377 d1 (.app3 .selp t378 a10
      (.app3 .selp t379 a10 (.app3 .selp t380 a10 (.app3 .selp t381 d2
      (.app3 .selp t382 a11 (.app3 .selp t383 a11 (.app3 .selp t384 a11 d3))))))))))))))) = some z := by
  have hp208_b := F.hp208_b; have hp224_b := F.hp224_b
  rcases F.halgo_01 with halgo | halgo <;>
  by_cases h208 : paramInt L 208 .w64 = 0 <;> by_cases h224 : paramInt L 224 .w64 = 0
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_true_int (by vl_eval_rv) (h00_0 halgo h208 h224)))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_true_int (by vl_eval_rv) (h01 h208 h224)))))))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_true_int (by vl_eval_rv) (h10 h208 h224)))))))))))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_true_int (by vl_eval_rv) (h11 h208 h224)))))))))))))))
  · exact evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_true_int (by vl_eval_rv) (h00_1 halgo h208 h224))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_true_int (by vl_eval_rv) (h01 h208 h224))))))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_true_int (by vl_eval_rv) (h10 h208 h224))))))))))
  · exact evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_false_int (by vl_eval_rv)
      (evalIntRV_selp_false_int (by vl_eval_rv) (evalIntRV_selp_true_int (by vl_eval_rv) (h11 h208 h224))))))))))))))

macro "vl_eval_arm_00" F:ident b:ident i_f:ident h_f:ident h208:ident h224:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b; have hbm_eq := ($F).hbMem_eq0 $b $h224
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_eq := (($F).hseq_mem $b).1 $h208
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  obtain ⟨hcu_row4_eq, hcu_row4_div, hcu_row4_mod⟩ := eval_o_cu_row2_facts $F $b $i_f $h_f $h208
  vl_eval_rv
))

macro "vl_eval_arm_01" F:ident b:ident i_f:ident h_f:ident h208:ident h224:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b; have hbm_load := (($F).hbMem_eqnz $b $h224).1; have hp224_cap := ($F).hp224_cap $h224
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_eq := (($F).hseq_mem $b).1 $h208
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  obtain ⟨hcu_row4_eq, hcu_row4_div, hcu_row4_mod⟩ := eval_o_cu_row2_facts $F $b $i_f $h_f $h208
  vl_eval_rv
))

macro "vl_eval_arm_10" F:ident b:ident h208:ident h224:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b; have hbm_eq := ($F).hbMem_eq0 $b $h224
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_load := (($F).hseq_mem $b).2 $h208 |>.1; have hp208_cap := ($F).hp208_cap $h208
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  vl_eval_rv
))

macro "vl_eval_arm_11" F:ident b:ident h208:ident h224:ident : tactic => `(tactic| (
  have hB_eq := ($F).hB_eq; have hB_lt := ($F).hB_lt
  have hH_eq := ($F).hH_eq; have hH_lt := ($F).hH_lt
  have hDv_eq := ($F).hDv_eq; have hDv_lt := ($F).hDv_lt; have hDv_mod4 := ($F).hDv_mod4
  have hp200_ne0 := ($F).hp200_ne0; have hp200_b := ($F).hp200_b; have hp200_cap := ($F).hp200_cap
  have hp208_b := ($F).hp208_b; have hp224_b := ($F).hp224_b; have hp216_b := ($F).hp216_b
  have hbm_b := ($F).hbMem_b $b; have hbm_load := (($F).hbMem_eqnz $b $h224).1; have hp224_cap := ($F).hp224_cap $h224
  have hcu_m := ($F).hcu_mem $b
  have hcu0_load := hcu_m.1; have hcu1_load := hcu_m.2.2.1
  have hcu0_nn := hcu_m.2.2.2.2.1; have hcu_le := hcu_m.2.2.2.2.2.1; have hcu1_lt := hcu_m.2.2.2.2.2.2.2
  have hseq_load := (($F).hseq_mem $b).2 $h208 |>.1; have hp208_cap := ($F).hp208_cap $h208
  have hseq_lt := ($F).hseq_lt $b; have hmax_lt := ($F).hmax_idx_lt $b; have hns_lt := ($F).hns_lt $b
  vl_eval_rv
))


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«e190de16ea».Structural
