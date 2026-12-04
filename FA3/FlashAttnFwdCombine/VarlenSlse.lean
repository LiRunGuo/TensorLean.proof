import FA3.FlashAttnFwdCombine.Varlen
import FA3.FlashAttnFwdCombine.NonVarlen

/-! O(|DAG|) `sLSE` `max_valid_idx` replay tactics (`vl_slse16_eval_mvi`, `vl_slse8_eval_mvi`)
for all 27 Varlen `FA-3/FlashAttnFwdCombine` instances (`BM ∈ {16, 8}`, `logS ∈ {4..8}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen FA_3.FlashAttnFwdCombine.NonVarlenDriver
open FA_3.FlashAttnFwdCombine.VarlenBase FA_3.FlashAttnFwdCombine.Varlen

namespace FA_3.FlashAttnFwdCombine.VarlenSlse

section Lemmas

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem evalIntRV_vl_sLSE_base_zero_and {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (tAct cond : SymTerm) {eqAddr : SymTerm}
    (heq : evalIntRV rv env M eqAddr = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) tAct (.app2 (.pbin .and) cond eqAddr)) = some 0 :=
  Varlen.evalIntRV_pbin_and_right0 (Varlen.evalIntRV_pbin_and_right0 heq)

theorem evalIntRV_vl_sLSE_base_match_one_and {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tAct cond eqAddr : SymTerm}
    (ht : evalIntRV rv env M tAct = some 1)
    (hcond : evalIntRV rv env M cond = some 1)
    (heq : evalIntRV rv env M eqAddr = some 1) :
    evalIntRV rv env M (.app2 (.pbin .and) tAct (.app2 (.pbin .and) cond eqAddr)) = some 1 :=
  evalIntRV_pbin_and_ones ht (evalIntRV_pbin_and_ones hcond heq)

theorem evalIntRV_vl_sLSE_base_match_zero_and {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (tAct eqAddr : SymTerm) {cond : SymTerm}
    (hcond : evalIntRV rv env M cond = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) tAct (.app2 (.pbin .and) cond eqAddr)) = some 0 :=
  Varlen.evalIntRV_pbin_and_right0 (Varlen.evalIntRV_pbin_and_left0 hcond)

theorem evalIntRV_vl_warp_gt31_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ)) (hv : v < 256) (hgt : 31 < v) :
    evalIntRV rv env M (.app2 (.setp .gt ⟨.u, .w32⟩) tc (.const 31)) = some 1 := by
  have hc := evalIntRV_setp (c := .gt) (t := ⟨.u, .w32⟩) htc (evalIntRV_const rv env M 31)
  simp only [ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (v : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (by norm_num : (0 : ℤ) ≤ 31) (by norm_num : (31 : ℤ) < 2 ^ 32)] at hc
  rw [hc, Option.some.injEq]; simp [show (31 : ℤ) < (v : ℤ) by omega]

theorem evalIntRV_vl_warp_gt31_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ)) (hle : v ≤ 31) :
    evalIntRV rv env M (.app2 (.setp .gt ⟨.u, .w32⟩) tc (.const 31)) = some 0 := by
  have hc := evalIntRV_setp (c := .gt) (t := ⟨.u, .w32⟩) htc (evalIntRV_const rv env M 31)
  simp only [ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (v : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (by norm_num : (0 : ℤ) ≤ 31) (by norm_num : (31 : ℤ) < 2 ^ 32)] at hc
  rw [hc, Option.some.injEq]; simp [show ¬((v : ℤ) > 31) by omega]

theorem evalIntRV_vl_bTerm_selp_t27 (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env)
    (b : Fin B) (hb : ctaBidb L rv cid = (b : ℤ)) (tFall : SymTerm) :
    evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidZ))
      (.app3 .selp vl_t26 (.const 0) (.app3 .selp vl_t27 vl_t52 tFall))) = some (b : ℤ) := by
  rcases F.halgo_01 with h0 | h1
  · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
    simp only [ctaBidb, h0, ↓reduceIte] at hb
    have hcz : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) :=
      evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he
    rw [hb] at hcz
    exact evalIntRV_selp_true_int h25 hcz
  · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
    simp only [ctaBidb, h1, one_ne_zero, ↓reduceIte] at hb
    have h52 : evalIntRV rv env M₀ vl_t52 = some (b : ℤ) := by
      have h := evalIntRV_cutValue (s := 141) (w := .w32)
        (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
      have h' : evalIntRV rv env M₀ vl_t52 = some (rv.cuts 141 (vlCtaKey cid) 0) := by
        simpa [vl_t52, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
      rw [h', hb]
    exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26 (evalIntRV_selp_true_int h27 h52))

theorem evalIntRV_vl_bTerm_selp_or (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env)
    (b : Fin B) (hb : ctaBidb L rv cid = (b : ℤ)) (tOther tFall : SymTerm) :
    evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidZ))
      (.app3 .selp vl_t26 (.const 0)
        (.app3 .selp (.app2 (.pbin .or) vl_t27 tOther) vl_t52 tFall))) = some (b : ℤ) := by
  rcases F.halgo_01 with h0 | h1
  · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
    simp only [ctaBidb, h0, ↓reduceIte] at hb
    have hcz : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) :=
      evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he
    rw [hb] at hcz
    exact evalIntRV_selp_true_int h25 hcz
  · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
    simp only [ctaBidb, h1, one_ne_zero, ↓reduceIte] at hb
    have h52 : evalIntRV rv env M₀ vl_t52 = some (b : ℤ) := by
      have h := evalIntRV_cutValue (s := 141) (w := .w32)
        (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
      have h' : evalIntRV rv env M₀ vl_t52 = some (rv.cuts 141 (vlCtaKey cid) 0) := by
        simpa [vl_t52, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
      rw [h', hb]
    exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26
      (evalIntRV_selp_true_int (evalIntRV_pbin_or_left h27) h52))

theorem evalIntRV_vl_rowBase_selp16_t27 (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) {mb : ℕ} (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hmb16 : (mb : ℤ) * 16 < 2 ^ 31) (tFall : SymTerm) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
        (.app3 .selp vl_t26 (.const 0) (.app3 .selp vl_t27 vl_t46 tFall))) (.const 4)) =
      some ((mb : ℤ) * 16) := by
  have hsel : evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
      (.app3 .selp vl_t26 (.const 0) (.app3 .selp vl_t27 vl_t46 tFall))) = some (mb : ℤ) := by
    rcases F.halgo_01 with h0 | h1
    · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
      simp only [ctaMBlock, h0, ↓reduceIte] at hmb
      have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) :=
        evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) he
      rw [hmb] at hcx; exact evalIntRV_selp_true_int h25 hcx
    · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
      simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte] at hmb
      have h46 : evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
        have h := evalIntRV_cutValue (s := 143) (w := .w32)
          (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
        have h' : evalIntRV rv env M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
          simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
        rw [h', hmb]
      exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26 (evalIntRV_selp_true_int h27 h46))
  have h := evalIntRV_shl32_exact (bas := .b) (k := 4) hsel (evalIntRV_const _ _ _ 4) (by decide) (by positivity) (by omega)
  simpa [vl_t25] using h

theorem evalIntRV_vl_rowBase_selp16_or (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) {mb : ℕ} (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hmb16 : (mb : ℤ) * 16 < 2 ^ 31) (tOther tFall : SymTerm) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
        (.app3 .selp vl_t26 (.const 0)
          (.app3 .selp (.app2 (.pbin .or) vl_t27 tOther) vl_t46 tFall))) (.const 4)) =
      some ((mb : ℤ) * 16) := by
  have hsel : evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
      (.app3 .selp vl_t26 (.const 0)
        (.app3 .selp (.app2 (.pbin .or) vl_t27 tOther) vl_t46 tFall))) = some (mb : ℤ) := by
    rcases F.halgo_01 with h0 | h1
    · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
      simp only [ctaMBlock, h0, ↓reduceIte] at hmb
      have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) :=
        evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) he
      rw [hmb] at hcx; exact evalIntRV_selp_true_int h25 hcx
    · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
      simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte] at hmb
      have h46 : evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
        have h := evalIntRV_cutValue (s := 143) (w := .w32)
          (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
        have h' : evalIntRV rv env M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
          simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
        rw [h', hmb]
      exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26
        (evalIntRV_selp_true_int (evalIntRV_pbin_or_left h27) h46))
  have h := evalIntRV_shl32_exact (bas := .b) (k := 4) hsel (evalIntRV_const _ _ _ 4) (by decide) (by positivity) (by omega)
  simpa [vl_t25] using h

theorem evalIntRV_vl_rowBase_selp8_t27 (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) {mb : ℕ} (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hmb8 : (mb : ℤ) * 8 < 2 ^ 31) (tFall : SymTerm) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
        (.app3 .selp vl_t26 (.const 0) (.app3 .selp vl_t27 vl_t46 tFall))) (.const 3)) =
      some ((mb : ℤ) * 8) := by
  have hsel : evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
      (.app3 .selp vl_t26 (.const 0) (.app3 .selp vl_t27 vl_t46 tFall))) = some (mb : ℤ) := by
    rcases F.halgo_01 with h0 | h1
    · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
      simp only [ctaMBlock, h0, ↓reduceIte] at hmb
      have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) :=
        evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) he
      rw [hmb] at hcx; exact evalIntRV_selp_true_int h25 hcx
    · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
      simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte] at hmb
      have h46 : evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
        have h := evalIntRV_cutValue (s := 143) (w := .w32)
          (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
        have h' : evalIntRV rv env M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
          simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
        rw [h', hmb]
      exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26 (evalIntRV_selp_true_int h27 h46))
  have h := evalIntRV_shl32_exact (bas := .b) (k := 3) hsel (evalIntRV_const _ _ _ 3) (by decide) (by positivity) (by omega)
  simpa [vl_t25] using h

theorem evalIntRV_vl_rowBase_selp8_or (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) {mb : ℕ} (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hmb8 : (mb : ℤ) * 8 < 2 ^ 31) (tOther tFall : SymTerm) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩)
      (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
        (.app3 .selp vl_t26 (.const 0)
          (.app3 .selp (.app2 (.pbin .or) vl_t27 tOther) vl_t46 tFall))) (.const 3)) =
      some ((mb : ℤ) * 8) := by
  have hsel : evalIntRV rv env M₀ (.app3 .selp vl_t25 (.var (.sreg .ctaidX))
      (.app3 .selp vl_t26 (.const 0)
        (.app3 .selp (.app2 (.pbin .or) vl_t27 tOther) vl_t46 tFall))) = some (mb : ℤ) := by
    rcases F.halgo_01 with h0 | h1
    · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
      simp only [ctaMBlock, h0, ↓reduceIte] at hmb
      have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) :=
        evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) he
      rw [hmb] at hcx; exact evalIntRV_selp_true_int h25 hcx
    · have ⟨h25, h26, h27, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
      simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte] at hmb
      have h46 : evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
        have h := evalIntRV_cutValue (s := 143) (w := .w32)
          (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
        have h' : evalIntRV rv env M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
          simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using h
        rw [h', hmb]
      exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26
        (evalIntRV_selp_true_int (evalIntRV_pbin_or_left h27) h46))
  have h := evalIntRV_shl32_exact (bas := .b) (k := 3) hsel (evalIntRV_const _ _ _ 3) (by decide) (by positivity) (by omega)
  simpa [vl_t25] using h

theorem evalIntRV_vl_t45_rv (rv : RunVal 𝕜) {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits) (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ (.app3 .selp vl_t6 (.app1 .pnot vl_t7) (.const 1)) = some 1 :=
  (evalIntRV_vl_t45 (rv := rv) F he).2

theorem evalIntRV_vl_lse_div_mod_bounds {row seq : ℤ}
    (hrow0 : 0 ≤ row) (hrow31 : row < 2 ^ 31) (hseq_pos : 0 < seq) :
    1 ≤ seq ∧ 0 ≤ row / seq ∧ row / seq < 2 ^ 31 ∧ 0 ≤ row % seq ∧ row % seq < 2 ^ 31 := by
  have hh0 : 0 ≤ row / seq := Int.ediv_nonneg hrow0 (le_of_lt hseq_pos)
  have hhl : row / seq < 2 ^ 31 := lt_of_le_of_lt (Int.ediv_le_self _ hrow0) hrow31
  have hi0 : 0 ≤ row % seq := Int.emod_nonneg _ (ne_of_gt hseq_pos)
  have hil : row % seq < 2 ^ 31 := by
    have := Int.emod_add_mul_ediv row seq
    have : 0 ≤ seq * (row / seq) := mul_nonneg (le_of_lt hseq_pos) hh0
    omega
  exact ⟨by omega, hh0, hhl, hi0, hil⟩

theorem evalIntRV_vl_lse_accum_addr_sbh_of_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {tS tCu tH tI : SymTerm} {s cu row seq : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hs : evalIntRV rv env M tS = some s)
    (hcu : evalIntRV rv env M tCu = some cu)
    (hh : evalIntRV rv env M tH = some (row / seq))
    (hi : evalIntRV rv env M tI = some (row % seq))
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31)
    (hrow0 : 0 ≤ row) (hrow31 : row < 2 ^ 31) (hseq_pos : 0 < seq) :
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tS)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tH)
    let iTerm := SymTerm.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tI
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) sTerm tCu) hTerm) iTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         (row / seq) * signedBits .w64 (paramInt L 104 .w64) +
         (row % seq) + cu) * 4) % 2 ^ 64) := by
  obtain ⟨_, hh0, hhl, hi0, hil⟩ := evalIntRV_vl_lse_div_mod_bounds hrow0 hrow31 hseq_pos
  exact evalIntRV_vl_lse_accum_addr_sbh he hp72 hp96 hp104 hs hcu hh hi hs0 hsl hh0 hhl hi0 hil

theorem evalIntRV_vl_lse_accum_addr_hcs_of_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {tS tCu tH tI : SymTerm} {s cu row seq : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hs : evalIntRV rv env M tS = some s)
    (hcu : evalIntRV rv env M tCu = some cu)
    (hh : evalIntRV rv env M tH = some (row / seq))
    (hi : evalIntRV rv env M tI = some (row % seq))
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31)
    (hrow0 : 0 ≤ row) (hrow31 : row < 2 ^ 31) (hseq_pos : 0 < seq) :
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tS)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tH)
    let iTerm := SymTerm.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tI
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) hTerm tCu) iTerm) sTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         (row / seq) * signedBits .w64 (paramInt L 104 .w64) +
         (row % seq) + cu) * 4) % 2 ^ 64) := by
  obtain ⟨_, hh0, hhl, hi0, hil⟩ := evalIntRV_vl_lse_div_mod_bounds hrow0 hrow31 hseq_pos
  exact evalIntRV_vl_lse_accum_addr_hcs he hp72 hp96 hp104 hs hcu hh hi hs0 hsl hh0 hhl hi0 hil

theorem evalIntRV_vl_rowS_of_rb {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tRb tRl : SymTerm} {rb rl : ℤ}
    (hrb : evalIntRV rv env M tRb = some rb)
    (hrl : evalIntRV rv env M tRl = some rl)
    (h0 : 0 ≤ rb + rl) (hlt : rb + rl < 2 ^ 31) :
    evalIntRV rv env M (signed32Term (.app2 (.ibin .add ⟨.s, .w32⟩) tRb tRl)) = some (rb + rl) :=
  evalIntRV_signed32_of_lt (evalIntRV_add32_exact (bas := .s) hrb hrl h0 (by omega)) h0 hlt

/-- Context bundle for Varlen `kBlockM = 16` `sLSE` `max_valid_idx` replay. -/
structure VlSlse16Ctx {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (L : Launch 𝕜) (cid : Dim3) (t : ℕ) (b : Fin B) (mb : ℕ)
    (tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm)
    (F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits) : Prop where
  he : EnvAgrees L cid t env
  hb : ctaBidb L rv cid = (b : ℤ)
  hmb : ctaMBlock L rv cid = (mb : ℤ)
  hact : evalIntRV rv env M₀ tAct = some 1
  hrb : evalIntRV rv env M₀ tRb = some ((mb : ℤ) * 16)
  hmx : evalIntRV rv env M₀ tMaxIdx = some ((H : ℤ) * (seqlen_q b : ℤ))
  hns : evalIntRV rv env M₀ tNs = some (numSplits b : ℤ)
  hcu : evalIntRV rv env M₀ tCu = some (cuStartOf L M₀ b)
  hmod16 : evalIntRV rv env M₀ tMod16 = some ((t % 16 : ℕ) : ℤ)
  haddr0 : evalIntRV rv env M₀ tAddr0 = some ((swiz16 t : ℤ) * 4)
  ht_lt : t < 256
  hrow_lt : (mb : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)
  hmx_lt : (H : ℤ) * (seqlen_q b : ℤ) < 2 ^ 31
  hns_lt : (numSplits b : ℤ) < 2 ^ 31
  hseq_pos : 0 < (seqlen_q b : ℤ)
  hmaxS_le : (maxS : ℤ) ≤ 2 ^ 31
  hLSE : ∀ s : ℕ, (s : ℤ) < (numSplits b : ℤ) →
    let row := (mb : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
    let p := paramInt L 72 .w64 +
      ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (row / (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
       (row % (seqlen_q b : ℤ)) +
       cuStartOf L M₀ b) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)

theorem VlSlse16Ctx.hrow0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    0 ≤ (mb : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) := by positivity

theorem VlSlse16Ctx.hcx16_lt {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    (mb : ℤ) * 16 < 2 ^ 31 := by
  have := ctx.hrow_lt; have := ctx.hmx_lt; omega

theorem VlSlse16Ctx.hns0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    (0 : ℤ) ≤ (numSplits b : ℤ) := Int.natCast_nonneg _

theorem VlSlse16Ctx.hmaxS0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    (0 : ℤ) ≤ (maxS : ℤ) := Int.natCast_nonneg _

theorem VlSlse16Ctx.eval_addr_k {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F)
    {bas : Basic} (off : ℤ) (hoff0 : 0 ≤ off) (hoff1 : off + 1024 < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) tAddr0 (.const off)) =
      some ((swiz16 t : ℤ) * 4 + off) := by
  have hsw := swiz16_lt_256 t ctx.ht_lt
  exact evalIntRV_add32_exact (bas := bas) ctx.haddr0 (evalIntRV_const rv env M₀ off) (by omega) (by omega)

theorem VlSlse16Ctx.addr_k_bounds {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F)
    (off : ℤ) :
    off ≤ (swiz16 t : ℤ) * 4 + off ∧ (swiz16 t : ℤ) * 4 + off < off + 1024 := by
  have hsw := swiz16_lt_256 t ctx.ht_lt; omega

theorem VlSlse16Ctx.addr0_bounds {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    (0 : ℤ) ≤ (swiz16 t : ℤ) * 4 ∧ (swiz16 t : ℤ) * 4 < 0 + 1024 := by
  have hsw := swiz16_lt_256 t ctx.ht_lt; omega

theorem VlSlse16Ctx.eval_split_off {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F)
    (k16 : ℕ) (hk : ((k16 : ℤ) + 16) ≤ (maxS : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) tMod16 (.const (k16 : ℤ))) = some (((t % 16 + k16 : ℕ) : ℤ)) ∧
      0 ≤ (((t % 16 + k16 : ℕ) : ℤ)) ∧ (((t % 16 + k16 : ℕ) : ℤ)) < (maxS : ℤ) := by
  have hlt : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have hmax := ctx.hmaxS_le
  have ha := evalIntRV_add32_exact (bas := .s) ctx.hmod16 (evalIntRV_const rv env M₀ k16) (by omega) (by omega)
  refine ⟨?_, Int.natCast_nonneg _, by omega⟩
  rw [ha]; push_cast; rfl

theorem VlSlse16Ctx.eval_split0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F)
    (h16 : (16 : ℤ) ≤ (maxS : ℤ)) :
    evalIntRV rv env M₀ tMod16 = some ((t % 16 : ℕ) : ℤ) ∧
      0 ≤ ((t % 16 : ℕ) : ℤ) ∧ ((t % 16 : ℕ) : ℤ) < (maxS : ℤ) := by
  have hlt : t % 16 < 16 := Nat.mod_lt _ (by decide)
  exact ⟨ctx.hmod16, Int.natCast_nonneg _, by omega⟩

theorem VlSlse16Ctx.hseq1 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 : SymTerm}
    {F : PreFactsVL 16 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse16Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F) :
    (1 : ℤ) ≤ (seqlen_q b : ℤ) := by have := ctx.hseq_pos; omega

theorem VlSlse16Ctx.fsetp_num_exists {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {e : SymTerm} {x : ExtReal 𝕜}
    (he : evalRunVal rv env M e = some (.num .fp32 x)) :
    ∃ b : Bool, evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) e (.const 4286578688)) =
      some (if b then 1 else 0) :=
  Slse16Ctx.fsetp_num_exists he

/-- Context bundle for Varlen `kBlockM = 8` `sLSE` `max_valid_idx` replay. -/
structure VlSlse8Ctx {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (L : Launch 𝕜) (cid : Dim3) (t : ℕ) (b : Fin B) (mb : ℕ)
    (tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm)
    (F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits) : Prop where
  he : EnvAgrees L cid t env
  hb : ctaBidb L rv cid = (b : ℤ)
  hmb : ctaMBlock L rv cid = (mb : ℤ)
  hact : evalIntRV rv env M₀ tAct = some 1
  hrb : evalIntRV rv env M₀ tRb = some ((mb : ℤ) * 8)
  hmx : evalIntRV rv env M₀ tMaxIdx = some ((H : ℤ) * (seqlen_q b : ℤ))
  hns : evalIntRV rv env M₀ tNs = some (numSplits b : ℤ)
  hcu : evalIntRV rv env M₀ tCu = some (cuStartOf L M₀ b)
  hmod32 : evalIntRV rv env M₀ tMod32 = some ((t % 32 : ℕ) : ℤ)
  haddr0 : evalIntRV rv env M₀ tAddr0 = some ((swiz8ChunkAddr t 0 : ℕ) : ℤ)
  ht_lt : t < 256
  hrow_lt : (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)
  hmx_lt : (H : ℤ) * (seqlen_q b : ℤ) < 2 ^ 31
  hns_lt : (numSplits b : ℤ) < 2 ^ 31
  hseq_pos : 0 < (seqlen_q b : ℤ)
  hmaxS_le : (maxS : ℤ) ≤ 256
  hLSE : ∀ s : ℕ, (s : ℤ) < (numSplits b : ℤ) →
    let row := (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ)
    let p := paramInt L 72 .w64 +
      ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (row / (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
       (row % (seqlen_q b : ℤ)) +
       cuStartOf L M₀ b) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)

theorem VlSlse8Ctx.hrow0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F) :
    0 ≤ (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ) := by positivity

theorem VlSlse8Ctx.hcx8_lt {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F) :
    (mb : ℤ) * 8 < 2 ^ 31 := by
  have := ctx.hrow_lt; have := ctx.hmx_lt; omega

theorem VlSlse8Ctx.hns0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F) :
    (0 : ℤ) ≤ (numSplits b : ℤ) := Int.natCast_nonneg _

theorem VlSlse8Ctx.hmaxS0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (_ : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F) :
    (0 : ℤ) ≤ (maxS : ℤ) := Int.natCast_nonneg _

theorem VlSlse8Ctx.eval_split_off {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F)
    (k32 : ℕ) (hk : ((k32 : ℤ) + 32) ≤ (maxS : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) tMod32 (.const (k32 : ℤ))) = some (((t % 32 + k32 : ℕ) : ℤ)) ∧
      0 ≤ (((t % 32 + k32 : ℕ) : ℤ)) ∧ (((t % 32 + k32 : ℕ) : ℤ)) < (maxS : ℤ) := by
  have hlt : t % 32 < 32 := Nat.mod_lt _ (by decide)
  have hmax := ctx.hmaxS_le
  have ha := evalIntRV_add32_exact (bas := .s) ctx.hmod32 (evalIntRV_const rv env M₀ k32) (by omega) (by omega)
  refine ⟨?_, Int.natCast_nonneg _, by omega⟩
  rw [ha]; push_cast; rfl

theorem VlSlse8Ctx.eval_split0 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F)
    (h32 : (32 : ℤ) ≤ (maxS : ℤ)) :
    evalIntRV rv env M₀ tMod32 = some ((t % 32 : ℕ) : ℤ) ∧
      0 ≤ ((t % 32 : ℕ) : ℤ) ∧ ((t % 32 : ℕ) : ℤ) < (maxS : ℤ) := by
  have hlt : t % 32 < 32 := Nat.mod_lt _ (by decide)
  exact ⟨ctx.hmod32, Int.natCast_nonneg _, by omega⟩

theorem VlSlse8Ctx.hseq1 {B H Dv BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {b : Fin B} {mb : ℕ}
    {tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 : SymTerm}
    {F : PreFactsVL 8 BK maxS L M₀ B H Dv seqlen_q numSplits}
    (ctx : VlSlse8Ctx rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod32 tAddr0 F) :
    (1 : ℤ) ≤ (seqlen_q b : ℤ) := by have := ctx.hseq_pos; omega

theorem VlSlse8Ctx.fsetp_num_exists {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {e : SymTerm} {x : ExtReal 𝕜}
    (he : evalRunVal rv env M e = some (.num .fp32 x)) :
    ∃ b : Bool, evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) e (.const 4286578688)) =
      some (if b then 1 else 0) :=
  Slse16Ctx.fsetp_num_exists he

end Lemmas

section Tactic16

open Lean Meta Elab Tactic

private structure VlSlse16Info where
  ctxPrf : Expr
  rv : Expr
  env : Expr
  mem : Expr
  L : Expr
  cid : Expr
  t : Expr
  b : Expr
  tAct : Expr
  tRb : Expr
  tMaxIdx : Expr
  tNs : Expr
  tCu : Expr
  tMod16 : Expr
  tAddr0 : Expr
  F : Expr
  maxS : Expr
  seq : Expr
  ns : Expr

private structure VlSlse16State where
  goal : MVarId
  defMemo : Std.HashMap Expr Expr := {}
  baseZeroMemo : Std.HashMap Expr Expr := {}
  nextIdx : Nat := 0

private abbrev VlSlse16M := ReaderT VlSlse16Info (StateRefT VlSlse16State MetaM)

private def noteL16 (pfx : String) (val : Expr) : VlSlse16M Expr := do
  let st ← get
  let nm := Name.mkSimple s!"{pfx}{st.nextIdx}"
  let (fv, g') ← st.goal.note nm val
  set { st with goal := g', nextIdx := st.nextIdx + 1 }
  return mkFVar fv

private partial def unfoldSym16 (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match_expr e with
  | SymTerm.const _ => return e
  | SymTerm.var _ => return e
  | SymTerm.app1 _ _ => return e
  | SymTerm.app2 _ _ _ => return e
  | SymTerm.app3 _ _ _ _ => return e
  | SymTerm.unknown => return e
  | _ =>
    if let some e' ← unfoldDefinition? e then unfoldSym16 e' else return e

private partial def intLit16? (e : Expr) : MetaM (Option ℤ) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some (n : ℤ)
  match_expr e with
  | OfNat.ofNat _ n _ => return (n.rawNatLit?).map fun k => (k : ℤ)
  | Int.ofNat n => return (n.rawNatLit?).map fun k => (k : ℤ)
  | Int.negSucc n => return (n.rawNatLit?).map fun k => -((k : ℤ) + 1)
  | Neg.neg _ _ a => return (← intLit16? a).map fun z => -z
  | _ => return none

private def proveDec16 (prop : Expr) : MetaM Expr := do
  let dec ← synthInstance (← mkAppM ``Decidable #[prop])
  let rflP ← mkEqRefl (mkConst ``Bool.true)
  mkAppOptM ``of_decide_eq_true #[prop, dec, rflP]

private partial def proveDef16 (addrK hdefAddrK e : Expr) : VlSlse16M Expr := do
  if e == addrK then return hdefAddrK
  if let some p := (← get).defMemo.get? e then return p
  let info ← read
  let w ← (← get).goal.withContext (unfoldSym16 e)
  if w == addrK then return hdefAddrK
  let prf ← match_expr w with
    | SymTerm.const z => (← get).goal.withContext (mkAppM ``definedRV_const #[info.rv, info.env, info.mem, z])
    | SymTerm.app1 fn a =>
      let ha ← proveDef16 addrK hdefAddrK a
      (← get).goal.withContext do
        let fn ← whnf fn
        match_expr fn with
        | Fn1.pnot => mkAppM ``definedRV_pnot #[ha]
        | Fn1.cvt ss sw ds dw rw => mkAppM ``definedRV_cvt #[ss, sw, ds, dw, rw, ha]
        | _ => throwError "vl_slse16: unsupported app1 in proveDef16: {fn}"
    | SymTerm.app2 fn a b =>
      let ha ← proveDef16 addrK hdefAddrK a
      let hb ← proveDef16 addrK hdefAddrK b
      (← get).goal.withContext do
        let fn ← whnf fn
        match_expr fn with
        | Fn2.ibin op ity =>
          let htot ← mkFreshExprMVar (← mkAppM ``Or #[← mkEq op (mkConst ``IBin.add),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.sub),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.mulLo),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.mulHi),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.and),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.or),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.xor),
            ← mkAppM ``Or #[← mkEq op (mkConst ``IBin.max), ← mkEq op (mkConst ``IBin.min)]]]]]]]]) .syntheticOpaque
          let _ ← Elab.runTactic htot.mvarId! (← `(tactic| simp))
          mkAppM ``definedRV_ibin_total #[ity, ← instantiateMVars htot, ha, hb]
        | Fn2.shl ity => mkAppM ``definedRV_shl #[ity, ha, hb]
        | Fn2.shr ity => mkAppM ``definedRV_shr #[ity, ha, hb]
        | Fn2.setp c ity => mkAppM ``definedRV_setp #[c, ity, ha, hb]
        | Fn2.pbin op => mkAppM ``definedRV_pbin #[op, ha, hb]
        | Fn2.zcmp c => mkAppM ``definedRV_zcmp #[c, ha, hb]
        | _ => throwError "vl_slse16: unsupported app2 in proveDef16: {fn}"
    | _ => throwError "vl_slse16: unsupported term in proveDef16: {w}"
  let out ← noteL16 "d" prf
  modify fun s => { s with defMemo := s.defMemo.insert e out }
  return out

private def parseSwiz16WriteAddrV (e : Expr) : MetaM (ℤ × Option Expr × Expr) := do
  let w ← unfoldSym16 e
  match_expr w with
  | SymTerm.app2 fn a b =>
    let fn ← whnf fn
    match_expr fn with
    | Fn2.ibin op ity =>
      if (← whnf op).isConstOf ``IBin.add then
        let bw ← unfoldSym16 b
        match_expr bw with
        | SymTerm.const z =>
          let some zv ← intLit16? z | throwError "vl_slse16: non-lit offset {z}"
          let bas := (← whnf ity).getAppArgs[0]!
          let aw ← unfoldSym16 a
          match_expr aw with
          | SymTerm.app2 _ sw _ => return (zv, some bas, sw)
          | _ => throwError "vl_slse16: expected shl in {aw}"
        | _ => throwError "vl_slse16: expected const offset in {bw}"
      else throwError "vl_slse16: unexpected ibin {op}"
    | Fn2.shl _ => return (0, none, a)
    | _ => throwError "vl_slse16: unexpected writeAddr {fn}"
  | _ => throwError "vl_slse16: bad writeAddr {w}"

private def parseSwiz16ABV (sw : Expr) : MetaM (Expr × Expr) := do
  let w ← unfoldSym16 sw
  match_expr w with
  | SymTerm.app2 _ lhs _ =>
    let lw ← unfoldSym16 lhs
    match_expr lw with
    | SymTerm.app2 _ a b =>
      let bw ← unfoldSym16 b
      match_expr bw with
      | SymTerm.app2 _ b' _ =>
        let aw ← unfoldSym16 a
        match_expr aw with
        | SymTerm.app2 _ a' _ => return (a', b')
        | _ => return (a, b')
      | _ => throwError "vl_slse16: expected and15 in {bw}"
    | _ => throwError "vl_slse16: expected or in {lw}"
  | _ => throwError "vl_slse16: expected xor in {w}"

/-- Parse Varlen base: either `(tAct ∧ (cond ∧ eqAddr)) ∨ (eqTid ∧ (cond ∧ eqAddr))` (isOr=true)
or `tAct ∧ (cond ∧ eqAddr)` (isOr=false). -/
private def parseVlBase16 (baseE : Expr) : MetaM (Bool × Expr × Expr × Expr × Option Expr) := do
  let w ← unfoldSym16 baseE
  match_expr w with
  | SymTerm.app2 fn lhs rhs =>
    let fn ← whnf fn
    match_expr fn with
    | Fn2.pbin op =>
      let op ← whnf op
      if op.isConstOf ``PBin.or then
        let lw ← unfoldSym16 lhs
        let rw ← unfoldSym16 rhs
        let (tActE, condAll) ← match_expr lw with | SymTerm.app2 _ a c => pure (a, c) | _ => throwError "vl_slse16: bad or-lhs {lw}"
        let eqTidE ← match_expr rw with | SymTerm.app2 _ e _ => pure e | _ => throwError "vl_slse16: bad or-rhs {rw}"
        let cw ← unfoldSym16 condAll
        let (condE, eqAddrE) ← match_expr cw with | SymTerm.app2 _ c e => pure (c, e) | _ => throwError "vl_slse16: bad condAll {cw}"
        return (true, tActE, condE, eqAddrE, some eqTidE)
      else if op.isConstOf ``PBin.and then
        let cw ← unfoldSym16 rhs
        let (condE, eqAddrE) ← match_expr cw with | SymTerm.app2 _ c e => pure (c, e) | _ => throwError "vl_slse16: bad and-condAll {cw}"
        return (false, lhs, condE, eqAddrE, none)
      else throwError "vl_slse16: bad base pbin {op}"
    | _ => throwError "vl_slse16: bad base fn {fn}"
  | _ => throwError "vl_slse16: bad base {w}"

private partial def guardBaseLeaf16 (gE : Expr) : MetaM Expr := do
  let w ← unfoldSym16 gE
  match_expr w with
  | SymTerm.app2 fn lhs _ =>
    let fn ← whnf fn
    match_expr fn with
    | Fn2.pbin op =>
      if (← whnf op).isConstOf ``PBin.and then
        let lw ← unfoldSym16 lhs
        -- Stop if `gE` itself is a `tAct ∧ (cond ∧ eqAddr)` base!
        let isBase ← do
          let rw := match_expr w with | SymTerm.app2 _ _ r => r | _ => lhs
          let rww ← unfoldSym16 rw
          match_expr rww with
          | SymTerm.app2 f2 _ r2 =>
            let f2w ← whnf f2
            match_expr f2w with
            | Fn2.pbin op2 =>
              if (← whnf op2).isConstOf ``PBin.and then
                let r2w ← unfoldSym16 r2
                match_expr r2w with
                | SymTerm.app2 f3 _ _ => pure ((← whnf f3).isAppOf ``Fn2.setp)
                | _ => pure false
              else pure false
            | _ => pure false
          | _ => pure false
        if isBase then return gE else guardBaseLeaf16 lhs
      else return gE
    | _ => return gE
  | _ => return gE

private def proveBaseZero16 (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (baseE : Expr) : VlSlse16M Expr := do
  if let some p := (← get).baseZeroMemo.get? baseE then return p
  let g := (← get).goal
  let (isOr, tActE, condE, eqAddrE, eqTidE?) ← g.withContext (parseVlBase16 baseE)
  let eqW ← g.withContext (unfoldSym16 eqAddrE)
  let writeAddrE ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse16: bad eqAddr"
  let (offJ, bas?, swE) ← g.withContext (parseSwiz16WriteAddrV writeAddrE)
  if offJ == offK then throwError "vl_slse16: proveBaseZero16 on matching offset {offJ}"
  let (aE, bE) ← g.withContext (parseSwiz16ABV swE)
  let ha ← proveDef16 addrK hdefAddrK aE
  let hb ← proveDef16 addrK hdefAddrK bE
  let prf ← (← get).goal.withContext do
    let heq0 ← match bas? with
      | some bas =>
        let hlo0 ← proveDec16 (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
        let hlo1 ← proveDec16 (← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 63)])
        let hoff0 ← proveDec16 (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offJ])
        let hoff1 ← proveDec16 (← mkAppM ``LT.lt #[toExpr (offJ + 1024), toExpr ((2 : ℤ) ^ 32)])
        let hdisj ← proveDec16 (← mkAppM ``Or #[
          ← mkAppM ``LE.le #[toExpr (offJ + 1024), toExpr offK],
          ← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr offJ]])
        mkAppM ``evalIntRV_swiz16_eq_zero_off #[bas, ha, hb, haddrK, hloK, hhiK, hlo0, hlo1, hoff0, hoff1, hdisj]
      | none =>
        let hloGe ← proveDec16 (← mkAppM ``LE.le #[toExpr (1024 : ℤ), toExpr offK])
        let hlo1 ← proveDec16 (← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 63)])
        mkAppM ``evalIntRV_swiz16_eq_zero_0 #[ha, hb, haddrK, hloK, hhiK, hloGe, hlo1]
    if isOr then
      mkAppM ``evalIntRV_sLSE_base_zero #[tActE, condE, eqTidE?.get!, heq0]
    else
      mkAppM ``evalIntRV_vl_sLSE_base_zero_and #[tActE, condE, heq0]
  let out ← noteL16 "b0" prf
  modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE out }
  return out

private partial def proveGuardZero16 (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (gE : Expr) : VlSlse16M Expr := do
  if let some p := (← get).baseZeroMemo.get? gE then return p
  let baseLeaf ← (← get).goal.withContext (guardBaseLeaf16 gE)
  if baseLeaf == gE then
    return ← proveBaseZero16 addrK offK haddrK hloK hhiK hdefAddrK gE
  let gW ← (← get).goal.withContext (unfoldSym16 gE)
  match_expr gW with
  | SymTerm.app2 _ lhs rhs =>
    let hl ← proveGuardZero16 addrK offK haddrK hloK hhiK hdefAddrK lhs
    (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_left0_ex #[rhs, hl])
  | _ => proveBaseZero16 addrK offK haddrK hloK hhiK hdefAddrK gE

private def proveConjOne16 (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (cE : Expr) : VlSlse16M Expr := do
  let cW ← (← get).goal.withContext (unfoldSym16 cE)
  match_expr cW with
  | SymTerm.app1 _ bE =>
    let hb0 ← proveBaseZero16 addrK offK haddrK hloK hhiK hdefAddrK bE
    (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
  | SymTerm.app2 _ lhs rhs =>
    let lW ← (← get).goal.withContext (unfoldSym16 lhs)
    match_expr lW with
    | SymTerm.app1 _ bE =>
      let hb0 ← proveBaseZero16 addrK offK haddrK hloK hhiK hdefAddrK bE
      let hnot ← (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_or_left_ex #[rhs, hnot])
    | _ => throwError "vl_slse16: unexpected lhs in conj or: {lW}"
  | _ => throwError "vl_slse16: unexpected conj: {cW}"

private partial def proveGuardOne16 (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (activeBase hActiveBase gE : Expr) : VlSlse16M Expr := do
  if gE == activeBase then return hActiveBase
  let gW ← (← get).goal.withContext (unfoldSym16 gE)
  if gW == activeBase then return hActiveBase
  if ← (← get).goal.withContext (isDefEq gE activeBase) then return hActiveBase
  match_expr gW with
  | SymTerm.app2 _ lhs rhs =>
    let hl ← proveGuardOne16 addrK offK haddrK hloK hhiK hdefAddrK activeBase hActiveBase lhs
    let hr ← proveConjOne16 addrK offK haddrK hloK hhiK hdefAddrK rhs
    (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[hl, hr])
  | _ => throwError "vl_slse16: unexpected leaf in proveGuardOne16"

private partial def findSubBas16 (e : Expr) : MetaM Expr := do
  let w ← unfoldSym16 e
  match_expr w with
  | SymTerm.app2 f a _ =>
    let f ← whnf f
    match_expr f with
    | Fn2.shr _ =>
      let aw ← unfoldSym16 a
      match_expr aw with
      | SymTerm.app2 f2 _ _ =>
        let f2 ← whnf f2
        match_expr f2 with
        | Fn2.ibin op ity =>
          if (← whnf op).isConstOf ``IBin.sub then return (← whnf ity).getAppArgs[0]!
          else findSubBas16 a
        | _ => findSubBas16 a
      | _ => findSubBas16 a
    | _ => findSubBas16 a
  | _ => throwError "vl_slse16: cannot find sub in tc"

/-- Evaluate matching Varlen base (`offJ == offK`), returning `(isActive, hBase, hRowLoc, hSplitLoc)`. -/
private def evalMatchingBase16 (addrK : Expr) (offK : ℤ) (k16 : Nat) (haddrK : Expr)
    (baseE : Expr) (isLtBranch tcGt31 : Bool) (hCmp hWarpCmp : Expr) :
    VlSlse16M (Bool × Expr × Expr × Expr) := do
  let info ← read
  let g := (← get).goal
  let (isOr, tActE, condE, eqAddrE, eqTidE?) ← g.withContext (parseVlBase16 baseE)
  let eqW ← g.withContext (unfoldSym16 eqAddrE)
  let writeAddrE ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse16: bad eqAddr"
  let (_, bas?, swE) ← g.withContext (parseSwiz16WriteAddrV writeAddrE)
  let (_, tcE) ← g.withContext (parseSwiz16ABV swE)
  -- condE = ((rsE ∧ warpGuardE) ∧ tcLtE)
  let condW ← g.withContext (unfoldSym16 condE)
  let (rswE, tcLtE) ← g.withContext do
    match_expr condW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse16: bad cond"
  let rswW ← g.withContext (unfoldSym16 rswE)
  let (rsE, warpGuardE) ← g.withContext do
    match_expr rswW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse16: bad rsw"
  let rsW ← g.withContext (unfoldSym16 rsE)
  let (rowOkE, spGuardE) ← g.withContext do
    match_expr rsW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse16: bad rs"
  let spW ← g.withContext (unfoldSym16 spGuardE)
  let isLoad ← g.withContext do
    match_expr spW with | SymTerm.app1 _ _ => return false | _ => return true
  let wgW ← g.withContext (unfoldSym16 warpGuardE)
  let isWarpGt ← g.withContext do
    match_expr wgW with | SymTerm.app1 _ _ => return false | _ => return true
  let htc ← g.withContext do
    let hx ← if offK == 0 then
        mkAppM ``evalIntRV_swiz16_shr0 #[haddrK, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
      else
        let hoff0 ← proveDec16 (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
        let hoff1 ← proveDec16 (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
        let basSub ← findSubBas16 tcE
        mkAppOptM ``evalIntRV_swiz16_shr_sub
          #[none, none, none, none, none, none, none, none, none, some basSub, none, none, none,
            some haddrK, some (← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]), some hoff0, some hoff1]
    mkAppM ``evalIntRV_swiz16Inv_of_eq #[hx, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
  let htcN ← noteL16 "tc" htc
  let hadj ← (← get).goal.withContext do
    let htw_lt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
      ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit 16],
        ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 16]], mkNatLit 256]) .syntheticOpaque
    let _ ← Elab.runTactic htw_lt.mvarId! (← `(tactic| omega))
    mkAppM ``evalIntRV_swiz16_adj_lt256 #[htcN, ← instantiateMVars htw_lt]
  let hadjN ← noteL16 "adj" hadj
  let hrowLoc ← (← get).goal.withContext do
    mkAppM ``evalIntRV_swiz16_row_local #[htcN, hadjN, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
  let hrowLocN ← noteL16 "rl" hrowLoc
  let hsplitLoc ← (← get).goal.withContext do
    if k16 == 0 then
      mkAppM ``evalIntRV_swiz16_split_local0 #[hadjN, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
    else
      let hk ← proveDec16 (← mkAppM ``LT.lt #[mkNatLit k16, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]])
      mkAppM ``evalIntRV_swiz16_split_local_off #[hadjN, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf], hk]
  let hsplitLocN ← noteL16 "sl" hsplitLoc
  let active := (isLoad == isLtBranch) && (isWarpGt == tcGt31)
  let hBase ← (← get).goal.withContext do
    let htw_lt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
      ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit 16],
        ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 16]], mkNatLit 256]) .syntheticOpaque
    let _ ← Elab.runTactic htw_lt.mvarId! (← `(tactic| omega))
    let htw_lt ← instantiateMVars htw_lt
    let hwgRaw ← if tcGt31 then
        mkAppM ``evalIntRV_vl_warp_gt31_true #[htcN, htw_lt, hWarpCmp]
      else
        mkAppM ``evalIntRV_vl_warp_gt31_false #[htcN, hWarpCmp]
    let hwg ← if isWarpGt then pure hwgRaw
      else if tcGt31 then mkAppM ``evalIntRV_pnot_one #[hwgRaw]
      else mkAppM ``evalIntRV_pnot_zero #[hwgRaw]
    if isWarpGt != tcGt31 then
      let hrsw0 ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rsE, hwg]
      let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE, hrsw0]
      if isOr then mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE?.get!, hcond0]
      else mkAppM ``evalIntRV_vl_sLSE_base_match_zero_and #[tActE, eqAddrE, hcond0]
    else
      let sExpr ← if k16 == 0 then
          mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (← mkAppM ``HMod.hMod #[info.t, mkNatLit 16])]
        else
          mkAppOptM ``Nat.cast #[some (mkConst ``Int), none,
            some (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16])]
      let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sExpr]) .syntheticOpaque
      let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
      let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sExpr, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
      let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
      let hspLt ← if isLtBranch then
          mkAppM ``evalIntRV_sLSE_split_lt_true #[hsplitLocN, ← mkAppM ``VlSlse16Ctx.hns #[info.ctxPrf],
            ← instantiateMVars hs0, ← instantiateMVars hsl,
            ← mkAppM ``VlSlse16Ctx.hns0 #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hns_lt #[info.ctxPrf], hCmp]
        else
          mkAppM ``evalIntRV_sLSE_split_lt_false #[hsplitLocN, ← mkAppM ``VlSlse16Ctx.hns #[info.ctxPrf],
            ← instantiateMVars hs0, ← instantiateMVars hsl,
            ← mkAppM ``VlSlse16Ctx.hns0 #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hns_lt #[info.ctxPrf], hCmp]
      let hspGuard ← if isLoad then pure hspLt else
        if isLtBranch then mkAppM ``evalIntRV_pnot_one #[hspLt]
        else mkAppM ``evalIntRV_pnot_zero #[hspLt]
      if isLoad != isLtBranch then
        let hrs0 ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rowOkE, hspGuard]
        let hrsw0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[warpGuardE, hrs0]
        let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE, hrsw0]
        if isOr then mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE?.get!, hcond0]
        else mkAppM ``evalIntRV_vl_sLSE_base_match_zero_and #[tActE, eqAddrE, hcond0]
      else
        let hrowOk ← mkAppM ``evalIntRV_sLSE_row_ok #[
          ← mkAppM ``VlSlse16Ctx.hact #[info.ctxPrf],
          ← mkAppM ``VlSlse16Ctx.hrb #[info.ctxPrf],
          hrowLocN,
          ← mkAppM ``VlSlse16Ctx.hmx #[info.ctxPrf],
          ← mkAppM ``VlSlse16Ctx.hrow0 #[info.ctxPrf],
          ← mkAppM ``VlSlse16Ctx.hrow_lt #[info.ctxPrf],
          ← mkAppM ``VlSlse16Ctx.hmx_lt #[info.ctxPrf]]
        let htcLt ← mkAppM ``evalIntRV_sLSE_tc_lt256 #[htcN, htw_lt]
        let hcond1 ← mkAppM ``evalIntRV_pbin_and_ones
          #[← mkAppM ``evalIntRV_pbin_and_ones #[← mkAppM ``evalIntRV_pbin_and_ones #[hrowOk, hspGuard], hwg], htcLt]
        let heq1 ← match bas? with
          | some bas =>
            let hoff0 ← proveDec16 (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
            let hoff1 ← proveDec16 (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
            mkAppOptM ``evalIntRV_swiz16_eq_one_off
              #[none, none, none, none, none, none, none, none, none, none, none, none, some bas,
                none, some (toExpr offK), some hadjN, some htcN, some haddrK,
                some (← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]), some hoff0, some hoff1]
          | none =>
            let e0 ← mkAppM ``evalIntRV_swiz16_eq_one_0 #[hadjN, htcN, haddrK, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
            let ty0 ← whnf (← inferType e0)
            let eqTerm0 := (ty0.getAppArgs[1]!).getAppArgs.back!
            if ← isDefEq eqTerm0 eqAddrE then pure e0
            else mkAppM ``evalIntRV_swiz16_eq_one_0_shl #[hadjN, htcN, haddrK, ← mkAppM ``VlSlse16Ctx.ht_lt #[info.ctxPrf]]
        if isOr then
          mkAppM ``evalIntRV_sLSE_base_match_one #[eqTidE?.get!, ← mkAppM ``VlSlse16Ctx.hact #[info.ctxPrf], hcond1, heq1]
        else
          mkAppM ``evalIntRV_vl_sLSE_base_match_one_and #[← mkAppM ``VlSlse16Ctx.hact #[info.ctxPrf], hcond1, heq1]
  let hBaseN ← noteL16 (if active then "mAct" else "mInact") hBase
  return (active, hBaseN, hrowLocN, hsplitLocN)

/-- Collect ALL companion matching bases (`offJ == offK`) in `restE`. -/
private partial def findCompanionBases16 (offK : ℤ) (e : Expr) : MetaM (List Expr) := do
  let w ← unfoldSym16 e
  match_expr w with
  | SymTerm.app3 _ g' _ r' =>
    let b' ← guardBaseLeaf16 g'
    let (_, _, _, eq', _) ← parseVlBase16 b'
    let eqW' ← unfoldSym16 eq'
    let wa' ← match_expr eqW' with | SymTerm.app2 _ wa _ => pure wa | _ => return []
    let (oj', _, _) ← parseSwiz16WriteAddrV wa'
    let tail ← findCompanionBases16 offK r'
    if oj' == offK then return b' :: tail else return tail
  | _ => return []

/-- Prove Varlen `LSE_partial` byte address for `initCell` value branch `vE`. -/
private def proveVlLseAddr16 (info : VlSlse16Info) (hRowLoc hSplitLoc : Expr) (k16 : Nat)
    (vE : Expr) : MetaM Expr := do
  let vW ← unfoldSym16 vE
  let addrLse ← match_expr vW with
    | SymTerm.app1 _ a => pure a
    | _ => throwError "vl_slse16: expected initCell in {vW}"
  let addrW ← unfoldSym16 addrLse
  let shlE ← match_expr addrW with
    | SymTerm.app2 _ _ s => pure s
    | _ => throwError "vl_slse16: expected add p72 in {addrW}"
  let shlW ← unfoldSym16 shlE
  let idxSumE ← match_expr shlW with
    | SymTerm.app2 _ idx _ => pure idx
    | _ => throwError "vl_slse16: expected shl 2 in {shlW}"
  let idxW ← unfoldSym16 idxSumE
  -- Distinguish Order S `(((sTerm + tCu) + hTerm) + iTerm)` vs Order H `(((hTerm + tCu) + iTerm) + sTerm)`.
  let (isOrderS, hTermE, iTermE) ← match_expr idxW with
    | SymTerm.app2 _ lhs rhs =>
      let rhsW ← unfoldSym16 rhs
      match_expr rhsW with
      | SymTerm.app1 _ iE =>
        let lhsW ← unfoldSym16 lhs
        match_expr lhsW with
        | SymTerm.app2 _ _ hMul =>
          let hmW ← unfoldSym16 hMul
          match_expr hmW with
          | SymTerm.app2 _ _ hCvt =>
            let hcW ← unfoldSym16 hCvt
            match_expr hcW with
            | SymTerm.app1 _ hE => pure (true, hE, iE)
            | _ => throwError "vl_slse16: expected cvtData in hMul"
          | _ => throwError "vl_slse16: expected mulLo in hMul"
        | _ => throwError "vl_slse16: expected add in Order S"
      | _ =>
        let lhsW ← unfoldSym16 lhs
        match_expr lhsW with
        | SymTerm.app2 _ hcE iCvt =>
          let iW ← unfoldSym16 iCvt
          let iE ← match_expr iW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse16: bad iCvt"
          let hcW ← unfoldSym16 hcE
          let hMul ← match_expr hcW with | SymTerm.app2 _ x _ => pure x | _ => throwError "vl_slse16: bad hcE"
          let hmW ← unfoldSym16 hMul
          let hCvt ← match_expr hmW with | SymTerm.app2 _ _ x => pure x | _ => throwError "vl_slse16: bad hMul"
          let hW ← unfoldSym16 hCvt
          let hE ← match_expr hW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse16: bad hCvt"
          pure (false, hE, iE)
        | _ => throwError "vl_slse16: expected add in Order H"
    | _ => throwError "vl_slse16: expected add in idxSum"
  -- Inspect `hTermE = selp t45 (selp cond (ediv rowS seqS) cut) fast`
  let hEW ← unfoldSym16 hTermE
  let (_, hIn, hFast) ← match_expr hEW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse16: bad hTermE"
  let hInW ← unfoldSym16 hIn
  let (_, edivE, hCut) ← match_expr hInW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse16: bad hIn"
  let edivW ← unfoldSym16 edivE
  let (rowSE, seqSE) ← match_expr edivW with | SymTerm.app2 _ r s => pure (r, s) | _ => throwError "vl_slse16: bad ediv"
  let iEW ← unfoldSym16 iTermE
  let (_, iIn, iFast) ← match_expr iEW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse16: bad iTermE"
  let iInW ← unfoldSym16 iIn
  let (_, _, iCut) ← match_expr iInW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse16: bad iIn"
  -- Evaluate `rowSE = signed32Term (tRb_w + trowloc)`
  let rowSW ← unfoldSym16 rowSE
  let row32E ← match_expr rowSW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse16: bad rowS"
  let row32W ← unfoldSym16 row32E
  let rbWE ← match_expr row32W with | SymTerm.app2 _ r _ => pure r | _ => throwError "vl_slse16: bad row32"
  let rbWW ← unfoldSym16 rbWE
  let rbSelE ← match_expr rbWW with | SymTerm.app2 _ s _ => pure s | _ => throwError "vl_slse16: bad rbW"
  let rbSelW ← unfoldSym16 rbSelE
  let rbRestE ← match_expr rbSelW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse16: bad rbSel"
  let rbRestW ← unfoldSym16 rbRestE
  let rbInE ← match_expr rbRestW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse16: bad rbRest"
  let rbInW ← unfoldSym16 rbInE
  let (rbCondE, rbFallE) ← match_expr rbInW with | SymTerm.app3 _ c _ f => pure (c, f) | _ => throwError "vl_slse16: bad rbIn"
  let rbCondW ← unfoldSym16 rbCondE
  let hRbW ← do
    match_expr rbCondW with
    | SymTerm.app2 fn _ tOther =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.pbin op =>
        if (← whnf op).isConstOf ``PBin.or then
          mkAppM ``evalIntRV_vl_rowBase_selp16_or #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
            ← mkAppM ``VlSlse16Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hcx16_lt #[info.ctxPrf], tOther, rbFallE]
        else
          mkAppM ``evalIntRV_vl_rowBase_selp16_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
            ← mkAppM ``VlSlse16Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hcx16_lt #[info.ctxPrf], rbFallE]
      | _ =>
        mkAppM ``evalIntRV_vl_rowBase_selp16_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
          ← mkAppM ``VlSlse16Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hcx16_lt #[info.ctxPrf], rbFallE]
    | _ =>
      mkAppM ``evalIntRV_vl_rowBase_selp16_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
        ← mkAppM ``VlSlse16Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hcx16_lt #[info.ctxPrf], rbFallE]
  let hrowLt31 ← mkAppM ``lt_trans #[← mkAppM ``VlSlse16Ctx.hrow_lt #[info.ctxPrf],
    ← mkAppM ``VlSlse16Ctx.hmx_lt #[info.ctxPrf]]
  let hRowS ← mkAppM ``evalIntRV_vl_rowS_of_rb #[hRbW, hRowLoc, ← mkAppM ``VlSlse16Ctx.hrow0 #[info.ctxPrf], hrowLt31]
  -- Evaluate `seqSE` via `evalIntRV_vl_seqlen_signed`
  let seqSW ← unfoldSym16 seqSE
  let suS ← match_expr seqSW with | SymTerm.app3 _ _ _ x => pure x | _ => throwError "vl_slse16: bad seqS"
  let suSW ← unfoldSym16 suS
  let suCell ← match_expr suSW with | SymTerm.app3 _ _ _ x => pure x | _ => throwError "vl_slse16: bad suS"
  let suCellW ← unfoldSym16 suCell
  let suAddr ← match_expr suCellW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse16: bad suCell"
  let suAddrW ← unfoldSym16 suAddr
  let tOff ← match_expr suAddrW with | SymTerm.app2 _ _ x => pure x | _ => throwError "vl_slse16: bad suAddr"
  let tOffW ← unfoldSym16 tOff
  let tBM ← match_expr tOffW with | SymTerm.app2 _ x _ => pure x | _ => throwError "vl_slse16: bad tOff"
  let tBMW ← unfoldSym16 tBM
  let tB ← match_expr tBMW with | SymTerm.app3 _ _ x _ => pure x | _ => throwError "vl_slse16: bad tBM"
  let tBW ← unfoldSym16 tB
  let tBRest ← match_expr tBW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse16: bad tB"
  let tBRestW ← unfoldSym16 tBRest
  let tBInE ← match_expr tBRestW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse16: bad tBRest"
  let tBInW ← unfoldSym16 tBInE
  let (tBCondE, tBFallE) ← match_expr tBInW with | SymTerm.app3 _ c _ f => pure (c, f) | _ => throwError "vl_slse16: bad tBIn"
  let tBCondW ← unfoldSym16 tBCondE
  let htB ← do
    match_expr tBCondW with
    | SymTerm.app2 fn _ tOther =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.pbin op =>
        if (← whnf op).isConstOf ``PBin.or then
          mkAppM ``evalIntRV_vl_bTerm_selp_or #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
            info.b, ← mkAppM ``VlSlse16Ctx.hb #[info.ctxPrf], tOther, tBFallE]
        else
          mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
            info.b, ← mkAppM ``VlSlse16Ctx.hb #[info.ctxPrf], tBFallE]
      | _ =>
        mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
          info.b, ← mkAppM ``VlSlse16Ctx.hb #[info.ctxPrf], tBFallE]
    | _ =>
      mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
        info.b, ← mkAppM ``VlSlse16Ctx.hb #[info.ctxPrf], tBFallE]
  let hSeqS ← mkAppM ``evalIntRV_vl_seqlen_signed #[info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf], info.b, htB]
  let h45 ← mkAppM ``evalIntRV_vl_t45_rv #[info.rv, info.F, ← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf]]
  let hseq1 ← mkAppM ``VlSlse16Ctx.hseq1 #[info.ctxPrf]
  let hDiv ← mkAppOptM ``evalIntRV_vl_div_selp #[none, none, none, none, none, none, none, none, none,
    none, none, none, some hCut, some hFast, none, none, some h45, some hRowS, some hSeqS,
    some (← mkAppM ``VlSlse16Ctx.hrow0 #[info.ctxPrf]), some hseq1]
  let hMod ← mkAppOptM ``evalIntRV_vl_mod_selp #[none, none, none, none, none, none, none, none, none,
    none, none, none, some iCut, some iFast, none, none, some h45, some hRowS, some hSeqS,
    some (← mkAppM ``VlSlse16Ctx.hrow0 #[info.ctxPrf]), some hseq1]
  let sNat ← if k16 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 16]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16]
  let sInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat]
  let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
  let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
  let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
  let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
  let lemmaNm := if isOrderS then ``evalIntRV_vl_lse_accum_addr_sbh_of_bounds else ``evalIntRV_vl_lse_accum_addr_hcs_of_bounds
  mkAppM lemmaNm #[← mkAppM ``VlSlse16Ctx.he #[info.ctxPrf],
    ← mkAppM ``PreFactsVL.hload_72 #[info.F],
    ← mkAppM ``PreFactsVL.hload_96 #[info.F],
    ← mkAppM ``PreFactsVL.hload_104 #[info.F],
    hSplitLoc, ← mkAppM ``VlSlse16Ctx.hcu #[info.ctxPrf], hDiv, hMod,
    ← instantiateMVars hs0, ← instantiateMVars hsl,
    ← mkAppM ``VlSlse16Ctx.hrow0 #[info.ctxPrf], hrowLt31,
    ← mkAppM ``VlSlse16Ctx.hseq_pos #[info.ctxPrf]]

private partial def proveSelpReadNum16 (addrK : Expr) (offK : ℤ) (k16 : Nat)
    (haddrK hloK hhiK hdefAddrK : Expr) (tcGt31 : Bool) (hLt hWarpCmp xF hxF hBounds : Expr)
    (selpE : Expr) : VlSlse16M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSym16 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf16 gE)
    let (_, _, _, eqAddrE, _) ← (← get).goal.withContext (parseVlBase16 baseE)
    let eqW ← (← get).goal.withContext (unfoldSym16 eqAddrE)
    let writeAddrE ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse16: bad eqAddr"
    let (offJ, _, _) ← (← get).goal.withContext (parseSwiz16WriteAddrV writeAddrE)
    if offJ ≠ offK then
      let hg0 ← proveGuardZero16 addrK offK haddrK hloK hhiK hdefAddrK gE
      let hrest ← proveSelpReadNum16 addrK offK k16 haddrK hloK hhiK hdefAddrK tcGt31 hLt hWarpCmp xF hxF hBounds restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isActive, hBase, hRowLoc, hSplitLoc) ← evalMatchingBase16 addrK offK k16 haddrK baseE true tcGt31 hLt hWarpCmp
      if !isActive then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero16 addrK offK haddrK hloK hhiK hdefAddrK gE
        let hrest ← proveSelpReadNum16 addrK offK k16 haddrK hloK hhiK hdefAddrK tcGt31 hLt hWarpCmp xF hxF hBounds restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        let comps ← (← get).goal.withContext (findCompanionBases16 offK restE)
        for compBase in comps do
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase16 addrK offK k16 haddrK compBase true tcGt31 hLt hWarpCmp
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne16 addrK offK haddrK hloK hhiK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let hAddr ← proveVlLseAddr16 info hRowLoc hSplitLoc k16 vE
          let hInit ← mkAppM ``evalRunVal_initCell_fp32 #[hAddr, hBounds, hxF]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hInit]
  | _ => throwError "vl_slse16: end of selp chain in proveSelpReadNum16"

private partial def proveSelpReadNegInf16 (addrK : Expr) (offK : ℤ) (k16 : Nat)
    (haddrK hloK hhiK hdefAddrK : Expr) (tcGt31 : Bool) (hGe hWarpCmp : Expr)
    (selpE : Expr) : VlSlse16M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSym16 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf16 gE)
    let (_, _, _, eqAddrE, _) ← (← get).goal.withContext (parseVlBase16 baseE)
    let eqW ← (← get).goal.withContext (unfoldSym16 eqAddrE)
    let writeAddrE ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse16: bad eqAddr"
    let (offJ, _, _) ← (← get).goal.withContext (parseSwiz16WriteAddrV writeAddrE)
    if offJ ≠ offK then
      let hg0 ← proveGuardZero16 addrK offK haddrK hloK hhiK hdefAddrK gE
      let hrest ← proveSelpReadNegInf16 addrK offK k16 haddrK hloK hhiK hdefAddrK tcGt31 hGe hWarpCmp restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isActive, hBase, _, _) ← evalMatchingBase16 addrK offK k16 haddrK baseE false tcGt31 hGe hWarpCmp
      if !isActive then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero16 addrK offK haddrK hloK hhiK hdefAddrK gE
        let hrest ← proveSelpReadNegInf16 addrK offK k16 haddrK hloK hhiK hdefAddrK tcGt31 hGe hWarpCmp restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        let comps ← (← get).goal.withContext (findCompanionBases16 offK restE)
        for compBase in comps do
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase16 addrK offK k16 haddrK compBase false tcGt31 hGe hWarpCmp
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne16 addrK offK haddrK hloK hhiK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let hConst ← mkAppM ``evalRunVal_const #[info.rv, info.env, info.mem, toExpr (4286578688 : ℤ)]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hConst]
  | _ => throwError "vl_slse16: end of selp chain in proveSelpReadNegInf16"

private partial def findInitSharedAddr16 (e : Expr) : MetaM Expr := do
  let w ← unfoldSym16 e
  match_expr w with
  | SymTerm.app3 _ _ _ rest => findInitSharedAddr16 rest
  | SymTerm.app1 _ addr => return addr
  | _ => throwError "vl_slse16: expected initShared, got {w}"

private partial def collectDisjointBases16 (offK : ℤ) (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let w ← unfoldSym16 e
  match_expr w with
  | SymTerm.app3 _ gE _ restE =>
    let baseE ← guardBaseLeaf16 gE
    let (_, _, _, eqAddrE, _) ← parseVlBase16 baseE
    let eqW ← unfoldSym16 eqAddrE
    let writeAddrE ← match_expr eqW with
      | SymTerm.app2 _ wa _ => pure wa
      | _ => throwError "vl_slse16: bad eqAddr in collectDisjointBases16"
    let (offJ, _, _) ← parseSwiz16WriteAddrV writeAddrE
    let acc' := if offJ ≠ offK && !acc.contains baseE then acc.push baseE else acc
    collectDisjointBases16 offK restE acc'
  | _ => return acc

private def proveBucketCond16 (condE : Expr) (k16 : Nat) : VlSlse16M Expr := do
  let info ← read
  let outerGoal := (← get).goal
  let cW ← outerGoal.withContext (unfoldSym16 condE)
  let readE ← outerGoal.withContext do
    match_expr cW with | SymTerm.app2 _ r _ => pure r | _ => throwError "vl_slse16: expected fsetp"
  let addrK ← outerGoal.withContext (findInitSharedAddr16 readE)
  let offK : ℤ := (k16 / 16 : ℕ) * 1024
  let (haddrK, hloK, hhiK) ← outerGoal.withContext do
    if offK == 0 then
      let ha ← mkAppM ``VlSlse16Ctx.haddr0 #[info.ctxPrf]
      let hbd ← mkAppM ``VlSlse16Ctx.addr0_bounds #[info.ctxPrf]
      pure (ha, ← mkAppM ``And.left #[hbd], ← mkAppM ``And.right #[hbd])
    else
      let aw ← unfoldSym16 addrK
      let bas ← match_expr aw with
        | SymTerm.app2 fn _ _ =>
          let fn ← whnf fn
          match_expr fn with | Fn2.ibin _ ity => pure ((← whnf ity).getAppArgs[0]!) | _ => throwError "vl_slse16: bad addrK"
        | _ => throwError "vl_slse16: bad addrK"
      let hoff0 ← proveDec16 (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
      let hoff1 ← proveDec16 (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
      let ha ← mkAppOptM ``VlSlse16Ctx.eval_addr_k
        #[none, none, none, none, none, none, none, none, none, none, none, none, none,
          none, none, none, none, none, none, none, none, none, none, none, none, none, none,
          none, none,
          some info.ctxPrf, some bas, some (toExpr offK), some hoff0, some hoff1]
      let hbd ← mkAppM ``VlSlse16Ctx.addr_k_bounds #[info.ctxPrf, toExpr offK]
      pure (ha, ← mkAppM ``And.left #[hbd], ← mkAppM ``And.right #[hbd])
  let sNat ← outerGoal.withContext do
    if k16 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 16]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16]
  let sInt ← outerGoal.withContext (mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat])
  let tcNat ← outerGoal.withContext do
    mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit 16],
      ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 16]]
  let ltTy ← outerGoal.withContext (mkAppM ``LT.lt #[sInt, info.ns])
  let geTy ← outerGoal.withContext (mkAppM ``LE.le #[info.ns, sInt])
  let gt31Prop ← outerGoal.withContext (mkAppM ``LT.lt #[mkNatLit 31, tcNat])
  let le31Prop ← outerGoal.withContext (mkAppM ``LE.le #[tcNat, mkNatLit 31])
  let (ltGoalTy, geGoalTy, condTy) ← outerGoal.withContext do
    let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
    let bPred ← withLocalDeclD `b (mkConst ``Bool) fun bF => do
      let iteE ← mkAppM ``ite #[← mkEq bF (mkConst ``Bool.true), toExpr (1 : ℤ), toExpr (0 : ℤ)]
      mkLambdaFVars #[bF] (← mkEq condEv (← mkAppM ``Option.some #[iteE]))
    let ltG ← mkArrow ltTy (← mkAppM ``Exists #[bPred])
    let geG ← mkArrow geTy (← mkEq condEv (← mkAppM ``Option.some #[toExpr (0 : ℤ)]))
    pure (ltG, geG, ← mkAppM ``And #[ltG, geG])
  let mCond ← outerGoal.withContext (mkFreshExprMVar condTy .syntheticOpaque)
  -- Helper: split a goal on `31 < tcNat` vs `tcNat ≤ 31`; `k` assigns the branch goal directly.
  let splitOnWarp (g0 : MVarId) (k : Bool → Expr → MVarId → MetaM Unit) : MetaM Expr := do
    let tgt ← g0.getType
    let mPos ← g0.withContext (mkFreshExprMVar (← mkArrow gt31Prop tgt) .syntheticOpaque)
    let (hPosFv, gPos) ← mPos.mvarId!.intro `hgt31
    k true (mkFVar hPosFv) gPos
    let mNeg ← g0.withContext (mkFreshExprMVar (← mkArrow le31Prop tgt) .syntheticOpaque)
    let (hNegFv, gNeg) ← mNeg.mvarId!.intro `hle31
    k false (mkFVar hNegFv) gNeg
    g0.withContext do
      let hOr ← mkFreshExprMVar (← mkAppM ``Or #[gt31Prop, le31Prop]) .syntheticOpaque
      let _ ← Elab.runTactic hOr.mvarId! (← `(tactic| omega))
      mkAppM ``Or.elim #[← instantiateMVars hOr, ← instantiateMVars mPos, ← instantiateMVars mNeg]
  -- Scope all chunk-local `let` bindings inside `mCond` and pre-prove disjoint bases ONCE for all 4 branches.
  let ((), _) ← ((do
    let haddrKN ← noteL16 "ak" haddrK
    let hdefKN ← noteL16 "dak" (← (← get).goal.withContext (mkAppM ``definedRV_of_exact #[haddrKN]))
    let disjBases ← (← get).goal.withContext (collectDisjointBases16 offK readE)
    for bE in disjBases do
      let _ ← proveBaseZero16 addrK offK haddrKN hloK hhiK hdefKN bE
    let preSt ← get
    let sharedGoal := preSt.goal
    let hLtLam ← do
      let mLt ← sharedGoal.withContext (mkFreshExprMVar ltGoalTy .syntheticOpaque)
      let (hLtFv, gLt) ← mLt.mvarId!.intro `hlt
      let hLseAll ← gLt.withContext (mkAppM ``VlSlse16Ctx.hLSE #[info.ctxPrf, sNat, mkFVar hLtFv])
      let (lseFv, gLt) ← gLt.note `hlse hLseAll
      let hp0 ← gLt.withContext (mkAppM ``And.left #[mkFVar lseFv])
      let hpRest ← gLt.withContext (mkAppM ``And.right #[mkFVar lseFv])
      let hp64 ← gLt.withContext (mkAppM ``And.left #[hpRest])
      let hxEx ← gLt.withContext (mkAppM ``And.right #[hpRest])
      let hBounds ← gLt.withContext (mkAppM ``And.intro #[hp0, hp64])
      let (exFv, gLt) ← gLt.note `hxEx hxEx
      let subgoals ← gLt.cases exFv
      let some sg0 := subgoals[0]? | throwError "vl_slse16: cases hxEx failed"
      let gLt := sg0.mvarId
      let xF := sg0.fields[0]!
      let hxF := sg0.fields[1]!
      let prf ← splitOnWarp gLt fun tcGt31 hWCmp gBranch => do
        let branchSt : VlSlse16State :=
          { goal := gBranch, baseZeroMemo := preSt.baseZeroMemo, defMemo := preSt.defMemo, nextIdx := preSt.nextIdx }
        let (hRead, st1) ← ((proveSelpReadNum16 addrK offK k16 haddrKN hloK hhiK hdefKN tcGt31 (mkFVar hLtFv) hWCmp xF hxF hBounds readE).run info).run branchSt
        let hFsetp ← st1.goal.withContext (mkAppM ``VlSlse16Ctx.fsetp_num_exists #[hRead])
        st1.goal.assign hFsetp
      gLt.assign prf
      instantiateMVars mLt
    let hGeLam ← do
      let mGe ← sharedGoal.withContext (mkFreshExprMVar geGoalTy .syntheticOpaque)
      let (hGeFv, gGe) ← mGe.mvarId!.intro `hge
      let prf ← splitOnWarp gGe fun tcGt31 hWCmp gBranch => do
        let branchSt : VlSlse16State :=
          { goal := gBranch, baseZeroMemo := preSt.baseZeroMemo, defMemo := preSt.defMemo, nextIdx := preSt.nextIdx }
        let (hRead, st2) ← ((proveSelpReadNegInf16 addrK offK k16 haddrKN hloK hhiK hdefKN tcGt31 (mkFVar hGeFv) hWCmp readE).run info).run branchSt
        let hFsetp ← st2.goal.withContext (mkAppM ``evalIntRV_fsetp_ne_neginf_neginf #[hRead])
        st2.goal.assign hFsetp
      gGe.assign prf
      instantiateMVars mGe
    let hBoth ← sharedGoal.withContext (mkAppM ``And.intro #[hLtLam, hGeLam])
    sharedGoal.assign hBoth
  ).run info).run { goal := mCond.mvarId! }
  outerGoal.withContext (instantiateMVars mCond)

private partial def proveOuterMvi16 (term : Expr) : VlSlse16M Expr := do
  let info ← read
  let w ← (← get).goal.withContext (unfoldSym16 term)
  match_expr w with
  | SymTerm.const _ =>
    (← get).goal.withContext do
      mkAppM ``evalIntRV_mvi_base_ex #[info.rv, info.env, info.mem,
        ← mkAppM ``VlSlse16Ctx.hmaxS0 #[info.ctxPrf], ← mkAppM ``VlSlse16Ctx.hns0 #[info.ctxPrf]]
  | SymTerm.app3 _ condE splitE accE =>
    let hAccEx ← proveOuterMvi16 accE
    let k16 ← (← get).goal.withContext do
      if splitE == info.tMod16 then return 0
      let sw ← unfoldSym16 splitE
      match_expr sw with
      | SymTerm.app2 _ _ rhs =>
        let rw ← unfoldSym16 rhs
        match_expr rw with
        | SymTerm.const z =>
          let some zv ← intLit16? z | throwError "vl_slse16: non-lit k16 {z}"
          return zv.toNat
        | _ => throwError "vl_slse16: bad splitE rhs {rw}"
      | _ => return 0
    let hSplit ← (← get).goal.withContext do
      if k16 == 0 then
        let h16 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (16 : ℤ), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic h16.mvarId! (← `(tactic| omega))
        mkAppM ``VlSlse16Ctx.eval_split0 #[info.ctxPrf, ← instantiateMVars h16]
      else
        let hk ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr ((k16 : ℤ) + 16), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic hk.mvarId! (← `(tactic| omega))
        mkAppM ``VlSlse16Ctx.eval_split_off #[info.ctxPrf, mkNatLit k16, ← instantiateMVars hk]
    let hCond ← proveBucketCond16 condE k16
    (← get).goal.withContext do
      let hMaxLe ← mkAppM ``VlSlse16Ctx.hmaxS_le #[info.ctxPrf]
      let lam ← withLocalDeclD `a (mkConst ``Int) fun aF => do
        let accTy := (← inferType hAccEx).getAppArgs[1]!.beta #[aF]
        withLocalDeclD `ha accTy fun haF => do
          mkLambdaFVars #[aF, haF] (← mkAppM ``evalIntRV_mvi_step #[hMaxLe, haF, hSplit, hCond])
      mkAppM ``Exists.elim #[hAccEx, lam]
  | _ => throwError "vl_slse16: unexpected outer term {w}"

elab "vl_slse16_eval_mvi" ctxStx:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ctxPrf ← elabTerm ctxStx none
    let ctxTy ← whnf (← inferType ctxPrf)
    let args := ctxTy.getAppArgs
    let n := args.size
    if n < 21 then throwError "vl_slse16_eval_mvi: expected VlSlse16Ctx, got {ctxTy}"
    -- VlSlse16Ctx {𝕜} [5 insts] {B H Dv BK maxS} {seqlen_q numSplits} rv env M₀ L cid t b mb tAct tRb tMaxIdx tNs tCu tMod16 tAddr0 F
    let maxSNat := args[n - 19]!
    let seqFn := args[n - 18]!
    let nsFn := args[n - 17]!
    let rvE := args[n - 16]!
    let envE := args[n - 15]!
    let memE := args[n - 14]!
    let LE := args[n - 13]!
    let cidE := args[n - 12]!
    let tE := args[n - 11]!
    let bE := args[n - 10]!
    let tActE := args[n - 8]!
    let tRbE := args[n - 7]!
    let tMaxIdxE := args[n - 6]!
    let tNsE := args[n - 5]!
    let tCuE := args[n - 4]!
    let tMod16E := args[n - 3]!
    let tAddr0E := args[n - 2]!
    let FE := args[n - 1]!
    let maxSInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some maxSNat]
    let seqInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (mkApp seqFn bE)]
    let nsInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (mkApp nsFn bE)]
    let info : VlSlse16Info := {
      ctxPrf := ctxPrf, rv := rvE, env := envE, mem := memE, L := LE, cid := cidE,
      t := tE, b := bE, tAct := tActE, tRb := tRbE, tMaxIdx := tMaxIdxE,
      tNs := tNsE, tCu := tCuE, tMod16 := tMod16E, tAddr0 := tAddr0E, F := FE,
      maxS := maxSInt, seq := seqInt, ns := nsInt
    }
    let tgt ← instantiateMVars (← g.getType)
    let term ← match_expr tgt with
      | Exists _ pred =>
        let body := pred.bindingBody!
        match_expr body with
        | And eqE _ =>
          match_expr eqE with
          | Eq _ lhs _ => pure lhs.getAppArgs.back!
          | _ => throwError "vl_slse16_eval_mvi: expected evalIntRV = some res"
        | _ => throwError "vl_slse16_eval_mvi: expected conjunction"
      | _ => throwError "vl_slse16_eval_mvi: expected existential"
    let (prf, st) ← ((proveOuterMvi16 term).run info).run { goal := g }
    st.goal.assign prf
    replaceMainGoal []

end Tactic16

section Tactic8

open Lean Meta Elab Tactic

private structure VlSlse8Info where
  ctxPrf   : Expr
  rv       : Expr
  env      : Expr
  mem      : Expr
  L        : Expr
  cid      : Expr
  t        : Expr
  b        : Expr
  tAct     : Expr
  tRb      : Expr
  tMaxIdx  : Expr
  tNs      : Expr
  tCu      : Expr
  tMod32   : Expr
  tAddr0   : Expr
  F        : Expr
  maxS     : Expr
  seq      : Expr
  ns       : Expr

private structure VlSlse8State where
  goal         : MVarId
  defMemo      : Std.HashMap Expr Expr := {}
  baseZeroMemo : Std.HashMap Expr Expr := {}
  counter      : Nat := 0

private abbrev VlSlse8M := ReaderT VlSlse8Info (StateRefT VlSlse8State TermElabM)

private def noteL8 (pfx : String) (prf : Expr) : VlSlse8M Expr := do
  let st ← get
  let nm := Name.mkSimple s!"_v8_{pfx}_{st.counter}"
  let (fv, g') ← st.goal.note nm prf
  set { st with goal := g', counter := st.counter + 1 }
  return mkFVar fv

private partial def unfoldSym8 (e : Expr) : MetaM Expr := do
  match_expr e with
  | SymTerm.const _ => return e
  | SymTerm.var _ => return e
  | SymTerm.app1 _ _ => return e
  | SymTerm.app2 _ _ _ => return e
  | SymTerm.app3 _ _ _ _ => return e
  | _ =>
    if let some e' ← unfoldDefinition? e then
      unfoldSym8 e'
    else
      whnf e

private partial def intLit8? (e : Expr) : MetaM (Option ℤ) := do
  let e' ← whnf e
  match_expr e' with
  | OfNat.ofNat _ n _ =>
    match (← whnf n) with
    | .lit (.natVal k) => return some (k : ℤ)
    | _ => return none
  | Int.ofNat n =>
    match (← whnf n) with
    | .lit (.natVal k) => return some (k : ℤ)
    | _ => return none
  | Neg.neg _ _ a => return (← intLit8? a).map (fun x => -x)
  | _ => return none

private def proveDec8 (ty : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar ty .syntheticOpaque
  let _ ← Elab.runTactic m.mvarId! (← `(tactic| decide))
  instantiateMVars m

private partial def guardBaseLeaf8 (gE : Expr) : MetaM Expr := do
  let w ← unfoldSym8 gE
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.pbin op =>
      if (← whnf op).isConstOf ``PBin.and then
        -- Stop if `gE` itself is a `tAct ∧ (cond ∧ eqAddr)` base (warps 1..7)!
        let isBase ← do
          let bW ← unfoldSym8 b
          match_expr bW with
          | SymTerm.app2 f2 _ r2 =>
            let f2W ← whnf f2
            match_expr f2W with
            | Fn2.pbin op2 =>
              if (← whnf op2).isConstOf ``PBin.and then
                let r2W ← unfoldSym8 r2
                match_expr r2W with
                | SymTerm.app2 f3 _ _ => pure ((← whnf f3).isAppOf ``Fn2.setp)
                | _ => pure false
              else pure false
            | _ => pure false
          | _ => pure false
        if isBase then return gE else guardBaseLeaf8 a
      else return gE
    | _ => return gE
  | _ => return gE

private def parseVlBase8 (baseE : Expr) : MetaM (Bool × Expr × Expr × Expr × Option Expr) := do
  let w ← unfoldSym8 baseE
  match_expr w with
  | SymTerm.app2 f lhs rhs =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.pbin op =>
      let opW ← whnf op
      if opW.isConstOf ``PBin.or then
        let lhsW ← unfoldSym8 lhs
        let (tActE, ceE) ← match_expr lhsW with
          | SymTerm.app2 _ a b => pure (a, b)
          | _ => throwError "vl_slse8: bad or-lhs {lhsW}"
        let ceW ← unfoldSym8 ceE
        let (condE, eqAddrE) ← match_expr ceW with
          | SymTerm.app2 _ c e => pure (c, e)
          | _ => throwError "vl_slse8: bad ce {ceW}"
        let rhsW ← unfoldSym8 rhs
        let eqTidE ← match_expr rhsW with
          | SymTerm.app2 _ e _ => pure e
          | _ => throwError "vl_slse8: bad or-rhs {rhsW}"
        return (true, tActE, condE, eqAddrE, some eqTidE)
      else
        let rhsW ← unfoldSym8 rhs
        let (condE, eqAddrE) ← match_expr rhsW with
          | SymTerm.app2 _ c e => pure (c, e)
          | _ => throwError "vl_slse8: bad and-rhs {rhsW}"
        return (false, lhs, condE, eqAddrE, none)
    | _ => throwError "vl_slse8: unexpected base head {fW}"
  | _ => throwError "vl_slse8: unexpected base {w}"

private structure VlWriteAddr8Shape where
  chunk   : Nat
  bas4?   : Option Expr
  hasD1   : Bool
  hasD2   : Bool
  coreIsShl : Bool
  tcE     : Expr
  tadjE?  : Option Expr
  tsplitE : Expr
  d1Bas?  : Option Expr
  d2Bas?  : Option Expr

private partial def flattenAdd8V (e : Expr) : MetaM (Array Expr) := do
  let w ← unfoldSym8 e
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.ibin op _ =>
      if (← whnf op).isConstOf ``IBin.add then
        return (← flattenAdd8V a) ++ (← flattenAdd8V b)
      else return #[e]
    | _ => return #[e]
  | _ => return #[e]

private def classifyD1D2V (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let w ← unfoldSym8 e
  match_expr w with
  | SymTerm.app3 _ cmpE tv _ =>
    let tvW ← unfoldSym8 tv
    match_expr tvW with
    | SymTerm.const z =>
      let some zv ← intLit8? z | return none
      let cmpW ← unfoldSym8 cmpE
      let bas ← match_expr cmpW with
        | SymTerm.app2 f _ _ =>
          let fW ← whnf f
          match_expr fW with
          | Fn2.setp _ ity => pure ((← whnf ity).getAppArgs[0]!)
          | _ => throwError "vl_slse8: bad setp in d1/d2"
        | _ => throwError "vl_slse8: bad cmp in d1/d2"
      if zv == 248 then return some (1, bas)
      else if zv == 528 then return some (2, bas)
      else return none
    | _ => return none
  | _ => return none

private def parseCore8V (coreE : Expr) : MetaM (Bool × Expr × Option Expr × Expr) := do
  let w ← unfoldSym8 coreE
  match_expr w with
  | SymTerm.app2 _ orE xorR =>
    let orW ← unfoldSym8 orE
    let (lhsAnd, rhsAnd) ← match_expr orW with
      | SymTerm.app2 _ l r => pure (l, r)
      | _ => throwError "vl_slse8: bad core or {orW}"
    let rhsW ← unfoldSym8 rhsAnd
    let tcE ← match_expr rhsW with
      | SymTerm.app2 _ tc _ => pure tc
      | _ => throwError "vl_slse8: bad core tc {rhsW}"
    let xorRW ← unfoldSym8 xorR
    let shrE ← match_expr xorRW with
      | SymTerm.app2 _ s _ => pure s
      | _ => throwError "vl_slse8: bad core xorR {xorRW}"
    let shrW ← unfoldSym8 shrE
    let tsplitE ← match_expr shrW with
      | SymTerm.app2 _ sp _ => pure sp
      | _ => throwError "vl_slse8: bad core tsplit {shrW}"
    let lhsW ← unfoldSym8 lhsAnd
    let aE ← match_expr lhsW with
      | SymTerm.app2 _ a _ => pure a
      | _ => throwError "vl_slse8: bad core lhs {lhsW}"
    let aW ← unfoldSym8 aE
    match_expr aW with
    | SymTerm.app2 f _ _ =>
      let fW ← whnf f
      match_expr fW with
      | Fn2.shl _ => return (true, tcE, none, tsplitE)
      | _ => return (false, tcE, some aE, tsplitE)
    | _ => return (false, tcE, some aE, tsplitE)
  | _ => throwError "vl_slse8: bad core {w}"

private def parseWriteAddr8V (wAddr : Expr) : MetaM VlWriteAddr8Shape := do
  let w ← unfoldSym8 wAddr
  let (bas4?, shlE) ← match_expr w with
    | SymTerm.app2 f a _ =>
      let fW ← whnf f
      match_expr fW with
      | Fn2.ibin op ity =>
        if (← whnf op).isConstOf ``IBin.add then
          let bas := (← whnf ity).getAppArgs[0]!
          pure (some bas, a)
        else pure (none, wAddr)
      | _ => pure (none, wAddr)
    | _ => pure (none, wAddr)
  let shlW ← unfoldSym8 shlE
  let sumE ← match_expr shlW with
    | SymTerm.app2 _ s _ => pure s
    | _ => throwError "vl_slse8: expected shl in writeAddr {shlW}"
  let parts ← flattenAdd8V sumE
  let mut hasD1 := false
  let mut hasD2 := false
  let mut d1Bas? : Option Expr := none
  let mut d2Bas? : Option Expr := none
  let mut coreE? : Option Expr := none
  for p in parts do
    if let some (kind, bas) ← classifyD1D2V p then
      if kind == 1 then hasD1 := true; d1Bas? := some bas
      else hasD2 := true; d2Bas? := some bas
    else
      coreE? := some p
  let some coreE := coreE? | throwError "vl_slse8: missing core in writeAddr {wAddr}"
  let (coreIsShl, tcE, tadjE?, tsplitE) ← parseCore8V coreE
  let c := (if hasD1 then 1 else 0) + (if hasD2 then 2 else 0) + (if bas4?.isSome then 4 else 0)
  return { chunk := c, bas4?, hasD1, hasD2, coreIsShl, tcE, tadjE?, tsplitE, d1Bas?, d2Bas? }

private partial def proveDefRV8V (e : Expr) : VlSlse8M Expr := do
  if let some p := (← get).defMemo.get? e then return p
  let info ← read
  let g := (← get).goal
  let w ← g.withContext (unfoldSym8 e)
  let prf ← match_expr w with
    | SymTerm.const z => g.withContext (mkAppM ``definedRV_const #[info.rv, info.env, info.mem, z])
    | SymTerm.var v =>
      let vW ← g.withContext (whnf v)
      match_expr vW with
      | Var.tid => g.withContext (mkAppM ``definedRV_of_exact #[← mkAppM ``evalIntRV_env_tid #[← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf], info.mem]])
      | _ => throwError "vl_slse8: unexpected var in proveDefRV8V {vW}"
    | SymTerm.app1 f a =>
      let pa ← proveDefRV8V a
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn1.pnot => (← get).goal.withContext (mkAppM ``definedRV_pnot #[pa])
      | _ => throwError "vl_slse8: unexpected app1 in proveDefRV8V {fW}"
    | SymTerm.app2 f a b =>
      let fW ← (← get).goal.withContext (whnf f)
      let pa ← proveDefRV8V a
      let pb ← proveDefRV8V b
      match_expr fW with
      | Fn2.ibin op ity =>
        let totTy ← (← get).goal.withContext do
          let mkEqOp (c : Name) := mkEq op (mkConst c)
          let mut acc ← mkEqOp ``IBin.min
          for c in [``IBin.max, ``IBin.xor, ``IBin.or, ``IBin.and, ``IBin.mulHi, ``IBin.mulLo, ``IBin.sub, ``IBin.add] do
            acc ← mkAppM ``Or #[← mkEqOp c, acc]
          pure acc
        let hTot ← (← get).goal.withContext (proveDec8 totTy)
        (← get).goal.withContext (mkAppM ``definedRV_ibin_total #[ity, hTot, pa, pb])
      | Fn2.shl ity => (← get).goal.withContext (mkAppM ``definedRV_shl #[ity, pa, pb])
      | Fn2.shr ity => (← get).goal.withContext (mkAppM ``definedRV_shr #[ity, pa, pb])
      | Fn2.setp c ity => (← get).goal.withContext (mkAppM ``definedRV_setp #[c, ity, pa, pb])
      | Fn2.pbin op => (← get).goal.withContext (mkAppM ``definedRV_pbin #[op, pa, pb])
      | _ => throwError "vl_slse8: unexpected app2 in proveDefRV8V {fW}"
    | SymTerm.app3 f c a b =>
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn3.selp =>
        let pc ← proveDefRV8V c
        let pa ← proveDefRV8V a
        let pb ← proveDefRV8V b
        (← get).goal.withContext (mkAppM ``definedRV_selp #[pc, pa, pb])
      | _ => throwError "vl_slse8: unexpected app3 in proveDefRV8V {fW}"
    | _ => throwError "vl_slse8: unexpected expr in proveDefRV8V {w}"
  let prfN ← noteL8 "def" prf
  modify fun s => { s with defMemo := s.defMemo.insert e prfN }
  return prfN

private def findXInSwiz8InvV (tcE : Expr) : MetaM Expr := do
  let w ← unfoldSym8 tcE
  let mut cur := w
  for _ in [0:7] do
    match_expr cur with
    | SymTerm.app2 _ l _ => cur ← unfoldSym8 l
    | _ => throwError "vl_slse8: bad swiz8Inv spine"
  let shlArg ← match_expr cur with | SymTerm.app2 _ a _ => unfoldSym8 a | _ => throwError "vl_slse8: bad shl0"
  let xorL ← match_expr shlArg with | SymTerm.app2 _ a _ => unfoldSym8 a | _ => throwError "vl_slse8: bad xor0"
  let andL ← match_expr xorL with | SymTerm.app2 _ a _ => unfoldSym8 a | _ => throwError "vl_slse8: bad and0"
  match_expr andL with | SymTerm.app2 _ x _ => return x | _ => throwError "vl_slse8: bad shr0"

private partial def proveSumEval8V (tcNat : Expr) (htcLt : Expr) (htcE hadjE hspE : Expr)
    (e : Expr) : VlSlse8M (Expr × Expr) := do
  let g := (← get).goal
  let w ← g.withContext (unfoldSym8 e)
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← g.withContext (whnf f)
    match_expr fW with
    | Fn2.ibin op _ =>
      if (← g.withContext (whnf op)).isConstOf ``IBin.add then
        let (va, pa) ← proveSumEval8V tcNat htcLt htcE hadjE hspE a
        let (vb, pb) ← proveSumEval8V tcNat htcLt htcE hadjE hspE b
        let vsum ← g.withContext (mkAppM ``HAdd.hAdd #[va, vb])
        let hlt ← g.withContext do
          let m ← mkFreshExprMVar (← mkAppM ``LT.lt #[vsum, mkNatLit (2 ^ 31)]) .syntheticOpaque
          let htcLtStx ← Term.exprToSyntax htcLt
          let _ ← Elab.runTactic m.mvarId! (← `(tactic| (have := swiz8OfTc_lt_256 _ $htcLtStx; dsimp only [swiz8D1, swiz8D2]; split_ifs <;> omega)))
          instantiateMVars m
        let p ← g.withContext (mkAppM ``evalIntRV_sum_comm_nat #[pa, pb, ← mkEqRefl vsum, hlt])
        return (vsum, p)
      else
        let p ← g.withContext (mkAppM ``evalIntRV_swiz8_core_adj #[htcE, hadjE, hspE, htcLt])
        let ok ← g.withContext do
          let ty ← inferType p
          let lhs := ty.getAppArgs[1]!.getAppArgs.back!
          isDefEq lhs e
        if ok then
          return (← g.withContext (mkAppM ``swiz8OfTc #[tcNat]), p)
        else
          let p2 ← g.withContext (mkAppM ``evalIntRV_swiz8_core_shl #[htcE, hspE, htcLt])
          return (← g.withContext (mkAppM ``swiz8OfTc #[tcNat]), p2)
    | _ => throwError "vl_slse8: unexpected sum term {w}"
  | SymTerm.app3 _ _ _ _ =>
    let some (kind, bas) ← g.withContext (classifyD1D2V e)
      | throwError "vl_slse8: unexpected selp in sum {w}"
    if kind == 1 then
      let p ← g.withContext do
        mkAppOptM ``evalIntRV_swiz8_d1
          #[none, none, none, none, none, none, none, none, none, some bas, none, some tcNat, some hspE, some htcLt]
      return (← g.withContext (mkAppM ``swiz8D1 #[tcNat]), p)
    else
      let p ← g.withContext do
        mkAppOptM ``evalIntRV_swiz8_d2
          #[none, none, none, none, none, none, none, none, none, some bas, none, some tcNat, some hspE, some htcLt]
      return (← g.withContext (mkAppM ``swiz8D2 #[tcNat]), p)
  | _ => throwError "vl_slse8: unexpected sum leaf {w}"

private def proveWriteAddrEval8V (sh : VlWriteAddr8Shape) (tcNat htcLt htcE hadjE hspE : Expr)
    (wAddr : Expr) : VlSlse8M Expr := do
  let g := (← get).goal
  let w ← g.withContext (unfoldSym8 wAddr)
  let shlE ← match sh.bas4? with
    | some _ => g.withContext do
      match_expr w with | SymTerm.app2 _ a _ => pure a | _ => throwError "vl_slse8: bad +4096"
    | none => pure wAddr
  let sumE ← g.withContext do
    let sw ← unfoldSym8 shlE
    match_expr sw with | SymTerm.app2 _ s _ => pure s | _ => throwError "vl_slse8: bad shl"
  let (vsum, psum) ← proveSumEval8V tcNat htcLt htcE hadjE hspE sumE
  let cLow := sh.chunk % 4
  let hsumEq ← g.withContext do
    let d1E ← if sh.hasD1 then mkAppM ``swiz8D1 #[tcNat] else pure (mkNatLit 0)
    let d2E ← if sh.hasD2 then mkAppM ``swiz8D2 #[tcNat] else pure (mkNatLit 0)
    let tgtSum ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[← mkAppM ``swiz8OfTc #[tcNat], d1E], d2E]
    let m ← mkFreshExprMVar (← mkEq vsum tgtSum) .syntheticOpaque
    let _ ← Elab.runTactic m.mvarId! (← `(tactic| omega))
    instantiateMVars m
  let psum' ← g.withContext do
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) hsumEq
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans psum hsome
  let hcLow ← g.withContext (proveDec8 (← mkAppM ``LT.lt #[mkNatLit cLow, mkNatLit 4]))
  let pshl ← g.withContext do
    mkAppOptM ``evalIntRV_swiz8_write_addr_eq
      #[none, none, none, none, none, none, none, none, none, some sumE, some tcNat, some (mkNatLit cLow),
        some psum', some htcLt, some hcLow]
  match sh.bas4? with
  | none => return pshl
  | some bas4 =>
    g.withContext do
      mkAppOptM ``evalIntRV_swiz8_write_addr_add4096
        #[none, none, none, none, none, none, none, none, none, some bas4, some shlE, some tcNat,
          some (mkNatLit cLow), some pshl, some htcLt, some hcLow]

private def proveBaseZeroDisjoint8V (ck : Nat) (haddrK hdefAddrK : Expr) (baseE : Expr) : VlSlse8M Expr := do
  if let some p := (← get).baseZeroMemo.get? baseE then return p
  let info ← read
  let g := (← get).goal
  let (isOr, tActE, condE, eqAddrE, eqTidE?) ← g.withContext (parseVlBase8 baseE)
  let eqW ← g.withContext (unfoldSym8 eqAddrE)
  let wAddr ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse8: bad eqAddr"
  let sh ← g.withContext (parseWriteAddr8V wAddr)
  let xE ← g.withContext (findXInSwiz8InvV sh.tcE)
  let rAddrKey ← g.withContext do
    let ew ← unfoldSym8 eqAddrE
    match_expr ew with | SymTerm.app2 _ _ ra => pure ra | _ => pure eqAddrE
  modify fun s => { s with defMemo := s.defMemo.insert rAddrKey hdefAddrK }
  let xW ← (← get).goal.withContext (unfoldSym8 xE)
  let hxU32 ← match_expr xW with
    | SymTerm.app2 f a b =>
      let pa ← proveDefRV8V a
      let pb ← proveDefRV8V b
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn2.shr _ => (← get).goal.withContext (mkAppM ``definedU32RV_shr #[pa, pb])
      | Fn2.ibin _ _ => (← get).goal.withContext (mkAppM ``definedU32RV_xor #[pa, pb])
      | _ => throwError "vl_slse8: unexpected xE head {fW}"
    | _ => throwError "vl_slse8: unexpected xE {xW}"
  let pDisj ← do
    let m ← (← get).goal.withContext do
      let mGoal ← mkEq (← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, baseE]) (← mkAppM ``Option.some #[toExpr (0 : ℤ)])
      mkFreshExprMVar mGoal .syntheticOpaque
    let (fv, gSub) ← m.mvarId!.note `hxU32 hxU32
    let sgs ← gSub.cases fv
    let some s0 := sgs[0]? | throwError "vl_slse8: cases hxU32 failed"
    let gS := s0.mvarId
    let hvAll := s0.fields[1]!
    let savedSt ← get
    set { savedSt with goal := gS }
    let hvF ← (← get).goal.withContext (mkAppM ``And.left #[hvAll])
    let hvRest ← (← get).goal.withContext (mkAppM ``And.right #[hvAll])
    let hv0 ← (← get).goal.withContext (mkAppM ``And.left #[hvRest])
    let hv32 ← (← get).goal.withContext (mkAppM ``And.right #[hvRest])
    let htcRaw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8Inv_any #[hvF, hv0, hv32])
    let htcN ← noteL8 "tc" htcRaw
    let tcNat ← (← get).goal.withContext do
      let ty ← inferType htcN
      let someV := ty.getAppArgs[2]!
      let intV := someV.getAppArgs[1]!
      pure intV.getAppArgs.back!
    let htcLt ← (← get).goal.withContext do
      let argN := tcNat.getAppArgs.back!
      mkAppM ``swiz8Inv_lt_256 #[argN]
    let hadj ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_adj_lt256 #[htcN, htcLt])
    let hadjN ← noteL8 "adj" hadj
    let hsp ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_split_local0 #[hadjN, htcLt])
    let hspN ← noteL8 "sp" hsp
    let hwAddr ← proveWriteAddrEval8V sh tcNat htcLt htcN hadjN hspN wAddr
    let heq0 ← (← get).goal.withContext do
      let hcj ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit sh.chunk, mkNatLit 8])
      let hck ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
      let hne ← proveDec8 (← mkAppM ``Ne #[mkNatLit sh.chunk, mkNatLit ck])
      mkAppM ``evalIntRV_swiz8_eq_zero_of_ne #[hwAddr, haddrK, htcLt, ← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf], hcj, hck, hne]
    let hbase0 ← (← get).goal.withContext do
      if isOr then mkAppM ``evalIntRV_sLSE_base_zero #[tActE, condE, eqTidE?.get!, heq0]
      else mkAppM ``evalIntRV_vl_sLSE_base_zero_and #[tActE, condE, heq0]
    (← get).goal.assign hbase0
    set savedSt
    instantiateMVars m
  let pN ← noteL8 "bz" pDisj
  modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE pN }
  return pN

private partial def proveGuardZero8V (ck : Nat) (haddrK hdefAddrK : Expr) (gE : Expr) : VlSlse8M Expr := do
  if let some p := (← get).baseZeroMemo.get? gE then return p
  let baseLeaf ← (← get).goal.withContext (guardBaseLeaf8 gE)
  if baseLeaf == gE then
    return ← proveBaseZeroDisjoint8V ck haddrK hdefAddrK gE
  let w ← (← get).goal.withContext (unfoldSym8 gE)
  match_expr w with
  | SymTerm.app2 _ a b =>
    let ha0 ← proveGuardZero8V ck haddrK hdefAddrK a
    (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_left0_ex #[b, ha0])
  | _ => proveBaseZeroDisjoint8V ck haddrK hdefAddrK gE

private partial def proveDisjOne8V (ck : Nat) (haddrK hdefAddrK : Expr) (e : Expr) : VlSlse8M Expr := do
  let w ← (← get).goal.withContext (unfoldSym8 e)
  match_expr w with
  | SymTerm.app2 f a b =>
    let opKind ← (← get).goal.withContext do
      let fW ← whnf f
      match_expr fW with
      | Fn2.pbin op =>
        let opW ← whnf op
        if opW.isConstOf ``PBin.and then return 1
        else if opW.isConstOf ``PBin.or then return 2
        else return 0
      | _ => return 0
    if opKind == 1 then
      let pa ← proveDisjOne8V ck haddrK hdefAddrK a
      let pb ← proveDisjOne8V ck haddrK hdefAddrK b
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[pa, pb])
    else if opKind == 2 then
      let aW ← (← get).goal.withContext (unfoldSym8 a)
      match_expr aW with
      | SymTerm.app1 _ baseE =>
        let hb0 ← proveBaseZeroDisjoint8V ck haddrK hdefAddrK baseE
        (← get).goal.withContext do
          let hnot1 ← mkAppM ``evalIntRV_pnot_zero #[hb0]
          mkAppM ``evalIntRV_pbin_or_left_ex #[b, hnot1]
      | _ => throwError "vl_slse8: expected pnot in disj {aW}"
    else throwError "vl_slse8: unexpected app2 in disj {w}"
  | SymTerm.app1 _ baseE =>
    let hb0 ← proveBaseZeroDisjoint8V ck haddrK hdefAddrK baseE
    (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
  | _ => throwError "vl_slse8: unexpected disj {w}"

private partial def proveGuardOne8V (ck : Nat) (haddrK hdefAddrK activeBase hBase1 gE : Expr) : VlSlse8M Expr := do
  if gE == activeBase then return hBase1
  let w ← (← get).goal.withContext (unfoldSym8 gE)
  if w == activeBase then return hBase1
  if ← (← get).goal.withContext (isDefEq gE activeBase) then return hBase1
  match_expr w with
  | SymTerm.app2 _ a rest =>
    let ha ← proveGuardOne8V ck haddrK hdefAddrK activeBase hBase1 a
    let hrest ← proveDisjOne8V ck haddrK hdefAddrK rest
    (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[ha, hrest])
  | _ => throwError "vl_slse8: unexpected leaf in proveGuardOne8V"

private def evalMatchingBase8V (ck k32 : Nat) (haddrK : Expr) (baseE : Expr)
    (isLtBranch : Bool) (tcGt31 : Bool) (hCmp hWarpCmp : Expr) :
    VlSlse8M (Bool × Expr × Expr × Expr) := do
  let info ← read
  let g := (← get).goal
  let (isOr, tActE, condE, eqAddrE, eqTidE?) ← g.withContext (parseVlBase8 baseE)
  let eqW ← g.withContext (unfoldSym8 eqAddrE)
  let wAddr ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse8: bad eqAddr in match"
  let sh ← g.withContext (parseWriteAddr8V wAddr)
  let condW ← g.withContext (unfoldSym8 condE)
  let (rswE, tcLtE) ← g.withContext do
    match_expr condW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse8: bad cond"
  let rswW ← g.withContext (unfoldSym8 rswE)
  let (rsE, warpGuardE) ← g.withContext do
    match_expr rswW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse8: bad rsw"
  let rsW ← g.withContext (unfoldSym8 rsE)
  let (rowOkE, spGuardE) ← g.withContext do
    match_expr rsW with | SymTerm.app2 _ a b => pure (a, b) | _ => throwError "vl_slse8: bad rs"
  let spW ← g.withContext (unfoldSym8 spGuardE)
  let isLoad ← g.withContext do
    match_expr spW with | SymTerm.app1 _ _ => return false | _ => return true
  let wgW ← g.withContext (unfoldSym8 warpGuardE)
  let isWarpGt ← g.withContext do
    match_expr wgW with | SymTerm.app1 _ _ => return false | _ => return true
  let xE ← g.withContext (findXInSwiz8InvV sh.tcE)
  let htc ← g.withContext do
    let xW ← unfoldSym8 xE
    let (hasXor, shrE) ← match_expr xW with
      | SymTerm.app2 f a _ =>
        let fW ← whnf f
        match_expr fW with
        | Fn2.ibin op _ => if (← whnf op).isConstOf ``IBin.xor then pure (true, a) else pure (false, xE)
        | _ => pure (false, xE)
      | _ => pure (false, xE)
    let shrW ← unfoldSym8 shrE
    let subOrAddr ← match_expr shrW with | SymTerm.app2 _ a _ => pure a | _ => throwError "vl_slse8: bad shr in xE"
    let saW ← unfoldSym8 subOrAddr
    let subBas? ← match_expr saW with
      | SymTerm.app2 f _ _ =>
        let fW ← whnf f
        match_expr fW with
        | Fn2.ibin op ity =>
          if (← whnf op).isConstOf ``IBin.sub then pure (some ((← whnf ity).getAppArgs[0]!)) else pure none
        | _ => pure none
      | _ => pure none
    let hck ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
    let htLt ← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf]
    match subBas? with
    | none =>
      let hsh ← mkAppM ``evalIntRV_swiz8_shr_direct #[haddrK, htLt, hck]
      if hasXor then
        let xr := swiz8ChunkXor ck
        let hvLt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
          ← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``swiz8ChunkAddr #[info.t, mkNatLit ck], mkNatLit 2],
          mkNatLit (2 ^ 32)]) .syntheticOpaque
        let ctxStx ← Term.exprToSyntax info.ctxPrf
        let ckStx := Syntax.mkNumLit (toString ck)
        let _ ← Elab.runTactic hvLt.mvarId! (← `(tactic| (have := swiz8ChunkAddr_range _ (VlSlse8Ctx.ht_lt $ctxStx) $ckStx (by decide); rw [Nat.shiftRight_eq_div_pow]; omega)))
        let hxrLt ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit xr, mkNatLit (2 ^ 32)])
        let hx ← mkAppM ``evalIntRV_swiz8_shr_xor #[hsh, ← instantiateMVars hvLt, hxrLt]
        mkAppOptM ``evalIntRV_swiz8Inv_match_direct
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hx, some htLt, some hck]
      else
        let hxr0 ← proveDec8 (← mkEq (← mkAppM ``swiz8ChunkXor #[mkNatLit ck]) (mkNatLit 0))
        mkAppOptM ``evalIntRV_swiz8Inv_match_direct_noxor
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hsh, some hxr0, some htLt, some hck]
    | some basSub =>
      let hck4 ← proveDec8 (← mkAppM ``LE.le #[mkNatLit 4, mkNatLit ck])
      let hsh ← mkAppOptM ``evalIntRV_swiz8_shr_sub4096
        #[none, none, none, none, none, none, none, none, none, some basSub, none, some info.t, some (mkNatLit ck),
          some haddrK, some htLt, some hck4, some hck]
      if hasXor then
        let xr := swiz8ChunkXor ck
        let hvLt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
          ← mkAppM ``HShiftRight.hShiftRight #[
            ← mkAppM ``HSub.hSub #[← mkAppM ``swiz8ChunkAddr #[info.t, mkNatLit ck], mkNatLit 4096], mkNatLit 2],
          mkNatLit (2 ^ 32)]) .syntheticOpaque
        let ctxStx ← Term.exprToSyntax info.ctxPrf
        let ckStx := Syntax.mkNumLit (toString ck)
        let _ ← Elab.runTactic hvLt.mvarId! (← `(tactic| (have := swiz8ChunkAddr_range _ (VlSlse8Ctx.ht_lt $ctxStx) $ckStx (by decide); rw [Nat.shiftRight_eq_div_pow]; omega)))
        let hxrLt ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit xr, mkNatLit (2 ^ 32)])
        let hx ← mkAppM ``evalIntRV_swiz8_shr_xor #[hsh, ← instantiateMVars hvLt, hxrLt]
        mkAppOptM ``evalIntRV_swiz8Inv_match_sub4096
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hx, some htLt, some hck4, some hck]
      else
        let hxr0 ← proveDec8 (← mkEq (← mkAppM ``swiz8ChunkXor #[mkNatLit ck]) (mkNatLit 0))
        mkAppOptM ``evalIntRV_swiz8Inv_match_sub4096_noxor
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hsh, some hxr0, some htLt, some hck4, some hck]
  let htcN ← noteL8 "tc" htc
  let tcNat ← (← get).goal.withContext do
    mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit 8],
      ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 32]]
  let htwLt ← (← get).goal.withContext do
    let m ← mkFreshExprMVar (← mkAppM ``LT.lt #[tcNat, mkNatLit 256]) .syntheticOpaque
    let _ ← Elab.runTactic m.mvarId! (← `(tactic| (have := VlSlse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    instantiateMVars m
  let hadj ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_adj_lt256 #[htcN, htwLt])
  let hadjN ← noteL8 "adj" hadj
  let hrowLocRaw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_row_local #[htcN, hadjN, htwLt])
  let hrowLoc ← (← get).goal.withContext do
    let heq ← mkFreshExprMVar (← mkEq (← mkAppM ``HMod.hMod #[tcNat, mkNatLit 8]) (← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 32])) .syntheticOpaque
    let _ ← Elab.runTactic heq.mvarId! (← `(tactic| (have := VlSlse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) (← instantiateMVars heq)
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans hrowLocRaw hsome
  let hrowLocN ← noteL8 "rl" hrowLoc
  let hsp0Raw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_split_local0 #[hadjN, htwLt])
  let hsp0N ← noteL8 "sp0" hsp0Raw
  let hsplitLocRaw ← (← get).goal.withContext do
    if k32 == 0 then pure hsp0N
    else
      let hk ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit k32, mkNatLit (2 ^ 30)])
      mkAppM ``evalIntRV_swiz8_split_local_off #[hadjN, htwLt, hk]
  let sNat ← (← get).goal.withContext do
    if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
  let hsplitLoc ← (← get).goal.withContext do
    let lhsNat ← if k32 == 0 then mkAppM ``HDiv.hDiv #[tcNat, mkNatLit 8]
      else mkAppM ``HAdd.hAdd #[← mkAppM ``HDiv.hDiv #[tcNat, mkNatLit 8], mkNatLit k32]
    let heq ← mkFreshExprMVar (← mkEq lhsNat sNat) .syntheticOpaque
    let _ ← Elab.runTactic heq.mvarId! (← `(tactic| (have := VlSlse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) (← instantiateMVars heq)
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans hsplitLocRaw hsome
  let hsplitLocN ← noteL8 "sl" hsplitLoc
  let active := (isLoad == isLtBranch) && (isWarpGt == tcGt31)
  let hBase ← do
    let hwgRaw ← (← get).goal.withContext do
      if tcGt31 then mkAppM ``evalIntRV_vl_warp_gt31_true #[htcN, htwLt, hWarpCmp]
      else mkAppM ``evalIntRV_vl_warp_gt31_false #[htcN, hWarpCmp]
    let hwg ← (← get).goal.withContext do
      if isWarpGt then pure hwgRaw
      else if tcGt31 then mkAppM ``evalIntRV_pnot_one #[hwgRaw]
      else mkAppM ``evalIntRV_pnot_zero #[hwgRaw]
    if isWarpGt != tcGt31 then
      (← get).goal.withContext do
        let hrsw0 ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rsE, hwg]
        let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE, hrsw0]
        if isOr then mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE?.get!, hcond0]
        else mkAppM ``evalIntRV_vl_sLSE_base_match_zero_and #[tActE, eqAddrE, hcond0]
    else
      let hspGuard ← (← get).goal.withContext do
        let sInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat]
        let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
        let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
        let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
        let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
        let hspLt ← if isLtBranch then
            mkAppM ``evalIntRV_sLSE_split_lt_true #[hsplitLocN, ← mkAppM ``VlSlse8Ctx.hns #[info.ctxPrf],
              ← instantiateMVars hs0, ← instantiateMVars hsl,
              ← mkAppM ``VlSlse8Ctx.hns0 #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hns_lt #[info.ctxPrf], hCmp]
          else
            mkAppM ``evalIntRV_sLSE_split_lt_false #[hsplitLocN, ← mkAppM ``VlSlse8Ctx.hns #[info.ctxPrf],
              ← instantiateMVars hs0, ← instantiateMVars hsl,
              ← mkAppM ``VlSlse8Ctx.hns0 #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hns_lt #[info.ctxPrf], hCmp]
        if isLoad then pure hspLt
        else if isLtBranch then mkAppM ``evalIntRV_pnot_one #[hspLt]
        else mkAppM ``evalIntRV_pnot_zero #[hspLt]
      if isLoad != isLtBranch then
        (← get).goal.withContext do
          let hrs0 ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rowOkE, hspGuard]
          let hrsw0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[warpGuardE, hrs0]
          let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE, hrsw0]
          if isOr then mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE?.get!, hcond0]
          else mkAppM ``evalIntRV_vl_sLSE_base_match_zero_and #[tActE, eqAddrE, hcond0]
      else
        let hwAddr ← proveWriteAddrEval8V sh tcNat htwLt htcN hadjN hsp0N wAddr
        (← get).goal.withContext do
          let hrowOk ← mkAppM ``evalIntRV_swiz8_row_ok #[
            ← mkAppM ``VlSlse8Ctx.hact #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hrb #[info.ctxPrf],
            hrowLocN, ← mkAppM ``VlSlse8Ctx.hmx #[info.ctxPrf],
            ← mkAppM ``VlSlse8Ctx.hrow0 #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hrow_lt #[info.ctxPrf],
            ← mkAppM ``VlSlse8Ctx.hmx_lt #[info.ctxPrf]]
          let htcLt ← mkAppM ``evalIntRV_sLSE_tc_lt256 #[htcN, htwLt]
          let hcond1 ← mkAppM ``evalIntRV_pbin_and_ones
            #[← mkAppM ``evalIntRV_pbin_and_ones #[← mkAppM ``evalIntRV_pbin_and_ones #[hrowOk, hspGuard], hwg], htcLt]
          let hck ← proveDec8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
          let heq1 ← mkAppM ``evalIntRV_swiz8_eq_one_match #[hwAddr, haddrK, ← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf], hck]
          if isOr then
            mkAppM ``evalIntRV_sLSE_base_match_one #[eqTidE?.get!, ← mkAppM ``VlSlse8Ctx.hact #[info.ctxPrf], hcond1, heq1]
          else
            mkAppM ``evalIntRV_vl_sLSE_base_match_one_and #[← mkAppM ``VlSlse8Ctx.hact #[info.ctxPrf], hcond1, heq1]
  let hBaseN ← noteL8 (if active then "mAct" else "mInact") hBase
  return (active, hBaseN, hrowLocN, hsplitLocN)

private partial def findCompanionBases8V (ck : Nat) (e : Expr) : MetaM (List Expr) := do
  let w ← unfoldSym8 e
  match_expr w with
  | SymTerm.app3 _ g' _ r' =>
    let b' ← guardBaseLeaf8 g'
    let (_, _, _, eq', _) ← parseVlBase8 b'
    let eqW' ← unfoldSym8 eq'
    let wa' ← match_expr eqW' with | SymTerm.app2 _ wa _ => pure wa | _ => return []
    let sh ← parseWriteAddr8V wa'
    let tail ← findCompanionBases8V ck r'
    if sh.chunk == ck then return b' :: tail else return tail
  | _ => return []

private def proveVlLseAddr8 (info : VlSlse8Info) (hRowLoc hSplitLoc : Expr) (k32 : Nat)
    (vE : Expr) : MetaM Expr := do
  let vW ← unfoldSym8 vE
  let addrLse ← match_expr vW with | SymTerm.app1 _ a => pure a | _ => throwError "vl_slse8: expected initCell"
  let addrW ← unfoldSym8 addrLse
  let shlE ← match_expr addrW with | SymTerm.app2 _ _ s => pure s | _ => throwError "vl_slse8: expected add p72"
  let shlW ← unfoldSym8 shlE
  let idxSumE ← match_expr shlW with | SymTerm.app2 _ idx _ => pure idx | _ => throwError "vl_slse8: expected shl 2"
  let idxW ← unfoldSym8 idxSumE
  let (isOrderS, hTermE, iTermE) ← match_expr idxW with
    | SymTerm.app2 _ lhs rhs =>
      let rhsW ← unfoldSym8 rhs
      match_expr rhsW with
      | SymTerm.app1 _ iE =>
        let lhsW ← unfoldSym8 lhs
        match_expr lhsW with
        | SymTerm.app2 _ _ hMul =>
          let hmW ← unfoldSym8 hMul
          match_expr hmW with
          | SymTerm.app2 _ _ hCvt =>
            let hcW ← unfoldSym8 hCvt
            match_expr hcW with
            | SymTerm.app1 _ hE => pure (true, hE, iE)
            | _ => throwError "vl_slse8: expected cvtData in hMul"
          | _ => throwError "vl_slse8: expected mulLo in hMul"
        | _ => throwError "vl_slse8: expected add in Order S"
      | _ =>
        let lhsW ← unfoldSym8 lhs
        match_expr lhsW with
        | SymTerm.app2 _ hcE iCvt =>
          let iW ← unfoldSym8 iCvt
          let iE ← match_expr iW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse8: bad iCvt"
          let hcW ← unfoldSym8 hcE
          let hMul ← match_expr hcW with | SymTerm.app2 _ x _ => pure x | _ => throwError "vl_slse8: bad hcE"
          let hmW ← unfoldSym8 hMul
          let hCvt ← match_expr hmW with | SymTerm.app2 _ _ x => pure x | _ => throwError "vl_slse8: bad hMul"
          let hW ← unfoldSym8 hCvt
          let hE ← match_expr hW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse8: bad hCvt"
          pure (false, hE, iE)
        | _ => throwError "vl_slse8: expected add in Order H"
    | _ => throwError "vl_slse8: expected add in idxSum"
  let hEW ← unfoldSym8 hTermE
  let (_, hIn, hFast) ← match_expr hEW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse8: bad hTermE"
  let hInW ← unfoldSym8 hIn
  let (_, edivE, hCut) ← match_expr hInW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse8: bad hIn"
  let edivW ← unfoldSym8 edivE
  let (rowSE, seqSE) ← match_expr edivW with | SymTerm.app2 _ r s => pure (r, s) | _ => throwError "vl_slse8: bad ediv"
  let iEW ← unfoldSym8 iTermE
  let (_, iIn, iFast) ← match_expr iEW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse8: bad iTermE"
  let iInW ← unfoldSym8 iIn
  let (_, _, iCut) ← match_expr iInW with | SymTerm.app3 _ a b c => pure (a, b, c) | _ => throwError "vl_slse8: bad iIn"
  let rowSW ← unfoldSym8 rowSE
  let row32E ← match_expr rowSW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse8: bad rowS"
  let row32W ← unfoldSym8 row32E
  let rbWE ← match_expr row32W with | SymTerm.app2 _ r _ => pure r | _ => throwError "vl_slse8: bad row32"
  let rbWW ← unfoldSym8 rbWE
  let rbSelE ← match_expr rbWW with | SymTerm.app2 _ s _ => pure s | _ => throwError "vl_slse8: bad rbW"
  let rbSelW ← unfoldSym8 rbSelE
  let rbRestE ← match_expr rbSelW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse8: bad rbSel"
  let rbRestW ← unfoldSym8 rbRestE
  let rbInE ← match_expr rbRestW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse8: bad rbRest"
  let rbInW ← unfoldSym8 rbInE
  let (rbCondE, rbFallE) ← match_expr rbInW with | SymTerm.app3 _ c _ f => pure (c, f) | _ => throwError "vl_slse8: bad rbIn"
  let rbCondW ← unfoldSym8 rbCondE
  let hRbW ← do
    match_expr rbCondW with
    | SymTerm.app2 fn _ tOther =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.pbin op =>
        if (← whnf op).isConstOf ``PBin.or then
          mkAppM ``evalIntRV_vl_rowBase_selp8_or #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
            ← mkAppM ``VlSlse8Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hcx8_lt #[info.ctxPrf], tOther, rbFallE]
        else
          mkAppM ``evalIntRV_vl_rowBase_selp8_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
            ← mkAppM ``VlSlse8Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hcx8_lt #[info.ctxPrf], rbFallE]
      | _ =>
        mkAppM ``evalIntRV_vl_rowBase_selp8_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
          ← mkAppM ``VlSlse8Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hcx8_lt #[info.ctxPrf], rbFallE]
    | _ =>
      mkAppM ``evalIntRV_vl_rowBase_selp8_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
        ← mkAppM ``VlSlse8Ctx.hmb #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hcx8_lt #[info.ctxPrf], rbFallE]
  let hrowLt31 ← mkAppM ``lt_trans #[← mkAppM ``VlSlse8Ctx.hrow_lt #[info.ctxPrf],
    ← mkAppM ``VlSlse8Ctx.hmx_lt #[info.ctxPrf]]
  let hRowS ← mkAppM ``evalIntRV_vl_rowS_of_rb #[hRbW, hRowLoc, ← mkAppM ``VlSlse8Ctx.hrow0 #[info.ctxPrf], hrowLt31]
  let seqSW ← unfoldSym8 seqSE
  let suS ← match_expr seqSW with | SymTerm.app3 _ _ _ x => pure x | _ => throwError "vl_slse8: bad seqS"
  let suSW ← unfoldSym8 suS
  let suCell ← match_expr suSW with | SymTerm.app3 _ _ _ x => pure x | _ => throwError "vl_slse8: bad suS"
  let suCellW ← unfoldSym8 suCell
  let suAddr ← match_expr suCellW with | SymTerm.app1 _ x => pure x | _ => throwError "vl_slse8: bad suCell"
  let suAddrW ← unfoldSym8 suAddr
  let tOff ← match_expr suAddrW with | SymTerm.app2 _ _ x => pure x | _ => throwError "vl_slse8: bad suAddr"
  let tOffW ← unfoldSym8 tOff
  let tBM ← match_expr tOffW with | SymTerm.app2 _ x _ => pure x | _ => throwError "vl_slse8: bad tOff"
  let tBMW ← unfoldSym8 tBM
  let tB ← match_expr tBMW with | SymTerm.app3 _ _ x _ => pure x | _ => throwError "vl_slse8: bad tBM"
  let tBW ← unfoldSym8 tB
  let tBRest ← match_expr tBW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse8: bad tB"
  let tBRestW ← unfoldSym8 tBRest
  let tBInE ← match_expr tBRestW with | SymTerm.app3 _ _ _ r => pure r | _ => throwError "vl_slse8: bad tBRest"
  let tBInW ← unfoldSym8 tBInE
  let (tBCondE, tBFallE) ← match_expr tBInW with | SymTerm.app3 _ c _ f => pure (c, f) | _ => throwError "vl_slse8: bad tBIn"
  let tBCondW ← unfoldSym8 tBCondE
  let htB ← do
    match_expr tBCondW with
    | SymTerm.app2 fn _ tOther =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.pbin op =>
        if (← whnf op).isConstOf ``PBin.or then
          mkAppM ``evalIntRV_vl_bTerm_selp_or #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
            info.b, ← mkAppM ``VlSlse8Ctx.hb #[info.ctxPrf], tOther, tBFallE]
        else
          mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
            info.b, ← mkAppM ``VlSlse8Ctx.hb #[info.ctxPrf], tBFallE]
      | _ =>
        mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
          info.b, ← mkAppM ``VlSlse8Ctx.hb #[info.ctxPrf], tBFallE]
    | _ =>
      mkAppM ``evalIntRV_vl_bTerm_selp_t27 #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
        info.b, ← mkAppM ``VlSlse8Ctx.hb #[info.ctxPrf], tBFallE]
  let hSeqS ← mkAppM ``evalIntRV_vl_seqlen_signed #[info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf], info.b, htB]
  let h45 ← mkAppM ``evalIntRV_vl_t45_rv #[info.rv, info.F, ← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf]]
  let hseq1 ← mkAppM ``VlSlse8Ctx.hseq1 #[info.ctxPrf]
  let hDiv ← mkAppOptM ``evalIntRV_vl_div_selp #[none, none, none, none, none, none, none, none, none,
    none, none, none, some hCut, some hFast, none, none, some h45, some hRowS, some hSeqS,
    some (← mkAppM ``VlSlse8Ctx.hrow0 #[info.ctxPrf]), some hseq1]
  let hMod ← mkAppOptM ``evalIntRV_vl_mod_selp #[none, none, none, none, none, none, none, none, none,
    none, none, none, some iCut, some iFast, none, none, some h45, some hRowS, some hSeqS,
    some (← mkAppM ``VlSlse8Ctx.hrow0 #[info.ctxPrf]), some hseq1]
  let sNat ← if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
  let sInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat]
  let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
  let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
  let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
  let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
  let lemmaNm := if isOrderS then ``evalIntRV_vl_lse_accum_addr_sbh_of_bounds else ``evalIntRV_vl_lse_accum_addr_hcs_of_bounds
  mkAppM lemmaNm #[← mkAppM ``VlSlse8Ctx.he #[info.ctxPrf],
    ← mkAppM ``PreFactsVL.hload_72 #[info.F],
    ← mkAppM ``PreFactsVL.hload_96 #[info.F],
    ← mkAppM ``PreFactsVL.hload_104 #[info.F],
    hSplitLoc, ← mkAppM ``VlSlse8Ctx.hcu #[info.ctxPrf], hDiv, hMod,
    ← instantiateMVars hs0, ← instantiateMVars hsl,
    ← mkAppM ``VlSlse8Ctx.hrow0 #[info.ctxPrf], hrowLt31,
    ← mkAppM ``VlSlse8Ctx.hseq_pos #[info.ctxPrf]]

private partial def proveSelpReadNum8V (ck k32 : Nat) (haddrK hdefAddrK : Expr)
    (tcGt31 : Bool) (hLt hWarpCmp xF hxF hBounds : Expr) (selpE : Expr) : VlSlse8M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSym8 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf8 gE)
    let (_, _, _, eqAddrE, _) ← (← get).goal.withContext (parseVlBase8 baseE)
    let eqW ← (← get).goal.withContext (unfoldSym8 eqAddrE)
    let wAddr ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse8: bad eqAddr"
    let sh ← (← get).goal.withContext (parseWriteAddr8V wAddr)
    if sh.chunk ≠ ck then
      let hg0 ← proveGuardZero8V ck haddrK hdefAddrK gE
      let hrest ← proveSelpReadNum8V ck k32 haddrK hdefAddrK tcGt31 hLt hWarpCmp xF hxF hBounds restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isActive, hBase, hRowLoc, hSplitLoc) ← evalMatchingBase8V ck k32 haddrK baseE true tcGt31 hLt hWarpCmp
      if !isActive then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero8V ck haddrK hdefAddrK gE
        let hrest ← proveSelpReadNum8V ck k32 haddrK hdefAddrK tcGt31 hLt hWarpCmp xF hxF hBounds restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        let comps ← (← get).goal.withContext (findCompanionBases8V ck restE)
        for compBase in comps do
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase8V ck k32 haddrK compBase true tcGt31 hLt hWarpCmp
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne8V ck haddrK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let hAddr ← proveVlLseAddr8 info hRowLoc hSplitLoc k32 vE
          let hInit ← mkAppM ``evalRunVal_initCell_fp32 #[hAddr, hBounds, hxF]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hInit]
  | _ => throwError "vl_slse8: end of selp chain in proveSelpReadNum8V"

private partial def proveSelpReadNegInf8V (ck k32 : Nat) (haddrK hdefAddrK : Expr)
    (tcGt31 : Bool) (hGe hWarpCmp : Expr) (selpE : Expr) : VlSlse8M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSym8 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf8 gE)
    let (_, _, _, eqAddrE, _) ← (← get).goal.withContext (parseVlBase8 baseE)
    let eqW ← (← get).goal.withContext (unfoldSym8 eqAddrE)
    let wAddr ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "vl_slse8: bad eqAddr"
    let sh ← (← get).goal.withContext (parseWriteAddr8V wAddr)
    if sh.chunk ≠ ck then
      let hg0 ← proveGuardZero8V ck haddrK hdefAddrK gE
      let hrest ← proveSelpReadNegInf8V ck k32 haddrK hdefAddrK tcGt31 hGe hWarpCmp restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isActive, hBase, _, _) ← evalMatchingBase8V ck k32 haddrK baseE false tcGt31 hGe hWarpCmp
      if !isActive then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero8V ck haddrK hdefAddrK gE
        let hrest ← proveSelpReadNegInf8V ck k32 haddrK hdefAddrK tcGt31 hGe hWarpCmp restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        let comps ← (← get).goal.withContext (findCompanionBases8V ck restE)
        for compBase in comps do
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase8V ck k32 haddrK compBase false tcGt31 hGe hWarpCmp
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne8V ck haddrK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let hConst ← mkAppM ``evalRunVal_const #[info.rv, info.env, info.mem, toExpr (4286578688 : ℤ)]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hConst]
  | _ => throwError "vl_slse8: end of selp chain in proveSelpReadNegInf8V"

private partial def findInitSharedAddr8V (e : Expr) : MetaM Expr := do
  let w ← unfoldSym8 e
  match_expr w with
  | SymTerm.app3 _ _ _ rest => findInitSharedAddr8V rest
  | SymTerm.app1 _ addr => return addr
  | _ => throwError "vl_slse8: expected initShared, got {w}"

private partial def proveReadAddr8V (addrE : Expr) : VlSlse8M (Nat × Expr) := do
  let info ← read
  let g := (← get).goal
  if addrE == info.tAddr0 then
    return (0, ← g.withContext (mkAppM ``VlSlse8Ctx.haddr0 #[info.ctxPrf]))
  let w ← g.withContext (unfoldSym8 addrE)
  match_expr w with
  | SymTerm.app2 f lhs rhs =>
    let fW ← g.withContext (whnf f)
    match_expr fW with
    | Fn2.ibin op ity =>
      if (← g.withContext (whnf op)).isConstOf ``IBin.add then
        let bas := (← g.withContext (whnf ity)).getAppArgs[0]!
        let (cL, pL) ← proveReadAddr8V lhs
        let rhsW ← g.withContext (unfoldSym8 rhs)
        match_expr rhsW with
        | SymTerm.const z =>
          let some zv ← g.withContext (intLit8? z) | throwError "vl_slse8: non-lit read off"
          if zv == 4096 then
            let hcL ← g.withContext (proveDec8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 4]))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_4096
                #[none, none, none, none, none, none, none, none, none, some bas, some lhs,
                  some info.t, some (mkNatLit cL), some pL, some (← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf]), some hcL]
            return (cL + 4, p)
          else throwError "vl_slse8: unexpected const {zv} in readAddr"
        | SymTerm.app3 _ cmpE tv _ =>
          let tvW ← g.withContext (unfoldSym8 tv)
          let some zv ← (match_expr tvW with | SymTerm.const z => g.withContext (intLit8? z) | _ => pure none)
            | throwError "vl_slse8: bad read selp const"
          let basCmp ← g.withContext do
            let cmpW ← unfoldSym8 cmpE
            match_expr cmpW with
            | SymTerm.app2 f' _ _ =>
              let fW' ← whnf f'
              match_expr fW' with
              | Fn2.setp _ ity' => pure ((← whnf ity').getAppArgs[0]!)
              | _ => throwError "vl_slse8: bad read setp"
            | _ => throwError "vl_slse8: bad read cmp"
          if zv == 992 then
            let hcL ← g.withContext (proveDec8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 4]))
            let hev ← g.withContext (proveDec8 (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit cL, mkNatLit 2]) (mkNatLit 0)))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_d1
                #[none, none, none, none, none, none, none, none, none, some bas, some basCmp,
                  some lhs, some info.tMod32, some info.t, some (mkNatLit cL), some pL,
                  some (← mkAppM ``VlSlse8Ctx.hmod32 #[info.ctxPrf]),
                  some (← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf]), some hcL, some hev]
            return (cL + 1, p)
          else if zv == 2112 then
            let hcL ← g.withContext (proveDec8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 2]))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_d2
                #[none, none, none, none, none, none, none, none, none, some bas, some basCmp,
                  some lhs, some info.tMod32, some info.t, some (mkNatLit cL), some pL,
                  some (← mkAppM ``VlSlse8Ctx.hmod32 #[info.ctxPrf]),
                  some (← mkAppM ``VlSlse8Ctx.ht_lt #[info.ctxPrf]), some hcL]
            return (cL + 2, p)
          else throwError "vl_slse8: unexpected read selp val {zv}"
        | _ => throwError "vl_slse8: unexpected read rhs {rhsW}"
      else return (0, ← g.withContext (mkAppM ``VlSlse8Ctx.haddr0 #[info.ctxPrf]))
    | _ => return (0, ← g.withContext (mkAppM ``VlSlse8Ctx.haddr0 #[info.ctxPrf]))
  | _ => return (0, ← g.withContext (mkAppM ``VlSlse8Ctx.haddr0 #[info.ctxPrf]))

private partial def collectDisjointBases8V (ck : Nat) (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let w ← unfoldSym8 e
  match_expr w with
  | SymTerm.app3 _ gE _ restE =>
    let baseE ← guardBaseLeaf8 gE
    let (_, _, _, eqAddrE, _) ← parseVlBase8 baseE
    let eqW ← unfoldSym8 eqAddrE
    let wAddr ← match_expr eqW with
      | SymTerm.app2 _ wa _ => pure wa
      | _ => throwError "vl_slse8: bad eqAddr in collectDisjointBases8V"
    let sh ← parseWriteAddr8V wAddr
    let acc' := if sh.chunk ≠ ck && !acc.contains baseE then acc.push baseE else acc
    collectDisjointBases8V ck restE acc'
  | _ => return acc

private def proveBucketCond8V (condE : Expr) (k32 : Nat) : VlSlse8M Expr := do
  let info ← read
  let outerGoal := (← get).goal
  let cW ← outerGoal.withContext (unfoldSym8 condE)
  let readE ← outerGoal.withContext do
    match_expr cW with | SymTerm.app2 _ r _ => pure r | _ => throwError "vl_slse8: expected fsetp"
  let addrK ← outerGoal.withContext (findInitSharedAddr8V readE)
  let sNat ← outerGoal.withContext do
    if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
  let sInt ← outerGoal.withContext (mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat])
  let tcNat ← outerGoal.withContext do
    mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit 8],
      ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 32]]
  let ltTy ← outerGoal.withContext (mkAppM ``LT.lt #[sInt, info.ns])
  let geTy ← outerGoal.withContext (mkAppM ``LE.le #[info.ns, sInt])
  let gt31Prop ← outerGoal.withContext (mkAppM ``LT.lt #[mkNatLit 31, tcNat])
  let le31Prop ← outerGoal.withContext (mkAppM ``LE.le #[tcNat, mkNatLit 31])
  let (ltGoalTy, geGoalTy, condTy) ← outerGoal.withContext do
    let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
    let bPred ← withLocalDeclD `b (mkConst ``Bool) fun bF => do
      let iteE ← mkAppM ``ite #[← mkEq bF (mkConst ``Bool.true), toExpr (1 : ℤ), toExpr (0 : ℤ)]
      mkLambdaFVars #[bF] (← mkEq condEv (← mkAppM ``Option.some #[iteE]))
    let ltG ← mkArrow ltTy (← mkAppM ``Exists #[bPred])
    let geG ← mkArrow geTy (← mkEq condEv (← mkAppM ``Option.some #[toExpr (0 : ℤ)]))
    pure (ltG, geG, ← mkAppM ``And #[ltG, geG])
  let mCond ← outerGoal.withContext (mkFreshExprMVar condTy .syntheticOpaque)
  let splitOnWarp (g0 : MVarId) (k : Bool → Expr → MVarId → TermElabM Unit) : TermElabM Expr := do
    let tgt ← g0.getType
    let mPos ← g0.withContext (mkFreshExprMVar (← mkArrow gt31Prop tgt) .syntheticOpaque)
    let (hPosFv, gPos) ← mPos.mvarId!.intro `hgt31
    k true (mkFVar hPosFv) gPos
    let mNeg ← g0.withContext (mkFreshExprMVar (← mkArrow le31Prop tgt) .syntheticOpaque)
    let (hNegFv, gNeg) ← mNeg.mvarId!.intro `hle31
    k false (mkFVar hNegFv) gNeg
    g0.withContext do
      let hOr ← mkFreshExprMVar (← mkAppM ``Or #[gt31Prop, le31Prop]) .syntheticOpaque
      let _ ← Elab.runTactic hOr.mvarId! (← `(tactic| omega))
      mkAppM ``Or.elim #[← instantiateMVars hOr, ← instantiateMVars mPos, ← instantiateMVars mNeg]
  -- Scope all chunk-local `let` bindings inside `mCond` and pre-prove disjoint bases ONCE for all 4 branches.
  let ((), _) ← ((do
    let (ck, haddrK) ← proveReadAddr8V addrK
    let haddrKN ← noteL8 "ak" haddrK
    let hdefKN ← noteL8 "dak" (← (← get).goal.withContext (mkAppM ``definedRV_of_exact #[haddrKN]))
    let disjBases ← (← get).goal.withContext (collectDisjointBases8V ck readE)
    for bE in disjBases do
      let _ ← proveBaseZeroDisjoint8V ck haddrKN hdefKN bE
    let preSt ← get
    let sharedGoal := preSt.goal
    let hLtLam ← do
      let mLt ← sharedGoal.withContext (mkFreshExprMVar ltGoalTy .syntheticOpaque)
      let (hLtFv, gLt) ← mLt.mvarId!.intro `hlt
      let hLseAll ← gLt.withContext (mkAppM ``VlSlse8Ctx.hLSE #[info.ctxPrf, sNat, mkFVar hLtFv])
      let (lseFv, gLt) ← gLt.note `hlse hLseAll
      let hp0 ← gLt.withContext (mkAppM ``And.left #[mkFVar lseFv])
      let hpRest ← gLt.withContext (mkAppM ``And.right #[mkFVar lseFv])
      let hp64 ← gLt.withContext (mkAppM ``And.left #[hpRest])
      let hxEx ← gLt.withContext (mkAppM ``And.right #[hpRest])
      let hBounds ← gLt.withContext (mkAppM ``And.intro #[hp0, hp64])
      let (exFv, gLt) ← gLt.note `hxEx hxEx
      let subgoals ← gLt.cases exFv
      let some sg0 := subgoals[0]? | throwError "vl_slse8: cases hxEx failed"
      let gLt := sg0.mvarId
      let xF := sg0.fields[0]!
      let hxF := sg0.fields[1]!
      let prf ← splitOnWarp gLt fun tcGt31 hWCmp gBranch => do
        let branchSt : VlSlse8State :=
          { goal := gBranch, baseZeroMemo := preSt.baseZeroMemo, defMemo := preSt.defMemo, counter := preSt.counter }
        let (hRead, st1) ← ((proveSelpReadNum8V ck k32 haddrKN hdefKN tcGt31 (mkFVar hLtFv) hWCmp xF hxF hBounds readE).run info).run branchSt
        let hFsetp ← st1.goal.withContext (mkAppM ``VlSlse8Ctx.fsetp_num_exists #[hRead])
        st1.goal.assign hFsetp
      gLt.assign prf
      instantiateMVars mLt
    let hGeLam ← do
      let mGe ← sharedGoal.withContext (mkFreshExprMVar geGoalTy .syntheticOpaque)
      let (hGeFv, gGe) ← mGe.mvarId!.intro `hge
      let prf ← splitOnWarp gGe fun tcGt31 hWCmp gBranch => do
        let branchSt : VlSlse8State :=
          { goal := gBranch, baseZeroMemo := preSt.baseZeroMemo, defMemo := preSt.defMemo, counter := preSt.counter }
        let (hRead, st2) ← ((proveSelpReadNegInf8V ck k32 haddrKN hdefKN tcGt31 (mkFVar hGeFv) hWCmp readE).run info).run branchSt
        let hFsetp ← st2.goal.withContext (mkAppM ``evalIntRV_fsetp_ne_neginf_neginf #[hRead])
        st2.goal.assign hFsetp
      gGe.assign prf
      instantiateMVars mGe
    let hBoth ← sharedGoal.withContext (mkAppM ``And.intro #[hLtLam, hGeLam])
    sharedGoal.assign hBoth
  ).run info).run { goal := mCond.mvarId! }
  outerGoal.withContext (instantiateMVars mCond)

private partial def proveOuterMvi8V (term : Expr) : VlSlse8M Expr := do
  let info ← read
  let w ← (← get).goal.withContext (unfoldSym8 term)
  match_expr w with
  | SymTerm.const _ =>
    (← get).goal.withContext do
      mkAppM ``evalIntRV_mvi_base_ex #[info.rv, info.env, info.mem,
        ← mkAppM ``VlSlse8Ctx.hmaxS0 #[info.ctxPrf], ← mkAppM ``VlSlse8Ctx.hns0 #[info.ctxPrf]]
  | SymTerm.app3 _ condE splitE accE =>
    let hAccEx ← proveOuterMvi8V accE
    let k32 ← (← get).goal.withContext do
      if splitE == info.tMod32 then return 0
      let sw ← unfoldSym8 splitE
      match_expr sw with
      | SymTerm.app2 _ _ rhs =>
        let rw ← unfoldSym8 rhs
        match_expr rw with
        | SymTerm.const z =>
          let some zv ← intLit8? z | throwError "vl_slse8: non-lit k32 {z}"
          return zv.toNat
        | _ => throwError "vl_slse8: bad splitE rhs {rw}"
      | _ => return 0
    let hSplit ← (← get).goal.withContext do
      if k32 == 0 then
        let h32 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (32 : ℤ), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic h32.mvarId! (← `(tactic| omega))
        mkAppM ``VlSlse8Ctx.eval_split0 #[info.ctxPrf, ← instantiateMVars h32]
      else
        let hk ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr ((k32 : ℤ) + 32), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic hk.mvarId! (← `(tactic| omega))
        mkAppM ``VlSlse8Ctx.eval_split_off #[info.ctxPrf, mkNatLit k32, ← instantiateMVars hk]
    let hCond ← proveBucketCond8V condE k32
    (← get).goal.withContext do
      let h256Le ← proveDec8 (← mkAppM ``LE.le #[toExpr (256 : ℤ), toExpr ((2 : ℤ) ^ 31)])
      let hMaxLe ← mkAppM ``le_trans #[← mkAppM ``VlSlse8Ctx.hmaxS_le #[info.ctxPrf], h256Le]
      let lam ← withLocalDeclD `a (mkConst ``Int) fun aF => do
        let accTy := (← inferType hAccEx).getAppArgs[1]!.beta #[aF]
        withLocalDeclD `ha accTy fun haF => do
          mkLambdaFVars #[aF, haF] (← mkAppM ``evalIntRV_mvi_step #[hMaxLe, haF, hSplit, hCond])
      mkAppM ``Exists.elim #[hAccEx, lam]
  | _ => throwError "vl_slse8: unexpected outer term {w}"

elab "vl_slse8_eval_mvi" ctxStx:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ctxPrf ← elabTerm ctxStx none
    let ctxTy ← whnf (← inferType ctxPrf)
    let args := ctxTy.getAppArgs
    let n := args.size
    if n < 21 then throwError "vl_slse8_eval_mvi: expected VlSlse8Ctx, got {ctxTy}"
    let maxSNat := args[n - 19]!
    let seqFn := args[n - 18]!
    let nsFn := args[n - 17]!
    let rvE := args[n - 16]!
    let envE := args[n - 15]!
    let memE := args[n - 14]!
    let LE := args[n - 13]!
    let cidE := args[n - 12]!
    let tE := args[n - 11]!
    let bE := args[n - 10]!
    let tActE := args[n - 8]!
    let tRbE := args[n - 7]!
    let tMaxIdxE := args[n - 6]!
    let tNsE := args[n - 5]!
    let tCuE := args[n - 4]!
    let tMod32E := args[n - 3]!
    let tAddr0E := args[n - 2]!
    let FE := args[n - 1]!
    let maxSInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some maxSNat]
    let seqInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (mkApp seqFn bE)]
    let nsInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (mkApp nsFn bE)]
    let info : VlSlse8Info := {
      ctxPrf := ctxPrf, rv := rvE, env := envE, mem := memE, L := LE, cid := cidE,
      t := tE, b := bE, tAct := tActE, tRb := tRbE, tMaxIdx := tMaxIdxE,
      tNs := tNsE, tCu := tCuE, tMod32 := tMod32E, tAddr0 := tAddr0E, F := FE,
      maxS := maxSInt, seq := seqInt, ns := nsInt
    }
    let tgt ← instantiateMVars (← g.getType)
    let term ← match_expr tgt with
      | Exists _ pred =>
        let body := pred.bindingBody!
        match_expr body with
        | And eqE _ =>
          match_expr eqE with
          | Eq _ lhs _ => pure lhs.getAppArgs.back!
          | _ => throwError "vl_slse8_eval_mvi: expected evalIntRV = some res"
        | _ => throwError "vl_slse8_eval_mvi: expected conjunction"
      | _ => throwError "vl_slse8_eval_mvi: expected existential"
    let (prf, st) ← ((proveOuterMvi8V term).run info).run { goal := g }
    st.goal.assign prf
    replaceMainGoal []

end Tactic8

end FA_3.FlashAttnFwdCombine.VarlenSlse
