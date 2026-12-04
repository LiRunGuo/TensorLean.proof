import FA3.FlashAttnFwdCombine.sm90_8ab1b525c7.Internal.Structural.ElementsWrittenBase
import FA3.FlashAttnFwdCombine.sm90_8ab1b525c7.Internal.Structural.ElementsWrittenW0
import FA3.FlashAttnFwdCombine.sm90_8ab1b525c7.Internal.Structural.ElementsWrittenW1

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi5ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«8ab1b525c7».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem elements_written_of_multi_split :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
        (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
        (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
        SafeVarlen L M₀ sz rv →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
            HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k _ L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts layout hlay view hview idx
  let F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  have hDv_lt := F.hDv_lt; have hDv_mod4 := F.hDv_mod4
  match k with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, i_f, h_f, d_f, ⟨⟩⟩
    have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
    have hns2 : 2 ≤ (sz.numSplits b : ℤ) := by have := (hSafe.2.1.1 b).1; omega
    let row : ℕ := h_f.val * sz.seqlen_q b + i_f.val
    let mb : ℕ := row / 16
    let cy : ℕ := d_f.val / 64
    let t : ℕ := (row % 16) * 16 + (d_f.val % 64) / 4
    have hrow_lt : (row : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by
      have hh : (h_f : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h_f.2
      have hi : (i_f : ℤ) < (sz.seqlen_q b : ℤ) := by exact_mod_cast i_f.2
      dsimp [row]; push_cast; nlinarith
    have hcy_lt_g : cy < L.nctaid.y := by
      have hgy := F.hgy; have := cta_col_lt_grid (d := d_f.val) (Dv := sz.Dv) (BK := 64) (by norm_num) (by omega) (by exact_mod_cast d_f.2)
      omega
    have hmb_lt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by dsimp [mb]; omega
    obtain ⟨cx, cz, hcx_lt_g, hcz_lt_g, hb, hmb, hcta_cases⟩ := vl_choose_cta F hSafe b mb cy hcy_lt_g hmb_lt
    let cid : Dim3 := ⟨cx, cy, cz⟩
    have ht_lt : t < 256 := by omega
    have hg : InGrid L summary.ntid cid t := ⟨hcx_lt_g, hcy_lt_g, hcz_lt_g, ht_lt⟩
    have hrow_eq : (mb : ℤ) * 16 + (t : ℤ) / 16 = (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) := by
      dsimp [mb, t, row]; omega
    have hdiv_eq : ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) = (h_f : ℤ) := by
      rw [hrow_eq, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i_f.2)]; omega
    have hmod_eq : ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) = (i_f : ℤ) := by
      rw [hrow_eq, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i_f.2)]
    have hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) := by
      have : (d_f : ℤ) < (sz.Dv : ℤ) := by exact_mod_cast d_f.2
      dsimp [cid, cy, t]; omega
    have he := envAgrees_threadEnv L cid t
    have hrow_lt' : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by rw [hrow_eq]; simpa [row] using hrow_lt
    have h24_1 := evalIntRV_vl_t24_intro vlCF F (Or.inl rfl) (by decide) hL.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg b mb hb hmb hns2 hmb_lt
    obtain ⟨b', mb', hb', hmb', _, _, _, _, _, _, _, ht2, ht5, ht14, ht84, ht16, _, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b'' => (hSafe.2.1.1 b'').2) hcuts he hg ((holdsInRV_iff_evalIntRV h24_1).mpr rfl)
    have hbb : b' = b := Fin.ext (by dsimp [cid] at hb'; omega); subst b'
    have hmm : mb' = mb := by dsimp [cid] at hmb'; omega
    subst mb'
    have ⟨h0, h1, h2⟩ := eval_o_idx_bih F hSafe hg b mb h_f i_f hb hmb hrow_lt' hdiv_eq.symm hmod_eq.symm ht2 ht5 ht14 ht84 ht16 ht38
    have hfinish_o : ∀ (wIdx : ℕ) (hwIdx : wIdx < summary.writes.length) (isW1 : Bool) (dOff : ℕ),
        (if isW1 then 32 ≤ t else t < 32) → d_f.val % 4 = dOff →
        (summary.writes[wIdx]'hwIdx).elem.view = 0 →
        (summary.writes[wIdx]'hwIdx).loop = none →
        (summary.writes[wIdx]'hwIdx).span = 1 →
        (summary.writes[wIdx]'hwIdx).guard = (if isW1 then t786 else t301) →
        (summary.writes[wIdx]'hwIdx).writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, t, 0) →
        (summary.writes[wIdx]'hwIdx).elem.indicesAtRV rv (threadEnv L cid t) M₀ = some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] →
        ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid' t' iter,
          w.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid', t', iter) ∧
          InGrid L summary.ntid cid' t' ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid' t') M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid' t') iter) M₀ w.guard ∧
          runPos [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w.span < w.span ∧
          (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid' t') iter) M₀).map
            (bumpLast · (runPos [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w.span)) =
            some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := by
      intro wIdx hwIdx isW1 dOff hwarp hdmod hv hlp hsp hgd hwr hidx_ev
      refine ⟨summary.writes[wIdx]'hwIdx, List.getElem_mem _, hv, cid, t, 0, hwr, hg, by rw [hlp]; rfl, ?_, ?_, ?_⟩
      · rw [hlp, hgd]; exact intro_o_guard F hSafe hL hcuts hg b mb hb hmb hns2 hrow_lt' hcol3 isW1 hwarp
      · rw [hsp]; simp [runPos]
      · rw [hlp, hsp]; simp only [LoopSummary.envAt, hidx_ev, Option.map_some, runPos, Nat.mod_one, bumpLast]; simp
    have hd_ev : ∀ (dOff : ℕ) (tD : SymTerm), d_f.val % 4 = dOff →
        evalIntRV rv (threadEnv L cid t) M₀ tD = some ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + (dOff : ℤ)) →
        evalIntRV rv (threadEnv L cid t) M₀ tD = some (d_f : ℤ) := fun dOff tD hdmod h => by
      rw [h, Option.some.injEq]; dsimp [cid, cy, t]; omega
    have hwr_helper : ∀ (w : WriteEventSummary),
        w.loop = none →
        (∃ xE yE zE tE, w.writerCta.lookup (.sreg .ctaidX) = some xE ∧
          w.writerCta.lookup (.sreg .ctaidY) = some yE ∧
          w.writerCta.lookup (.sreg .ctaidZ) = some zE ∧
          w.writerThread = tE ∧
          evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ xE = some (cx : ℤ) ∧
          evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ yE = some (cy : ℤ) ∧
          evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ zE = some (cz : ℤ) ∧
          evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ tE = some (t : ℤ)) →
        w.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, t, 0) := by
      intro w hlp ⟨xE, yE, zE, tE, hx, hy, hz, hwt, hex, hey, hez, het⟩
      simp [WriteEventSummary.writerAtRV, hlp, hx, hy, hz, hwt, hex, hey, hez, het, cid]
    have hmb_eq : (mb : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16 := by dsimp [mb, row]
    have hcy_eq : (cy : ℤ) = (d_f : ℤ) / 64 := by dsimp [cy]
    have ht_eq : (t : ℤ) = (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4 := by
      dsimp [t, row]
    have hcx_spec : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
        (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)) := by
      rcases hcta_cases with ⟨ha0, rfl, _⟩ | ⟨ha1, _, hcov⟩
      · exact Or.inl ⟨ha0, hmb_eq⟩
      · rw [hmb_eq] at hcov; exact Or.inr ⟨ha1, hcov⟩
    have hcz_spec : (paramInt L 288 .w32 = 0 ∧ cz = b.val) ∨ (paramInt L 288 .w32 = 1 ∧ cz = 0) := by
      rcases hcta_cases with ⟨ha0, _, hcz0⟩ | ⟨ha1, hcz1, _⟩
      · exact Or.inl ⟨ha0, hcz0⟩
      · exact Or.inr ⟨ha1, hcz1⟩
    have hidx_o_eq : ∀ (tD : SymTerm),
        evalIntRV rv (threadEnv L cid t) M₀ tD = some (d_f : ℤ) →
        ({ view := 0, indices := [t314, t348, t355, tD] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
          some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := fun tD h3 => by
      simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]; rfl
    have hz_o := eval_o_wr_z (rv := rv) F b i_f h_f d_f cz hcz_spec
    have h4 : d_f.val % 4 = 0 ∨ d_f.val % 4 = 1 ∨ d_f.val % 4 = 2 ∨ d_f.val % 4 = 3 := by omega
    by_cases hw0 : t < 32
    · rcases h4 with hd0 | hd1 | hd2 | hd3
      · refine hfinish_o 1 (by decide) false 0 hw0 hd0 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w0_0 F b i_f h_f d_f cx hcx_spec hd0 hw0
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 0 hd0, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t359 (hd_ev 0 t359 hd0 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 2 (by decide) false 1 hw0 hd1 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w0_1 F b i_f h_f d_f cx hcx_spec hd1 hw0
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 1 hd1, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t502 (hd_ev 1 t502 hd1 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 3 (by decide) false 2 hw0 hd2 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w0_2 F b i_f h_f d_f cx hcx_spec hd2 hw0
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 2 hd2, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t563 (hd_ev 2 t563 hd2 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 4 (by decide) false 3 hw0 hd3 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w0_3 F b i_f h_f d_f cx hcx_spec hd3 hw0
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 3 hd3, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t624 (hd_ev 3 t624 hd3 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
    · have hw1 : 32 ≤ t := by omega
      rcases h4 with hd0 | hd1 | hd2 | hd3
      · refine hfinish_o 6 (by decide) true 0 hw1 hd0 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w1_0 F b i_f h_f d_f cx hcx_spec hd0 hw1
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 0 hd0, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t359 (hd_ev 0 t359 hd0 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 7 (by decide) true 1 hw1 hd1 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w1_1 F b i_f h_f d_f cx hcx_spec hd1 hw1
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 1 hd1, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t502 (hd_ev 1 t502 hd1 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 8 (by decide) true 2 hw1 hd2 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w1_2 F b i_f h_f d_f cx hcx_spec hd2 hw1
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 2 hd2, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t563 (hd_ev 2 t563 hd2 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
      · refine hfinish_o 9 (by decide) true 3 hw1 hd3 rfl rfl rfl rfl ?_ ?_
        · have ⟨hx, ht_w⟩ := eval_o_wr_w1_3 F b i_f h_f d_f cx hcx_spec hd3 hw1
          exact hwr_helper _ rfl ⟨_, _, _, _, rfl, rfl, rfl, rfl, hx,
            by rw [hcy_eq]; exact eval_o_wr_y F b i_f h_f d_f 3 hd3, hz_o, by rw [ht_eq]; exact ht_w⟩
        · exact hidx_o_eq t624 (hd_ev 3 t624 hd3 (by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, h_f, i_f, ⟨⟩⟩
    have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
    have hns2 : 2 ≤ (sz.numSplits b : ℤ) := by have := (hSafe.2.1.1 b).1; omega
    let row : ℕ := h_f.val * sz.seqlen_q b + i_f.val
    let mb : ℕ := row / 16
    let t : ℕ := (row % 16) * 16
    have hrow_lt : (row : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by
      have hh : (h_f : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h_f.2
      have hi : (i_f : ℤ) < (sz.seqlen_q b : ℤ) := by exact_mod_cast i_f.2
      dsimp [row]; push_cast; nlinarith
    have hcy_lt_g : 0 < L.nctaid.y := by
      have hgy := F.hgy; have hDv0 := hSafe.2.1.2; omega
    have hmb_lt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by dsimp [mb]; omega
    obtain ⟨cx, cz, hcx_lt_g, hcz_lt_g, hb, hmb, hcta_cases⟩ := vl_choose_cta F hSafe b mb 0 hcy_lt_g hmb_lt
    let cid : Dim3 := ⟨cx, 0, cz⟩
    have ht_lt : t < 256 := by omega
    have hg : InGrid L summary.ntid cid t := ⟨hcx_lt_g, hcy_lt_g, hcz_lt_g, ht_lt⟩
    have he := envAgrees_threadEnv L cid t
    have hrow_eq : (mb : ℤ) * 16 + (t : ℤ) / 16 = (h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ) := by
      dsimp [mb, t, row]; omega
    have hdiv_eq : ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) = (h_f : ℤ) := by
      rw [hrow_eq, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i_f.2)]; omega
    have hmod_eq : ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) = (i_f : ℤ) := by
      rw [hrow_eq, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i_f.2)]
    have hrow_lt' : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by rw [hrow_eq]; simpa [row] using hrow_lt
    have h24_1 := evalIntRV_vl_t24_intro vlCF F (Or.inl rfl) (by decide) hL.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg b mb hb hmb hns2 hmb_lt
    obtain ⟨b', mb', hb', hmb', _, _, _, _, _, _, _, ht2, ht5, ht14, ht84, ht16, _, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b'' => (hSafe.2.1.1 b'').2) hcuts he hg ((holdsInRV_iff_evalIntRV h24_1).mpr rfl)
    have hbb : b' = b := Fin.ext (by dsimp [cid] at hb'; omega); subst b'
    have hmm : mb' = mb := by dsimp [cid] at hmb'; omega
    subst mb'
    have hmb_eq : (mb : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16 := by dsimp [mb, row]
    have ht_eq : (t : ℤ) = (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 := by dsimp [t, row]
    obtain ⟨hrow_lt_i, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
    have hh := hdiv_eq.symm; have hi := hmod_eq.symm
    have htmod : (t : ℤ) % 16 = 0 := by dsimp [t]; omega
    have hcy0 : (cid.y : ℤ) = 0 := rfl
    have hbm_lt := (hSafe.2.1.1 b).2; have hmax_lt := F.hmax_idx_lt b
    have hx_lse : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]) M₀ t190 = some (cx : ℤ) := by
      rcases hcta_cases with ⟨halgo, rfl, _⟩ | ⟨halgo, _, hcov⟩
      · rw [hmb_eq]; vl_eval_split_mem_row4 L M₀ F b i_f h_f
      · rw [hmb_eq] at hcov; vl_eval_split_mem_row4 L M₀ F b i_f h_f
    have hz_lse : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]) M₀ t157 = some (cz : ℤ) := by
      rcases hcta_cases with ⟨halgo, _, rfl⟩ | ⟨halgo, rfl, _⟩
      · vl_eval_split_mem L M₀ F b
      · vl_eval_split_mem L M₀ F b
    by_cases hw0 : t < 32
    · have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by dsimp [t, row] at hw0; omega
      refine ⟨summary.writes[0]'(by decide), List.getElem_mem _, rfl, cid, t, 0, ?_, hg, rfl, ?_, by change runPos _ 1 < 1; simp [runPos], ?_⟩
      · have ht_w : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]) M₀
            (.app3 .selp t131 t195 (.app3 .selp t136 t200 (.app3 .selp t138 t205 t263))) = some (t : ℤ) := by
          rw [ht_eq]; rcases F.halgo_01 with halgo | halgo <;> vl_eval_split_mem_row4 L M₀ F b i_f h_f
        change WriteEventSummary.writerAtRV _ L M₀ rv [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] = some (cid, t, 0)
        have hlkX : (summary.writes[0]'(by decide)).writerCta.lookup (.sreg .ctaidX) = some t190 := rfl
        have hlkY : (summary.writes[0]'(by decide)).writerCta.lookup (.sreg .ctaidY) = some (.const 0) := rfl
        have hlkZ : (summary.writes[0]'(by decide)).writerCta.lookup (.sreg .ctaidZ) = some t157 := rfl
        have hlp0 : (summary.writes[0]'(by decide)).loop = none := rfl
        have hwt0 : (summary.writes[0]'(by decide)).writerThread =
            .app3 .selp t131 t195 (.app3 .selp t136 t200 (.app3 .selp t138 t205 t263)) := rfl
        simp [WriteEventSummary.writerAtRV, hlp0, hlkX, hlkY, hlkZ, hwt0, hx_lse, hz_lse, ht_w, evalIntRV_const, cid]
      · have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_1
        change HoldsInRV rv (threadEnv L cid t) M₀ t43
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      · have h0 : evalIntRV rv (threadEnv L cid t) M₀ t96 = some (b : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        have h1 : evalIntRV rv (threadEnv L cid t) M₀
            (SymTerm.app3 .selp t90 (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (SymTerm.app3 .selp t105 t106 t67)) t116) = some (h_f : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        have h2 : evalIntRV rv (threadEnv L cid t) M₀ t127 = some (i_f : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        change (({ view := 1, indices := [t96, SymTerm.app3 .selp t90 (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (SymTerm.app3 .selp t105 t106 t67)) t116, t127] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀).map
          (bumpLast · (runPos [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] 1)) = some [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]
        simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, Option.map_some, runPos, Nat.mod_one]; simp [bumpLast]
    · have hw1 : 32 ≤ t := by omega
      refine ⟨summary.writes[5]'(by decide), List.getElem_mem _, rfl, cid, t, 0, ?_, hg, rfl, ?_, by change runPos _ 1 < 1; simp [runPos], ?_⟩
      · have ht_w : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]) M₀
            (.app3 .selp t131 t742 (.app3 .selp t136 t744 (.app3 .selp t138 t746 t762))) = some (t : ℤ) := by
          rw [ht_eq]; rcases F.halgo_01 with halgo | halgo <;> vl_eval_split_mem_row4 L M₀ F b i_f h_f
        change WriteEventSummary.writerAtRV _ L M₀ rv [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] = some (cid, t, 0)
        have hlkX : (summary.writes[5]'(by decide)).writerCta.lookup (.sreg .ctaidX) = some t190 := rfl
        have hlkY : (summary.writes[5]'(by decide)).writerCta.lookup (.sreg .ctaidY) = some (.const 0) := rfl
        have hlkZ : (summary.writes[5]'(by decide)).writerCta.lookup (.sreg .ctaidZ) = some t157 := rfl
        have hlp5 : (summary.writes[5]'(by decide)).loop = none := rfl
        have hwt5 : (summary.writes[5]'(by decide)).writerThread =
            .app3 .selp t131 t742 (.app3 .selp t136 t744 (.app3 .selp t138 t746 t762)) := rfl
        simp [WriteEventSummary.writerAtRV, hlp5, hlkX, hlkY, hlkZ, hwt5, hx_lse, hz_lse, ht_w, evalIntRV_const, cid]
      · have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_1
        change HoldsInRV rv (threadEnv L cid t) M₀ t688
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      · have h0 : evalIntRV rv (threadEnv L cid t) M₀ t713 = some (b : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        have h1 : evalIntRV rv (threadEnv L cid t) M₀
            (SymTerm.app3 .selp t90 (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (SymTerm.app3 .selp t721 t722 t67)) t732) = some (h_f : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        have h2 : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t721 t733 t86)) t740) = some (i_f : ℤ) := by
          vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
        change (({ view := 1, indices := [t713, SymTerm.app3 .selp t90 (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (SymTerm.app3 .selp t721 t722 t67)) t732, (SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t721 t733 t86)) t740)] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀).map
          (bumpLast · (runPos [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] 1)) = some [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]
        simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, Option.map_some, runPos, Nat.mod_one]; simp [bumpLast]
  | _ + 2 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«8ab1b525c7».Structural
