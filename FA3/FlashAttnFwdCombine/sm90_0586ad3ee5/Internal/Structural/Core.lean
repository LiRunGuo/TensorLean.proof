import FA3.FlashAttnFwdCombine.sm90_0586ad3ee5.Internal.Structural.Summary
import FA3.FlashAttnFwdCombine.VarlenDriver

/-! Standalone, release-clean (`ProofCore`-only) Structural proof for `FlashAttnFwdCombine`
(`0586ad3ee5`, `kBlockM=16`, `kBlockK=64`, `kLogMaxSplits=7`, `Varlen=1`, `Element=bfloat16_t`, `sm90`). -/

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi7ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«0586ad3ee5».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

def cfg : VarlenCfg params binding where
  pName := "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi7ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0"
  kBlockM := 16
  kBlockK := 64
  kMaxSplits := 128
  oFmt := .bf16
  hkBlockM := by decide
  hkBlockK := by decide
  hparams := rfl
  hVarlen := rfl
  hBM := rfl
  hBK := rfl
  hMaxSplits := rfl
  hElemsLoad := rfl
  hMaxThr := rfl
  hGridX := rfl
  hGridY := rfl
  hGridZ := rfl
  hBlkX := rfl
  hBlkY := rfl
  hBlkZ := rfl
  hp_b := rfl
  hp_ptrOP := rfl
  hp_sOP1 := rfl
  hp_stOP0 := rfl
  hp_stOP1 := rfl
  hp_stOP2 := rfl
  hp_stOP3 := rfl
  hp_stOP4 := rfl
  hp_ptrLP := rfl
  hp_sLP0 := rfl
  hp_sLP1 := rfl
  hp_sLP2 := rfl
  hp_stLP0 := rfl
  hp_stLP1 := rfl
  hp_stLP2 := rfl
  hp_stLP3 := rfl
  hp_ptrO := rfl
  hp_stO0 := rfl
  hp_stO1 := rfl
  hp_stO2 := rfl
  hp_stO3 := rfl
  hp_ptrLSE := rfl
  hp_stLSE0 := rfl
  hp_stLSE1 := rfl
  hp_stLSE2 := rfl
  hp_cu := rfl
  hp_seqused := rfl
  hp_nsPtr := rfl
  hp_vbPtr := rfl
  hp_sched_b := rfl
  hp_sched_nh := rfl
  hp_sched_nhkv := rfl
  hp_sched_pgqa := rfl
  hp_sched_cu := rfl
  hp_sched_su := rfl
  hp_sched_prep := rfl
  hp_sched_vb := rfl
  hp_sched_algo := rfl
  hp_cu_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none_at "params.cu_seqlens[" _ _ 7 17 (by decide) (by decide) (by decide)
  hp_seqused_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none_at "params.seqused[" _ _ 7 14 (by decide) (by decide) (by decide)
  hp_nsPtr_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none_at "params.num_splits_dynamic_ptr[" _ _ 7 29 (by decide) (by decide) (by decide)
  hp_vbPtr_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none_at "params.varlen_batch_idx_ptr[" _ _ 7 27 (by decide) (by decide) (by decide)

def SafeVarlen (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  SafeVarlenRV 16 params binding L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits rv

theorem summary_reqParams :
    ∀ p ∈ reqParamsVL, p ∈ summary.params ∧ summary.isIntParam p.1 p.2 = true := by
  vl_prove_req_params

theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits :=
  launch_pre_facts_vl cfg hL hM summary_reqParams hpre

theorem vlCF : VlCutFacts summary 16 128 753 where
  hntid := rfl
  hcf2 := List.getElem_mem (l := summary.cutFacts) (n := 2) (by decide)
  hcf5 := List.getElem_mem (l := summary.cutFacts) (n := 5) (by decide)
  hcf8 := List.getElem_mem (l := summary.cutFacts) (n := 8) (by decide)
  hcf9 := List.getElem_mem (l := summary.cutFacts) (n := 9) (by decide)
  hcf10 := List.getElem_mem (l := summary.cutFacts) (n := 10) (by decide)
  hcf11 := List.getElem_mem (l := summary.cutFacts) (n := 11) (by decide)
  hcf12 := List.getElem_mem (l := summary.cutFacts) (n := 12) (by decide)
  hcf20 := List.getElem_mem (l := summary.cutFacts) (n := 20) (by decide)

theorem vl_algo_seeds_of_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (hSafe : SafeVarlen L M₀ sz rv) (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (h1 : paramInt L 288 .w32 = 1) (b : Fin sz.B) (mb : ℕ)
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ)) :
    rv.sharedLoad 148 2 .w32 cid.x cid.y cid.z = some (.int b) ∧
    rv.sharedLoad 148 0 .w32 cid.x cid.y cid.z = some (.int mb) ∧
    evalIntRV rv env M₀ vl_t52 = some (b : ℤ) ∧
    evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
  have h141 : rv.cuts 141 (vlCtaKey cid) 0 = (b : ℤ) := by
    simpa [ctaBidb, h1] using hb
  have h143 : rv.cuts 143 (vlCtaKey cid) 0 = (mb : ℤ) := by
    simpa [ctaMBlock, h1] using hmb
  have ⟨hsh0, hsh2⟩ := (hSafe.1 h1).1 cid hg.1 hg.2.1 hg.2.2.1
  rw [h143] at hsh0; rw [h141] at hsh2
  have hcta : evalIntRV rv env M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have ht52 : evalIntRV rv env M₀ vl_t52 = some (b : ℤ) := by
    rw [← h141]; exact evalIntRV_cutValue (s := 141) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
  have ht46 : evalIntRV rv env M₀ vl_t46 = some (mb : ℤ) := by
    rw [← h143]; exact evalIntRV_cutValue (s := 143) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
  exact ⟨hsh2, hsh0, ht52, ht46⟩

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L :=
  launch_fits_of_cuda_vl cfg rfl (by decide) hL

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms :=
  view_forms_combine (fun sz : Sizes => sz.B) (fun sz => sz.H) (fun sz => sz.Dv)
    (fun sz => sz.seqlen_q) (fun sz => sz.numSplits) _

macro "vl_eval_split_mem" L:ident M:ident F:ident b:ident : tactic => `(tactic| (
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
    vl_eval_rv
  · have hbm_load := (($F).hbMem_eqnz $b h224).1
    have hp224_cap := ($F).hp224_cap h224
    have hseq_eq := (($F).hseq_mem $b).1 h208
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

macro "vl_eval_split_mem_cta" L:ident M:ident F:ident hSafe:ident cid:ident he:ident hg:ident b:ident mb:ident hb:ident hmb:ident : tactic => `(tactic| (
  rcases ($F).halgo_01 with halgo | halgo
  · have hcz_algo0 : (($cid).z : ℤ) = ($b : ℤ) := by simpa [ctaBidb, halgo] using $hb
    have hcx_algo0 : (($cid).x : ℤ) = ($mb : ℤ) := by simpa [ctaMBlock, halgo] using $hmb
    vl_eval_split_mem $L $M $F $b
  · obtain ⟨hsh2_a1, hsh0_a1, ht52_a1, ht46_a1⟩ := vl_algo_seeds_of_eq $hSafe $he $hg halgo $b $mb $hb $hmb
    vl_eval_split_mem $L $M $F $b
))

macro "vl_eval_rv_cta" F:ident hSafe:ident cid:ident he:ident hg:ident b:ident mb:ident hb:ident hmb:ident : tactic => `(tactic| (
  rcases ($F).halgo_01 with halgo | halgo
  · have hcz_algo0 : (($cid).z : ℤ) = ($b : ℤ) := by simpa [ctaBidb, halgo] using $hb
    have hcx_algo0 : (($cid).x : ℤ) = ($mb : ℤ) := by simpa [ctaMBlock, halgo] using $hmb
    vl_eval_rv
  · obtain ⟨hsh2_a1, hsh0_a1, ht52_a1, ht46_a1⟩ := vl_algo_seeds_of_eq $hSafe $he $hg halgo $b $mb $hb $hmb
    vl_eval_rv
))

theorem elim_o_guard_core_not1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    {tDiv tY : SymTerm} (b : Fin sz.B) (mb : ℕ)
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht17 : evalIntRV rv env M₀ t17 = some ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)))
    (htY : evalIntRV rv env M₀ tY = some (cid.y : ℤ))
    (hcxlt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hseq0 : 0 < (sz.seqlen_q b : ℤ))
    (hDiv : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) →
      evalIntRV rv env M₀ tDiv = some (((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)))
    (hnot1 : evalIntRV rv env M₀ (.app2 (.pbin .or)
      (.app2 (.setp .lt ⟨.s, .w32⟩) (.app3 .selp t293 tDiv (.const 4294967295)) (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) t298
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) (.app2 (.shl ⟨.b, .w32⟩) tY (.const 6))))) ≠ some 1) :
    (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
    (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) := by
  have ht_lt : t < 256 := hg.2.2.2
  have ⟨ht32, ht33, ht36⟩ := evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt
  have hbm_lt := (hSafe.2.1.1 b).2
  have ht35 := evalIntRV_shl32_exact (bas := .b) (k := 4) ht5 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht37 := evalIntRV_add32_exact (bas := .s) ht35 ht36 (by omega) (by omega)
  have hrow_lt31 : (mb : ℤ) * 2 ^ 4 + (t : ℤ) / 16 < 2 ^ 31 := by omega
  have hmax_lt := F.hmax_idx_lt b
  have h291 : evalIntRV rv env M₀ t293 =
      some (if (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) then 1 else 0) := by
    have h := evalIntRV_setp_s32 (c := .lt) ht37 ht17
    rw [toSigned_w32_of_lt hrow_lt31, toSigned_w32_of_lt hmax_lt] at h
    simpa [t293, t37, t35, t36, t32, Cmp.eval] using h
  have hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by
    by_contra hge
    have h291_0 : evalIntRV rv env M₀ t293 = some 0 := by
      simpa [hge] using h291
    have hsel := evalIntRV_selp_false_int (a := tDiv) h291_0 (evalIntRV_const rv env M₀ 4294967295)
    have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.app3 .selp t293 tDiv (.const 4294967295)) (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s32 (c := .lt) hsel (evalIntRV_const _ _ _ 0)
      simpa [toSigned, Width.bits, Cmp.eval] using h
    exact hnot1 (evalIntRV_pbin_or_left1 hlt0)
  have h291_1 : evalIntRV rv env M₀ t293 = some 1 := by
    simpa [hrow_lt] using h291
  have ⟨hd0, hdH, _, _⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  have hsel := evalIntRV_selp_true_int (b := .const 4294967295) h291_1 (hDiv hrow_lt)
  have ht296 : evalIntRV rv env M₀ t298 = some ((t : ℤ) % 16 * 2 ^ 2) := by
    have h := evalIntRV_shl32_exact (bas := .b) (k := 2) ht33 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    simpa [t298, t33, t32] using h
  have hgy := F.hgy; have hDv_lt := F.hDv_lt; have hDv_eq := F.hDv_eq; have hDv_mod4 := F.hDv_mod4
  have hcy_lt : (cid.y : ℤ) * 64 < (sz.Dv : ℤ) :=
    div_add_mul_lt_of_lt (by norm_num : (0 : ℤ) < 64) (by have := hg.2.1; omega)
  have hshY := evalIntRV_shl32_exact (bas := .b) (k := 6) htY (evalIntRV_const _ _ _ 6) (by decide) (by omega) (by omega)
  have hsub := evalIntRV_sub32_exact (bas := .s) (evalIntRV_env_param (rv := rv) he M₀ F.hload_20) hshY
    (by rw [hDv_eq]; omega) (by rw [hDv_eq]; omega)
  have hge := evalIntRV_setp_s32 (c := .ge) ht296 hsub
  have hcol_lt : (t : ℤ) % 16 * 4 < (sz.Dv : ℤ) - (cid.y : ℤ) * 64 := by
    by_contra hcol_ge
    have hge1 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t298
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) (.app2 (.shl ⟨.b, .w32⟩) tY (.const 6)))) = some 1 := by
      rw [hge, Option.some.injEq]
      rw [toSigned_w32_of_lt (by omega : (t : ℤ) % 16 * 2 ^ 2 < 2 ^ 31),
          toSigned_w32_of_lt (by rw [hDv_eq]; omega : paramInt L 20 .w32 - (cid.y : ℤ) * 2 ^ 6 < 2 ^ 31)]
      rw [hDv_eq]; simp [Cmp.eval]; omega
    exact hnot1 (evalIntRV_pbin_or_right hge1)
  exact ⟨hrow_lt, by omega⟩

theorem elim_o_guard_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    {tDiv tY : SymTerm} (b : Fin sz.B) (mb : ℕ)
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht17 : evalIntRV rv env M₀ t17 = some ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)))
    (htY : evalIntRV rv env M₀ tY = some (cid.y : ℤ))
    (hcxlt : (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hseq0 : 0 < (sz.seqlen_q b : ℤ))
    (hDiv : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) →
      evalIntRV rv env M₀ tDiv = some (((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)))
    (hnotOr : HoldsInRV rv env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .lt ⟨.s, .w32⟩) (.app3 .selp t293 tDiv (.const 4294967295)) (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) t298
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) (.app2 (.shl ⟨.b, .w32⟩) tY (.const 6))))))) :
    (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
    (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) :=
  elim_o_guard_core_not1 F hSafe he hg b mb ht5 ht17 htY hcxlt hseq0 hDiv
    (fun h1 => absurd ((holdsInRV_iff_evalIntRV (evalIntRV_pnot_one h1)).mp hnotOr) (by decide))

theorem eval_o_h_w0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) (b : Fin sz.B) (mb : ℕ)
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hseq0 : 0 < (sz.seqlen_q b : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv env M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv env M₀ t14 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv env M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv env M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ t296 = some (((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)) := by
  have ht_lt : t < 256 := hg.2.2.2; have hmax := F.hmax_idx_lt b
  vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

theorem eval_o_h_w1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) (b : Fin sz.B) (mb : ℕ)
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hseq0 : 0 < (sz.seqlen_q b : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv env M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv env M₀ t14 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv env M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv env M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ t705 = some (((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)) := by
  have ht_lt : t < 256 := hg.2.2.2; have hmax := F.hmax_idx_lt b
  vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

theorem eval_o_idx_bih {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (hg : InGrid L 256 cid t) (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv (threadEnv L cid t) M₀ t315 = some (b : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ t349 = some (i_f : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ t356 = some (h_f : ℤ) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  have hmax := F.hmax_idx_lt b
  refine ⟨by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb⟩


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«0586ad3ee5».Structural
