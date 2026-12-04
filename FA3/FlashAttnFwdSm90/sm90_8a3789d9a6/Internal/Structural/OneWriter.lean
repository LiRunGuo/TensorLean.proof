import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.Writes

/-! One-writer and elements-written proofs for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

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
open FA_3.FlashAttnFwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (FwdState BatchFwdIn batchForward forward)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section OneWriterProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_of_evalInt_ow {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x : SymTerm} {z : ℤ}
    (h : evalInt env M x = some z) : x.evalVal env M = some (.int z) := by
  cases hx : x.evalVal env M with
  | none => simp [evalInt, hx] at h
  | some v => cases v <;> simp [evalInt, hx] at h; subst h; rfl

private theorem toSigned_w32_id_ow {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w32_nn_ow {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_id_ow h0 h1

private theorem tmod_eq_emod_nn_ow {a b : ℤ} (ha : 0 ≤ a) : a.tmod b = a % b := by
  rw [Int.tmod_eq_emod]; simp [ha]

private theorem write_span_view_bytes (n : Nat) (hn : n < summary.writes.length) :
    summary.writes[n].span = 1 ∧
    ((summary.writes[n].elem.view = 4 ∧ summary.writes[n].bytes = 4) ∨
     (summary.writes[n].elem.view = 3 ∧ summary.writes[n].bytes = 2)) := by
  have hlen : n < 14 := hn
  interval_cases n <;> exact ⟨rfl, by simp [summary]⟩

theorem one_writer : summary.IterBoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.iterBoxOneWriter_of_elems_noPadding_pre (memSpec (𝕜 := 𝕜)) ?_ ?_
  · intro n₁ n₂ h₁ h₂ _
    have ⟨hs1, hvb1⟩ := write_span_view_bytes n₁ h₁
    have ⟨hs2, hvb2⟩ := write_span_view_bytes n₂ h₂
    intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho hview
    have hb : summary.writes[n₂].bytes = summary.writes[n₁].bytes := by
      rcases hvb1 with ⟨hv1, hb1⟩ | ⟨hv1, hb1⟩ <;> rcases hvb2 with ⟨hv2, hb2⟩ | ⟨hv2, hb2⟩ <;> omega
    exact summary.iterBoxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) hs1 hs2 hb
      L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho hview
  · intro w hw L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts layout hlay o ho
      cid t iter box hg hiter hbox hgd idx hidx
    have hwl := writes_land L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hg
    obtain ⟨view, hview, _, _, idx', hidx', _, _, hsp_pos, _, hcases⟩ :=
      hwl.2 iter hiter box hbox hgd layout hlay
    rw [ho, Option.some.injEq] at hview; subst hview
    rw [hidx, Option.some.injEq] at hidx'; subst hidx'
    rcases hcases with hin | ⟨hbuf, _⟩
    · exact ⟨0, hsp_pos, (hin 0 hsp_pos).1⟩
    · exfalso
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
      have ⟨_, hvb⟩ := write_span_view_bytes n hn
      dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
      rcases Option.some.inj hlay with rfl
      rcases hvb with ⟨hv, _⟩ | ⟨hv, _⟩
      · rw [hv] at ho; rcases Option.some.inj ho with rfl
        simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
          Spec.TensorLayout.buffer, Spec.TensorLayout.allocation] at hbuf
      · rw [hv] at ho; rcases Option.some.inj ho with rfl
        simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
          Spec.TensorLayout.buffer, Spec.TensorLayout.allocation] at hbuf

private theorem holds_pbin_and {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (ha : HoldsIn env M a) (hb : HoldsIn env M b) :
    HoldsIn env M (.app2 (.pbin .and) a b) := by
  dsimp only [HoldsIn, SymTerm.evalVal] at ha hb ⊢
  rw [ha, hb]; rfl

private theorem holds_setp_ge_u32_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x : SymTerm} {v : ℤ}
    (hx : x.evalVal env M = some (.int v)) (hv0 : 0 ≤ v) (hv31 : v < 2 ^ 31) :
    HoldsIn env M (.app2 (.setp .ge { basic := .s, width := .w32 }) x (.const 0)) := by
  dsimp only [HoldsIn, SymTerm.evalVal]; rw [hx]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Option.map_some, Width.bits,
    toSigned_w32_id_ow hv0 hv31, toSigned_w32_id_ow (by omega : 0 ≤ (0 : ℤ)) (by omega),
    decide_eq_true (by omega : v ≥ 0)]

private theorem holds_setp_lt_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm} {vx vy : ℤ}
    (hx : x.evalVal env M = some (.int vx)) (hy : y.evalVal env M = some (.int vy))
    (hx0 : 0 ≤ vx) (hx32 : vx < 2 ^ 32) (hy0 : 0 ≤ vy) (hy32 : vy < 2 ^ 32) (hlt : vx < vy) :
    HoldsIn env M (.app2 (.setp .lt { basic := .u, width := .w32 }) x y) := by
  dsimp only [HoldsIn, SymTerm.evalVal]; rw [hx, hy]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Option.map_some, Width.bits,
    Int.emod_eq_of_lt hx0 hx32, Int.emod_eq_of_lt hy0 hy32,
    decide_eq_true hlt]

private theorem persistent_witness {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    {eb : Fin sz.B} {eh : Fin (sz.Hk * sz.G)} {m : Nat} (hm_lt : (m : ℤ) < paramInt L 2280 .w32) :
    let G : ℤ := L.nctaid.x
    let M : ℤ := paramInt L 2280 .w32
    let H : ℤ := paramInt L 2292 .w32
    let idx_lin : ℤ := ((eb.val : ℤ) * H + (eh.val : ℤ)) * M + (m : ℤ)
    let cid : Dim3 := ⟨(idx_lin % G).toNat, 0, 0⟩
    let iter : Nat := (idx_lin / G).toNat
    (cid.x : ℤ) < G ∧ (cid.x : ℤ) < paramInt L 2276 .w32 ∧
    (cid.x : ℤ) + (iter : ℤ) * G = idx_lin ∧
    idx_lin < paramInt L 2276 .w32 ∧
    iter < 2 ^ 64 ∧
    idx_lin % M = m ∧ idx_lin / M % H = eh.val ∧ idx_lin / M / H = eb.val ∧
    (∀ t, t < 384 → InGrid L 384 cid t) ∧
    (∀ t, LoopSummary.InIteration
      (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 })
      (cutThreadEnv cuts L cid t) M₀ iter) := by
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have hM_pos : 0 < paramInt L 2280 .w32 := by omega
  have hH_pos : 0 < paramInt L 2292 .w32 := by have := eh.isLt; have := ctx.hH_eq; omega
  have hB_pos : 0 < paramInt L 20 .w32 := by have := eb.isLt; have := ctx.hB_eq; omega
  have henc := persistent_tile_encode hM_pos hH_pos hB_pos hG_pos
    (b := (eb.val : ℤ)) (h := (eh.val : ℤ)) (m := (m : ℤ))
    ⟨by omega, by have := eb.isLt; have := ctx.hB_eq; omega⟩
    ⟨by omega, by have := eh.isLt; have := ctx.hH_eq; omega⟩
    ⟨by omega, hm_lt⟩
  set G : ℤ := (L.nctaid.x : ℤ)
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  set idx_lin : ℤ := ((eb.val : ℤ) * H + (eh.val : ℤ)) * M + (m : ℤ)
  set cid : Dim3 := ⟨(idx_lin % G).toNat, 0, 0⟩
  set iter : Nat := (idx_lin / G).toNat
  have hidx_lt : idx_lin < paramInt L 2276 .w32 := by rw [ctx.htotal_eq]; exact henc.2.1
  have hcid_eq : (cid.x : ℤ) = idx_lin % G := by
    change ((idx_lin % G).toNat : ℤ) = idx_lin % G
    exact Int.toNat_of_nonneg henc.2.2.2.2.2.1
  have hit_eq : (iter : ℤ) = idx_lin / G := Int.toNat_of_nonneg henc.2.2.2.2.2.2.2.1
  have hsum : (cid.x : ℤ) + (iter : ℤ) * G = idx_lin := by rw [hcid_eq, hit_eq]; exact henc.2.2.2.2.2.2.2.2
  have hcid_lt_tot : (cid.x : ℤ) < paramInt L 2276 .w32 := by
    have : 0 ≤ (iter : ℤ) * G := by nlinarith
    omega
  have hit64 : iter < 2 ^ 64 := by have := ctx.htotal_r; nlinarith
  refine ⟨by rw [hcid_eq]; exact henc.2.2.2.2.2.2.1, hcid_lt_tot, hsum, hidx_lt, hit64,
    henc.2.2.1, henc.2.2.2.1, henc.2.2.2.2.1, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_, ?_, ht⟩
    · change (cid.x : ℕ) < L.nctaid.x
      have : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by rw [hcid_eq]; exact henc.2.2.2.2.2.2.1
      omega
    · rw [ctx.hgy]; exact Nat.zero_lt_one
    · rw [ctx.hgz]; exact Nat.zero_lt_one
  · intro t
    have hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int cid.x) := rfl
    have hgx : cutThreadEnv cuts L cid t (.sreg .nctaidX) = some (.int L.nctaid.x) := by
      simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have hp2276 : cutThreadEnv cuts L cid t (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]
    have ⟨ht57_ev, _⟩ := eval_persistent_loop_terms ctx hcx hgx hp2276 hcid_lt_tot
    refine ⟨(paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) + 1, ht57_ev, ?_⟩
    have hrem := Int.emod_add_mul_ediv (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) G
    have hr0 := Int.emod_nonneg (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (by omega : G ≠ 0)
    have hrlt := Int.emod_lt_of_pos (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) hG_pos
    nlinarith

theorem elements_written : summary.IterNestedBoxPresentElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts layout hlay view hview hws idx _
  have ctx := extract_fwd_ctx hL hT hM hSp hpre
  change Sizes at sz
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  -- Dispatch on output view index `k ∈ {0, 1, 2, 3, 4}`
  match k with
  | 0 =>
    rcases Option.some.inj hview with rfl
    simp [Spec.TensorLayout.of] at hws
  | 1 =>
    -- Unwritten state view `state.k` matches `layout.inputs[19]`
    rcases Option.some.inj hview with rfl
    right
    refine ⟨?_, _, List.getElem_mem (n := 19) (by dsimp only [List.length]; omega), rfl, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
      have ⟨_, hvb⟩ := write_span_view_bytes n hn
      rcases hvb with ⟨hv, _⟩ | ⟨hv, _⟩ <;> omega
    · intro M; rfl
    · intro _ _ hf; cases hf
    · rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      have hkn0 : sz.seqlen_knew eb = 0 := ctx.hseqknew_z eb
      have hj_lt : ej.val < sz.seqlen_k eb := by have := ej.isLt; omega
      have hcast : Fin.castAdd (sz.seqlen_knew eb) ⟨ej.val, hj_lt⟩ = ej := Fin.ext rfl
      apply heq_of_eq
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec,
        Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, cast_eq, batchForward, forward, BatchFwdIn.problem, Tensor.cat]
      simp [Spec.Shape.at, Fin.append, Fin.addCases, hj_lt, hcast]
  | 2 =>
    -- Unwritten state view `state.v` matches `layout.inputs[20]`
    rcases Option.some.inj hview with rfl
    right
    refine ⟨?_, _, List.getElem_mem (n := 20) (by dsimp only [List.length]; omega), rfl, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
      have ⟨_, hvb⟩ := write_span_view_bytes n hn
      rcases hvb with ⟨hv, _⟩ | ⟨hv, _⟩ <;> omega
    · intro M; rfl
    · intro _ _ hf; cases hf
    · rcases idx with ⟨eb, ej, eg, ee, ⟨⟩⟩
      have hkn0 : sz.seqlen_knew eb = 0 := ctx.hseqknew_z eb
      have hj_lt : ej.val < sz.seqlen_k eb := by have := ej.isLt; omega
      have hcast : Fin.castAdd (sz.seqlen_knew eb) ⟨ej.val, hj_lt⟩ = ej := Fin.ext rfl
      apply heq_of_eq
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec,
        Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, cast_eq, batchForward, forward, BatchFwdIn.problem, Tensor.cat]
      simp [Spec.Shape.at, Fin.append, Fin.addCases, hj_lt, hcast]
  | 3 =>
    -- Output view `oaccum` covered by TMA writes `writes[12]` (`ee < 64`) and `writes[13]` (`64 ≤ ee < 128`)
    rcases Option.some.inj hview with rfl
    left
    rcases idx with ⟨eb, es, eh, ei, ee, ⟨⟩⟩
    have hes0 : es.val = 0 := by have := es.isLt; have := ctx.hnsplits_1 eb; omega
    have hsq_eb : (sz.seqlen_q eb : ℤ) = paramInt L 1608 .w32 := ctx.hseqq_eq eb
    have hei_lt : (ei.val : ℤ) < paramInt L 1608 .w32 := by have := ei.isLt; omega
    have hm_lt : ((ei.val / 128 : Nat) : ℤ) < paramInt L 2280 .w32 := by rw [ctx.hm_block]; omega
    have hpw := persistent_witness ctx (cuts := cuts) (eb := eb) (eh := eh) (m := ei.val / 128) hm_lt
    set G : ℤ := (L.nctaid.x : ℤ)
    set M : ℤ := paramInt L 2280 .w32
    set H : ℤ := paramInt L 2292 .w32
    set idx_lin : ℤ := ((eb.val : ℤ) * H + (eh.val : ℤ)) * M + ((ei.val / 128 : Nat) : ℤ)
    set cid : Dim3 := ⟨(idx_lin % G).toNat, 0, 0⟩
    set iter : Nat := (idx_lin / G).toNat
    set box : Nat := (ei.val % 128) * 64 + (ee.val % 64)
    have hbox_lt : box < 8192 := by omega
    have hg352 : InGrid L 384 cid 352 := hpw.2.2.2.2.2.2.2.2.1 352 (by omega)
    have hit352 := hpw.2.2.2.2.2.2.2.2.2 352
    have hlin_eq : (cid.x : ℤ) + (iter : ℤ) * G = idx_lin := hpw.2.2.1
    have hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 := by
      rw [hlin_eq]; exact hpw.2.2.2.1
    have ⟨ht17_0, ht35_0, ht37_0⟩ := cut_vals_at_iter ctx hcuts hg352 hpw.2.2.2.2.1 hlin_lt
    rw [hlin_eq, hpw.2.2.2.2.2.1] at ht17_0
    rw [hlin_eq, hpw.2.2.2.2.2.2.2.1] at ht35_0
    rw [hlin_eq, hpw.2.2.2.2.2.2.1] at ht37_0
    set env := cutIterBoxEnv cuts L cid 352 (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter (some 8192) box
    have hagree_nonbox : ∀ v, v ≠ Var.boxElem → env v = cutIter0Env cuts L cid 352 iter v := by
      intro v hv
      cases v with
      | boxElem => exact absurd rfl hv
      | iter d => cases d <;> rfl
      | _ => rfl
    have ht15_eq : t15.evalVal env M₀ = t15.evalVal (cutIter0Env cuts L cid 352 iter) M₀ := by
      have hz : env (.sreg .ctaidZ) = some (.int cid.z) := rfl
      have hy : env (.sreg .ctaidY) = some (.int cid.y) := rfl
      have hx : env (.sreg .ctaidX) = some (.int cid.x) := rfl
      have hz0 : cutIter0Env cuts L cid 352 iter (.sreg .ctaidZ) = some (.int cid.z) := rfl
      have hy0 : cutIter0Env cuts L cid 352 iter (.sreg .ctaidY) = some (.int cid.y) := rfl
      have hx0 : cutIter0Env cuts L cid 352 iter (.sreg .ctaidX) = some (.int cid.x) := rfl
      dsimp only [t15, t14, SymTerm.evalVal]
      rw [hx, hy, hz, hx0, hy0, hz0]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits]
    have ht16_eq : t16.evalVal env M₀ = t16.evalVal (cutIter0Env cuts L cid 352 iter) M₀ := by
      have hi0 : env (.iter 0) = some (.int iter) := rfl
      have hi0' : cutIter0Env cuts L cid 352 iter (.iter 0) = some (.int iter) := rfl
      dsimp only [t16, SymTerm.evalVal]
      rw [hi0, hi0']
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, ZBin.evalInt, ZTy.holds,
        Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false, Option.map_some]
    have cut_eq : ∀ (site : Nat) (w : Width),
        (SymTerm.app2 (.cutValue site w) t15 t16).evalVal env M₀ =
        (SymTerm.app2 (.cutValue site w) t15 t16).evalVal (cutIter0Env cuts L cid 352 iter) M₀ := by
      intro site w
      dsimp only [SymTerm.evalVal]
      rw [ht15_eq, ht16_eq]
      cases t15.evalVal (cutIter0Env cuts L cid 352 iter) M₀ with
      | none => rfl
      | some va =>
        cases t16.evalVal (cutIter0Env cuts L cid 352 iter) M₀ with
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
    have ht17 : t17.evalVal env M₀ = some (.int ((ei.val / 128 : Nat) : ℤ)) :=
      (cut_eq 2886 .w32).trans ht17_0
    have ht35 : t35.evalVal env M₀ = some (.int eb.val) :=
      (cut_eq 300 .w32).trans ht35_0
    have ht37 : t37.evalVal env M₀ = some (.int eh.val) :=
      (cut_eq 302 .w32).trans ht37_0
    have hbox_ev : env .boxElem = some (.int box) := rfl
    have hbox_mod64 : (box : ℤ) % 64 = (ee.val % 64 : Nat) := by omega
    have hbox_div64 : (box : ℤ) / 64 = (ei.val % 128 : Nat) := by omega
    have ht164 : t164.evalVal env M₀ = some (.int (ee.val % 64 : Nat)) := by
      dsimp only [t164, SymTerm.evalVal]; rw [hbox_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (64 : ℤ) ≠ 0 by decide,
        tmod_eq_emod_nn_ow (by omega : 0 ≤ (box : ℤ)), hbox_mod64,
        Int.emod_eq_of_lt (by omega : 0 ≤ ((ee.val % 64 : Nat) : ℤ)) (by omega : ((ee.val % 64 : Nat) : ℤ) < 2 ^ 32)]
    have ht166 : t166.evalVal env M₀ = some (.int (ei.val % 128 : Nat)) := by
      dsimp only [t166, SymTerm.evalVal]; rw [hbox_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (64 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (box : ℤ)), hbox_div64,
        Int.emod_eq_of_lt (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)) (by omega : ((ei.val % 128 : Nat) : ℤ) < 2 ^ 32)]
    have ht18 : t18.evalVal env M₀ = some (.int (((ei.val / 128 : Nat) : ℤ) * 128)) := by
      have hm31 : ((ei.val / 128 : Nat) : ℤ) * 128 < 2 ^ 31 := by have := ctx.hseqq_lt31; omega
      dsimp only [t18, SymTerm.evalVal]; rw [ht17]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, Fn2.eval, Width.bits, Option.map_some]
      have hm7 : min (Int.toNat 7) 32 = 7 := rfl
      rw [hm7, show ((ei.val / 128 : Nat) : ℤ) * 2 ^ 7 = ((ei.val / 128 : Nat) : ℤ) * 128 by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have ht167 : t167.evalVal env M₀ = some (.int ei.val) := by
      have hei31 : (ei.val : ℤ) < 2 ^ 31 := by have := ctx.hseqq_lt31; omega
      have hm128_31 : ((ei.val / 128 : Nat) : ℤ) * 128 < 2 ^ 31 := by omega
      have hdecomp : ((ei.val / 128 : Nat) : ℤ) * 128 + ((ei.val % 128 : Nat) : ℤ) = (ei.val : ℤ) := by omega
      dsimp only [t167, SymTerm.evalVal]; rw [ht18, ht166]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (128 : ℤ) ≠ 0 by decide,
        tmod_eq_emod_nn_ow (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)),
        Int.emod_eq_of_lt (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)) (by omega : ((ei.val % 128 : Nat) : ℤ) < 128),
        Int.emod_eq_of_lt (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)) (by omega : ((ei.val % 128 : Nat) : ℤ) < 2 ^ 32),
        toSigned_w32_id_ow (by omega : 0 ≤ ((ei.val / 128 : Nat) : ℤ) * 128) hm128_31,
        toSigned_w32_id_ow (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)) (by omega),
        hdecomp, Int.emod_eq_of_lt (by omega : 0 ≤ (ei.val : ℤ)) (by omega : (ei.val : ℤ) < 2 ^ 32)]
    have ht169 : t169.evalVal env M₀ = some (.int 0) := by
      dsimp only [t169, SymTerm.evalVal]; rw [ht166]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (128 : ℤ) ≠ 0 by decide,
        Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)),
        Int.ediv_eq_zero_of_lt (by omega : 0 ≤ ((ei.val % 128 : Nat) : ℤ)) (by omega : ((ei.val % 128 : Nat) : ℤ) < 128)]; rfl
    have ht170 : t170.evalVal env M₀ = some (.int eh.val) := by
      have heh31 : (eh.val : ℤ) < 2 ^ 31 := by have := eh.isLt; have := ctx.hH_eq; have := ctx.hhead_r; omega
      dsimp only [t170, SymTerm.evalVal]; rw [ht37, ht169]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (1 : ℤ) ≠ 0 by decide, show Int.tmod 0 1 = 0 by decide, Int.zero_emod,
        toSigned_w32_id_ow (by omega : 0 ≤ (eh.val : ℤ)) heh31,
        toSigned_w32_id_ow (by omega : 0 ≤ (0 : ℤ)) (by omega),
        add_zero, Int.emod_eq_of_lt (by omega : 0 ≤ (eh.val : ℤ)) (by omega : (eh.val : ℤ) < 2 ^ 32)]
    have ht172 : t172.evalVal env M₀ = some (.int 0) := by
      dsimp only [t172, SymTerm.evalVal]; rw [ht169]; simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have ht173 : t173.evalVal env M₀ = some (.int eb.val) := by
      have heb31 : (eb.val : ℤ) < 2 ^ 31 := by have := eb.isLt; have := ctx.hB_eq; have := ctx.hB_r; omega
      dsimp only [t173, SymTerm.evalVal]; rw [ht35, ht172]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, or_false, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read,
        Option.map_some, Width.bits, show (1 : ℤ) ≠ 0 by decide, show Int.tmod 0 1 = 0 by decide, Int.zero_emod,
        toSigned_w32_id_ow (by omega : 0 ≤ (eb.val : ℤ)) heb31,
        toSigned_w32_id_ow (by omega : 0 ≤ (0 : ℤ)) (by omega),
        add_zero, Int.emod_eq_of_lt (by omega : 0 ≤ (eb.val : ℤ)) (by omega : (eb.val : ℤ) < 2 ^ 32)]
    have ht175 : t175.evalVal env M₀ = some (.int 0) := by
      dsimp only [t175, SymTerm.evalVal]; rw [ht172]; simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have ht177 : t177.evalVal env M₀ = some (.int (ee.val % 64 : Nat)) := by
      dsimp only [t177, SymTerm.evalVal]; rw [ht164]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
        Width.bits, Int.emod_emod,
        toSigned_w32_nn_ow (by omega : 0 ≤ ((ee.val % 64 : Nat) : ℤ)) (by omega),
        Int.emod_eq_of_lt (by omega : 0 ≤ ((ee.val % 64 : Nat) : ℤ)) (by omega : ((ee.val % 64 : Nat) : ℤ) < 2 ^ 64)]
    have ht178 : t178.evalVal env M₀ = some (.int ei.val) := by
      have hei31 : (ei.val : ℤ) < 2 ^ 31 := by have := ctx.hseqq_lt31; omega
      dsimp only [t178, SymTerm.evalVal]; rw [ht167]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
        Width.bits, Int.emod_emod,
        toSigned_w32_nn_ow (by omega : 0 ≤ (ei.val : ℤ)) hei31,
        Int.emod_eq_of_lt (by omega : 0 ≤ (ei.val : ℤ)) (by omega : (ei.val : ℤ) < 2 ^ 64)]
    have ht181 : t181.evalVal env M₀ = some (.int eh.val) := by
      have heh31 : (eh.val : ℤ) < 2 ^ 31 := by have := eh.isLt; have := ctx.hH_eq; have := ctx.hhead_r; omega
      dsimp only [t181, SymTerm.evalVal]; rw [ht170]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
        Width.bits, Int.emod_emod,
        toSigned_w32_nn_ow (by omega : 0 ≤ (eh.val : ℤ)) heh31,
        Int.emod_eq_of_lt (by omega : 0 ≤ (eh.val : ℤ)) (by omega : (eh.val : ℤ) < 2 ^ 64)]
    have ht183 : t183.evalVal env M₀ = some (.int eb.val) := by
      have heb31 : (eb.val : ℤ) < 2 ^ 31 := by have := eb.isLt; have := ctx.hB_eq; have := ctx.hB_r; omega
      dsimp only [t183, SymTerm.evalVal]; rw [ht173]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
        ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
        Width.bits, Int.emod_emod,
        toSigned_w32_nn_ow (by omega : 0 ≤ (eb.val : ℤ)) heb31,
        Int.emod_eq_of_lt (by omega : 0 ≤ (eb.val : ℤ)) (by omega : (eb.val : ℤ) < 2 ^ 64)]
    have ht185 : t185.evalVal env M₀ = some (.int 0) := by
      dsimp only [t185, SymTerm.evalVal]; rw [ht175]; simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits]
    have ht188 : t188.evalVal env M₀ = some (.int 0) := by
      have hp1656 : env (.param 1656 .w64) = some (.int (paramInt L 1656 .w64)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, ctx.hload_1656]
      dsimp only [t188, SymTerm.evalVal]; rw [ht185, hp1656]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
    obtain ⟨mO, s0, s1, s2, s3, _, _, _, _, _, htm, _⟩ := ctx.htmaO
    have hd0 := evalVal_of_evalInt_ow (htm.eval_dim0 (env := env) (by rfl) M₀)
    have hd1 := evalVal_of_evalInt_ow (htm.eval_dim1 (env := env) (by rfl) M₀)
    have hd2 := evalVal_of_evalInt_ow (htm.eval_dim2 (env := env) (by rfl) M₀)
    have hd3 := evalVal_of_evalInt_ow (htm.eval_dim3 (env := env) (by rfl) M₀)
    have hd4 := evalVal_of_evalInt_ow (htm.eval_dim4 (env := env) (by rfl) M₀)
    have ht0_holds : HoldsIn env M₀ t0 := by
      have hcid_lt_tot : (cid.x : ℤ) < paramInt L 2276 .w32 := hpw.2.1
      have hcid_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := ctx.htotal_r; omega
      have he := eval_t0_iff ctx (env := env) (cid := cid) rfl
        (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, ctx.hload_2276]) hcid_lt31
      simp only [hcid_lt_tot, ite_true] at he
      exact evalVal_of_evalInt_ow he
    have ht168_h : HoldsIn env M₀ t168 :=
      holds_pbin_and
        (holds_setp_ge_u32_zero ht167 (by omega) (by have := ctx.hseqq_lt31; omega))
        (holds_setp_lt_u32 ht167 hd1 (by omega) (by have := ctx.hseqq_lt31; omega)
          (by omega) (by have := ctx.hseqq_lt31; have := ctx.hseqq_nn; omega)
          (by have := ctx.hseqq_nn; omega))
    have ht171_h : HoldsIn env M₀ t171 :=
      holds_pbin_and
        (holds_setp_ge_u32_zero ht170 (by omega) (by have := eh.isLt; have := ctx.hH_eq; have := ctx.hhead_r; omega))
        (holds_setp_lt_u32 ht170 hd2 (by omega) (by have := eh.isLt; have := ctx.hH_eq; have := ctx.hhead_r; omega)
          (by omega) (by have := ctx.hH_eq; have := ctx.hhead_r; omega) (by exact_mod_cast eh.isLt))
    have ht174_h : HoldsIn env M₀ t174 :=
      holds_pbin_and
        (holds_setp_ge_u32_zero ht173 (by omega) (by have := eb.isLt; have := ctx.hB_eq; have := ctx.hB_r; omega))
        (holds_setp_lt_u32 ht173 hd3 (by omega) (by have := eb.isLt; have := ctx.hB_eq; have := ctx.hB_r; omega)
          (by omega) (by have := ctx.hB_eq; have := ctx.hB_r; omega) (by exact_mod_cast eb.isLt))
    have ht176_h : HoldsIn env M₀ t176 :=
      holds_pbin_and
        (holds_setp_ge_u32_zero ht175 (by omega) (by omega))
        (holds_setp_lt_u32 ht175 hd4 (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases hee : ee.val < 64
    · refine ⟨summary.writes[12], List.getElem_mem (by decide), rfl, cid, 352, iter, box,
        hg352, hit352, hbox_lt, ?_, by simp [runPos, summary], ?_⟩
      · have ht162_h : HoldsIn env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t164 (.const 0)) := holds_setp_ge_u32_zero ht164 (by omega) (by omega)
        have hlt_d0 : HoldsIn env M₀ (.app2 (.setp .lt { basic := .u, width := .w32 }) t164 (.var (.tmapDim 1984 0))) :=
          holds_setp_lt_u32 ht164 hd0 (by omega) (by omega) (by omega) (by have := ctx.hDv_le; omega)
            (by have := ee.isLt; omega)
        exact holds_pbin_and ht0_holds (holds_pbin_and (holds_pbin_and
          (holds_pbin_and (holds_pbin_and (holds_pbin_and ht162_h hlt_d0) ht168_h) ht171_h) ht174_h) ht176_h)
      · have h0_ev : evalInt env M₀ (.const 0) = some 0 := rfl
        have h183_i : evalInt env M₀ t183 = some (eb.val : ℤ) := by simp [evalInt, ht183]
        have h181_i : evalInt env M₀ t181 = some (eh.val : ℤ) := by simp [evalInt, ht181]
        have h178_i : evalInt env M₀ t178 = some (ei.val : ℤ) := by simp [evalInt, ht178]
        have hsum : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t177 t188) = some (ee.val : ℤ) := by
          have hm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t177 t188) (((ee.val % 64 : Nat) : ℤ) + 0) :=
            EvalMod.add (t := { basic := .s, width := .w64 })
              (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht177]) (by omega) (by omega))
              (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht188]) (by omega) (by omega))
          have hmod_eq : ((ee.val % 64 : Nat) : ℤ) + 0 = (ee.val : ℤ) := by omega
          have h := hm.to_evalInt (by omega) (by omega)
          rwa [hmod_eq] at h
        change (summary.writes[12].elem.indicesAt env M₀).map (bumpLast · (runPos _ 1)) = _
        simp only [summary, ViewElem.indicesAt, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mapM_cons, List.mapM_nil, h183_i, h181_i, h178_i, h0_ev, hsum,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, runPos, bumpLast, add_zero]
        congr 1
        dsimp (config := { instances := true }) only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, Spec.Shape.Index.toInts]
        simp [hes0]
    · have hee_lt128 : ee.val < 128 := by have := ee.isLt; have := ctx.hDv_le; omega
      have h64_eq : 64 + ((ee.val % 64 : Nat) : ℤ) = (ee.val : ℤ) := by omega
      have ht202 : t202.evalVal env M₀ = some (.int ee.val) := by
        dsimp only [t202, SymTerm.evalVal]; rw [ht164]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
          ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
          toSigned_w32_id_ow (by omega : 0 ≤ (64 : ℤ)) (by omega),
          toSigned_w32_id_ow (by omega : 0 ≤ ((ee.val % 64 : Nat) : ℤ)) (by omega),
          h64_eq, Int.emod_eq_of_lt (by omega : 0 ≤ (ee.val : ℤ)) (by omega : (ee.val : ℤ) < 2 ^ 32)]
      have ht204 : t204.evalVal env M₀ = some (.int ee.val) := by
        dsimp only [t204, SymTerm.evalVal]; rw [ht202]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
          ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
          Width.bits, Int.emod_emod,
          toSigned_w32_nn_ow (by omega : 0 ≤ (ee.val : ℤ)) (by omega),
          Int.emod_eq_of_lt (by omega : 0 ≤ (ee.val : ℤ)) (by omega : (ee.val : ℤ) < 2 ^ 64)]
      refine ⟨summary.writes[13], List.getElem_mem (by decide), rfl, cid, 352, iter, box,
        hg352, hit352, hbox_lt, ?_, by simp [runPos, summary], ?_⟩
      · have ht204_h : HoldsIn env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t202 (.const 0)) := holds_setp_ge_u32_zero ht202 (by omega) (by omega)
        have hlt_d0 : HoldsIn env M₀ (.app2 (.setp .lt { basic := .u, width := .w32 }) t202 (.var (.tmapDim 1984 0))) :=
          holds_setp_lt_u32 ht202 hd0 (by omega) (by omega) (by omega) (by have := ctx.hDv_le; omega)
            (by exact_mod_cast ee.isLt)
        exact holds_pbin_and ht0_holds (holds_pbin_and (holds_pbin_and
          (holds_pbin_and (holds_pbin_and (holds_pbin_and ht204_h hlt_d0) ht168_h) ht171_h) ht174_h) ht176_h)
      · have h0_ev : evalInt env M₀ (.const 0) = some 0 := rfl
        have h183_i : evalInt env M₀ t183 = some (eb.val : ℤ) := by simp [evalInt, ht183]
        have h181_i : evalInt env M₀ t181 = some (eh.val : ℤ) := by simp [evalInt, ht181]
        have h178_i : evalInt env M₀ t178 = some (ei.val : ℤ) := by simp [evalInt, ht178]
        have hsum : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t204 t188) = some (ee.val : ℤ) := by
          have hm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t204 t188) ((ee.val : ℤ) + 0) :=
            EvalMod.add (t := { basic := .s, width := .w64 })
              (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht204]) (by omega) (by omega))
              (EvalMod.of_evalInt (w := 64) (by simp [evalInt, ht188]) (by omega) (by omega))
          have h := hm.to_evalInt (by omega) (by omega)
          rwa [add_zero] at h
        change (summary.writes[13].elem.indicesAt env M₀).map (bumpLast · (runPos _ 1)) = _
        simp only [summary, ViewElem.indicesAt, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mapM_cons, List.mapM_nil, h183_i, h181_i, h178_i, h0_ev, hsum,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, runPos, bumpLast, add_zero]
        congr 1
        dsimp (config := { instances := true }) only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, Spec.Shape.Index.toInts]
        simp [hes0]
  | 4 =>
    -- Output view `softmax_lseaccum` covered by LSE writes `writes[0..11]`
    rcases Option.some.inj hview with rfl
    left
    set idx_ints : List ℤ := idx.toInts
    rcases idx with ⟨eb, es, eh, ei, ⟨⟩⟩
    have hes0 : es.val = 0 := by have := es.isLt; have := ctx.hnsplits_1 eb; omega
    have hidx_ints : idx_ints = [(eb.val : ℤ), 0, (eh.val : ℤ), (ei.val : ℤ)] := by
      dsimp (config := { instances := true }) only [idx_ints, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape, Spec.Shape.Index.toInts]
      simp [hes0]
    have hsq_eb : (sz.seqlen_q eb : ℤ) = paramInt L 1608 .w32 := ctx.hseqq_eq eb
    have hei_lt : (ei.val : ℤ) < paramInt L 1608 .w32 := by have := ei.isLt; omega
    have hm_lt : ((ei.val / 128 : Nat) : ℤ) < paramInt L 2280 .w32 := by rw [ctx.hm_block]; omega
    have hpw := persistent_witness ctx (cuts := cuts) (eb := eb) (eh := eh) (m := ei.val / 128) hm_lt
    set G : ℤ := (L.nctaid.x : ℤ)
    set M : ℤ := paramInt L 2280 .w32
    set H : ℤ := paramInt L 2292 .w32
    set idx_lin : ℤ := ((eb.val : ℤ) * H + (eh.val : ℤ)) * M + ((ei.val / 128 : Nat) : ℤ)
    set cid : Dim3 := ⟨(idx_lin % G).toNat, 0, 0⟩
    set iter : Nat := (idx_lin / G).toNat
    have hsurj := lseRowOfThread_surj (r := ((ei.val % 128 : Nat) : ℤ)) (by omega) (by omega)
    set t_int : ℤ := 128 + ((ei.val % 128 : Nat) : ℤ) / 64 * 128 + ((ei.val % 128 : Nat) : ℤ) % 64 / 16 * 32 + ((ei.val % 128 : Nat) : ℤ) % 8 * 4
    set hi : Bool := decide (((ei.val % 128 : Nat) : ℤ) % 16 ≥ 8)
    set t : Nat := t_int.toNat
    have ht_eq : (t : ℤ) = t_int := Int.toNat_of_nonneg (by omega)
    have ht_ge : 128 ≤ t := by omega
    have ht_lt : t < 384 := by omega
    have ht_mod4 : t % 4 = 0 := by omega
    have hrow_eq : lseRowOfThread (t : ℤ) hi = ((ei.val % 128 : Nat) : ℤ) := by rw [ht_eq]; exact hsurj.2.2.2
    have hgt : InGrid L 384 cid t := hpw.2.2.2.2.2.2.2.2.1 t ht_lt
    have hitt := hpw.2.2.2.2.2.2.2.2.2 t
    have hlin_eq : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) = idx_lin := hpw.2.2.1
    have hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 := by
      rw [hlin_eq]; exact hpw.2.2.2.1
    have hm_eq' : idx_lin % paramInt L 2280 .w32 = ((ei.val / 128 : Nat) : ℤ) := hpw.2.2.2.2.2.1
    have hh_eq' : idx_lin / paramInt L 2280 .w32 % paramInt L 2292 .w32 = (eh.val : ℤ) := hpw.2.2.2.2.2.2.1
    have hb_eq' : idx_lin / paramInt L 2280 .w32 / paramInt L 2292 .w32 = (eb.val : ℤ) := hpw.2.2.2.2.2.2.2.1
    have hM_pos : 0 < paramInt L 2280 .w32 := by omega
    have hH_pos : 0 < paramInt L 2292 .w32 := by have := eh.isLt; have := ctx.hH_eq; omega
    have hB_pos : 0 < paramInt L 20 .w32 := by have := eb.isLt; have := ctx.hB_eq; omega
    have hcore := lse_core_eval ctx hcuts hgt ht_ge hpw.2.2.2.2.1 hlin_lt hM_pos hH_pos hB_pos
    set env := cutIter0Env cuts L cid t iter
    have henv_box : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 }) iter none 0 = env := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    have ht0_holds : HoldsIn env M₀ t0 := by
      have hcid_lt_tot : (cid.x : ℤ) < paramInt L 2276 .w32 := hpw.2.1
      have hcid_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := ctx.htotal_r; omega
      have he := eval_t0_iff ctx (env := env) (cid := cid) rfl
        (by simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]) hcid_lt31
      simp only [hcid_lt_tot, ite_true] at he
      exact evalVal_of_evalInt_ow he
    have ht41 : t41.evalVal env M₀ = some (.int eb.val) := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hlin_eq, hb_eq'] at h
    have ht42 : t42.evalVal env M₀ = some (.int eh.val) := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hlin_eq, hh_eq'] at h
    have ht19 : t19.evalVal env M₀ = some (.int (((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false)) := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hlin_eq, hm_eq'] at h
    have ht53 : t53.evalVal env M₀ = some (.int (((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false)) := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hlin_eq, hm_eq'] at h
    have ht70 : t70.evalVal env M₀ = some (.int (((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false + 8)) := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hlin_eq, hm_eq'] at h
    have ht4_0 : t4.evalVal env M₀ = some (.int 0) := by
      have he4 := eval_t4 (env := env) (M₀ := M₀) rfl ht_lt
      simpa [ht_mod4] using he4
    have hp1608 : env (.param 1608 .w32) = some (.int (paramInt L 1608 .w32)) := by
      simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_1608]
    -- Helper to finish once we pick the right `(idx_w, gk)` for `t`'s thread bucket
    have finish_lo : ∀ (n : Nat) (hn : n < summary.writes.length) (gk : SymTerm),
        hi = false →
        summary.writes[n].elem = { view := 4, indices := [t41, SymTerm.const 0, t42, t53] } →
        summary.writes[n].guard = SymTerm.app2 (Fn2.pbin PBin.and) t20 gk →
        summary.writes[n].loop = some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 } →
        summary.writes[n].boxElems = none →
        summary.writes[n].span = 1 →
        HoldsIn env M₀ gk →
        ∃ w ∈ summary.writes, w.elem.view = 4 ∧ ∃ cid' t' iter' box',
          InGrid L 384 cid' t' ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t') M₀ iter' ∧
          InBox w.boxElems box' ∧
          HoldsIn (cutIterBoxEnv cuts L cid' t' w.loop iter' w.boxElems box') M₀ w.guard ∧
          runPos idx_ints w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w.loop iter' w.boxElems box') M₀).map
            (bumpLast · (runPos idx_ints w.span)) =
            some idx_ints := by
      intro n hn gk hhi helem hguard hloop hbox hspan hgk
      have hrow_f : ((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false = (ei.val : ℤ) := by
        rw [hhi] at hrow_eq; omega
      have ht20_h : HoldsIn env M₀ t20 := by
        refine holds_pbin_and ht0_holds ?_
        dsimp only [HoldsIn, SymTerm.evalVal]; rw [ht4_0, ht19, hp1608, hrow_f]
        have hnotge : ¬((ei.val : ℤ) ≥ paramInt L 1608 .w32) := by omega
        simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
          ite_false, ite_true, Fn2.eval, ITy.read, Cmp.eval, Fn1.evalVal, Fn1.isData, Fn1.eval,
          Option.map_some, Width.bits,
          toSigned_w32_id_ow (by omega : 0 ≤ (ei.val : ℤ)) (by have := ctx.hseqq_lt31; omega),
          toSigned_w32_id_ow ctx.hseqq_nn ctx.hseqq_lt31,
          decide_eq_false hnotge]
        rfl
      refine ⟨summary.writes[n], List.getElem_mem hn, by rw [helem], cid, t, iter, 0, hgt,
        by rw [hloop]; exact hitt, by rw [hbox]; trivial, ?_, by rw [hspan]; simp [runPos], ?_⟩
      · rw [hloop, hbox, henv_box, hguard]; exact holds_pbin_and ht20_h hgk
      · rw [hloop, hbox, henv_box, helem, hspan, hidx_ints]
        simp [ViewElem.indicesAt, evalInt, ht41, ht42, ht53, SymTerm.evalVal,
          bumpLast, runPos]; omega
    have finish_hi : ∀ (n : Nat) (hn : n < summary.writes.length) (gk : SymTerm),
        hi = true →
        summary.writes[n].elem = { view := 4, indices := [t41, SymTerm.const 0, t42, t70] } →
        summary.writes[n].guard = SymTerm.app2 (Fn2.pbin PBin.and) t67 gk →
        summary.writes[n].loop = some { depth := 0, trips := t57, tripsHold := t58, site := 285, entry := t0 } →
        summary.writes[n].boxElems = none →
        summary.writes[n].span = 1 →
        HoldsIn env M₀ gk →
        ∃ w ∈ summary.writes, w.elem.view = 4 ∧ ∃ cid' t' iter' box',
          InGrid L 384 cid' t' ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t') M₀ iter' ∧
          InBox w.boxElems box' ∧
          HoldsIn (cutIterBoxEnv cuts L cid' t' w.loop iter' w.boxElems box') M₀ w.guard ∧
          runPos idx_ints w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w.loop iter' w.boxElems box') M₀).map
            (bumpLast · (runPos idx_ints w.span)) =
            some idx_ints := by
      intro n hn gk hhi helem hguard hloop hbox hspan hgk
      have hrow_t : ((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false + 8 = (ei.val : ℤ) := by
        rw [hhi] at hrow_eq
        have : lseRowOfThread (t : ℤ) true = lseRowOfThread (t : ℤ) false + 8 := by
          unfold lseRowOfThread; simp only [Bool.false_eq_true, ite_true, ite_false]; ring
        omega
      have ht67_h : HoldsIn env M₀ t67 := by
        refine holds_pbin_and ht0_holds ?_
        dsimp only [t66, HoldsIn, SymTerm.evalVal]; rw [ht4_0, ht19, hp1608]
        have hnotge : ¬((ei.val : ℤ) ≥ paramInt L 1608 .w32) := by omega
        have hr0_nn : 0 ≤ ((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false := by
          have := (lseRowOfThread_range (t := (t : ℤ)) (hi := false) (by omega) (by omega)).1; omega
        have hr0_31 : ((ei.val / 128 : Nat) : ℤ) * 128 + lseRowOfThread t false < 2 ^ 31 := by have := ctx.hseqq_lt31; omega
        simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
          ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn1.evalVal, Fn1.isData,
          Fn1.eval, Option.map_some, Width.bits,
          toSigned_w32_id_ow hr0_nn hr0_31, toSigned_w32_id_ow (by omega : 0 ≤ (8 : ℤ)) (by omega),
          hrow_t, toSigned_w32_nn_ow (by omega : 0 ≤ (ei.val : ℤ)) (by have := ctx.hseqq_lt31; omega),
          toSigned_w32_id_ow ctx.hseqq_nn ctx.hseqq_lt31,
          decide_eq_false hnotge]
        rfl
      refine ⟨summary.writes[n], List.getElem_mem hn, by rw [helem], cid, t, iter, 0, hgt,
        by rw [hloop]; exact hitt, by rw [hbox]; trivial, ?_, by rw [hspan]; simp [runPos], ?_⟩
      · rw [hloop, hbox, henv_box, hguard]; exact holds_pbin_and ht67_h hgk
      · rw [hloop, hbox, henv_box, helem, hspan, hidx_ints]
        simp [ViewElem.indicesAt, evalInt, ht41, ht42, ht70, SymTerm.evalVal,
          bumpLast, runPos]; omega
    -- Partition `t ∈ [128, 384)` into the 6 buckets `{128}, (128,256), {256}, (256,352), {352}, (352,384)`
    by_cases h1 : t = 128
    · have hgk : HoldsIn env M₀ t34 := by rw [HoldsIn, eval_t34 rfl ht_lt]; simp [h1]
      cases hhi : hi
      · exact finish_lo 0 (by decide) t34 hhi rfl rfl rfl rfl rfl hgk
      · exact finish_hi 1 (by decide) t34 hhi rfl rfl rfl rfl rfl hgk
    · by_cases h2 : t < 256
      · have hgk : HoldsIn env M₀ t76 := by rw [HoldsIn, eval_t76 rfl ht_lt]; simp [show 128 < t ∧ t < 256 by omega]
        cases hhi : hi
        · exact finish_lo 2 (by decide) t76 hhi rfl rfl rfl rfl rfl hgk
        · exact finish_hi 3 (by decide) t76 hhi rfl rfl rfl rfl rfl hgk
      · by_cases h3 : t = 256
        · have hgk : HoldsIn env M₀ t108 := by rw [HoldsIn, eval_t108 rfl ht_lt]; simp [h3]
          cases hhi : hi
          · exact finish_lo 4 (by decide) t108 hhi rfl rfl rfl rfl rfl hgk
          · exact finish_hi 5 (by decide) t108 hhi rfl rfl rfl rfl rfl hgk
        · by_cases h4 : t < 352
          · have hgk : HoldsIn env M₀ t113 := by rw [HoldsIn, eval_t113 rfl ht_lt]; simp [show 256 < t ∧ t < 352 by omega]
            cases hhi : hi
            · exact finish_lo 6 (by decide) t113 hhi rfl rfl rfl rfl rfl hgk
            · exact finish_hi 7 (by decide) t113 hhi rfl rfl rfl rfl rfl hgk
          · by_cases h5 : t = 352
            · have hgk : HoldsIn env M₀ t138 := by rw [HoldsIn, eval_t138 rfl ht_lt]; simp [h5]
              cases hhi : hi
              · exact finish_lo 8 (by decide) t138 hhi rfl rfl rfl rfl rfl hgk
              · exact finish_hi 9 (by decide) t138 hhi rfl rfl rfl rfl rfl hgk
            · have hgk : HoldsIn env M₀ t139 := by rw [HoldsIn, eval_t139 rfl ht_lt]; simp [show 352 < t ∧ t < 384 by omega]
              cases hhi : hi
              · exact finish_lo 10 (by decide) t139 hhi rfl rfl rfl rfl rfl hgk
              · exact finish_hi 11 (by decide) t139 hhi rfl rfl rfl rfl rfl hgk
  | n + 5 =>
    rw [List.getElem?_eq_none (by dsimp only [List.length]; omega)] at hview
    cases hview

end OneWriterProofs

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
