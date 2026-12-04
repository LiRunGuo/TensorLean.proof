import DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.sm90_8712158c17.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_tf32_hc_prenorm_gemm_impl` (`8712158c17`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm
  (sm90_tf32_hc_prenorm_gemm_impl_spec)

namespace DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Structural

/-! ## 1. Bitwise Helpers & Launch / TensorMap Precondition Extraction -/

private theorem summary_ntid : summary.ntid = 256 := rfl

private theorem nat_and_pow2_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_or_disjoint (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
  have := or_eq_add_of_dvd k (show 2 ^ k ∣ b * 2 ^ k from ⟨b, by ring⟩) ha
  rw [Nat.or_comm] at this
  exact this

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda rfl ?_ hL
  intro p hp
  dsimp only [summary] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨"shape_m", _, 0, .int .w32 false, params[0]'(by decide), rfl, List.getElem_mem _,
      rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"sqr_sum", _, 0, .pointer (.float .fp32), params[4]'(by decide), rfl, List.getElem_mem _,
      rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;>
    · refine ⟨rfl, ?_⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
        Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (sz.M : ℤ))
  hload_448 : MemRead.load L.param 448 .w64 = some (.int (paramInt L 448 .w64))
  hint_448  : MemRead.intAt? L.param 448 .w64 = some (paramInt L 448 .w64)
  hptr_lo   : 0 ≤ paramInt L 448 .w64
  hptr_hi   : paramInt L 448 .w64 < 2 ^ 64
  hN        : sz.N = 24
  hK        : sz.K = 4096
  hS        : sz.S = 1
  hgx       : L.nctaid.x = (sz.M + 63) / 64
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hM_lt     : sz.M < 2 ^ 32
  hmd       : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M] ∧
                md.wellFormed = true ∧ md.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
                ∃ sd0 : Nat, md.strides = [sd0] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40
  hma       : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
                ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
                ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb       : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
                mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
                ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ :=
    hL.intParam_facts (off := 0) (w := .w32) (by decide) (by decide)
  obtain ⟨hload448, hint448, hp448_lo, hp448_hi⟩ :=
    hL.intParam_facts (off := 448) (w := .w64) (by decide) (by decide)
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hM_in, hN_in, hK_in, hS_in, hG_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hM_in hN_in hK_in hS_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.M : ℤ) := by omega
  have hN_eq : sz.N = 24 := by omega
  have hK_eq : sz.K = 4096 := by omega
  have hS_eq : sz.S = 1 := by omega
  have hgx_eq : L.nctaid.x = (sz.M + 63) / 64 := by
    have hgx := hG_in.1
    rw [hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hgy_eq : L.nctaid.y = 1 := by have := hG_in.2.1; omega
  have hgz_eq : L.nctaid.z = 1 := by have := hG_in.2.2; omega
  have hM_lt : sz.M < 2 ^ 32 := by simp [Width.bits] at hp0_hi; omega
  have hptr_hi : paramInt L 448 .w64 < 2 ^ 64 := by simpa [Width.bits] using hp448_hi
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [sm90_tf32_hc_prenorm_gemm_impl_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  rcases ht_out with ⟨hd_map, _⟩
  have hmd : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M] ∧
      md.wellFormed = true ∧ md.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
      ∃ sd0 : Nat, md.strides = [sd0] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40 := by
    intro hMpos
    have hv := hd_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_d" rfl _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : md.dims = [24, sz.M] := by
      cases hd0 : md.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 24 := by omega
            have hd1_eq : d1 = sz.M := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 320 md hmd_eq
    have hM_le : sz.M ≤ 2 ^ 31 := (hmw.2.2 sz.M (by rw [hdims]; simp)).2
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsd : ∃ sd0 : Nat, md.strides = [sd0] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40 := by
      cases hs : md.strides with
      | nil => simp [hs] at hslen
      | cons s0 ss =>
        cases ss with
        | nil => exact ⟨s0, rfl, hsf s0 (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : md.elem = .w32 := by
      change some Width.w32 = some md.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hM_le, hsd⟩
  have hma : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
      ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
    intro hMpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [4096, sz.M] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 4096 := by omega
            have hd1_eq : d1 = sz.M := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have hM_le : sz.M ≤ 2 ^ 31 := (hmw.2.2 sz.M (by rw [hdims]; simp)).2
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
      cases hs : ma.strides with
      | nil => simp [hs] at hslen
      | cons s0 ss =>
        cases ss with
        | nil => exact ⟨s0, rfl, hsf s0 (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hM_le, hsa⟩
  have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
      mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
    have hv := hb_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .fp32) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [4096, 24] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 4096 := by omega
            have hd1_eq : d1 = 24 := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
      cases hs : mb.strides with
      | nil => simp [hs] at hslen
      | cons s0 ss =>
        cases ss with
        | nil => exact ⟨s0, rfl, hsf s0 (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : mb.elem = .w32 := by
      change some Width.w32 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hsb⟩
  rw [hp0_eq] at hload0
  exact ⟨hload0, hload448, hint448, hp448_lo, hptr_hi, hN_eq, hK_eq, hS_eq, hgx_eq, hgy_eq, hgz_eq, hM_lt, hmd, hma, hmb⟩

/-! ## 2. Symbolic Evaluation for `sqr_sum` Writes (Writes 0..7) and TMA `d` Write (Write 8) -/

private theorem eval_sqrsum_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hg : InGrid L summary.ntid cid t) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    let m0 : ℕ := cid.x * 64 + (t / 32) * 16 + (t % 32) / 4
    evalInt env M₀ t5 = some (m0 : ℤ) ∧
    evalInt env M₀ t25 = some ((m0 + 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t14 = some (m0 : ℤ) ∧
    evalInt env M₀ t29 = some ((m0 + 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t6 = some (if m0 < sz.M then 1 else 0) ∧
    evalInt env M₀ t26 = some (if m0 + 8 < sz.M then 1 else 0) ∧
    evalInt env M₀ t7 = some (if t % 4 = 0 ∧ m0 < sz.M then 1 else 0) ∧
    evalInt env M₀ t27 = some (if t % 4 = 0 ∧ m0 + 8 < sz.M then 1 else 0) ∧
    evalInt env M₀ t9 = some (if t / 32 = 0 then 1 else 0) ∧
    evalInt env M₀ t44 = some (if t / 32 = 1 ∧ t % 32 = 0 then 1 else 0) ∧
    evalInt env M₀ t45 = some (if t / 32 = 1 ∧ t % 32 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ t56 = some (if t / 32 = 2 ∨ t / 32 = 3 then 1 else 0) := by
  intro env m0
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have ht_lt : t < 256 := by rw [summary_ntid] at hg; exact hg.2.2.2
  have hMpos : sz.M > 0 := by omega
  obtain ⟨_, _, _, _, _, _, hM_le, _⟩ := F.hmd hMpos
  have hm0_lt : m0 + 8 < 2 ^ 32 := by dsimp [m0]; omega
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have ht_e : evalInt env M₀ (.var .tid) = some t := rfl
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have ht0 : evalInt env M₀ t0 = some ((t % 32 : ℕ) : ℤ) := by
    dsimp only [t0]; rw [evalInt_rem_u32 ht_e (by omega) (by decide) (by decide)]; norm_cast
  have ht1 : evalInt env M₀ t1 = some (if t % 4 = 0 then 1 else 0) := by
    dsimp only [t1]
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 3)) = some ((t % 4 : ℕ) : ℤ) := by
      rw [evalInt_and32_b ht0 (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 2 ^ 2 - 1 by rfl, nat_and_pow2_sub_one]
      congr 1; omega
    have hne := evalInt_setp_s (c := .ne) (w := .w32) hand (evalInt_const env M₀ 0)
    rw [evalInt_pnot hne, toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by decide) (by decide), Option.some.injEq]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    split_ifs <;> omega
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t2]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e, Option.some.injEq]; omega
  have ht3 : evalInt env M₀ t3 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t3]; rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr32_u (by decide) ht_e, Option.some.injEq]; omega
  have ht4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t4]; rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr32_u (by decide) ht0, Option.some.injEq]; omega
  have ht5 : evalInt env M₀ t5 = some (m0 : ℤ) := by
    dsimp only [t5]
    have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t3 (.const 4)) = some (((t / 32) * 16 : ℕ) : ℤ) := by
      rw [show (4 : ℤ) = (4 : ℕ) from rfl, evalInt_shl32 (by decide) ht3, Option.some.injEq]; omega
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t3 (.const 4)) t4) =
        some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) := by
      rw [evalInt_add32 hsh ht4, Option.some.injEq]; omega
    rw [evalInt_add32 ht2 ha1, Option.some.injEq]; dsimp [m0]; omega
  have ht25 : evalInt env M₀ t25 = some ((m0 + 8 : ℕ) : ℤ) := by
    dsimp only [t25]; rw [evalInt_add32 ht5 (evalInt_const env M₀ 8), Option.some.injEq]; omega
  have ht11 : evalInt env M₀ t11 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t11]; rw [evalInt_mulLo64 hcx_e (evalInt_const env M₀ 64), Option.some.injEq]; omega
  have ht12 : evalInt env M₀ t12 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht4 (by omega) (by omega)
  have ht13 : evalInt env M₀ t13 = some (((t / 32) * 16 : ℕ) : ℤ) := by
    dsimp only [t13]
    have hc := evalInt_cvt_u32_u64 ht3 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 16), Option.some.injEq]; omega
  have ht14 : evalInt env M₀ t14 = some (m0 : ℤ) := by
    dsimp only [t14]
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t11 t12) = some ((cid.x * 64 + (t % 32) / 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht11 ht12, Option.some.injEq]; omega
    rw [evalInt_add64 ha1 ht13, Option.some.injEq]; dsimp [m0]; omega
  have ht29 : evalInt env M₀ t29 = some ((m0 + 8 : ℕ) : ℤ) := by
    dsimp only [t29]
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 8) t11) = some ((8 + cid.x * 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 8) ht11, Option.some.injEq]; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 8) t11) t12) =
        some ((8 + cid.x * 64 + (t % 32) / 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 ha1 ht12, Option.some.injEq]; omega
    rw [evalInt_add64 ha2 ht13, Option.some.injEq]; dsimp [m0]; omega
  have ht6 : evalInt env M₀ t6 = some (if m0 < sz.M then 1 else 0) := by
    dsimp only [t6]
    rw [evalInt_pnot (evalInt_setp_u (c := .ge) (w := .w32) ht5 hp0_e), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht26 : evalInt env M₀ t26 = some (if m0 + 8 < sz.M then 1 else 0) := by
    dsimp only [t26]
    rw [evalInt_pnot (evalInt_setp_u (c := .ge) (w := .w32) ht25 hp0_e), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht7 : evalInt env M₀ t7 = some (if t % 4 = 0 ∧ m0 < sz.M then 1 else 0) := by
    dsimp only [t7]; rw [evalInt_pbin_and ht1 ht6, Option.some.injEq]
    by_cases h1 : t % 4 = 0 <;> by_cases h2 : m0 < sz.M <;> simp [h1, h2]
  have ht27 : evalInt env M₀ t27 = some (if t % 4 = 0 ∧ m0 + 8 < sz.M then 1 else 0) := by
    dsimp only [t27]; rw [evalInt_pbin_and ht1 ht26, Option.some.injEq]
    by_cases h1 : t % 4 = 0 <;> by_cases h2 : m0 + 8 < sz.M <;> simp [h1, h2]
  have ht8 : evalInt env M₀ t8 = some (if t / 32 ≠ 0 then 1 else 0) := by
    dsimp only [t8]
    rw [evalInt_setp_s (c := .ne) (w := .w32) ht3 (evalInt_const env M₀ 0),
      toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by decide) (by decide), Option.some.injEq]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    split_ifs <;> omega
  have ht9 : evalInt env M₀ t9 = some (if t / 32 = 0 then 1 else 0) := by
    dsimp only [t9]; rw [evalInt_pnot ht8, Option.some.injEq]; split_ifs <;> omega
  have ht40 : evalInt env M₀ t40 = some (if t / 32 ≠ 1 then 1 else 0) := by
    dsimp only [t40]
    rw [evalInt_setp_s (c := .ne) (w := .w32) ht3 (evalInt_const env M₀ 1),
      toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by decide) (by decide), Option.some.injEq]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    split_ifs <;> omega
  have ht41 : evalInt env M₀ t41 = some (if t / 32 = 1 then 1 else 0) := by
    dsimp only [t41]; rw [evalInt_pbin_and ht8 (evalInt_pnot ht40), Option.some.injEq]
    have hw : t / 32 < 8 := by omega
    set w := t / 32; interval_cases w <;> decide
  have ht42 : evalInt env M₀ t42 = some (if t % 32 = 0 then 1 else 0) := by
    dsimp only [t42]
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) = some ((t % 32 : ℕ) : ℤ) := by
      rw [evalInt_and32_b ht_e (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 2 ^ 5 - 1 by rfl, nat_and_pow2_sub_one]; rfl
    have heq := evalInt_setp_u (c := .eq) (w := .w32) hand (evalInt_const env M₀ 0)
    rw [evalInt_selp heq (evalInt_const env M₀ 1) (evalInt_const env M₀ 0), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht43 : evalInt env M₀ t43 = some (if t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t43]
    rw [evalInt_setp_s (c := .eq) (w := .w32) ht42 (evalInt_const env M₀ 0),
      toSigned_eq_self (by split_ifs <;> omega) (by simp [Width.bits]; split_ifs <;> omega),
      toSigned_eq_self (by decide) (by decide), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h : t % 32 = 0 <;> simp [h]
  have ht44 : evalInt env M₀ t44 = some (if t / 32 = 1 ∧ t % 32 = 0 then 1 else 0) := by
    dsimp only [t44]; rw [evalInt_pbin_and ht41 (evalInt_pnot ht43), Option.some.injEq]
    by_cases h1 : t / 32 = 1 <;> by_cases h2 : t % 32 = 0 <;> simp [h1, h2]
  have ht45 : evalInt env M₀ t45 = some (if t / 32 = 1 ∧ t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t45]; rw [evalInt_pbin_and ht41 ht43, Option.some.injEq]
    by_cases h1 : t / 32 = 1 <;> by_cases h2 : t % 32 = 0 <;> simp [h1, h2]
  have ht56 : evalInt env M₀ t56 = some (if t / 32 = 2 ∨ t / 32 = 3 then 1 else 0) := by
    dsimp only [t56]
    have h4 : evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) t3 (.const 4)) = some (if t / 32 ≠ 4 then 1 else 0) := by
      rw [evalInt_setp_s ht3 (evalInt_const env M₀ 4),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by decide) (by decide), Option.some.injEq]
      simp only [Cmp.eval, ne_eq, decide_eq_true_eq]; split_ifs <;> omega
    have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t3 (.const 3)) = some (if t / 32 > 3 then 1 else 0) := by
      rw [evalInt_setp_u ht3 (evalInt_const env M₀ 3), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    have ha1 := evalInt_pbin_and ht8 ht40
    have ha2 := evalInt_pbin_and ha1 h4
    rw [evalInt_pbin_and ha2 (evalInt_pnot hgt), Option.some.injEq]
    have hw : t / 32 < 8 := by omega
    set w := t / 32; interval_cases w <;> decide
  exact ⟨ht5, ht25, ht14, ht29, ht6, ht26, ht7, ht27, ht9, ht44, ht45, ht56⟩

private theorem sqrsum_write_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat}
    {rowTerm elemTerm : SymTerm} {row : ℕ}
    (hrow_lt : row < sz.M)
    (hrow_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ rowTerm = some (row : ℤ))
    (helem_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ elemTerm = some (row : ℤ))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
      (SymTerm.var (Var.param 448 (Width.w64)))
      (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) rowTerm (SymTerm.const 4))
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [SymTerm.const 0, elemTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧ (widthOfBytes 4).isSome ∧
        (∀ k < 1, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0)) := by
  intro env addr
  have hM_lt := F.hM_lt
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [0, (row : ℤ)], ?_, ?_⟩
  · dsimp only [env]; simp [ViewElem.indicesAt, evalInt_const, helem_eval]
  have hp448_e : evalInt env M₀ (.var (.param 448 .w64)) = some (paramInt L 448 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_448]
  have haddr : evalInt env M₀ addr = some ((paramInt L 448 .w64 + (row : ℤ) * 4) % 2 ^ 64) := by
    dsimp only [addr]
    have hm := evalInt_mulWide_u32 hrow_eval (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
    exact evalInt_add64 hp448_e hm
  refine ⟨_, haddr, by decide, by decide, ?_⟩
  intro k hk
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hS := F.hS
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨es, em, ⟨⟩⟩
  change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hes, hem⟩ := he
  refine ⟨paramInt L 448 .w64 + (row : ℤ) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hp0_int : MemRead.intAt? L.param 0 .w32 = some (sz.M : ℤ) := by
    simp [MemRead.intAt?, F.hload_0]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at,
    F.hint_448, hp0_int, hes, hem]
  ring

private theorem eval_tma_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box : Nat}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 2048) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    let nIdx : ℕ := box % 32
    let mIdx : ℕ := cid.x * 64 + box / 32
    evalInt env M₀ t69 = some (nIdx : ℤ) ∧
    evalInt env M₀ t72 = some (mIdx : ℤ) ∧
    evalInt env M₀ t74 = some (nIdx : ℤ) ∧
    (mIdx < 2 ^ 31 → evalInt env M₀ t75 = some (mIdx : ℤ)) := by
  intro env nIdx mIdx
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have hMpos : sz.M > 0 := by omega
  obtain ⟨_, _, _, _, _, _, hM_le, _⟩ := F.hmd hMpos
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t2]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e, Option.some.injEq]; omega
  have ht69 : evalInt env M₀ t69 = some (nIdx : ℤ) := by
    dsimp only [t69]; rw [evalInt_rem_u32 hbox_e (by omega) (by decide) (by decide)]; norm_cast
  have ht71 : evalInt env M₀ t71 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t71]; rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
  have ht72 : evalInt env M₀ t72 = some (mIdx : ℤ) := by
    dsimp only [t72]
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t71 (.const 64)) = some ((box / 32 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 ht71 (by omega) (by decide) (by decide), Option.some.injEq]; omega
    rw [evalInt_add32 ht2 hr, Option.some.injEq]; dsimp [mIdx]; omega
  have ht74 : evalInt env M₀ t74 = some (nIdx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by dsimp [nIdx]; omega)
  refine ⟨ht69, ht72, ht74, fun hm31 => evalInt_cvt_s32_s64_of_lt ht72 (by omega) (by omega)⟩

/-! ## 3. Main Structural Theorems (`cuts_hold`, `writes_land`, `one_writer`, `output_places`, `elements_written`) -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  cases hcl

private theorem sqrsum_guard_lt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g1 g2 : SymTerm} {p q : Prop}
    [Decidable p] [Decidable q]
    (h1 : evalInt env M₀ g1 = some (if p then 1 else 0))
    (h2 : evalInt env M₀ g2 = some (if q then 1 else 0))
    (hgd : HoldsIn env M₀ (.app2 (.pbin .and) g1 g2)) : p ∧ q := by
  have h := (holdsIn_pbin_and_iff h1 h2).mp hgd
  exact ⟨by by_contra hp; simp [hp] at h, by by_contra hq; simp [hq] at h⟩

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw cid t hg
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Write 0 (`site 1744`, warp 0)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨ht5, _, ht14, _, _, _, ht7, _, ht9, _, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht9 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht5 ht14 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 1 (`site 1753`, warp 0)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, ht25, _, ht29, _, _, _, ht27, ht9, _, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht9 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht25 ht29 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 2 (`site 1744`, warp 1 lane 0)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨ht5, _, ht14, _, ht6, _, _, _, _, ht44, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨hlt, _⟩ := sqrsum_guard_lt ht6 ht44 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht5 ht14 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 3 (`site 1753`, warp 1 lane 0)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, ht25, _, ht29, _, ht26, _, _, _, ht44, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨hlt, _⟩ := sqrsum_guard_lt ht26 ht44 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht25 ht29 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 4 (`site 1744`, warp 1 lanes 1..31)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨ht5, _, ht14, _, _, _, ht7, _, _, _, ht45, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht45 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht5 ht14 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 5 (`site 1753`, warp 1 lanes 1..31)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, ht25, _, ht29, _, _, _, ht27, _, _, ht45, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht45 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht25 ht29 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 6 (`site 1744`, warps 2..3)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨ht5, _, ht14, _, _, _, ht7, _, _, _, _, ht56⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht56 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht5 ht14 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 7 (`site 1753`, warps 2..3)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, ht25, _, ht29, _, _, _, ht27, _, _, _, ht56⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht56 hgd
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ := sqrsum_write_lands_common F hlt ht25 ht29 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 8 (`site 1828`, TMA store `tensor_map_d`)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, hbase, hM_le, sd0, hsd, _, hsd0_lt⟩ := F.hmd hMpos
    obtain ⟨ht69, ht72, ht74, ht75_of⟩ := eval_tma_d_coords (cuts := cuts) F hg hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht69 (evalInt_const env M₀ 0)
    have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht69 hdim0
    have he_n := evalInt_pbin_and he_nge he_nlt
    have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht72 (evalInt_const env M₀ 0)
    have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht72 hdim1
    have he_m := evalInt_pbin_and he_mge he_mlt
    have hgd1 := (holdsIn_pbin_and_iff he_n he_m).mp hgd
    have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.1)
    have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
    have hn_lt : box % 32 < 24 := by
      have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have hm_lt : cid.x * 64 + box / 32 < sz.M := by
      have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have ht75 := ht75_of (by omega)
    dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [0, ((cid.x * 64 + box / 32 : ℕ) : ℤ), ((box % 32 : ℕ) : ℤ)], ?_, ?_⟩
    · dsimp only [env] at ht74 ht75 ⊢; simp [ViewElem.indicesAt, evalInt_const, ht74, ht75]
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd0 : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr : evalInt env M₀ t77 =
        some (((md.base : ℤ) + (((cid.x * 64 + box / 32 : ℕ) : ℤ) * (sd0 / 4 : ℕ) + (box % 32 : ℕ)) * 4) % 2 ^ 64) := by
      dsimp only [t77, t76]
      have hn4 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t74 (.const 4)) = some (((box % 32 : ℕ) : ℤ) * 4) := by
        rw [evalInt_mulLo64 ht74 (evalInt_const env M₀ 4), Option.some.injEq]; omega
      have hb1 := evalInt_add64 (bas := .u) hbase_e hn4
      have hsd_d : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) = some ((sd0 / 4 : ℕ) : ℤ) := by
        rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
      have hsd_m : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) (.const 4)) =
          some (((sd0 / 4 : ℕ) : ℤ) * 4) := by
        rw [evalInt_mulLo64 hsd_d (evalInt_const env M₀ 4), Option.some.injEq]; omega
      have hm_s := evalInt_mulLo64 (bas := .u) ht75 hsd_m
      rw [evalInt_add64 hb1 hm_s, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring
    refine ⟨_, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hS := F.hS; have hN := F.hN
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨es, em, en, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hes, hem, hen⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
      hstr_b, Option.isSome_some, hmd, hsd, hem, hen]

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hS := F.hS; have hN := F.hN
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, ht14, _, _, _, ht7, _, ht9, _, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht9 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht14] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, ht29, _, _, _, ht27, ht9, _, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht9 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht29] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, ht14, _, ht6, _, _, _, _, ht44, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨hlt, _⟩ := sqrsum_guard_lt ht6 ht44 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht14] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, ht29, _, ht26, _, _, _, ht44, _, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨hlt, _⟩ := sqrsum_guard_lt ht26 ht44 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht29] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, ht14, _, _, _, ht7, _, _, _, ht45, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht45 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht14] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, ht29, _, _, _, ht27, _, _, ht45, _⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht45 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht29] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, ht14, _, _, _, ht7, _, _, _, _, ht56⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht7 ht56 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht14] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, ht29, _, _, _, ht27, _, _, _, ht56⟩ := eval_sqrsum_common (cuts := cuts) F hg
    have ⟨⟨_, hlt⟩, _⟩ := sqrsum_guard_lt ht27 ht56 hgd
    simp [ViewElem.indicesAt, evalInt_const, ht29] at hidx; subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; dsimp only [InBox] at hbox; cases ho
    have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, _, hM_le, _⟩ := F.hmd hMpos
    obtain ⟨ht69, ht72, ht74, ht75_of⟩ := eval_tma_d_coords (cuts := cuts) F hg hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht69 (evalInt_const env M₀ 0)
    have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht69 hdim0
    have he_n := evalInt_pbin_and he_nge he_nlt
    have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht72 (evalInt_const env M₀ 0)
    have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht72 hdim1
    have he_m := evalInt_pbin_and he_mge he_mlt
    have hgd1 := (holdsIn_pbin_and_iff he_n he_m).mp hgd
    have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.1)
    have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
    have hn_lt : box % 32 < 24 := by
      have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have hm_lt : cid.x * 64 + box / 32 < sz.M := by
      have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have ht75 := ht75_of (by omega)
    simp [ViewElem.indicesAt, evalInt_const, ht74, ht75] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _
  have h1' : n₁ < 9 := h₁
  have h2' : n₂ < 9 := h₂
  apply StructuralSummary.boxOneWriterElems_of_span_one
  · interval_cases n₁ <;> rfl
  · interval_cases n₂ <;> rfl
  · interval_cases n₁ <;> interval_cases n₂ <;> rfl

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

/-- Shared evaluation of the `sqr_sum` inverse writer coordinates `t16, t17, t19, t21, t47, t59`
(for `m0` writes) and `t31, t32, t34, t36, t52, t65` (for `m0 + 8` writes). -/
private theorem eval_sqrsum_inv_even {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : ℕ}
    (hm : m < 2 ^ 31) (ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ)) :
    let r := m % 64
    evalInt env M₀ t16 = some ((m / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t21 = some (((r % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t47 = some ((32 + (r % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t59 = some ((64 + ((r / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
  intro r
  have ht15 : evalInt env M₀ t15 = some ((m * 4 : ℕ) : ℤ) := by
    dsimp only [t15]; rw [evalInt_mulLo64 ho1 (evalInt_const env M₀ 4), Option.some.injEq]; omega
  have ht16 : evalInt env M₀ t16 = some ((m / 64 : ℕ) : ℤ) := by
    dsimp only [t16]; rw [evalInt_div_u64 ht15 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht17 : evalInt env M₀ t17 = some ((r * 4 : ℕ) : ℤ) := by
    dsimp only [t17]; rw [evalInt_rem_u64 ht15 (by omega) (by decide) (by decide), Option.some.injEq]; dsimp [r]; omega
  have ht18 : evalInt env M₀ t18 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t18]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t17 (.const 2)) = some (r : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr64_u (by decide) ht17, Option.some.injEq]; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t17 (.const 2)) (.const 7)) =
        some ((r % 8 : ℕ) : ℤ) := by
      rw [evalInt_and64_u hs (evalInt_const env M₀ 7) (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 2 ^ 3 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]; rfl
    change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
  have ht19 : evalInt env M₀ t19 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t19]
    rw [evalInt_or64_u (evalInt_const env M₀ 0) ht18 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.zero_or]
  have or_zero : ∀ {a : SymTerm} {v : ℕ}, v < 2 ^ 32 → evalInt env M₀ a = some (v : ℤ) →
      evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) a (.const 0)) = some (v : ℤ) := by
    intro a v hv ha
    rw [evalInt_or64_u ha (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.or_zero]
  have ht21 : evalInt env M₀ t21 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t21, t20]
    exact or_zero (by omega) (or_zero (by omega) (or_zero (by omega) (or_zero (by omega) ht19)))
  have ht47 : evalInt env M₀ t47 = some ((32 + (r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t47, t46]
    have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) t19 (.const 32)) = some ((32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u ht19 (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (32 : ℤ).toNat = 1 * 2 ^ 5 by rfl]
      have hd := nat_or_disjoint ((r % 8) * 4) 1 5 (by omega)
      rw [hd]; omega
    exact or_zero (by omega) (or_zero (by omega) (or_zero (by omega) h1))
  have ht57 : evalInt env M₀ t57 = some ((((r / 16) % 2) * 32 : ℕ) : ℤ) := by
    dsimp only [t57]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t17 (.const 6)) = some ((r / 16 : ℕ) : ℤ) := by
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr64_u (by decide) ht17, Option.some.injEq]; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t17 (.const 6)) (.const 1)) =
        some (((r / 16) % 2 : ℕ) : ℤ) := by
      rw [evalInt_and64_u hs (evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (1 : ℤ).toNat = 2 ^ 1 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
      rfl
    change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
  have ht59 : evalInt env M₀ t59 = some ((64 + ((r / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t59, t58]
    have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) t19 t57) = some ((((r / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u ht19 ht57 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hd := nat_or_disjoint ((r % 8) * 4) ((r / 16) % 2) 5 (by omega)
      exact_mod_cast hd
    have h2 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) t19 t57) (.const 64)) =
        some ((64 + ((r / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u h1 (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (64 : ℤ).toNat = 1 * 2 ^ 6 by rfl]
      have hd := nat_or_disjoint (((r / 16) % 2) * 32 + (r % 8) * 4) 1 6 (by omega)
      rw [hd]; omega
    exact or_zero (by omega) (or_zero (by omega) h2)
  exact ⟨ht16, ht21, ht47, ht59⟩

private theorem eval_sqrsum_inv_odd {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {m : ℕ}
    (hm : m < 2 ^ 31) (hr8 : 8 ≤ m % 64) (ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ)) :
    let r := m % 64
    evalInt env M₀ t31 = some ((m / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t36 = some (((r % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t52 = some ((32 + (r % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t65 = some ((64 + (((r - 8) / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
  intro r
  have hm8 : 8 ≤ m := by omega
  have ht15 : evalInt env M₀ t15 = some ((m * 4 : ℕ) : ℤ) := by
    dsimp only [t15]; rw [evalInt_mulLo64 ho1 (evalInt_const env M₀ 4), Option.some.injEq]; omega
  have ht30 : evalInt env M₀ t30 = some (((m - 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t30]; rw [evalInt_add64 (evalInt_const env M₀ (-32)) ht15, Option.some.injEq]; omega
  have ht31 : evalInt env M₀ t31 = some ((m / 64 : ℕ) : ℤ) := by
    dsimp only [t31]; rw [evalInt_div_u64 ht30 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht32 : evalInt env M₀ t32 = some (((r - 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t32]; rw [evalInt_rem_u64 ht30 (by omega) (by decide) (by decide), Option.some.injEq]; dsimp [r]; omega
  have ht33 : evalInt env M₀ t33 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t33]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t32 (.const 2)) = some ((r - 8 : ℕ) : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr64_u (by decide) ht32, Option.some.injEq]; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t32 (.const 2)) (.const 7)) =
        some ((r % 8 : ℕ) : ℤ) := by
      rw [evalInt_and64_u hs (evalInt_const env M₀ 7) (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 2 ^ 3 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
      omega
    change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
  have ht34 : evalInt env M₀ t34 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t34]
    rw [evalInt_or64_u (evalInt_const env M₀ 0) ht33 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.zero_or]
  have or_zero : ∀ {a : SymTerm} {v : ℕ}, v < 2 ^ 32 → evalInt env M₀ a = some (v : ℤ) →
      evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) a (.const 0)) = some (v : ℤ) := by
    intro a v hv ha
    rw [evalInt_or64_u ha (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.or_zero]
  have ht36 : evalInt env M₀ t36 = some (((r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t36, t35]
    exact or_zero (by omega) (or_zero (by omega) (or_zero (by omega) (or_zero (by omega) ht34)))
  have ht52 : evalInt env M₀ t52 = some ((32 + (r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t52, t51]
    have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) t34 (.const 32)) = some ((32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u ht34 (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (32 : ℤ).toNat = 1 * 2 ^ 5 by rfl]
      have hd := nat_or_disjoint ((r % 8) * 4) 1 5 (by omega)
      rw [hd]; omega
    exact or_zero (by omega) (or_zero (by omega) (or_zero (by omega) h1))
  have ht63 : evalInt env M₀ t63 = some (((((r - 8) / 16) % 2) * 32 : ℕ) : ℤ) := by
    dsimp only [t63]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t32 (.const 6)) = some (((r - 8) / 16 : ℕ) : ℤ) := by
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr64_u (by decide) ht32, Option.some.injEq]; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t32 (.const 6)) (.const 1)) =
        some ((((r - 8) / 16) % 2 : ℕ) : ℤ) := by
      rw [evalInt_and64_u hs (evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (1 : ℤ).toNat = 2 ^ 1 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
      rfl
    change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
  have ht65 : evalInt env M₀ t65 = some ((64 + (((r - 8) / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [t65, t64]
    have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) t34 t63) =
        some (((((r - 8) / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u ht34 ht63 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hd := nat_or_disjoint ((r % 8) * 4) (((r - 8) / 16) % 2) 5 (by omega)
      exact_mod_cast hd
    have h2 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) t34 t63) (.const 64)) =
        some ((64 + (((r - 8) / 16) % 2) * 32 + (r % 8) * 4 : ℕ) : ℤ) := by
      rw [evalInt_or64_u h1 (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (64 : ℤ).toNat = 1 * 2 ^ 6 by rfl]
      have hd := nat_or_disjoint (((((r - 8) / 16) % 2) * 32 + (r % 8) * 4)) 1 6 (by omega)
      rw [hd]; omega
    exact or_zero (by omega) (or_zero (by omega) h2)
  exact ⟨ht31, ht36, ht52, ht65⟩

theorem elements_written : summary.BoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview e
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hS := F.hS; have hN := F.hN; have hM_lt := F.hM_lt
  cases k with
  | zero =>
    -- View 0: output.d[s, m, n] covered by Write 8 (`site 1828`, TMA)
    cases hview
    let es := e.1; let em := e.2.1; let en := e.2.2.1
    have hes0 : (es : ℕ) = 0 := by omega
    have hm_lt : (em : ℕ) < sz.M := em.isLt
    have hn_lt : (en : ℕ) < 24 := by omega
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, _, hM_le, _⟩ := F.hmd hMpos
    let m : ℕ := em.val
    let n : ℕ := en.val
    let cid : Dim3 := ⟨m / 64, 0, 0⟩
    let box : ℕ := (m % 64) * 32 + n
    have htoInts : e.toInts = [0, (m : ℤ), (n : ℤ)] := by
      rcases e with ⟨es', em', en', ⟨⟩⟩
      change [((es' : ℕ) : ℤ), ((em' : ℕ) : ℤ), ((en' : ℕ) : ℤ)] = _
      simp only [List.cons.injEq, Nat.cast_inj, and_true, m, em, n, en]; omega
    have hgrid : InGrid L summary.ntid cid 0 := by
      rw [summary_ntid]
      refine ⟨?_, ?_, ?_, by decide⟩
      · dsimp [cid]; rw [F.hgx]; omega
      · dsimp [cid]; rw [F.hgy]; decide
      · dsimp [cid]; rw [F.hgz]; decide
    refine ⟨summary.writes[8]'(by decide), List.getElem_mem _, rfl, cid, 0, 0, box, ?_, hgrid, rfl, ?_, ?_, ?_, ?_⟩
    · rw [htoInts]
      dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
      unfold WriteEventSummary.boxWriterAt
      set env := withCutVal cuts (atIndices (launchEnv L) [0, (m : ℤ), (n : ℤ)])
      have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ) := rfl
      have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (n : ℤ) := rfl
      have ht78 : evalInt env M₀ t78 = some (m : ℤ) := evalInt_cvt_u32_u64 ho1 (by omega) (by omega)
      have ht79 : evalInt env M₀ t79 = some (n : ℤ) := evalInt_cvt_u32_u64 ho2 (by omega) (by omega)
      have hcta : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t78 (.const 64)) = some ((m / 64 : ℕ) : ℤ) := by
        rw [evalInt_div_u64 ht78 (by omega) (by omega) (by decide)]; norm_cast
      have ht81 : evalInt env M₀ t81 = some ((m % 64 : ℕ) : ℤ) := by
        dsimp only [t81]; rw [evalInt_rem_u64 ht78 (by omega) (by decide) (by decide)]; norm_cast
      have ht80 : evalInt env M₀ t80 = some (n : ℤ) := by
        dsimp only [t80]
        have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t79 (.const 0)) = some (n : ℤ) := by
          rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht79, Option.some.injEq]; omega
        have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t79 (.const 0)) (.const 31)) = some (n : ℤ) := by
          rw [evalInt_and64_u hs (evalInt_const env M₀ 31) (by omega) (by omega) (by decide) (by decide)]
          simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 2 ^ 5 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]; omega
        change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (0 : ℕ))) = _
        rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
      have ht82 : evalInt env M₀ t82 = some (((m % 64) * 32 : ℕ) : ℤ) := by
        dsimp only [t82]
        have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t81 (.const 0)) = some ((m % 64 : ℕ) : ℤ) := by
          rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht81, Option.some.injEq]; omega
        have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t81 (.const 0)) (.const 63)) = some ((m % 64 : ℕ) : ℤ) := by
          rw [evalInt_and64_u hs (evalInt_const env M₀ 63) (by omega) (by omega) (by decide) (by decide)]
          simp only [Int.toNat_natCast, show (63 : ℤ).toNat = 2 ^ 6 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]; omega
        change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
        rw [evalInt_shl64 (by decide) ha, Option.some.injEq]; omega
      have ht83 : evalInt env M₀ t83 = some (box : ℤ) := by
        dsimp only [t83]
        have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) t80) = some (n : ℤ) := by
          rw [evalInt_or64_u (evalInt_const env M₀ 0) ht80 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
          simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.zero_or]
        have h2 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) t80) t82) = some (box : ℤ) := by
          rw [evalInt_or64_u h1 ht82 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
          simp only [Int.toNat_natCast]
          have hd := nat_or_disjoint n (m % 64) 5 (by omega)
          exact_mod_cast hd
        rw [evalInt_or64_u h2 (evalInt_const env M₀ 0) (by omega) (by dsimp [box]; omega) (by decide) (by decide), Option.some.injEq]
        simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl, Nat.or_zero]
      have hy : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := rfl
      have hz : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := rfl
      simp [List.lookup, hcta, ht83, evalInt_const, cid, hy, hz, Int.toNat_natCast]
      omega
    · change box < 2048; dsimp [box, n]; omega
    · have hbox_lt : box < 2048 := by dsimp [box]; omega
      obtain ⟨ht69, ht72, _, _⟩ := eval_tma_d_coords (cuts := cuts) F hgrid hbox_lt
      have hn_eq : box % 32 = n := by dsimp [box]; omega
      have hm_eq : cid.x * 64 + box / 32 = m := by dsimp [cid, box]; omega
      rw [hn_eq] at ht69; rw [hm_eq] at ht72
      dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
      set env := cutIterBoxEnv cuts L cid 0 none 0 (some 2048) box
      have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t69 (.const 0)) = some 1 := by
        rw [evalInt_setp_s ht69 (evalInt_const env M₀ 0),
          toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (by decide) (by decide)]; simp [Cmp.eval]
      have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t69 (.var (.tmapDim 320 0))) = some 1 := by
        rw [evalInt_setp_u ht69 hdim0]; simp [Cmp.eval, show (n : ℤ) < 24 by omega]
      have h12 : evalInt env M₀ t70 = some 1 := by dsimp only [t70]; rw [evalInt_pbin_and h1 h2]; rfl
      have h3 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t72 (.const 0)) = some 1 := by
        rw [evalInt_setp_s ht72 (evalInt_const env M₀ 0),
          toSigned_eq_self (by omega) (by simp [Width.bits]; dsimp [m]; omega),
          toSigned_eq_self (by decide) (by decide)]; simp [Cmp.eval]
      have h4 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t72 (.var (.tmapDim 320 1))) = some 1 := by
        rw [evalInt_setp_u ht72 hdim1]; simp [Cmp.eval, show (m : ℤ) < sz.M by omega]
      have h34 : evalInt env M₀ t73 = some 1 := by dsimp only [t73]; rw [evalInt_pbin_and h3 h4]; rfl
      exact (holdsIn_pbin_and_iff h12 h34).mpr ⟨rfl, rfl⟩
    · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
    · have hbox_lt : box < 2048 := by dsimp [box]; omega
      obtain ⟨_, _, ht74, ht75_of⟩ := eval_tma_d_coords (cuts := cuts) F hgrid hbox_lt
      have hn_eq : box % 32 = n := by dsimp [box]; omega
      have hm_eq : cid.x * 64 + box / 32 = m := by dsimp [cid, box]; omega
      rw [hn_eq] at ht74; rw [hm_eq] at ht75_of
      have ht75 := ht75_of (by dsimp [m]; omega)
      dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [htoInts]; simp [ViewElem.indicesAt, evalInt_const, ht74, ht75, runPos, bumpLast]
  | succ k' =>
    cases k' with
    | zero =>
      -- View 1: output.sqr_sum[s, m] covered by Writes 0..7 partitioned by `r = m % 64`
      cases hview
      let es := e.1; let em := e.2.1
      have hes0 : (es : ℕ) = 0 := by omega
      let m : ℕ := em.val
      have hm_lt : m < sz.M := em.isLt
      have hMpos : sz.M > 0 := by omega
      obtain ⟨_, _, _, _, _, _, hM_le, _⟩ := F.hmd hMpos
      have hm31 : m < 2 ^ 31 := by omega
      let r : ℕ := m % 64
      let cid : Dim3 := ⟨m / 64, 0, 0⟩
      let tid : ℕ := (r / 16) * 32 + (r % 8) * 4
      have htoInts : e.toInts = [0, (m : ℤ)] := by
        rcases e with ⟨es', em', ⟨⟩⟩
        change [((es' : ℕ) : ℤ), ((em' : ℕ) : ℤ)] = _
        simp only [List.cons.injEq, Nat.cast_inj, and_true, m, em]; omega
      have hgrid : InGrid L summary.ntid cid tid := by
        rw [summary_ntid]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [cid]; rw [F.hgx]; omega
        · dsimp [cid]; rw [F.hgy]; decide
        · dsimp [cid]; rw [F.hgz]; decide
        · dsimp [tid, r]; omega
      have htid_div : tid / 32 = r / 16 := by dsimp [tid, r]; omega
      have htid_mod : tid % 32 = (r % 8) * 4 := by dsimp [tid, r]; omega
      have htid_m4 : tid % 4 = 0 := by dsimp [tid, r]; omega
      have hm0_even : r % 16 < 8 → cid.x * 64 + (tid / 32) * 16 + (tid % 32) / 4 = m := by
        intro h; dsimp [cid, r] at *; omega
      have hm0_odd : 8 ≤ r % 16 → cid.x * 64 + (tid / 32) * 16 + (tid % 32) / 4 + 8 = m := by
        intro h; dsimp [cid, r] at *; omega
      have hy : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := rfl
      have hz : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := rfl
      obtain ⟨_, _, ht14, ht29, ht6, ht26, ht7, ht27, ht9, ht44, ht45, ht56⟩ := eval_sqrsum_common (cuts := cuts) F hgrid
      set tenv := cutIterBoxEnv cuts L cid tid none 0 none 0
      set wenv := withCutVal cuts (atIndices (launchEnv L) [0, (m : ℤ)])
      have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (m : ℤ) := rfl
      by_cases hr16 : r < 16
      · by_cases hr8 : r < 8
        · -- Write 0 (`r ∈ 0..7`, warp 0)
          obtain ⟨ht16, ht21, _, _⟩ := eval_sqrsum_inv_even (env := wenv) (M₀ := M₀) hm31 ho1
          have htid_eq : (r % 8) * 4 = tid := by dsimp [tid]; omega
          refine ⟨summary.writes[0]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
          · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
            simp [List.lookup, wenv, ht16, ht21, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_zero]
            have h1 : evalInt tenv M₀ t7 = some 1 := by rw [ht7, hm0_even (by omega)]; simp [htid_m4, hm_lt]
            have h2 : evalInt tenv M₀ t9 = some 1 := by rw [ht9]; simp [show tid / 32 = 0 by omega]
            exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_zero]; rw [htoInts]
            rw [hm0_even (by omega)] at ht14; dsimp only [tenv] at ht14; simp [ViewElem.indicesAt, evalInt_const, ht14, runPos, bumpLast]
        · -- Write 1 (`r ∈ 8..15`, warp 0)
          obtain ⟨ht31, ht36, _, _⟩ := eval_sqrsum_inv_odd (env := wenv) (M₀ := M₀) hm31 (by dsimp [r] at *; omega) ho1
          have htid_eq : (r % 8) * 4 = tid := by dsimp [tid]; omega
          refine ⟨summary.writes[1]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
          · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
            simp [List.lookup, wenv, ht31, ht36, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
            have h1 : evalInt tenv M₀ t27 = some 1 := by rw [ht27, hm0_odd (by omega)]; simp [htid_m4, hm_lt]
            have h2 : evalInt tenv M₀ t9 = some 1 := by rw [ht9]; simp [show tid / 32 = 0 by omega]
            exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
          · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
            rw [hm0_odd (by omega)] at ht29; dsimp only [tenv] at ht29; simp [ViewElem.indicesAt, evalInt_const, ht29, runPos, bumpLast]
      · by_cases hr32 : r < 32
        · by_cases hr24 : r < 24
          · by_cases hreq16 : r = 16
            · -- Write 2 (`r = 16`, warp 1 lane 0, `tid = 32`)
              obtain ⟨ht16, _, _, _⟩ := eval_sqrsum_inv_even (env := wenv) (M₀ := M₀) hm31 ho1
              have htid32 : tid = 32 := by dsimp [tid]; omega
              refine ⟨summary.writes[2]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
              · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
                simp [List.lookup, wenv, ht16, evalInt_const, cid, hy, hz, Int.toNat_natCast, htid32]; omega
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
                have h1 : evalInt tenv M₀ t6 = some 1 := by rw [ht6, hm0_even (by omega)]; simp [hm_lt]
                have h2 : evalInt tenv M₀ t44 = some 1 := by rw [ht44]; simp [show tid / 32 = 1 by omega, show tid % 32 = 0 by omega]
                exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
                rw [hm0_even (by omega)] at ht14; dsimp only [tenv] at ht14; simp [ViewElem.indicesAt, evalInt_const, ht14, runPos, bumpLast]
            · -- Write 4 (`r ∈ 17..23`, warp 1 lanes 4..28)
              obtain ⟨ht16, _, ht47, _⟩ := eval_sqrsum_inv_even (env := wenv) (M₀ := M₀) hm31 ho1
              have htid_eq : 32 + (r % 8) * 4 = tid := by dsimp [tid]; omega
              refine ⟨summary.writes[4]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
              · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
                simp [List.lookup, wenv, ht16, ht47, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
                have h1 : evalInt tenv M₀ t7 = some 1 := by rw [ht7, hm0_even (by omega)]; simp [htid_m4, hm_lt]
                have h2 : evalInt tenv M₀ t45 = some 1 := by rw [ht45]; simp [show tid / 32 = 1 by omega, show tid % 32 ≠ 0 by omega]
                exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
                rw [hm0_even (by omega)] at ht14; dsimp only [tenv] at ht14; simp [ViewElem.indicesAt, evalInt_const, ht14, runPos, bumpLast]
          · by_cases hreq24 : r = 24
            · -- Write 3 (`r = 24`, warp 1 lane 0, `tid = 32`)
              obtain ⟨ht31, _, _, _⟩ := eval_sqrsum_inv_odd (env := wenv) (M₀ := M₀) hm31 (by dsimp [r] at *; omega) ho1
              have htid32 : tid = 32 := by dsimp [tid]; omega
              refine ⟨summary.writes[3]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
              · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
                simp [List.lookup, wenv, ht31, evalInt_const, cid, hy, hz, Int.toNat_natCast, htid32]; omega
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
                have h1 : evalInt tenv M₀ t26 = some 1 := by rw [ht26, hm0_odd (by omega)]; simp [hm_lt]
                have h2 : evalInt tenv M₀ t44 = some 1 := by rw [ht44]; simp [show tid / 32 = 1 by omega, show tid % 32 = 0 by omega]
                exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
                rw [hm0_odd (by omega)] at ht29; dsimp only [tenv] at ht29; simp [ViewElem.indicesAt, evalInt_const, ht29, runPos, bumpLast]
            · -- Write 5 (`r ∈ 25..31`, warp 1 lanes 4..28)
              obtain ⟨ht31, _, ht52, _⟩ := eval_sqrsum_inv_odd (env := wenv) (M₀ := M₀) hm31 (by dsimp [r] at *; omega) ho1
              have htid_eq : 32 + (r % 8) * 4 = tid := by dsimp [tid]; omega
              refine ⟨summary.writes[5]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
              · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
                simp [List.lookup, wenv, ht31, ht52, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
                have h1 : evalInt tenv M₀ t27 = some 1 := by rw [ht27, hm0_odd (by omega)]; simp [htid_m4, hm_lt]
                have h2 : evalInt tenv M₀ t45 = some 1 := by rw [ht45]; simp [show tid / 32 = 1 by omega, show tid % 32 ≠ 0 by omega]
                exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
              · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
                rw [hm0_odd (by omega)] at ht29; dsimp only [tenv] at ht29; simp [ViewElem.indicesAt, evalInt_const, ht29, runPos, bumpLast]
        · by_cases hm8 : r % 16 < 8
          · -- Write 6 (`r ∈ 32..39 ∪ 48..55`, warps 2..3)
            obtain ⟨ht16, _, _, ht59⟩ := eval_sqrsum_inv_even (env := wenv) (M₀ := M₀) hm31 ho1
            have htid_eq : 64 + ((r / 16) % 2) * 32 + (r % 8) * 4 = tid := by dsimp [tid, r] at *; omega
            refine ⟨summary.writes[6]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
            · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
              simp [List.lookup, wenv, ht16, ht59, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
              have h1 : evalInt tenv M₀ t7 = some 1 := by rw [ht7, hm0_even hm8]; simp [htid_m4, hm_lt]
              have h2 : evalInt tenv M₀ t56 = some 1 := by rw [ht56]; simp [show tid / 32 = 2 ∨ tid / 32 = 3 by dsimp [r] at *; omega]
              exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
              rw [hm0_even hm8] at ht14; dsimp only [tenv] at ht14; simp [ViewElem.indicesAt, evalInt_const, ht14, runPos, bumpLast]
          · -- Write 7 (`r ∈ 40..47 ∪ 56..63`, warps 2..3)
            obtain ⟨ht31, _, _, ht65⟩ := eval_sqrsum_inv_odd (env := wenv) (M₀ := M₀) hm31 (by dsimp [r] at *; omega) ho1
            have htid_eq : 64 + (((r - 8) / 16) % 2) * 32 + (r % 8) * 4 = tid := by dsimp [tid, r] at *; omega
            refine ⟨summary.writes[7]'(by decide), List.getElem_mem _, rfl, cid, tid, 0, 0, ?_, hgrid, rfl, rfl, ?_, ?_, ?_⟩
            · rw [htoInts]; dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; unfold WriteEventSummary.boxWriterAt
              simp [List.lookup, wenv, ht31, ht65, cid, hy, hz, Int.toNat_natCast, htid_eq]; omega
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]
              have h1 : evalInt tenv M₀ t27 = some 1 := by rw [ht27, hm0_odd (by omega)]; simp [htid_m4, hm_lt]
              have h2 : evalInt tenv M₀ t56 = some 1 := by rw [ht56]; simp [show tid / 32 = 2 ∨ tid / 32 = 3 by dsimp [r] at *; omega]
              exact (holdsIn_pbin_and_iff h1 h2).mpr ⟨rfl, rfl⟩
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]; simp [runPos]
            · dsimp only [summary, GetElem.getElem, List.getElem_cons_succ, List.getElem_cons_zero]; rw [htoInts]
              rw [hm0_odd (by omega)] at ht29; dsimp only [tenv] at ht29; simp [ViewElem.indicesAt, evalInt_const, ht29, runPos, bumpLast]
    | succ k'' => cases hview

/-! ## 4. TMA Read Events (`read_events_land`, 12 reads across K-loop `site 110`, 16 iterations) -/

private def kLoop : LoopSummary :=
  { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 110, entry := SymTerm.const 1 }

private theorem eval_read_k_base {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter : Nat}
    (hiter : iter < 16) (hit : evalInt env M₀ (.var (.iter 0)) = some iter) :
    evalInt env M₀ t86 = some ((iter * 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t108 = some ((iter * 256 + 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t119 = some ((iter * 256 + 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t130 = some ((iter * 256 + 224 : ℕ) : ℤ) ∧
    evalInt env M₀ t131 = some ((iter * 256 + 192 : ℕ) : ℤ) ∧
    evalInt env M₀ t96 = some ((iter * 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t112 = some ((iter * 256 + 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t123 = some ((iter * 256 + 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t135 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
  have ht86 : evalInt env M₀ t86 = some ((iter * 256 : ℕ) : ℤ) := by
    dsimp only [t86]; rw [evalInt_mulLo32 hit (evalInt_const env M₀ 256), Option.some.injEq]; omega
  have ht108 : evalInt env M₀ t108 = some ((iter * 256 + 64 : ℕ) : ℤ) := by
    dsimp only [t108]; rw [evalInt_add32 ht86 (evalInt_const env M₀ 64), Option.some.injEq]; omega
  have ht119 : evalInt env M₀ t119 = some ((iter * 256 + 128 : ℕ) : ℤ) := by
    dsimp only [t119]; rw [evalInt_add32 ht86 (evalInt_const env M₀ 128), Option.some.injEq]; omega
  have ht130 : evalInt env M₀ t130 = some ((iter * 256 + 224 : ℕ) : ℤ) := by
    dsimp only [t130]; rw [evalInt_add32 (evalInt_const env M₀ 224) ht86, Option.some.injEq]; omega
  have ht131 : evalInt env M₀ t131 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
    dsimp only [t131]; rw [evalInt_add32 ht130 (evalInt_const env M₀ 4294967264), Option.some.injEq]; omega
  have ht96 : evalInt env M₀ t96 = some ((iter * 256 : ℕ) : ℤ) := by
    dsimp only [t96]
    have hc := evalInt_cvt_s32_s64_of_lt hit (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 256), Option.some.injEq]; omega
  have ht112 : evalInt env M₀ t112 = some ((iter * 256 + 64 : ℕ) : ℤ) := by
    dsimp only [t112]; rw [evalInt_add64 (evalInt_const env M₀ 64) ht96, Option.some.injEq]; omega
  have ht123 : evalInt env M₀ t123 = some ((iter * 256 + 128 : ℕ) : ℤ) := by
    dsimp only [t123]; rw [evalInt_add64 (evalInt_const env M₀ 128) ht96, Option.some.injEq]; omega
  have ht135 : evalInt env M₀ t135 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
    dsimp only [t135]; rw [evalInt_add64 (evalInt_const env M₀ 192) ht96, Option.some.injEq]; omega
  exact ⟨ht86, ht108, ht119, ht130, ht131, ht96, ht112, ht123, ht135⟩

private theorem read_a_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter box : Nat}
    (hg : InGrid L summary.ntid cid t) (hiter : iter < 16) (hbox : box < 4096)
    {kTerm kIdxTerm : SymTerm} {kOff : ℕ} (hkOff : kOff + 64 ≤ 256)
    (hk_eval : evalInt (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box) M₀ kTerm = some ((iter * 256 + kOff + box % 64 : ℕ) : ℤ))
    (hki_eval : evalInt (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box) M₀ kIdxTerm = some ((iter * 256 + kOff + box % 64 : ℕ) : ℤ))
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box) M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) kTerm (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) kTerm (.var (.tmapDim 64 0)))) t92))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) kTerm) (SymTerm.const 2))) t94
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[0]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [t95, kIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ j : ℕ, j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have hMpos : sz.M > 0 := by omega
  obtain ⟨ma, hma, _, hma_dims, _, hbase, hM_le, sa, hsa, _, hsa_lt⟩ := F.hma hMpos
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t2]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e, Option.some.injEq]; omega
  have ht90 : evalInt env M₀ t90 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t90]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) = some ((box / 64 : ℕ) : ℤ) := by
      rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
    rw [evalInt_rem_u32 hd (by omega) (by decide) (by decide), Option.some.injEq]; omega
  have ht91 : evalInt env M₀ t91 = some ((cid.x * 64 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t91]; rw [evalInt_add32 ht2 ht90, Option.some.injEq]; omega
  have hdim0 : evalInt env M₀ (.var (.tmapDim 64 0)) = some 4096 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
  have he_kge := evalInt_setp_s (c := .ge) (w := .w32) hk_eval (evalInt_const env M₀ 0)
  have he_klt := evalInt_setp_u (c := .lt) (w := .w32) hk_eval hdim0
  have he_k := evalInt_pbin_and he_kge he_klt
  have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht91 (evalInt_const env M₀ 0)
  have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht91 hdim1
  have he_m := evalInt_pbin_and he_mge he_mlt
  have hgd1 := (holdsIn_pbin_and_iff he_k he_m).mp hgd
  have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
  have hm_lt : cid.x * 64 + box / 64 < sz.M := by
    have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  have ht95 : evalInt env M₀ t95 = some ((cid.x * 64 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t95]
    have hcx64 := evalInt_cvt_s32_s64_of_lt hcx_e (by omega) (by omega)
    have hcm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)) = some ((cid.x * 64 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcx64 (evalInt_const _ _ _), Option.some.injEq]; omega
    have hc90 := evalInt_cvt_s32_s64_of_lt ht90 (by omega) (by omega)
    rw [evalInt_add64 hcm hc90, Option.some.injEq]; omega
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [((cid.x * 64 + box / 64 : ℕ) : ℤ), ((iter * 256 + kOff + box % 64 : ℕ) : ℤ)], ?_, ?_⟩
  · dsimp only [env] at ht95 ⊢; simp [ViewElem.indicesAt, ht95, hki_eval]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma]
  have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hsa]
  have haddr : evalInt env M₀ addr =
      some (((ma.base : ℤ) + (((cid.x * 64 + box / 64 : ℕ) : ℤ) * (sa / 2 : ℕ) + (iter * 256 + kOff + box % 64 : ℕ)) * 2) % 2 ^ 64) := by
    dsimp only [addr, t94]
    have hkc := evalInt_cvt_s32_s64_of_lt hk_eval (by omega) (by omega)
    have hkm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) kTerm) (.const 2)) =
        some (((iter * 256 + kOff + box % 64 : ℕ) : ℤ) * 2) := by
      rw [evalInt_mulLo64 hkc (evalInt_const _ _ _), Option.some.injEq]; omega
    have hb1 := evalInt_add64 (bas := .u) hbase_e hkm
    have hmc := evalInt_cvt_s32_s64_of_lt ht91 (by omega) (by omega)
    have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) = some ((sa / 2 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
    have hsm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2)) =
        some (((sa / 2 : ℕ) : ℤ) * 2) := by
      rw [evalInt_mulLo64 hsd (evalInt_const _ _ _), Option.some.injEq]; omega
    have hms := evalInt_mulLo64 (bas := .u) hmc hsm
    rw [evalInt_add64 hb1 hms, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  refine ⟨_, haddr, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hK := F.hK
  refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨em, ek, ⟨⟩⟩
  change [((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hem, hek⟩ := he
  refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hma, hsa, hem, hek]

private theorem read_b_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter box : Nat}
    (hiter : iter < 16) (hbox : box < 1024)
    {kTerm kIdxTerm : SymTerm} {kOff : ℕ} (hkOff : kOff + 32 ≤ 256)
    (hk_eval : evalInt (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box) M₀ kTerm = some ((iter * 256 + kOff + box % 32 : ℕ) : ℤ))
    (hki_eval : evalInt (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box) M₀ kIdxTerm = some ((iter * 256 + kOff + box % 32 : ℕ) : ℤ))
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box) M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) kTerm (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) kTerm (.var (.tmapDim 192 0)))) t101))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) kTerm) (SymTerm.const 4))) t104
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [t103, kIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ j : ℕ, j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  obtain ⟨mb, hmb, _, hmb_dims, _, hbase, sb, hsb, _, hsb_lt⟩ := F.hmb
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht71 : evalInt env M₀ t71 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t71]; rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
  have ht100 : evalInt env M₀ t100 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t100]; rw [evalInt_rem_u32 ht71 (by omega) (by decide) (by decide), Option.some.injEq]; omega
  have ht103 : evalInt env M₀ t103 = some ((box / 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht100 (by omega) (by omega)
  have hdim0 : evalInt env M₀ (.var (.tmapDim 192 0)) = some 4096 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 192 1)) = some 24 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims]
  have he_kge := evalInt_setp_s (c := .ge) (w := .w32) hk_eval (evalInt_const env M₀ 0)
  have he_klt := evalInt_setp_u (c := .lt) (w := .w32) hk_eval hdim0
  have he_k := evalInt_pbin_and he_kge he_klt
  have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht100 (evalInt_const env M₀ 0)
  have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht100 hdim1
  have he_n := evalInt_pbin_and he_nge he_nlt
  have hgd1 := (holdsIn_pbin_and_iff he_k he_n).mp hgd
  have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.2)
  have hn_lt : box / 32 < 24 := by
    have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [((box / 32 : ℕ) : ℤ), ((iter * 256 + kOff + box % 32 : ℕ) : ℤ)], ?_, ?_⟩
  · dsimp only [env] at ht103 ⊢; simp [ViewElem.indicesAt, ht103, hki_eval]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb]
  have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
  have haddr : evalInt env M₀ addr =
      some (((mb.base : ℤ) + (((box / 32 : ℕ) : ℤ) * (sb / 4 : ℕ) + (iter * 256 + kOff + box % 32 : ℕ)) * 4) % 2 ^ 64) := by
    dsimp only [addr, t104]
    have hkc := evalInt_cvt_s32_s64_of_lt hk_eval (by omega) (by omega)
    have hkm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) kTerm) (.const 4)) =
        some (((iter * 256 + kOff + box % 32 : ℕ) : ℤ) * 4) := by
      rw [evalInt_mulLo64 hkc (evalInt_const _ _ _), Option.some.injEq]; omega
    have hb1 := evalInt_add64 (bas := .u) hbase_e hkm
    have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 4)) = some ((sb / 4 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
    have hsm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 4)) (.const 4)) =
        some (((sb / 4 : ℕ) : ℤ) * 4) := by
      rw [evalInt_mulLo64 hsd (evalInt_const _ _ _), Option.some.injEq]; omega
    have hns := evalInt_mulLo64 (bas := .u) ht103 hsm
    rw [evalInt_add64 hb1 hns, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  refine ⟨_, haddr, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hN := F.hN; have hK := F.hK
  refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨en, ek, ⟨⟩⟩
  change [((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hen, hek⟩ := he
  refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_2" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmb, hsb, hen, hek]

theorem read_events_land : summary.BoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Read 0 (A, kOff = 0)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box
    obtain ⟨ht86, _, _, _, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht87 : evalInt env M₀ t87 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t87]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht88 : evalInt env M₀ t88 = some ((iter * 256 + 0 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t88]; rw [evalInt_add32 ht86 ht87, Option.some.injEq]; omega
    have ht97 : evalInt env M₀ t97 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht87 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t96 t97) = some ((iter * 256 + 0 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht96 ht97, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 0) (by decide) ht88 hki hgd hlay
  · -- Read 1 (B, kOff = 0)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨ht86, _, _, _, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht98 : evalInt env M₀ t98 = some ((iter * 256 + 0 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t98]; rw [evalInt_add32 ht86 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t96 t74) = some ((iter * 256 + 0 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht96 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 0) (by decide) ht98 hki hgd hlay
  · -- Read 2 (B, kOff = 32)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨ht86, _, _, _, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht105 : evalInt env M₀ t105 = some ((iter * 256 + 32 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t105]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t86 (.const 32)) = some ((iter * 256 + 32 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht86 (evalInt_const env M₀ 32), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t96) t74) =
        some ((iter * 256 + 32 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t96) = some ((iter * 256 + 32 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 32) ht96, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 32) (by decide) ht105 hki hgd hlay
  · -- Read 3 (A, kOff = 64)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box
    obtain ⟨_, ht108, _, _, _, _, ht112, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht87 : evalInt env M₀ t87 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t87]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht109 : evalInt env M₀ t109 = some ((iter * 256 + 64 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t109]; rw [evalInt_add32 ht108 ht87, Option.some.injEq]; omega
    have ht97 : evalInt env M₀ t97 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht87 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t112 t97) = some ((iter * 256 + 64 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht112 ht97, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 64) (by decide) ht109 hki hgd hlay
  · -- Read 4 (B, kOff = 64)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨_, ht108, _, _, _, _, ht112, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht113 : evalInt env M₀ t113 = some ((iter * 256 + 64 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t113]; rw [evalInt_add32 ht108 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t112 t74) = some ((iter * 256 + 64 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht112 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 64) (by decide) ht113 hki hgd hlay
  · -- Read 5 (B, kOff = 96)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨ht86, _, _, _, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht116 : evalInt env M₀ t116 = some ((iter * 256 + 96 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t116]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t86 (.const 96)) = some ((iter * 256 + 96 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht86 (evalInt_const env M₀ 96), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 96) t96) t74) =
        some ((iter * 256 + 96 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 96) t96) = some ((iter * 256 + 96 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 96) ht96, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 96) (by decide) ht116 hki hgd hlay
  · -- Read 6 (A, kOff = 128)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box
    obtain ⟨_, _, ht119, _, _, _, _, ht123, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht87 : evalInt env M₀ t87 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t87]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht120 : evalInt env M₀ t120 = some ((iter * 256 + 128 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t120]; rw [evalInt_add32 ht119 ht87, Option.some.injEq]; omega
    have ht97 : evalInt env M₀ t97 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht87 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t123 t97) = some ((iter * 256 + 128 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht123 ht97, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 128) (by decide) ht120 hki hgd hlay
  · -- Read 7 (B, kOff = 128)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨_, _, ht119, _, _, _, _, ht123, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht124 : evalInt env M₀ t124 = some ((iter * 256 + 128 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t124]; rw [evalInt_add32 ht119 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t123 t74) = some ((iter * 256 + 128 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht123 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 128) (by decide) ht124 hki hgd hlay
  · -- Read 8 (B, kOff = 160)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨ht86, _, _, _, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht127 : evalInt env M₀ t127 = some ((iter * 256 + 160 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t127]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t86 (.const 160)) = some ((iter * 256 + 160 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht86 (evalInt_const env M₀ 160), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 160) t96) t74) =
        some ((iter * 256 + 160 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 160) t96) = some ((iter * 256 + 160 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 160) ht96, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 160) (by decide) ht127 hki hgd hlay
  · -- Read 9 (A, kOff = 192)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 4096) box
    obtain ⟨_, _, _, _, ht131, _, _, _, ht135⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht87 : evalInt env M₀ t87 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t87]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht132 : evalInt env M₀ t132 = some ((iter * 256 + 192 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t132]; rw [evalInt_add32 ht131 ht87, Option.some.injEq]; omega
    have ht97 : evalInt env M₀ t97 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht87 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t135 t97) = some ((iter * 256 + 192 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht135 ht97, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 192) (by decide) ht132 hki hgd hlay
  · -- Read 10 (B, kOff = 192)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨_, _, _, _, ht131, _, _, _, ht135⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht136 : evalInt env M₀ t136 = some ((iter * 256 + 192 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t136]; rw [evalInt_add32 ht131 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t135 t74) = some ((iter * 256 + 192 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht135 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 192) (by decide) ht136 hki hgd hlay
  · -- Read 11 (B, kOff = 224)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some kLoop) iter (some 1024) box
    obtain ⟨_, _, _, ht130, _, ht96, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht69 : evalInt env M₀ t69 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t69]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht139 : evalInt env M₀ t139 = some ((iter * 256 + 224 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t139]; rw [evalInt_add32 ht130 ht69, Option.some.injEq]; omega
    have ht74 : evalInt env M₀ t74 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht69 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 224) t96) t74) =
        some ((iter * 256 + 224 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 224) t96) = some ((iter * 256 + 224 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 224) ht96, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht74, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 224) (by decide) ht139 hki hgd hlay

/-! ## 5. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.BoxAllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.BoxAllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
    view_forms output_places cuts_hold writes_land read_events_land one_writer elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Structural
