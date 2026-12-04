import FA3.FlashAttnBwdSm90.sm90_54aefe98c6.Internal.Structural.Core

/-! Disjointness and output-coverage proofs for `FA-3/FlashAttnBwdSm90` (`54aefe98c6`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«54aefe98c6».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_pre (memSpec (𝕜 := 𝕜)) ?_ ?_
  · intro n₁ n₂ h₁ h₂ _hle
    dsimp [summary] at h₁ h₂
    exact boxOneWriterElems_of_span_one
      (by interval_cases n₁ <;> rfl) (by interval_cases n₂ <;> rfl)
      (by intro hview; interval_cases n₁ <;> interval_cases n₂ <;> first | rfl | (simp [summary] at hview))
  · intro n₁ n₂ h₁ h₂ hle L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts hplaced layout hlay o₁ ho₁ o₂ ho₂
      cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
    change Sizes at sz
    have C := extract_bwd_ctx hL hT hM hSp hpre
    have hwl := hplaced.2.2.2
    by_cases hge2 : 6 ≤ n₂
    · exfalso
      have hnoBuf : o₂.hasBuffer binding params L = false := by
        have hvw : summary.writes[n₂].elem.view = 4 ∨ summary.writes[n₂].elem.view = 3 := by
          have : n₂ = 6 ∨ n₂ = 7 ∨ n₂ = 8 ∨ n₂ = 9 := by dsimp [summary] at h₂; omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [summary]
        dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
        rcases Option.some.inj hlay with rfl
        rcases hvw with hvw | hvw <;> rw [hvw] at ho₂ <;>
          simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_zero, List.getElem?_cons_succ] at ho₂ <;>
          rcases Option.some.inj ho₂ with rfl <;>
          simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance,
            Spec.TensorLayout.of, Spec.TensorLayout.buffer, Spec.TensorLayout.allocation, String.reduceAppend, reduceBindingIsSome]
      exact boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₂)) ho₂ hnoBuf hg' hit₂ hb₂ hg₂ hi₂ hpad₂
    have hlt1 : n₁ < 6 := by omega
    have hlt2 : n₂ < 6 := by omega
    have hmod4 : ∀ {n : ℕ} (hn : n < 6) (hn_len : n < summary.writes.length) {c' t' it' bx' a'},
        InGrid L summary.ntid c' t' →
        LoopSummary.InIteration summary.writes[n].loop (cutThreadEnv cuts L c' t') M₀ it' →
        InBox summary.writes[n].boxElems bx' →
        HoldsIn (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].guard →
        evalInt (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].addr = some a' →
        0 ≤ a' ∧ a' % 4 = paramInt L 64 .w64 % 4 ∧ summary.writes[n].bytes = 4 := by
      intro n hn hn_len c' t' it' bx' a' hgr' hit' hbx' hgd' ha'
      have hbytes : summary.writes[n].bytes = 4 := by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hview0 : summary.writes[n].elem.view = 0 := by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      obtain ⟨_, hl⟩ := hwl summary.writes[n] (List.getElem_mem (by dsimp [summary]; omega)) c' t' hgr'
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
        exact ⟨Int.emod_nonneg _ (by positivity), by omega, hbytes⟩
      · obtain ⟨_, p, wt, hbc, _, hsa, _, _⟩ := hpd 0 hsp'
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hsa
        rcases hbc with ⟨name, hname, base, tar, hsrc, hwt, dims, _, coords, _, hp_eq⟩ | ⟨_, _, _, halloc, _⟩
        · rw [dqAccumView_buffer_eq, Option.some.injEq] at hname; subst hname
          dsimp only [MemSpec.of, memSpec] at hsrc
          have hbase := dq_accum_srcVar C
          rw [hbase, Option.some.injEq] at hsrc; injection hsrc with hb_eq htar_eq; subst hb_eq; subst htar_eq
          simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt; subst hwt
          rw [hsa, hp_eq]; simp only [Width.bytes]
          exact ⟨Int.emod_nonneg _ (by positivity), by omega, hbytes⟩
        · dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs,
            List.head, Spec.TensorLayout.allocation, Spec.TensorLayout.withBuffer,
            Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at halloc
          cases halloc
    obtain ⟨ha1_nn, ha1_m4, hb1_4⟩ := hmod4 hlt1 h₁ hg hit₁ hb₁ hg₁ ha₁
    obtain ⟨ha2_nn, ha2_m4, hb2_4⟩ := hmod4 hlt2 h₂ hg' hit₂ hb₂ hg₂ ha₂
    rw [hb1_4, hb2_4] at hmeet ⊢
    exact ⟨aligned4_overlap_eq ha1_nn ha2_nn ha1_m4 ha2_m4 hmeet, rfl⟩

private theorem tma_box_writer_lo {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {eb ej eg ed : ℤ} (heb : 0 ≤ eb ∧ eb < 2 ^ 16) (hej : 0 ≤ ej ∧ ej < 2 ^ 31)
    (heg : 0 ≤ eg ∧ eg < 2 ^ 16) (hed : 0 ≤ ed ∧ ed < 64) :
    let outEnv := withCutVal cuts (atIndices (launchEnv L) [eb, ej, eg, ed])
    evalInt outEnv M₀ t147 = some eb ∧
    evalInt outEnv M₀ t149 = some (ej / 128) ∧
    evalInt outEnv M₀ t150 = some eg ∧
    evalInt outEnv M₀ t155 = some (ej % 128 * 64 + ed) := by
  intro outEnv
  have ho0 : evalInt outEnv M₀ (.var (.outIndex 0)) = some eb := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho1 : evalInt outEnv M₀ (.var (.outIndex 1)) = some ej := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho2 : evalInt outEnv M₀ (.var (.outIndex 2)) = some eg := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho3 : evalInt outEnv M₀ (.var (.outIndex 3)) = some ed := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have h147 : evalInt outEnv M₀ t147 = some eb := by structural_eval_dag
  have h149 : evalInt outEnv M₀ t149 = some (ej / 128) := by structural_eval_dag
  have h150 : evalInt outEnv M₀ t150 = some eg := by structural_eval_dag
  have h155 : evalInt outEnv M₀ t155 = some (ej % 128 * 64 + ed) := by
    have h152 : evalInt outEnv M₀ t152 = some ed := by
      have : evalInt outEnv M₀ t152 = some (ed % 64 * 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h154 : evalInt outEnv M₀ t154 = some (ej % 128 * 64) := by
      have : evalInt outEnv M₀ t154 = some (ej % 128 % 128 * 64) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h0 := evalInt_const outEnv M₀ 0
    have ha := evalInt_or64_u h0 h152 (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Nat.zero_or, Int.toNat_of_nonneg (by omega : 0 ≤ ed)] at ha
    have hb := evalInt_or64_u ha h154 (by omega) (by omega) (by omega) (by omega)
    have hlor : ((ed.toNat ||| (ej % 128 * 64).toNat : ℕ) : ℤ) = ej % 128 * 64 + ed := by
      have h := int_lor_add_pow2 (a := ed) (b := ej % 128) (k := 6) (by omega) (by omega) (by omega)
      norm_num at h; exact h
    rw [hlor] at hb
    have hc := evalInt_or64_u hb h0 (by omega) (by omega) (by omega) (by omega)
    rw [t155, hc]; congr 1
    simp only [Int.toNat_zero, Nat.or_zero, Int.toNat_of_nonneg (by omega : 0 ≤ ej % 128 * 64 + ed)]
  exact ⟨h147, h149, h150, h155⟩

private theorem tma_box_writer_hi {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {eb ej eg ed : ℤ} (heb : 0 ≤ eb ∧ eb < 2 ^ 16) (hej : 0 ≤ ej ∧ ej < 2 ^ 31)
    (heg : 0 ≤ eg ∧ eg < 2 ^ 16) (hed : 64 ≤ ed ∧ ed < 128) :
    let outEnv := withCutVal cuts (atIndices (launchEnv L) [eb, ej, eg, ed])
    evalInt outEnv M₀ t147 = some eb ∧
    evalInt outEnv M₀ t149 = some (ej / 128) ∧
    evalInt outEnv M₀ t150 = some eg ∧
    evalInt outEnv M₀ t168 = some (ej % 128 * 64 + (ed - 64)) := by
  intro outEnv
  have ho0 : evalInt outEnv M₀ (.var (.outIndex 0)) = some eb := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho1 : evalInt outEnv M₀ (.var (.outIndex 1)) = some ej := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho2 : evalInt outEnv M₀ (.var (.outIndex 2)) = some eg := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have ho3 : evalInt outEnv M₀ (.var (.outIndex 3)) = some ed := by simp [outEnv, evalInt, SymTerm.evalVal, withCutVal, atIndices]
  have h147 : evalInt outEnv M₀ t147 = some eb := by structural_eval_dag
  have h149 : evalInt outEnv M₀ t149 = some (ej / 128) := by structural_eval_dag
  have h150 : evalInt outEnv M₀ t150 = some eg := by structural_eval_dag
  have h168 : evalInt outEnv M₀ t168 = some (ej % 128 * 64 + (ed - 64)) := by
    have h167 : evalInt outEnv M₀ t167 = some (ed - 64) := by
      have : evalInt outEnv M₀ t167 = some ((ed - 64) % 64 * 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h154 : evalInt outEnv M₀ t154 = some (ej % 128 * 64) := by
      have : evalInt outEnv M₀ t154 = some (ej % 128 % 128 * 64) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h0 := evalInt_const outEnv M₀ 0
    have ha := evalInt_or64_u h0 h167 (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Nat.zero_or, Int.toNat_of_nonneg (by omega : 0 ≤ ed - 64)] at ha
    have hb := evalInt_or64_u ha h154 (by omega) (by omega) (by omega) (by omega)
    have hlor : (((ed - 64).toNat ||| (ej % 128 * 64).toNat : ℕ) : ℤ) = ej % 128 * 64 + (ed - 64) := by
      have h := int_lor_add_pow2 (a := ed - 64) (b := ej % 128) (k := 6) (by omega) (by omega) (by omega)
      norm_num at h; exact h
    rw [hlor] at hb
    have hc := evalInt_or64_u hb h0 (by omega) (by omega) (by omega) (by omega)
    rw [t168, hc]; congr 1
    simp only [Int.toNat_zero, Nat.or_zero, Int.toNat_of_nonneg (by omega : 0 ≤ ej % 128 * 64 + (ed - 64))]
  exact ⟨h147, h149, h150, h168⟩

private theorem isAtomicAccumView_0 : summary.isAtomicAccumView 0 = true := by
  unfold StructuralSummary.isAtomicAccumView
  dsimp only [summary, StructuralSummary.writes, List.filter, WriteEventSummary.elem, ViewElem.view,
    WriteEventSummary.atomic, beq_iff_eq, List.isEmpty, List.all]
  rfl

private theorem bw_eq_lo {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {eb ej eg ed : ℤ} {w : WriteEventSummary}
    (hloop : w.loop = none) (hbox : w.boxElems = some 8192)
    (hcta : w.writerCta = [(Var.sreg .ctaidZ, t147), (Var.sreg .ctaidX, t149), (Var.sreg .ctaidY, t150)])
    (hinst : w.writerInst = [(Var.boxElem, t155)])
    (hthr : w.writerThread = SymTerm.const 352)
    (heb : 0 ≤ eb ∧ eb < 2 ^ 16) (hej : 0 ≤ ej ∧ ej < 2 ^ 31)
    (heg : 0 ≤ eg ∧ eg < 2 ^ 16) (hed : 0 ≤ ed ∧ ed < 64)
    {cid : Dim3} (hcx : cid.x = ej.toNat / 128) (hcy : cid.y = eg.toNat) (hcz : cid.z = eb.toNat) :
    w.boxWriterAt L M₀ cuts [eb, ej, eg, ed] = some (cid, 352, 0, (ej.toNat % 128) * 64 + ed.toNat) := by
  obtain ⟨h147, h149, h150, h155⟩ := tma_box_writer_lo (L := L) (M₀ := M₀) (cuts := cuts) heb hej heg hed
  rw [WriteEventSummary.boxWriterAt, hloop, hbox, hcta, hinst, hthr]
  simp only [List.lookup, beq_self_eq_true, show (Var.sreg .ctaidX == Var.sreg .ctaidZ) = false from rfl,
    show (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false from rfl,
    show (Var.sreg .ctaidY == Var.sreg .ctaidX) = false from rfl,
    h147, h149, h150, h155, evalInt_const, Option.map_some, bind, Option.bind, pure, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Dim3.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · cases cid; simp only [Dim3.mk.injEq] at hcx hcy hcz ⊢; refine ⟨?_, ?_, ?_⟩ <;> omega
  · omega

private theorem bw_eq_hi {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {eb ej eg ed : ℤ} {w : WriteEventSummary}
    (hloop : w.loop = none) (hbox : w.boxElems = some 8192)
    (hcta : w.writerCta = [(Var.sreg .ctaidZ, t147), (Var.sreg .ctaidX, t149), (Var.sreg .ctaidY, t150)])
    (hinst : w.writerInst = [(Var.boxElem, t168)])
    (hthr : w.writerThread = SymTerm.const 352)
    (heb : 0 ≤ eb ∧ eb < 2 ^ 16) (hej : 0 ≤ ej ∧ ej < 2 ^ 31)
    (heg : 0 ≤ eg ∧ eg < 2 ^ 16) (hed : 64 ≤ ed ∧ ed < 128)
    {cid : Dim3} (hcx : cid.x = ej.toNat / 128) (hcy : cid.y = eg.toNat) (hcz : cid.z = eb.toNat) :
    w.boxWriterAt L M₀ cuts [eb, ej, eg, ed] = some (cid, 352, 0, (ej.toNat % 128) * 64 + (ed.toNat - 64)) := by
  obtain ⟨h147, h149, h150, h168⟩ := tma_box_writer_hi (L := L) (M₀ := M₀) (cuts := cuts) heb hej heg hed
  rw [WriteEventSummary.boxWriterAt, hloop, hbox, hcta, hinst, hthr]
  simp only [List.lookup, beq_self_eq_true, show (Var.sreg .ctaidX == Var.sreg .ctaidZ) = false from rfl,
    show (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false from rfl,
    show (Var.sreg .ctaidY == Var.sreg .ctaidX) = false from rfl,
    h147, h149, h150, h168, evalInt_const, Option.map_some, bind, Option.bind, pure, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, Dim3.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · cases cid; simp only [Dim3.mk.injEq] at hcx hcy hcz ⊢; refine ⟨?_, ?_, ?_⟩ <;> omega
  · omega

private theorem tma_elem_lo {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {w : WriteEventSummary} {v : ℕ} {off : ℕ} {g1 g2 : SymTerm}
    {eb ej eg ed : ℕ} {B N H D : ℕ} {m : TensorMap} {s0 s1 s2 : ℕ}
    (htf : TMap4Facts L off D N H B m s0 s1 s2)
    (hloop : w.loop = none) (hbox : w.boxElems = some 8192) (hspan : w.span = 1)
    (hcta : w.writerCta = [(Var.sreg .ctaidZ, t147), (Var.sreg .ctaidX, t149), (Var.sreg .ctaidY, t150)])
    (hinst : w.writerInst = [(Var.boxElem, t155)])
    (hthr : w.writerThread = SymTerm.const 352)
    (hgd_eq : w.guard = SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) g1 g2))
    (helem : w.elem = { view := v, indices := [t145, t140, t142, t138] })
    (heb : eb < B) (hej : ej < N) (heg : eg < H) (hed : ed < 64) (hedD : ed < D)
    (hB16 : (B : ℤ) ≤ 2 ^ 16) (hN31 : (N : ℤ) ≤ 2 ^ 31) (hH16 : (H : ℤ) ≤ 2 ^ 16)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    {cid : Dim3} (hcid : cid = ⟨ej / 128, eg, eb⟩) (hgrid : InGrid L summary.ntid cid 352)
    (hgd_pf : ∀ env,
      (∀ d, env (.tmapDim off d) = launchEnv L (.tmapDim off d)) →
      evalInt env M₀ t122 = some (ed : ℤ) →
      evalInt env M₀ t126 = some (ej : ℤ) →
      evalInt env M₀ t131 = some (eg : ℤ) →
      evalInt env M₀ t135 = some (eb : ℤ) →
      evalInt env M₀ t0 = some 1 →
      evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) g1 g2)) = some 1) :
    w.elem.view = v ∧
    ∃ cid' t iter box,
      w.boxWriterAt L M₀ cuts [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] = some (cid', t, iter, box) ∧
      InGrid L summary.ntid cid' t ∧
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t) M₀ iter ∧
      InBox w.boxElems box ∧
      HoldsIn (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀ w.guard ∧
      runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span < w.span ∧
      (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀).map
        (bumpLast · (runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span)) = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
  refine ⟨by rw [helem], cid, 352, 0, (ej % 128) * 64 + ed, ?_, hgrid, ?_, ?_, ?_, ?_, ?_⟩
  · have := bw_eq_lo (L := L) (M₀ := M₀) (cuts := cuts) hloop hbox hcta hinst hthr
      (eb := (eb : ℤ)) (ej := (ej : ℤ)) (eg := (eg : ℤ)) (ed := (ed : ℤ))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (cid := cid) (by rw [hcid]; simp) (by rw [hcid]; simp) (by rw [hcid]; simp)
    simpa only [Int.toNat_natCast] using this
  · rw [hloop]; rfl
  · rw [hbox]; dsimp only [InBox]; omega
  · rw [hloop, hbox, hgd_eq]
    set box := (ej % 128) * 64 + ed
    have hbox_eq : (box : ℤ) = (ej : ℤ) % 128 * 64 + (ed : ℤ) := by simp [box]
    have hbox_lt : (box : ℤ) < 8192 := by omega
    have hcid_x : (cid.x : ℤ) = (ej : ℤ) / 128 := by rw [hcid]; simp
    have hcid_y : (cid.y : ℤ) = (eg : ℤ) := by rw [hcid]
    have hcid_z : (cid.z : ℤ) = (eb : ℤ) := by rw [hcid]
    have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
    have hpeq : ∀ d, env (.tmapDim off d) = launchEnv L (.tmapDim off d) := fun d => by
      simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have ht0 : evalInt env M₀ t0 = some 1 := by structural_eval_dag
    have h131 : evalInt env M₀ t131 = some (eg : ℤ) := by
      have : evalInt env M₀ t131 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_y]
    have h135 : evalInt env M₀ t135 = some (eb : ℤ) := by
      have : evalInt env M₀ t135 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_z]
    have h122 : evalInt env M₀ t122 = some (ed : ℤ) := by
      have : evalInt env M₀ t122 = some ((box : ℤ) % 64) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h126 : evalInt env M₀ t126 = some (ej : ℤ) := by
      have : evalInt env M₀ t126 = some ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
      rw [this]; congr 1; omega
    exact (holdsIn_iff_evalInt (hgd_pf env hpeq h122 h126 h131 h135 ht0)).mpr rfl
  · rw [hspan]; simp only [runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero]; omega
  · rw [hloop, hbox, hspan, helem]
    set box := (ej % 128) * 64 + ed
    have hbox_eq : (box : ℤ) = (ej : ℤ) % 128 * 64 + (ed : ℤ) := by simp [box]
    have hbox_lt : (box : ℤ) < 8192 := by omega
    have hcid_x : (cid.x : ℤ) = (ej : ℤ) / 128 := by rw [hcid]; simp
    have hcid_y : (cid.y : ℤ) = (eg : ℤ) := by rw [hcid]
    have hcid_z : (cid.z : ℤ) = (eb : ℤ) := by rw [hcid]
    have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
    have h142 : evalInt env M₀ t142 = some (eg : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_y]
    have h145 : evalInt env M₀ t145 = some (eb : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_z]
    have hbox_d64 : (box : ℤ) / 64 = (ej : ℤ) % 128 := by omega
    have hbox_m64 : (box : ℤ) % 64 = (ed : ℤ) := by omega
    have hidx : ({ view := v, indices := [t145, t140, t142, t138] } : ViewElem).indicesAt env M₀ =
        some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
      structural_eval_indices <;> (try simp only [hbox_d64, hbox_m64]) <;> omega
    simp only [runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, env, hidx, Option.map_some, bumpLast_zero]

private theorem tma_elem_hi {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {w : WriteEventSummary} {v : ℕ} {off : ℕ} {g1 g2 : SymTerm}
    {eb ej eg ed : ℕ} {B N H D : ℕ} {m : TensorMap} {s0 s1 s2 : ℕ}
    (htf : TMap4Facts L off D N H B m s0 s1 s2)
    (hloop : w.loop = none) (hbox : w.boxElems = some 8192) (hspan : w.span = 1)
    (hcta : w.writerCta = [(Var.sreg .ctaidZ, t147), (Var.sreg .ctaidX, t149), (Var.sreg .ctaidY, t150)])
    (hinst : w.writerInst = [(Var.boxElem, t168)])
    (hthr : w.writerThread = SymTerm.const 352)
    (hgd_eq : w.guard = SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) g1 g2))
    (helem : w.elem = { view := v, indices := [t145, t140, t142, t163] })
    (heb : eb < B) (hej : ej < N) (heg : eg < H) (hed64 : 64 ≤ ed) (hed : ed < 128) (hedD : ed < D)
    (hB16 : (B : ℤ) ≤ 2 ^ 16) (hN31 : (N : ℤ) ≤ 2 ^ 31) (hH16 : (H : ℤ) ≤ 2 ^ 16)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    {cid : Dim3} (hcid : cid = ⟨ej / 128, eg, eb⟩) (hgrid : InGrid L summary.ntid cid 352)
    (hgd_pf : ∀ env,
      (∀ d, env (.tmapDim off d) = launchEnv L (.tmapDim off d)) →
      evalInt env M₀ t160 = some (ed : ℤ) →
      evalInt env M₀ t126 = some (ej : ℤ) →
      evalInt env M₀ t131 = some (eg : ℤ) →
      evalInt env M₀ t135 = some (eb : ℤ) →
      evalInt env M₀ t0 = some 1 →
      evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) g1 g2)) = some 1) :
    w.elem.view = v ∧
    ∃ cid' t iter box,
      w.boxWriterAt L M₀ cuts [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] = some (cid', t, iter, box) ∧
      InGrid L summary.ntid cid' t ∧
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t) M₀ iter ∧
      InBox w.boxElems box ∧
      HoldsIn (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀ w.guard ∧
      runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span < w.span ∧
      (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t w.loop iter w.boxElems box) M₀).map
        (bumpLast · (runPos [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] w.span)) = some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
  refine ⟨by rw [helem], cid, 352, 0, (ej % 128) * 64 + (ed - 64), ?_, hgrid, ?_, ?_, ?_, ?_, ?_⟩
  · have := bw_eq_hi (L := L) (M₀ := M₀) (cuts := cuts) hloop hbox hcta hinst hthr
      (eb := (eb : ℤ)) (ej := (ej : ℤ)) (eg := (eg : ℤ)) (ed := (ed : ℤ))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (cid := cid) (by rw [hcid]; simp) (by rw [hcid]; simp) (by rw [hcid]; simp)
    simpa only [Int.toNat_natCast] using this
  · rw [hloop]; rfl
  · rw [hbox]; dsimp only [InBox]; omega
  · rw [hloop, hbox, hgd_eq]
    set box := (ej % 128) * 64 + (ed - 64)
    have hbox_eq : (box : ℤ) = (ej : ℤ) % 128 * 64 + ((ed : ℤ) - 64) := by simp [box]; omega
    have hbox_lt : (box : ℤ) < 8192 := by omega
    have hcid_x : (cid.x : ℤ) = (ej : ℤ) / 128 := by rw [hcid]; simp
    have hcid_y : (cid.y : ℤ) = (eg : ℤ) := by rw [hcid]
    have hcid_z : (cid.z : ℤ) = (eb : ℤ) := by rw [hcid]
    have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
    have hpeq : ∀ d, env (.tmapDim off d) = launchEnv L (.tmapDim off d) := fun d => by
      simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have ht0 : evalInt env M₀ t0 = some 1 := by structural_eval_dag
    have h131 : evalInt env M₀ t131 = some (eg : ℤ) := by
      have : evalInt env M₀ t131 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_y]
    have h135 : evalInt env M₀ t135 = some (eb : ℤ) := by
      have : evalInt env M₀ t135 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_z]
    have h160 : evalInt env M₀ t160 = some (ed : ℤ) := by
      have : evalInt env M₀ t160 = some (64 + (box : ℤ) % 64) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h126 : evalInt env M₀ t126 = some (ej : ℤ) := by
      have : evalInt env M₀ t126 = some ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) := by structural_eval_dag
      rw [this]; congr 1; omega
    exact (holdsIn_iff_evalInt (hgd_pf env hpeq h160 h126 h131 h135 ht0)).mpr rfl
  · rw [hspan]; simp only [runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero]; omega
  · rw [hloop, hbox, hspan, helem]
    set box := (ej % 128) * 64 + (ed - 64)
    have hbox_eq : (box : ℤ) = (ej : ℤ) % 128 * 64 + ((ed : ℤ) - 64) := by simp [box]; omega
    have hbox_lt : (box : ℤ) < 8192 := by omega
    have hcid_x : (cid.x : ℤ) = (ej : ℤ) / 128 := by rw [hcid]; simp
    have hcid_y : (cid.y : ℤ) = (eg : ℤ) := by rw [hcid]
    have hcid_z : (cid.z : ℤ) = (eb : ℤ) := by rw [hcid]
    have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    set env := cutIterBoxEnv cuts L cid 352 none 0 (some 8192) box
    have h142 : evalInt env M₀ t142 = some (eg : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_y]
    have h145 : evalInt env M₀ t145 = some (eb : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero, hcid_z]
    have hbox_d64 : (box : ℤ) / 64 = (ej : ℤ) % 128 := by omega
    have hbox_m64 : (box : ℤ) % 64 = (ed : ℤ) - 64 := by omega
    have hidx : ({ view := v, indices := [t145, t140, t142, t163] } : ViewElem).indicesAt env M₀ =
        some [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] := by
      structural_eval_indices <;> (try simp only [hbox_d64, hbox_m64]) <;> omega
    simp only [runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, env, hidx, Option.map_some, bumpLast_zero]

theorem elements_written : summary.BoxPresentElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts layout hlay view hview hws idx habs hcell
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
    obtain ⟨p, wt, fl, hfl, tar, hev, _⟩ := hcell
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Option.map_some, HasShape.shape] at hfl idx
    rcases Option.some.inj hfl with rfl; rcases idx with ⟨eb, eg, ej, ed, ⟨⟩⟩
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.TensorLayout.var, Spec.TensorLayout.shape, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, cast_eq, Spec.Layout.Expr.add_eq, Spec.Lowering.eval] at hev
    rw [show srcVar binding params L "epilogue.mdKaccum" = none by simp only [reduceSrcVarFast, srcVarFromOpt]] at hev
    simp at hev
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    obtain ⟨p, wt, fl, hfl, tar, hev, _⟩ := hcell
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Option.map_some, HasShape.shape] at hfl idx
    rcases Option.some.inj hfl with rfl; rcases idx with ⟨eb, eg, ej, ed, ⟨⟩⟩
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.TensorLayout.var, Spec.TensorLayout.shape, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, cast_eq, Spec.Layout.Expr.add_eq, Spec.Lowering.eval] at hev
    rw [show srcVar binding params L "epilogue.mdVaccum" = none by simp only [reduceSrcVarFast, srcVarFromOpt]] at hev
    simp at hev
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at idx
    rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdK
    have heb_lt := eb.isLt; have hej_lt := ej.isLt; have heg_lt := eg.isLt; have hed_lt := ed.isLt
    have hsk_b : (sz.seqlen_k eb : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq eb
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le
    set cid : Dim3 := ⟨ej.val / 128, eg.val, eb.val⟩
    have hcid_x : cid.x = ej.val / 128 := rfl
    have hgrid : InGrid L summary.ntid cid 352 :=
      ⟨by rw [C.hgx, hcid_x]; omega, by rw [C.hgy]; exact eg.isLt, by rw [C.hgz]; exact eb.isLt, by decide⟩
    have hB16 : (sz.B : ℤ) ≤ 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
    have hH16 : (sz.Hk : ℤ) ≤ 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
    have hN31 : (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) ≤ 2 ^ 31 := by omega
    by_cases hd64 : ed.val < 64
    · refine ⟨summary.writes[8], List.getElem_mem (by decide), ?_⟩
      exact tma_elem_lo (L := L) (M₀ := M₀) (cuts := cuts)
        (w := summary.writes[8]) (v := 3) (g1 := t175) (g2 := t176) htf
        rfl rfl rfl rfl rfl rfl rfl rfl
        heb_lt (by omega) heg_lt hd64 hed_lt hB16 hN31 hH16 hL rfl hgrid
        (fun env hpeq h122 h126 h131 h135 htid => by
          have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (hpeq 0)
          have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (hpeq 1)
          have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (hpeq 2)
          have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (hpeq 3)
          show evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) t175 t176)) = some 1
          structural_eval_dag
          simp only [Cmp.eval,
            decide_eq_true (by omega : (0 : ℤ) ≤ ed.val), decide_eq_true (by omega : (ed.val : ℤ) < sz.D),
            decide_eq_true (by omega : (0 : ℤ) ≤ ej.val), decide_eq_true (by omega : (ej.val : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
            decide_eq_true (by omega : (0 : ℤ) ≤ eg.val), decide_eq_true (by omega : (eg.val : ℤ) < sz.Hk),
            decide_eq_true (by omega : (0 : ℤ) ≤ eb.val), decide_eq_true (by omega : (eb.val : ℤ) < sz.B),
            if_true, beq_self_eq_true, Bool.and_self])
    · refine ⟨summary.writes[9], List.getElem_mem (by decide), ?_⟩
      exact tma_elem_hi (L := L) (M₀ := M₀) (cuts := cuts)
        (w := summary.writes[9]) (v := 3) (g1 := t181) (g2 := t176) htf
        rfl rfl rfl rfl rfl rfl rfl rfl
        heb_lt (by omega) heg_lt (by omega) (by omega) hed_lt hB16 hN31 hH16 hL rfl hgrid
        (fun env hpeq h160 h126 h131 h135 htid => by
          have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (hpeq 0)
          have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (hpeq 1)
          have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (hpeq 2)
          have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (hpeq 3)
          show evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) t181 t176)) = some 1
          structural_eval_dag
          simp only [Cmp.eval,
            decide_eq_true (by omega : (0 : ℤ) ≤ ed.val), decide_eq_true (by omega : (ed.val : ℤ) < sz.D),
            decide_eq_true (by omega : (0 : ℤ) ≤ ej.val), decide_eq_true (by omega : (ej.val : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
            decide_eq_true (by omega : (0 : ℤ) ≤ eg.val), decide_eq_true (by omega : (eg.val : ℤ) < sz.Hk),
            decide_eq_true (by omega : (0 : ℤ) ≤ eb.val), decide_eq_true (by omega : (eb.val : ℤ) < sz.B),
            if_true, beq_self_eq_true, Bool.and_self])
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at idx
    rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdV
    have heb_lt := eb.isLt; have hej_lt := ej.isLt; have heg_lt := eg.isLt; have hed_lt := ed.isLt
    have hsk_b : (sz.seqlen_k eb : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq eb
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hDv_le := C.hDv_le
    set cid : Dim3 := ⟨ej.val / 128, eg.val, eb.val⟩
    have hcid_x : cid.x = ej.val / 128 := rfl
    have hgrid : InGrid L summary.ntid cid 352 :=
      ⟨by rw [C.hgx, hcid_x]; omega, by rw [C.hgy]; exact eg.isLt, by rw [C.hgz]; exact eb.isLt, by decide⟩
    have hB16 : (sz.B : ℤ) ≤ 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
    have hH16 : (sz.Hk : ℤ) ≤ 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
    have hN31 : (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) ≤ 2 ^ 31 := by omega
    by_cases hd64 : ed.val < 64
    · refine ⟨summary.writes[6], List.getElem_mem (by decide), ?_⟩
      exact tma_elem_lo (L := L) (M₀ := M₀) (cuts := cuts)
        (w := summary.writes[6]) (v := 4) (g1 := t134) (g2 := t137) htf
        rfl rfl rfl rfl rfl rfl rfl rfl
        heb_lt (by omega) heg_lt hd64 hed_lt hB16 hN31 hH16 hL rfl hgrid
        (fun env hpeq h122 h126 h131 h135 htid => by
          have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (hpeq 0)
          have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (hpeq 1)
          have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (hpeq 2)
          have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (hpeq 3)
          show evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) t134 t137)) = some 1
          structural_eval_dag
          simp only [Cmp.eval,
            decide_eq_true (by omega : (0 : ℤ) ≤ ed.val), decide_eq_true (by omega : (ed.val : ℤ) < sz.Dv),
            decide_eq_true (by omega : (0 : ℤ) ≤ ej.val), decide_eq_true (by omega : (ej.val : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
            decide_eq_true (by omega : (0 : ℤ) ≤ eg.val), decide_eq_true (by omega : (eg.val : ℤ) < sz.Hk),
            decide_eq_true (by omega : (0 : ℤ) ≤ eb.val), decide_eq_true (by omega : (eb.val : ℤ) < sz.B),
            if_true, beq_self_eq_true, Bool.and_self])
    · refine ⟨summary.writes[7], List.getElem_mem (by decide), ?_⟩
      exact tma_elem_hi (L := L) (M₀ := M₀) (cuts := cuts)
        (w := summary.writes[7]) (v := 4) (g1 := t162) (g2 := t137) htf
        rfl rfl rfl rfl rfl rfl rfl rfl
        heb_lt (by omega) heg_lt (by omega) (by omega) hed_lt hB16 hN31 hH16 hL rfl hgrid
        (fun env hpeq h160 h126 h131 h135 htid => by
          have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (hpeq 0)
          have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (hpeq 1)
          have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (hpeq 2)
          have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (hpeq 3)
          show evalInt env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) t0 (SymTerm.app2 (Fn2.pbin (PBin.and)) t162 t137)) = some 1
          structural_eval_dag
          simp only [Cmp.eval,
            decide_eq_true (by omega : (0 : ℤ) ≤ ed.val), decide_eq_true (by omega : (ed.val : ℤ) < sz.Dv),
            decide_eq_true (by omega : (0 : ℤ) ≤ ej.val), decide_eq_true (by omega : (ej.val : ℤ) < sz.seqlen_k ⟨0, C.hB_pos⟩),
            decide_eq_true (by omega : (0 : ℤ) ≤ eg.val), decide_eq_true (by omega : (eg.val : ℤ) < sz.Hk),
            decide_eq_true (by omega : (0 : ℤ) ≤ eb.val), decide_eq_true (by omega : (eb.val : ℤ) < sz.B),
            if_true, beq_self_eq_true, Bool.and_self])
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview


end StructuralProofs

end FA_3.FlashAttnBwdSm90.«54aefe98c6».Structural
