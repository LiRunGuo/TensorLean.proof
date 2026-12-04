import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.Summary
import FA3.FlashAttnFwdSm90.Common
import ProofCore

/-! Launch, view-form, and output-place proofs for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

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
open FA_3.FlashAttnFwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda (L : Launch 𝕜)
    (hntid : L.ntid = some ⟨384, 1, 1⟩)
    (hcx : L.nctaid.x < 2 ^ 31) (hcy : L.nctaid.y < 2 ^ 16) (hcz : L.nctaid.z < 2 ^ 16)
    (hparams : ∀ p ∈ summary.params,
      (ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits) ∨
      (summary.isIntParam p.1 p.2 = false ∧ ∃ fmt x, MemRead.load L.param p.1 p.2 = some (.num fmt x))) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L :=
  ⟨hntid, rfl, hcx, hcy, hcz, hparams⟩

theorem view_forms : HasWrittenViewFormsOfLayout (memSpec (𝕜 := 𝕜)) summary := by
  intro sz layout hlay
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
    rcases Option.some.inj hlay with rfl
    intro v hv
    dsimp only [Spec.Layout.inputs] at hv
    repeat (rcases List.mem_cons.mp hv with rfl | hv; · rfl)
    cases hv
  · dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
    rcases Option.some.inj hlay with rfl
    intro v hv
    dsimp only [Spec.Layout.outputs] at hv
    repeat (rcases List.mem_cons.mp hv with rfl | hv; · (
      dsimp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all,
        Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      try norm_num))
    cases hv
  · intro w hw view hview
    have hvw : w.elem.view = 3 ∨ w.elem.view = 4 := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      have hlt : idx < 14 := hidx
      interval_cases idx
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
    rcases hvw with h3 | h4
    · rw [h3] at hview
      dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
      rcases Option.some.inj hlay with rfl
      simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
      rcases Option.some.inj hview with rfl; rfl
    · rw [h4] at hview
      dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
      rcases Option.some.inj hlay with rfl
      simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
      rcases Option.some.inj hview with rfl; rfl

end StructuralProofs

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
