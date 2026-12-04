import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.Structural.Summary
import FA3.FlashAttnBwdSm90.Common
import ProofCore

/-! Launch, view-form, and output-place proofs for `FA-3/FlashAttnBwdSm90` (`0fb4469546`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».Structural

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

theorem view_forms : HasWrittenViewFormsOfLayout (memSpec (𝕜 := 𝕜)) summary :=
  hasWrittenViewFormsOfLayout_of_hasViewForms (by
    dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
    intro sz
    structural_view_forms)

theorem output_places : summary.IterBoxOutputPlaces (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.IterBoxOutputPlaces, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  structural_output_places

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0fb4469546».Structural
