import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.Meta
import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.Core
import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.Writes
import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.ReadsA
import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.ReadsB
import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.OneWriter

/-! Standalone ProofCore Structural certificate for `FA-3/FlashAttnBwdSm90`
(`0b2555204f`, `kBlockM=80, kBlockN=128, kHeadDim=128, Is_causal=0, Deterministic=1, GQA=1, sm90`). -/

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


theorem read_events_land : summary.IterNestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have houters : ∀ l, r.loop = some l → l.outers = [] := by
    have hall : ∀ r' ∈ summary.reads, ∀ l, r'.loop = some l → l.outers = [] := by
      intro r' hr'
      dsimp only [summary] at hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro l hl; cases hl <;> rfl)
    exact hall r hr
  refine nestedBoxReadEventLands_of_box houters ?_
  have h1 : r ∈ summary.reads.take 7 ∨ r ∈ summary.reads.drop 7 := by
    rw [← List.mem_append, List.take_append_drop]; exact hr
  rcases h1 with h | h
  · exact reads_land_0 L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r h
  have h2 : r ∈ (summary.reads.drop 7).take 12 ∨ r ∈ (summary.reads.drop 7).drop 12 := by
    rw [← List.mem_append, List.take_append_drop]; exact h
  rcases h2 with h | h
  · exact reads_land_1 L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r h
  rw [List.drop_drop] at h
  have h3 : r ∈ (summary.reads.drop 19).take 7 ∨ r ∈ (summary.reads.drop 19).drop 7 := by
    rw [← List.mem_append, List.take_append_drop]; exact h
  rcases h3 with h | h
  · exact reads_land_2 L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r h
  rw [List.drop_drop] at h
  exact reads_land_3 L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r h


theorem all_structural : summary.IterNestedBoxPresentAllStructural (memSpec (𝕜 := 𝕜)) :=
  { view_forms := view_forms
    output_places := output_places
    cuts_hold := cuts_hold
    writes_land := writes_land
    read_events_land := read_events_land
    one_writer := one_writer
    elements_written := elements_written }

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms all_structural

end FA_3.FlashAttnBwdSm90.«0b2555204f».Structural
