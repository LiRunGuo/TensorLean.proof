import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.OneWriter

/-! Release-clean ProofCore Structural certificate for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section StructuralCert

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem all_structural : summary.IterNestedBoxPresentAllStructural (memSpec (𝕜 := 𝕜)) :=
  { view_forms := view_forms
    output_places := output_places
    cuts_hold := cuts_hold
    writes_land := writes_land
    read_events_land := read_events_land
    one_writer := one_writer
    elements_written := elements_written }

end StructuralCert

#print axioms launch_fits_of_cuda
#print axioms all_structural

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
