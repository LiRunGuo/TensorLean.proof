import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.Core
import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.Writes
import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.Reads
import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.Cuts
import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.ElementsWritten

/-! Standalone, release-clean (`ProofCore`-only) Structural proof for `FlashAttnFwdCombine`
(`52cb2de993`, `kBlockM=8`, `kBlockK=128`, `kLogMaxSplits=8`, `Varlen=1`, `Element=bfloat16_t`, `sm90`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi8ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.«52cb2de993».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem all_structural_under_safe :
    summary.RunValAllStructuralUnder (memSpec (𝕜 := 𝕜)) (SafeVarlen (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold_under_safe
  writes_land := writes_land
  read_events_land := read_events_land
  one_writer := one_writer
  elements_written := elements_written_of_multi_split

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms writes_land
#print axioms read_events_land
#print axioms cuts_hold_under_safe
#print axioms output_places
#print axioms one_writer
#print axioms elements_written_of_multi_split
#print axioms all_structural_under_safe

end FA_3.FlashAttnFwdCombine.«52cb2de993».Structural
