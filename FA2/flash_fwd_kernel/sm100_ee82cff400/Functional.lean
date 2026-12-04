import FA2.flash_fwd_kernel.sm100_ee82cff400.Internal.Structural.Structural
import FA2.flash_fwd_kernel.sm100_ee82cff400.Internal.Concrete.Concrete

namespace FA2.flash_fwd_kernel.sm100_ee82cff400.Functional
abbrev memory_safety := @FA_2.flash_fwd_kernel.sm100_ee82cff400.Structural.not_writes_land_issue3162
abbrev operational_frame := @FA_2.flash_fwd_kernel.sm100_ee82cff400.Concrete.sgrid_frame_and_footprint
end FA2.flash_fwd_kernel.sm100_ee82cff400.Functional
