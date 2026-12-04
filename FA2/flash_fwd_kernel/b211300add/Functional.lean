import FA2.flash_fwd_kernel.b211300add.Internal.Structural.Structural
import FA2.flash_fwd_kernel.b211300add.Internal.Concrete.Concrete

namespace FA2.flash_fwd_kernel.b211300add.Functional
abbrev memory_safety := @FA_2.flash_fwd_kernel.b211300add.Structural.not_writes_land_issue3162
abbrev operational_frame := @FA_2.flash_fwd_kernel.b211300add.Concrete.sgrid_frame_and_footprint
end FA2.flash_fwd_kernel.b211300add.Functional
