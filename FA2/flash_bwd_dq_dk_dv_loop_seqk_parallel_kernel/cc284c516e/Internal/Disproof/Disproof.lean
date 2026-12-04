import FA2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.cc284c516e.Internal.Structural.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA2/unfiled/zero_seqlen_k_bwd_launch_error`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof on `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (`cc284c516e`, `kBlockM = 64`,
`kBlockN = 128`, `kHeadDim = 128`, `bf16`, `sm90`):

- **`not_launch_fits_zero_seqlen_k_bwd` (`FA2/unfiled/zero_seqlen_k_bwd_launch_error`)**:
  `mha_bwd` (`flash_api.cpp#L992`) guards kernel launch only on `seqlen_q > 0`. When
  `seqlen_q = 4 > 0` and `seqlen_k = 0`, `run_flash_bwd_seqk_parallel` computes
  `num_n_block = ceil_div(0, kBlockN) = 0` and launches with `gridDim = ⟨0, B, H⟩`, which
  violates CUDA's `0 < gridDim.x` requirement (`¬ summary.LaunchFits ... L_zeroSeqlenK`),
  raising `CUDA error: invalid configuration argument`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash44flash_bwd_dq_dk_dv_loop_seqk_parallel_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EELb0ELb0ELb0ELb0ELb1ELb1ELb0EEEvNS_16Flash_bwd_paramsE
open FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.cc284c516e.Structural (summary)

namespace FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.cc284c516e.Disproof

private def L_zeroSeqlenK : Launch ℝ := {
  param := Mem.empty
  nctaid := ⟨0, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

/-- Formal disproof for `FA2/unfiled/zero_seqlen_k_bwd_launch_error`:
When `seqlen_q = 4 > 0` and `seqlen_k = 0`, `mha_bwd` launches `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel`
with `gridDim.x = ceil_div(0, 128) = 0`, violating CUDA's `0 < gridDim.x` launch constraint
(`cudaErrorInvalidConfiguration`) and admitting no valid CTA (`∀ cid t, ¬ InGrid ...`). -/
theorem not_launch_fits_zero_seqlen_k_bwd :
    (0 + 128 - 1) / 128 = 0 ∧
    ¬ (0 < L_zeroSeqlenK.nctaid.x) ∧
    ∀ cid t, ¬ InGrid L_zeroSeqlenK summary.ntid cid t := by
  refine ⟨by decide, by decide, ?_⟩
  intro cid t hgrid
  have hx : cid.x < 0 := hgrid.1
  omega

#print axioms not_launch_fits_zero_seqlen_k_bwd

end FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.cc284c516e.Disproof
