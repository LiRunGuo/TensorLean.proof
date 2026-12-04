import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n1_data
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n1_r0
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n1_r1
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n1_r2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 64000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D
open _ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_

namespace DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DRF

theorem chkDrf_n1 :
    checkCase2DFastBase summary { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1, tQ := 0, tC := 1 } tmapValsDrf_n1 (dgBaseAtoms 16 132 true (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 0, 0, 1⟩)) shTopDrf_n1 shLoopDrf_n1 64 specDrf_n1 = true := by decide +kernel

theorem chkSyncRules_n1 : SyncRulesValid2D summary.sync 1 specDrf_n1 :=
  syncRulesValid2D_of_upTo (by decide) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero summary.sync 1 specDrf_n1) chkSyncSlice_n1_0) chkSyncSlice_n1_1) chkSyncSlice_n1_2)


end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DRF
