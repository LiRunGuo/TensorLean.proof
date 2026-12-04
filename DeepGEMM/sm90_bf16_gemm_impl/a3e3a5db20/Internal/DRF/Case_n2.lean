import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_data
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r0
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r1
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r2
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r3
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r4
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r5
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r6
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n2_r7

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 64000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8_

namespace DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DRF

theorem chkDrf_n2 :
    checkCase2DFastBase summary { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2, tQ := 0, tC := 1 } tmapValsDrf_n2 (dgBaseAtoms 8 132 false (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 0, 0, 2⟩)) shTopDrf_n2 shLoopDrf_n2 64 specDrf_n2 = true := by decide +kernel

theorem chkSyncRules_n2 : SyncRulesValid2D summary.sync 1 specDrf_n2 :=
  syncRulesValid2D_of_upTo (by decide) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero summary.sync 1 specDrf_n2) chkSyncSlice_n2_0) chkSyncSlice_n2_1) chkSyncSlice_n2_2) chkSyncSlice_n2_3) chkSyncSlice_n2_4) chkSyncSlice_n2_5) chkSyncSlice_n2_6) chkSyncSlice_n2_7)


end DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DRF
