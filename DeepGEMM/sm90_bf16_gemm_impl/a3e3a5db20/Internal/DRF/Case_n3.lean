import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_data
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r0
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r1
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r2
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r3
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r4
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r5
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r6
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r7
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r8
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r9
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r10
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r11
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r12
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r13
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r14
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r15
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_n3_r16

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

theorem chkDrf_n3 :
    checkCase2DFastBase summary { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3, tQ := 0, tC := 1 } tmapValsDrf_n3 (dgBaseAtoms 8 132 false (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 0, 0, 3⟩)) shTopDrf_n3 shLoopDrf_n3 64 specDrf_n3 = true := by decide +kernel

theorem chkSyncRules_n3 : SyncRulesValid2D summary.sync 1 specDrf_n3 :=
  syncRulesValid2D_of_upTo (by decide) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero summary.sync 1 specDrf_n3) chkSyncSlice_n3_0) chkSyncSlice_n3_1) chkSyncSlice_n3_2) chkSyncSlice_n3_3) chkSyncSlice_n3_4) chkSyncSlice_n3_5) chkSyncSlice_n3_6) chkSyncSlice_n3_7) chkSyncSlice_n3_8) chkSyncSlice_n3_9) chkSyncSlice_n3_10) chkSyncSlice_n3_11) chkSyncSlice_n3_12) chkSyncSlice_n3_13) chkSyncSlice_n3_14) chkSyncSlice_n3_15) chkSyncSlice_n3_16)


end DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DRF
