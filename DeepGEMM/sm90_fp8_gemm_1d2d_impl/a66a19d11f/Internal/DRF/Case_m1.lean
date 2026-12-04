import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_data
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r0
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r1
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r2
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r3
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r4
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r5
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r6
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r7
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r8
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r9
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r10
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r11
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r12
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r13
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r14
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r15
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r16
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r17
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r18
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r19
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r20
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r21
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r22
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r23
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r24
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r25
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_m1_r26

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

theorem chkDrf_m1 :
    checkCase2DFastBase summary { xMax := 0, qMax := 2711469, nQ := 3, nC := 1, sumMax := 8134408, tQ := 0, tC := 1 } tmapValsDrf_m1 (dgBaseAtoms 16 132 true (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 3, 0, 1⟩)) shTopDrf_m1 shLoopDrf_m1 64 specDrf_m1 = true := by decide +kernel

theorem chkSyncRules_m1 : SyncRulesValid2D summary.sync 2711469 specDrf_m1 :=
  syncRulesValid2D_of_upTo (by decide) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero summary.sync 2711469 specDrf_m1) chkSyncSlice_m1_0) chkSyncSlice_m1_1) chkSyncSlice_m1_2) chkSyncSlice_m1_3) chkSyncSlice_m1_4) chkSyncSlice_m1_5) chkSyncSlice_m1_6) chkSyncSlice_m1_7) chkSyncSlice_m1_8) chkSyncSlice_m1_9) chkSyncSlice_m1_10) chkSyncSlice_m1_11) chkSyncSlice_m1_12) chkSyncSlice_m1_13) chkSyncSlice_m1_14) chkSyncSlice_m1_15) chkSyncSlice_m1_16) chkSyncSlice_m1_17) chkSyncSlice_m1_18) chkSyncSlice_m1_19) chkSyncSlice_m1_20) chkSyncSlice_m1_21) chkSyncSlice_m1_22) chkSyncSlice_m1_23) chkSyncSlice_m1_24) chkSyncSlice_m1_25) chkSyncSlice_m1_26)


end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DRF
