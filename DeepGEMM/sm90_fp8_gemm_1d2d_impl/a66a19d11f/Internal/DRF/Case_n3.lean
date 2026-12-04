import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_data
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r0
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r1
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r2
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r3
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r4
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r5
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r6
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r7
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r8
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r9
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r10
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r11
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r12
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r13
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r14
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r15
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r16
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r17
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r18
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r19
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r20
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r21
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r22
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r23
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r24
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r25
import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DRF.Case_n3_r26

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

theorem chkDrf_n3 :
    checkCase2DFastBase summary { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3, tQ := 0, tC := 1 } tmapValsDrf_n3 (dgBaseAtoms 16 132 true (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 0, 0, 3⟩)) shTopDrf_n3 shLoopDrf_n3 64 specDrf_n3 = true := by decide +kernel

theorem chkSyncRules_n3 : SyncRulesValid2D summary.sync 1 specDrf_n3 :=
  syncRulesValid2D_of_upTo (by decide) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero summary.sync 1 specDrf_n3) chkSyncSlice_n3_0) chkSyncSlice_n3_1) chkSyncSlice_n3_2) chkSyncSlice_n3_3) chkSyncSlice_n3_4) chkSyncSlice_n3_5) chkSyncSlice_n3_6) chkSyncSlice_n3_7) chkSyncSlice_n3_8) chkSyncSlice_n3_9) chkSyncSlice_n3_10) chkSyncSlice_n3_11) chkSyncSlice_n3_12) chkSyncSlice_n3_13) chkSyncSlice_n3_14) chkSyncSlice_n3_15) chkSyncSlice_n3_16) chkSyncSlice_n3_17) chkSyncSlice_n3_18) chkSyncSlice_n3_19) chkSyncSlice_n3_20) chkSyncSlice_n3_21) chkSyncSlice_n3_22) chkSyncSlice_n3_23) chkSyncSlice_n3_24) chkSyncSlice_n3_25) chkSyncSlice_n3_26)


end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DRF
