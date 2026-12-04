import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DRF.Case_m2_data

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

theorem chkSyncSlice_m2_12 :
    checkSyncRulesSlice2D summary.sync 2711469 specDrf_m2.gMetas specDrf_m2.anchors specDrf_m2.syncKeys specDrf_m2.ruleEntries 6000 6500 = true := by decide +kernel

end DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DRF
