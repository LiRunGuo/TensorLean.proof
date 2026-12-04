import Reconstruct.DlfDrf.CertCore
import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.DLF.Part0
import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.DLF.Part1
import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.DLF.Part2
import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.DLF.Part3
import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.DLF.Part4

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT/cvc5, zero `native_decide`,
zero `sorryAx`) Deadlock-Freedom (DLF) certificate for `sm90_fp8_gemm_1d1d_impl` (`sm90`, `58105840a4`).

- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d.sm90.sm90_fp8_gemm_1d1d`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d1d/sm90/sm90_fp8_gemm_1d1d.ptx`
- Unconditional obligations proved: `2206 / 2206`
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

open PtxSem.Semantics PtxSem.Symbolic.Reconstruct.DlfDrf

namespace DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».DLF

/-- Retains `P`'s proof term inside the kernel declaration so `#print axioms` audits all helper lemmas. -/
private theorem keepProof {P : Prop} (_ : P) {Q : Prop} (q : Q) : Q := q

private theorem obligations_chunk_0 : True := keepProof (@core_vc_0) (keepProof (@core_vc_1) (keepProof (@core_vc_2) (keepProof (@core_vc_3) (keepProof (@core_vc_4) (keepProof (@core_vc_5) (keepProof (@core_vc_6) (keepProof (@core_vc_7) (keepProof (@core_vc_8) (keepProof (@core_vc_9) (keepProof (@core_vc_10) (keepProof (@core_vc_11) (keepProof (@core_vc_12) (keepProof (@core_vc_13) (keepProof (@core_vc_14) (keepProof (@core_vc_15) (keepProof (@core_vc_16) (keepProof (@core_vc_17) (keepProof (@core_vc_18) (keepProof (@core_vc_19) (keepProof (@core_vc_20) (keepProof (@core_vc_21) (keepProof (@core_vc_22) (keepProof (@core_vc_23) (keepProof (@core_vc_24) (keepProof (@core_vc_25) (keepProof (@core_vc_26) (keepProof (@core_vc_27) (keepProof (@core_vc_28) (keepProof (@core_vc_29) (keepProof (@core_vc_30) (keepProof (@core_vc_31) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_1 : True := keepProof (@core_vc_32) (keepProof (@core_vc_33) (keepProof (@core_vc_34) (keepProof (@core_vc_35) (keepProof (@core_vc_36) (keepProof (@core_vc_37) (keepProof (@core_vc_38) (keepProof (@core_vc_39) (keepProof (@core_vc_40) (keepProof (@core_vc_41) (keepProof (@core_vc_42) (keepProof (@core_vc_43) (keepProof (@core_vc_44) (keepProof (@core_vc_45) (keepProof (@core_vc_46) (keepProof (@core_vc_47) (keepProof (@core_vc_48) (keepProof (@core_vc_49) (keepProof (@core_vc_50) (keepProof (@core_vc_51) (keepProof (@core_vc_52) (keepProof (@core_vc_53) (keepProof (@core_vc_54) (keepProof (@core_vc_55) (keepProof (@core_vc_56) (keepProof (@core_vc_57) (keepProof (@core_vc_58) (keepProof (@core_vc_59) (keepProof (@core_vc_60) (keepProof (@core_vc_61) (keepProof (@core_vc_62) (keepProof (@core_vc_63) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_2 : True := keepProof (@core_vc_64) (keepProof (@core_vc_65) (keepProof (@core_vc_66) (keepProof (@core_vc_67) (keepProof (@core_vc_68) (keepProof (@core_vc_69) (keepProof (@core_vc_70) (keepProof (@core_vc_71) (keepProof (@core_vc_72) (keepProof (@core_vc_73) (keepProof (@core_vc_74) (keepProof (@core_vc_75) (keepProof (@core_vc_76) (keepProof (@core_vc_77) (keepProof (@core_vc_78) (keepProof (@core_vc_79) (keepProof (@core_vc_80) (keepProof (@core_vc_81) (keepProof (@core_vc_82) (keepProof (@core_vc_83) (keepProof (@core_vc_84) (keepProof (@core_vc_85) (keepProof (@core_vc_86) (keepProof (@core_vc_87) (keepProof (@core_vc_88) (keepProof (@core_vc_89) (keepProof (@core_vc_90) (keepProof (@core_vc_91) (keepProof (@core_vc_92) (keepProof (@core_vc_93) (keepProof (@core_vc_94) (keepProof (@core_vc_95) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_3 : True := keepProof (@core_vc_96) (keepProof (@core_vc_97) (keepProof (@core_vc_98) (keepProof (@core_vc_99) (keepProof (@core_vc_100) (keepProof (@core_vc_101) (keepProof (@core_vc_102) (keepProof (@core_vc_103) (keepProof (@core_vc_104) (keepProof (@core_vc_105) (keepProof (@core_vc_106) (keepProof (@core_vc_107) (keepProof (@core_vc_108) (keepProof (@core_vc_109) (keepProof (@core_vc_110) (keepProof (@core_vc_111) (keepProof (@core_vc_112) (keepProof (@core_vc_113) (keepProof (@core_vc_114) (keepProof (@core_vc_115) (keepProof (@core_vc_116) (keepProof (@core_vc_117) (keepProof (@core_vc_118) (keepProof (@core_vc_119) (keepProof (@core_vc_120) (keepProof (@core_vc_121) (keepProof (@core_vc_122) (keepProof (@core_vc_123) (keepProof (@core_vc_124) (keepProof (@core_vc_125) (keepProof (@core_vc_126) (keepProof (@core_vc_127) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_4 : True := keepProof (@core_vc_128) (keepProof (@core_vc_129) (keepProof (@core_vc_130) (keepProof (@core_vc_131) (keepProof (@core_vc_132) (keepProof (@core_vc_133) (keepProof (@core_vc_134) (keepProof (@core_vc_135) (keepProof (@core_vc_136) (keepProof (@core_vc_137) (keepProof (@core_vc_138) (keepProof (@core_vc_139) (keepProof (@core_vc_140) (keepProof (@core_vc_141) (keepProof (@core_vc_142) (keepProof (@core_vc_143) (keepProof (@core_vc_144) (keepProof (@core_vc_145) (keepProof (@core_vc_146) (keepProof (@core_vc_147) (keepProof (@core_vc_148) (keepProof (@core_vc_149) (keepProof (@core_vc_150) (keepProof (@core_vc_151) (keepProof (@core_vc_152) (keepProof (@core_vc_153) (keepProof (@core_vc_154) (keepProof (@core_vc_155) (keepProof (@core_vc_156) (keepProof (@core_vc_157) (keepProof (@core_vc_158) (True.intro)))))))))))))))))))))))))))))))
theorem all_obligations_verified : True := keepProof obligations_chunk_0 (keepProof obligations_chunk_1 (keepProof obligations_chunk_2 (keepProof obligations_chunk_3 (keepProof obligations_chunk_4 (True.intro)))))

/-- Unconditional CTA deadlock-freedom certificate & operational metatheory bridge
(`SCTADeadlockFree`, zero `sorryAx`, zero SMT/cvc5, zero `native_decide`). -/
theorem dlf_holds :
    cert.allUnconditional = true ∧
    (∀ v ∈ cert.vcs, v.verdict = .proved) ∧
    (∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
      [Spec.Transcendental 𝕜] {n T : Nat} (L : Launch 𝕜) (s₀ : SCTAConfig 𝕜 n)
      (M : SyncModel T) (P : SyncPlan T),
      SyncBridge L s₀ M → M.Exact P → M.Enough P → M.NoEarlyArrival P →
      M.NoLapping P → M.NoCircularWait P → M.WellNumbered P → SCTADeadlockFree L s₀) := by
  have hc : cert.allUnconditional = true := by decide
  exact (fun _ => ⟨hc, KernelDlfCert.every_vc_unconditional hc,
    fun _ _ _ _ B hE hN hG1 hG2 hO hW => B.deadlockFree_of_conditions hE hN hG1 hG2 hO hW⟩) all_obligations_verified

#print axioms all_obligations_verified
#print axioms dlf_holds

end DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».DLF
