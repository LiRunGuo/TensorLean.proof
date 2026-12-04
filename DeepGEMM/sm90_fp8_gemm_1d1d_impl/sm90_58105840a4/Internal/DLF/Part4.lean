import Reconstruct.DlfDrf.CertCore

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

theorem core_vc_128 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_19 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_13 = true) ∨ (x_18 = true) ∨ (x_6 = true))) →
    (x_2 = true) →
    (¬ (x_19 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_129 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_12 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_2 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_130 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_8 = true) ↔ (d_2 < d_4)) →
    ((x_9 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true))) →
    (x_2 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_131 (x_0 : Int) (x_1 : Int) (x_2 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_0)) →
    (x_2 = true) →
    False := by
  intros
  first | omega | grind
theorem core_vc_132 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_20 = true) ↔ (d_2 < d_4)) →
    ((x_21 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_12 = true) ∨ (x_19 = true) ∨ (x_20 = true))) →
    (x_2 = true) →
    (¬ (x_21 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_133 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_12 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_2 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_134 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_20 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true))) →
    (x_2 = true) →
    (¬ (x_20 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_135 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_30 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_25 = true) ∨ (x_29 = true) ∨ (x_22 = true))) →
    (x_2 = true) →
    (¬ (x_30 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_136 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_23 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true))) →
    (x_2 = true) →
    (¬ (x_23 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_137 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_19 = true) ↔ (d_2 < d_4)) →
    ((x_20 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true))) →
    (x_2 = true) →
    (¬ (x_20 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_138 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_31 = true) ↔ (d_2 < d_4)) →
    ((x_32 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_25 = true) ∨ (x_30 = true) ∨ (x_31 = true))) →
    (x_2 = true) →
    (¬ (x_32 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_139 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_23 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true))) →
    (x_2 = true) →
    (¬ (x_23 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_140 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_11 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_2 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_141 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_8 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true))) →
    (x_2 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_142 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_14 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_2 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_143 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_11 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_2 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_144 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_8 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true))) →
    (x_2 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_145 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_4 = true) ↔ (d_2 < d_0)) →
    ((x_15 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true))) →
    (x_2 = true) →
    (¬ (x_15 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_146 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_3 = true) ↔ (d_2 < d_1)) →
    ((x_17 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true))) →
    (x_2 = true) →
    (¬ (x_17 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_147 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_23 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true))) →
    (x_2 = true) →
    (¬ (x_23 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_148 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_20 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true))) →
    (x_2 = true) →
    (¬ (x_20 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_149 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_3 = true) ↔ (d_2 < d_0)) →
    ((x_17 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true))) →
    (x_2 = true) →
    (¬ (x_17 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_150 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((2 : Int) * x_0)
    let d_1 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_1 = d_1)) →
    ((x_11 = true) ↔ ((x_1 = true) ∨ (x_2 = true) ∨ (x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_151 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_4 = true) ↔ (d_2 < d_0)) →
    ((x_24 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true))) →
    (x_2 = true) →
    (¬ (x_24 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_152 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((2 : Int) * x_0)
    let d_1 : Int := (d_0 + (2 : Int))
    ((x_2 = true) ↔ (d_1 = d_1)) →
    ((x_11 = true) ↔ ((x_1 = true) ∨ (x_2 = true) ∨ (x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_153 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_19 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_17 = true) ∨ (x_16 = true) ∨ (x_18 = true) ∨ (x_13 = true))) →
    (x_2 = true) →
    (¬ (x_19 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_154 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_20 = true) ↔ (d_2 < d_4)) →
    ((x_21 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_16 = true) ∨ (x_19 = true) ∨ (x_20 = true))) →
    (x_2 = true) →
    (¬ (x_21 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_155 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    ((x_2 = true) ↔ (d_2 = d_0)) →
    ((x_4 = true) ↔ (d_2 < d_1)) →
    ((x_30 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_20 = true) ∨ (x_29 = true) ∨ (x_25 = true))) →
    (x_2 = true) →
    (¬ (x_30 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_156 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) :
    let d_0 : Int := ((2 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_0)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 - (1 : Int))
    let d_4 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_2 = d_3)) →
    ((x_31 = true) ↔ (d_2 < d_4)) →
    ((x_32 = true) ↔ ((x_3 = true) ∨ (x_4 = true) ∨ (x_5 = true) ∨ (x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true) ∨ (x_14 = true) ∨ (x_15 = true) ∨ (x_16 = true) ∨ (x_17 = true) ∨ (x_18 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_19 = true) ∨ (x_30 = true) ∨ (x_31 = true))) →
    (x_2 = true) →
    (¬ (x_32 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_157 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := (x_0 - (-1 : Int))
    let d_1 : Int := ((-1 : Int) + d_0)
    ((x_2 = true) ↔ (x_0 < (8 : Int))) →
    ((x_3 = true) ↔ ((x_1 = true) ∧ (x_2 = true))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ (d_1 < (8 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∨ (x_5 = true))) →
    (¬ (x_6 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_158 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_0 - (1 : Int))
    let d_1 : Int := (d_0 - (-1 : Int))
    let d_2 : Int := ((-1 : Int) + d_1)
    let d_3 : Int := (x_0 + (1 : Int))
    let d_4 : Int := ((-2 : Int) + d_3)
    ((x_2 = true) ↔ (x_0 < (8 : Int))) →
    ((x_3 = true) ↔ ((x_1 = true) ∧ (x_2 = true))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ (d_2 < (8 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∨ (x_5 = true))) →
    ((x_7 = true) ↔ (d_4 < (8 : Int))) →
    ((x_8 = true) ↔ ((x_4 = true) ∨ (x_7 = true))) →
    ((x_9 = true) ↔ ((x_6 = true) ∧ (x_8 = true))) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first | omega | grind

def cert : KernelDlfCert :=
  { kernelName := "sm90_fp8_gemm_1d1d_impl"
    instanceTag := "58105840a4"
    arch := "sm90"
    loweredModule := "Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d.sm90.sm90_fp8_gemm_1d1d"
    ptxPath := "compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d1d/sm90/sm90_fp8_gemm_1d1d.ptx"
    ntid := 384
    totalObligations := 2206
    unconditionalCount := 2206
    knownIssues := []
    vcs := [
    { idx := 0, name := "v0: align mbarrier 200704: group 0's and group 8's loops run alike (z3, answered before, with the count functions' facts) [dlf_sm90_fp8_gemm", verdict := .proved, count := 48 },
    { idx := 1, name := "v2: align mbarrier 200704: group 0's phases and group 8's batches at iterations 1 to 3 another follows (cvc5, answered before, with the coun", verdict := .proved, count := 185 },
    { idx := 28, name := "v28: align mbarrier 200736: group 0's and group 6's loops run alike (cvc5, answered beside, with the count functions' facts) [dlf_sm90_fp8_g", verdict := .proved, count := 36 },
    { idx := 216, name := "v1: mbarrier 200704: range (cvc5, answered before, with the count functions' facts)", verdict := .proved, count := 4 },
    { idx := 217, name := "v4: mbarrier 200736: groups 0 and 6 contribute to as many phases (cvc5, answered beside, with the count functions' facts)", verdict := .proved, count := 12 },
    { idx := 220, name := "v5: mbarrier 200712: bytes (33792 expected, (((box[320] + box[448]) + box[64]) + box[192]) loaded a phase; by group [(8, (33792, (((box[320]", verdict := .proved, count := 4 },
    { idx := 236, name := "v20: barrier 8: group 0 takes part in at most one round more than every group (cvc5, answered before, with the count functions' facts)", verdict := .proved, count := 8 },
    { idx := 240, name := "v24: barrier 8: the round after every group's is left incomplete (cvc5, answered before, with the count functions' facts)", verdict := .proved, count := 2 },
    { idx := 241, name := "v25: barrier 8: group 0's bar.sync at body index 2 of its loop gets its round (cvc5, answered before, with the count functions' facts)", verdict := .proved, count := 8 },
    { idx := 244, name := "v28: barrier 8: group 1's bar.sync at body index 3 of its loop gets its round (cvc5, answered in this process, with the count functions' fac", verdict := .proved, count := 8 },
    { idx := 262, name := "v47: wgmma: the threads of warpgroup 0 issue as many operations (cvc5, answered before, with the count functions' facts)", verdict := .proved, count := 6 },
    { idx := 268, name := "v53: mbarrier 200704: group 0's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 284 (cvc5, an", verdict := .proved, count := 32 },
    { idx := 269, name := "v52: mbarrier 200704: group 0's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 284 (cvc5, an", verdict := .proved, count := 32 },
    { idx := 270, name := "v55: mbarrier 200704: group 0's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 284 (cvc5, an", verdict := .proved, count := 32 },
    { idx := 271, name := "v57: mbarrier 200704: group 0's phase at iteration k + 1 of the loop at site 284, after its body at place 1 (cvc5, answered before, with the", verdict := .proved, count := 128 },
    { idx := 272, name := "v54: mbarrier 200704: group 0's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 284 (cvc5, an", verdict := .proved, count := 32 },
    { idx := 275, name := "v60: mbarrier 200736: group 0's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, answer", verdict := .proved, count := 80 },
    { idx := 282, name := "v64: mbarrier 200736: group 0's batches: before iteration k + 1 of the loop at site 284, those before k and k's (cvc5, answered before, with", verdict := .proved, count := 20 },
    { idx := 320, name := "v104: barrier 8: group 0's rounds: before iteration k + 1 of the loop at site 284, those before k and k's (cvc5, answered before, with the c", verdict := .proved, count := 8 },
    { idx := 321, name := "v105: warpgroup 0: group 0's issues: before iteration k + 1 of the loop at site 284, those before k and k's (cvc5, answered before, with the", verdict := .proved, count := 16 },
    { idx := 322, name := "v106: warpgroup 0: group 0's commits: before iteration k + 1 of the loop at site 284, those before k and k's (cvc5, answered before, with th", verdict := .proved, count := 16 },
    { idx := 325, name := "v109: warpgroup 0: group 0's issues before body index 2: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, wi", verdict := .proved, count := 32 },
    { idx := 326, name := "v110: warpgroup 0: group 0's issues before body index 4: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, wi", verdict := .proved, count := 32 },
    { idx := 327, name := "v111: warpgroup 0: group 0's issues before body index 6: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, wi", verdict := .proved, count := 32 },
    { idx := 328, name := "v112: warpgroup 0: group 0's issues before body index 8: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, wi", verdict := .proved, count := 32 },
    { idx := 329, name := "v113: warpgroup 0: group 0's issues before body index 16: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 64 },
    { idx := 330, name := "v114: warpgroup 0: group 0's issues before body index 18: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 331, name := "v116: warpgroup 0: group 0's issues before body index 22: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 332, name := "v115: warpgroup 0: group 0's issues before body index 20: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 333, name := "v118: warpgroup 0: group 0's issues before body index 32: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 334, name := "v117: warpgroup 0: group 0's issues before body index 30: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 64 },
    { idx := 335, name := "v119: warpgroup 0: group 0's issues before body index 34: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 336, name := "v120: warpgroup 0: group 0's issues before body index 36: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 337, name := "v121: warpgroup 0: group 0's issues before body index 44: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 64 },
    { idx := 338, name := "v122: warpgroup 0: group 0's issues before body index 46: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 339, name := "v124: warpgroup 0: group 0's issues before body index 50: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 340, name := "v123: warpgroup 0: group 0's issues before body index 48: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 341, name := "v126: warpgroup 0: group 0's commits before body index 25: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, ", verdict := .proved, count := 64 },
    { idx := 342, name := "v125: warpgroup 0: group 0's commits before body index 11: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, ", verdict := .proved, count := 64 },
    { idx := 345, name := "v127: warpgroup 0: group 0's commits before body index 39: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, ", verdict := .proved, count := 64 },
    { idx := 348, name := "v128: warpgroup 0: group 0's commits before body index 53: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, ", verdict := .proved, count := 32 },
    { idx := 351, name := "v136: warpgroup 0: group 0's issues before body index 52: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, w", verdict := .proved, count := 32 },
    { idx := 352, name := "v129: warpgroup 0: group 0's commits before body index 10: from iteration k to k + 1, in the body at place 0 of the loop at site 284 (cvc5, ", verdict := .proved, count := 32 },
    { idx := 1543, name := "v1329: mbarrier 200736: group 8's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 90 (cvc5, a", verdict := .proved, count := 4 },
    { idx := 1544, name := "v1331: mbarrier 200736: group 8's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 90 (cvc5, a", verdict := .proved, count := 4 },
    { idx := 1545, name := "v1330: mbarrier 200736: group 8's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 90 (cvc5, a", verdict := .proved, count := 4 },
    { idx := 1547, name := "v1332: mbarrier 200736: group 8's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 90 (cvc5, a", verdict := .proved, count := 4 },
    { idx := 1549, name := "v1335: mbarrier 200736: group 8's phase at iteration k + 1 of the loop at site 90, after its body at place 2 (cvc5, answered before, with th", verdict := .proved, count := 4 },
    { idx := 1550, name := "v1334: mbarrier 200736: group 8's phase at iteration k + 1 of the loop at site 90, after its body at place 1 (cvc5, answered before, with th", verdict := .proved, count := 4 },
    { idx := 1556, name := "v1333: mbarrier 200736: group 8's phase at iteration k + 1 of the loop at site 90, after its body at place 0 (cvc5, answered before, with th", verdict := .proved, count := 4 },
    { idx := 1561, name := "v1336: mbarrier 200736: group 8's phase at iteration k + 1 of the loop at site 90, after its body at place 3 (cvc5, answered before, with th", verdict := .proved, count := 4 },
    { idx := 1591, name := "v1376: G1 mbarrier 200704: g8@{ i := 5, j := some 0, sub := [1] } (phase J) before g8@{ i := 5, j := some 0, sub := [1] } (phase J+1) (cvc5,", verdict := .proved, count := 30 },
    { idx := 1593, name := "v1379: G1 mbarrier 200704: g8@{ i := 5, j := some 0, sub := [1] } (phase J) before g8@{ i := 5, j := some 0, sub := [4] } (phase J+1) (z3, a", verdict := .proved, count := 10 },
    { idx := 1617, name := "v1401: G2 mbarrier 200704: g0@{ i := 4, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 4 },
    { idx := 1619, name := "v1402: G2 mbarrier 200704: g1@{ i := 4, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 1 },
    { idx := 1620, name := "v1404: G2 mbarrier 200704: g3@{ i := 4, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, with the count functio", verdict := .proved, count := 1 },
    { idx := 1623, name := "v1409: G1 mbarrier 200736: g0@{ i := 4, j := some 0, sub := [13] } (phase J) before g0@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1624, name := "v1411: G1 mbarrier 200736: g0@{ i := 4, j := some 0, sub := [13] } (phase J) before g4@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1626, name := "v1406: G2 mbarrier 200704: g5@{ i := 4, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 1 },
    { idx := 1627, name := "v1408: G2 mbarrier 200704: g7@{ i := 4, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 1 },
    { idx := 1628, name := "v1415: G1 mbarrier 200736: g2@{ i := 4, j := some 0, sub := [13] } (phase J) before g4@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 4 },
    { idx := 1630, name := "v1417: G1 mbarrier 200736: g4@{ i := 4, j := some 0, sub := [13] } (phase J) before g0@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1632, name := "v1413: G1 mbarrier 200736: g2@{ i := 4, j := some 0, sub := [13] } (phase J) before g0@{ i := 4, j := some 0, sub := [13] } (phase J+1) (z3,", verdict := .proved, count := 1 },
    { idx := 1633, name := "v1410: G1 mbarrier 200736: g0@{ i := 4, j := some 0, sub := [13] } (phase J) before g2@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1637, name := "v1414: G1 mbarrier 200736: g2@{ i := 4, j := some 0, sub := [13] } (phase J) before g2@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1638, name := "v1425: G2 mbarrier 200736: g8@{ i := 5, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 1 },
    { idx := 1639, name := "v1426: G1 mbarrier 200712: g8@{ i := 5, j := some 0, sub := [7] } (phase J) before g8@{ i := 5, j := some 0, sub := [7] } (phase J+1) (z3, a", verdict := .proved, count := 30 },
    { idx := 1640, name := "v1420: G1 mbarrier 200736: g4@{ i := 4, j := some 0, sub := [13] } (phase J) before g6@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1641, name := "v1427: G1 mbarrier 200712: g8@{ i := 5, j := some 0, sub := [7] } (phase J) before g8@{ i := 5, j := some 0, sub := [8] } (phase J+1) (z3, a", verdict := .proved, count := 20 },
    { idx := 1663, name := "v1423: G1 mbarrier 200736: g6@{ i := 4, j := some 0, sub := [13] } (phase J) before g4@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1666, name := "v1424: G1 mbarrier 200736: g6@{ i := 4, j := some 0, sub := [13] } (phase J) before g6@{ i := 4, j := some 0, sub := [13] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1667, name := "v1451: G2 mbarrier 200712: g0@{ i := 4, j := some 0, sub := [14] } (phase J) before a contribution of phase J+1 (cvc5, with the count functi", verdict := .proved, count := 1 },
    { idx := 1668, name := "v1453: G2 mbarrier 200712: g2@{ i := 4, j := some 0, sub := [14] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 3 },
    { idx := 1669, name := "v1452: G2 mbarrier 200712: g1@{ i := 4, j := some 0, sub := [13] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1670, name := "v1454: G2 mbarrier 200712: g3@{ i := 4, j := some 0, sub := [13] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1671, name := "v1456: G2 mbarrier 200712: g5@{ i := 4, j := some 0, sub := [13] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1674, name := "v1458: G2 mbarrier 200712: g7@{ i := 4, j := some 0, sub := [13] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1675, name := "v1461: G1 mbarrier 200744: g0@{ i := 4, j := some 0, sub := [27] } (phase J) before g4@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1677, name := "v1459: G1 mbarrier 200744: g0@{ i := 4, j := some 0, sub := [27] } (phase J) before g0@{ i := 4, j := some 0, sub := [27] } (phase J+1) (z3,", verdict := .proved, count := 2 },
    { idx := 1678, name := "v1465: G1 mbarrier 200744: g2@{ i := 4, j := some 0, sub := [27] } (phase J) before g4@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 3 },
    { idx := 1680, name := "v1467: G1 mbarrier 200744: g4@{ i := 4, j := some 0, sub := [27] } (phase J) before g0@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1682, name := "v1464: G1 mbarrier 200744: g2@{ i := 4, j := some 0, sub := [27] } (phase J) before g2@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1684, name := "v1471: G1 mbarrier 200744: g6@{ i := 4, j := some 0, sub := [27] } (phase J) before g0@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1685, name := "v1472: G1 mbarrier 200744: g6@{ i := 4, j := some 0, sub := [27] } (phase J) before g2@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1686, name := "v1463: G1 mbarrier 200744: g2@{ i := 4, j := some 0, sub := [27] } (phase J) before g0@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1687, name := "v1460: G1 mbarrier 200744: g0@{ i := 4, j := some 0, sub := [27] } (phase J) before g2@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1688, name := "v1470: G1 mbarrier 200744: g4@{ i := 4, j := some 0, sub := [27] } (phase J) before g6@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1697, name := "v1473: G1 mbarrier 200744: g6@{ i := 4, j := some 0, sub := [27] } (phase J) before g4@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1706, name := "v1475: G2 mbarrier 200744: g8@{ i := 5, j := some 0, sub := [6] } (phase J) before a contribution of phase J+1 (z3, with the count functions", verdict := .proved, count := 1 },
    { idx := 1716, name := "v1474: G1 mbarrier 200744: g6@{ i := 4, j := some 0, sub := [27] } (phase J) before g6@{ i := 4, j := some 0, sub := [27] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1717, name := "v1503: G2 mbarrier 200720: g2@{ i := 4, j := some 0, sub := [28] } (phase J) before a contribution of phase J+1 (cvc5, with the count functi", verdict := .proved, count := 4 },
    { idx := 1719, name := "v1504: G2 mbarrier 200720: g3@{ i := 4, j := some 0, sub := [26] } (phase J) before a contribution of phase J+1 (cvc5, with the count functi", verdict := .proved, count := 1 },
    { idx := 1720, name := "v1502: G2 mbarrier 200720: g1@{ i := 4, j := some 0, sub := [26] } (phase J) before a contribution of phase J+1 (cvc5, with the count functi", verdict := .proved, count := 1 },
    { idx := 1722, name := "v1506: G2 mbarrier 200720: g5@{ i := 4, j := some 0, sub := [26] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1724, name := "v1511: G1 mbarrier 200752: g0@{ i := 4, j := some 0, sub := [41] } (phase J) before g4@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1725, name := "v1508: G2 mbarrier 200720: g7@{ i := 4, j := some 0, sub := [26] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1727, name := "v1509: G1 mbarrier 200752: g0@{ i := 4, j := some 0, sub := [41] } (phase J) before g0@{ i := 4, j := some 0, sub := [41] } (phase J+1) (z3,", verdict := .proved, count := 2 },
    { idx := 1728, name := "v1515: G1 mbarrier 200752: g2@{ i := 4, j := some 0, sub := [41] } (phase J) before g4@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 4 },
    { idx := 1730, name := "v1517: G1 mbarrier 200752: g4@{ i := 4, j := some 0, sub := [41] } (phase J) before g0@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1733, name := "v1513: G1 mbarrier 200752: g2@{ i := 4, j := some 0, sub := [41] } (phase J) before g0@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1734, name := "v1514: G1 mbarrier 200752: g2@{ i := 4, j := some 0, sub := [41] } (phase J) before g2@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1737, name := "v1510: G1 mbarrier 200752: g0@{ i := 4, j := some 0, sub := [41] } (phase J) before g2@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1738, name := "v1525: G2 mbarrier 200752: g8@{ i := 5, j := some 0, sub := [12] } (phase J) before a contribution of phase J+1 (cvc5, with the count functi", verdict := .proved, count := 1 },
    { idx := 1740, name := "v1527: G1 mbarrier 200728: g8@{ i := 5, j := some 0, sub := [19] } (phase J) before g8@{ i := 5, j := some 0, sub := [20] } (phase J+1) (cvc", verdict := .proved, count := 10 },
    { idx := 1746, name := "v1520: G1 mbarrier 200752: g4@{ i := 4, j := some 0, sub := [41] } (phase J) before g6@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1749, name := "v1524: G1 mbarrier 200752: g6@{ i := 4, j := some 0, sub := [41] } (phase J) before g6@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1759, name := "v1523: G1 mbarrier 200752: g6@{ i := 4, j := some 0, sub := [41] } (phase J) before g4@{ i := 4, j := some 0, sub := [41] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1767, name := "v1552: G2 mbarrier 200728: g1@{ i := 4, j := some 0, sub := [39] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1768, name := "v1551: G2 mbarrier 200728: g0@{ i := 4, j := some 0, sub := [42] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 4 },
    { idx := 1769, name := "v1554: G2 mbarrier 200728: g3@{ i := 4, j := some 0, sub := [39] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1772, name := "v1556: G2 mbarrier 200728: g5@{ i := 4, j := some 0, sub := [39] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1773, name := "v1559: G1 mbarrier 200760: g0@{ i := 4, j := some 0, sub := [55] } (phase J) before g0@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1774, name := "v1561: G1 mbarrier 200760: g0@{ i := 4, j := some 0, sub := [55] } (phase J) before g4@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 2 },
    { idx := 1776, name := "v1558: G2 mbarrier 200728: g7@{ i := 4, j := some 0, sub := [39] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1778, name := "v1565: G1 mbarrier 200760: g2@{ i := 4, j := some 0, sub := [55] } (phase J) before g4@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 3 },
    { idx := 1780, name := "v1567: G1 mbarrier 200760: g4@{ i := 4, j := some 0, sub := [55] } (phase J) before g0@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1782, name := "v1560: G1 mbarrier 200760: g0@{ i := 4, j := some 0, sub := [55] } (phase J) before g2@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1784, name := "v1571: G1 mbarrier 200760: g6@{ i := 4, j := some 0, sub := [55] } (phase J) before g0@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1785, name := "v1572: G1 mbarrier 200760: g6@{ i := 4, j := some 0, sub := [55] } (phase J) before g2@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1786, name := "v1563: G1 mbarrier 200760: g2@{ i := 4, j := some 0, sub := [55] } (phase J) before g0@{ i := 4, j := some 0, sub := [55] } (phase J+1) (z3,", verdict := .proved, count := 1 },
    { idx := 1787, name := "v1573: G1 mbarrier 200760: g6@{ i := 4, j := some 0, sub := [55] } (phase J) before g4@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1788, name := "v1570: G1 mbarrier 200760: g4@{ i := 4, j := some 0, sub := [55] } (phase J) before g6@{ i := 4, j := some 0, sub := [55] } (phase J+1) (z3,", verdict := .proved, count := 1 },
    { idx := 1789, name := "v1576: G1 barrier 0: g0@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved, count := 169 },
    { idx := 1792, name := "v1564: G1 mbarrier 200760: g2@{ i := 4, j := some 0, sub := [55] } (phase J) before g2@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1905, name := "v1575: G2 mbarrier 200760: g8@{ i := 5, j := some 0, sub := [18] } (phase J) before a contribution of phase J+1 (z3, with the count function", verdict := .proved, count := 1 },
    { idx := 1944, name := "v1574: G1 mbarrier 200760: g6@{ i := 4, j := some 0, sub := [55] } (phase J) before g6@{ i := 4, j := some 0, sub := [55] } (phase J+1) (cvc", verdict := .proved, count := 1 },
    { idx := 1974, name := "v1761: G1 barrier 8: g0@{ i := 4, j := some 2, sub := [] } (round J) before g1@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 2 },
    { idx := 1975, name := "v1760: G1 barrier 8: g0@{ i := 4, j := some 2, sub := [] } (round J) before g1@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 32 },
    { idx := 1977, name := "v1759: G1 barrier 8: g0@{ i := 4, j := some 2, sub := [] } (round J) before g0@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 1980, name := "v1763: G1 barrier 8: g0@{ i := 4, j := some 2, sub := [] } (round J) before g2@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 1981, name := "v1768: G1 barrier 8: g0@{ i := 4, j := some 3, sub := [] } (round J) before g1@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 2 },
    { idx := 1982, name := "v1769: G1 barrier 8: g0@{ i := 4, j := some 3, sub := [] } (round J) before g1@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 32 },
    { idx := 1983, name := "v1766: G1 barrier 8: g0@{ i := 4, j := some 3, sub := [] } (round J) before g0@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 1986, name := "v1770: G1 barrier 8: g0@{ i := 4, j := some 3, sub := [] } (round J) before g2@{ i := 4, j := some 1, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 1991, name := "v1775: G1 barrier 8: g1@{ i := 4, j := some 2, sub := [] } (round J) before g0@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 6 },
    { idx := 1993, name := "v1777: G1 barrier 8: g1@{ i := 4, j := some 2, sub := [] } (round J) before g1@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 1996, name := "v1779: G1 barrier 8: g1@{ i := 4, j := some 2, sub := [] } (round J) before g2@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 1998, name := "v1782: G1 barrier 8: g1@{ i := 4, j := some 3, sub := [] } (round J) before g0@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2000, name := "v1784: G1 barrier 8: g1@{ i := 4, j := some 3, sub := [] } (round J) before g1@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 2002, name := "v1786: G1 barrier 8: g1@{ i := 4, j := some 3, sub := [] } (round J) before g2@{ i := 4, j := some 1, sub := [] } (round J+1) (z3, with the ", verdict := .proved, count := 4 },
    { idx := 2006, name := "v1791: G1 barrier 8: g2@{ i := 4, j := some 1, sub := [] } (round J) before g0@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 2011, name := "v1797: G1 barrier 8: g2@{ i := 4, j := some 1, sub := [] } (round J) before g3@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 2 },
    { idx := 2014, name := "v1795: G1 barrier 8: g2@{ i := 4, j := some 1, sub := [] } (round J) before g2@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2015, name := "v1798: G1 barrier 8: g2@{ i := 4, j := some 2, sub := [] } (round J) before g0@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 2017, name := "v1804: G1 barrier 8: g2@{ i := 4, j := some 2, sub := [] } (round J) before g3@{ i := 4, j := some 1, sub := [] } (round J+1) (cvc5, answere", verdict := .proved, count := 2 },
    { idx := 2021, name := "v1802: G1 barrier 8: g2@{ i := 4, j := some 2, sub := [] } (round J) before g2@{ i := 4, j := some 1, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2028, name := "v1811: G1 barrier 8: g3@{ i := 4, j := some 1, sub := [] } (round J) before g2@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2030, name := "v1813: G1 barrier 8: g3@{ i := 4, j := some 1, sub := [] } (round J) before g3@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2031, name := "v1814: G1 barrier 8: g3@{ i := 4, j := some 2, sub := [] } (round J) before g0@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 4 },
    { idx := 2035, name := "v1818: G1 barrier 8: g3@{ i := 4, j := some 2, sub := [] } (round J) before g2@{ i := 4, j := some 1, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2037, name := "v1822: G2 barrier 8: g0@{ i := 4, j := some 2, sub := [] } (round J) before a use of round J+1 (cvc5, with the count functions' facts)", verdict := .proved, count := 8 },
    { idx := 2038, name := "v1820: G1 barrier 8: g3@{ i := 4, j := some 2, sub := [] } (round J) before g3@{ i := 4, j := some 1, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 2 },
    { idx := 2039, name := "v1823: G2 barrier 8: g0@{ i := 4, j := some 3, sub := [] } (round J) before a use of round J+1 (cvc5, with the count functions' facts)", verdict := .proved, count := 8 },
    { idx := 2048, name := "v1831: G1 barrier 9: g4@{ i := 4, j := some 2, sub := [] } (round J) before g4@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 2056, name := "v1838: G1 barrier 9: g4@{ i := 4, j := some 3, sub := [] } (round J) before g4@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 2066, name := "v1849: G1 barrier 9: g5@{ i := 4, j := some 2, sub := [] } (round J) before g5@{ i := 4, j := some 3, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 2074, name := "v1856: G1 barrier 9: g5@{ i := 4, j := some 3, sub := [] } (round J) before g5@{ i := 4, j := some 2, sub := [] } (round J+1) (cvc5, with th", verdict := .proved, count := 1 },
    { idx := 2157, name := "v1944: phase by alignment, mbarrier 200704: group 2's wait at 0.0 in iterations 0 to 11 gets its batch from group 8 (cvc5, answered in this ", verdict := .proved, count := 32 },
    { idx := 2166, name := "v1951: phase by alignment, mbarrier 200736: group 8's wait at 0.0 in iterations 0 to 11 gets its batch from group 2 (cvc5, answered beside, ", verdict := .proved, count := 16 }
  ] }


end DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».DLF
