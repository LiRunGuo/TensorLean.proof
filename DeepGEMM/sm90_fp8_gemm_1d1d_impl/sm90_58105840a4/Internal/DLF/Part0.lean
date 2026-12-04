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

theorem core_vc_0 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Int) (x_10 : Int) (x_11 : Int) (x_12 : Int) (x_13 : Int) (x_14 : Int) (vc_h_0 : (x_9 = ((if (x_1 ≥ (2147483648 : Int)) then (x_1 - (4294967296 : Int)) else x_1) + (127 : Int)))) (vc_h_1 : (x_10 = ((if (x_9 < (0 : Int)) then (x_9 + (4294967296 : Int)) else x_9) / (128 : Int)))) (vc_h_2 : (x_11 = ((if (x_9 < (0 : Int)) then (x_9 + (4294967296 : Int)) else x_9) / (4 : Int)))) (vc_h_3 : (x_12 = (if (((132 : Int) + x_0) < (0 : Int)) then (((132 : Int) + x_0) + (4294967296 : Int)) else ((132 : Int) + x_0)))) (vc_h_4 : (x_13 = (if (((((32 : Int) * (x_11 / (32 : Int))) - x_12) + (131 : Int)) ≥ (0 : Int)) then (((((32 : Int) * (x_11 / (32 : Int))) - x_12) + (131 : Int)) / (132 : Int)) else (- ((- ((((32 : Int) * (x_11 / (32 : Int))) - x_12) + (131 : Int))) / (132 : Int)))))) (vc_h_5 : (x_14 = (if ((((x_10 * (32 : Int)) - x_12) + (131 : Int)) ≥ (0 : Int)) then ((((x_10 * (32 : Int)) - x_12) + (131 : Int)) / (132 : Int)) else (- ((- (((x_10 * (32 : Int)) - x_12) + (131 : Int))) / (132 : Int)))))) (vc_h_6 : ((0 : Int) ≤ x_0)) (vc_h_7 : ((x_2 = true) ↔ (x_0 ≥ (x_10 * (32 : Int))))) (vc_h_8 : ((x_3 = true) ↔ (¬ (x_2 = true)))) (vc_h_9 : ((x_4 = true) ↔ (¬ (x_3 = true)))) (vc_h_10 : ((x_5 = true) ↔ ((x_4 = true) ∨ (x_3 = true)))) (vc_h_11 : ((x_6 = true) ↔ (((if ((0 : Int) ≤ x_13) then x_13 else (0 : Int)) + (1 : Int)) = ((if ((0 : Int) ≤ x_14) then x_14 else (0 : Int)) + (1 : Int))))) (vc_h_12 : ((x_7 = true) ↔ ((x_4 = true) ∨ (x_6 = true)))) (vc_h_13 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_7 = true)))) (vc_h_14 : (¬ (x_8 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_1 :
    (¬ True) →
    False := by
  intros
  first | omega | grind
theorem core_vc_2 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Int) (x_9 : Int) (x_10 : Int) (x_11 : Int) (vc_h_0 : (x_8 = ((if (x_1 ≥ (2147483648 : Int)) then (x_1 - (4294967296 : Int)) else x_1) + (127 : Int)))) (vc_h_1 : (x_9 = ((if (x_8 < (0 : Int)) then (x_8 + (4294967296 : Int)) else x_8) / (4 : Int)))) (vc_h_2 : (x_10 = (if (((132 : Int) + x_0) < (0 : Int)) then (((132 : Int) + x_0) + (4294967296 : Int)) else ((132 : Int) + x_0)))) (vc_h_3 : (x_11 = (if (((((32 : Int) * (x_9 / (32 : Int))) - x_10) + (131 : Int)) ≥ (0 : Int)) then (((((32 : Int) * (x_9 / (32 : Int))) - x_10) + (131 : Int)) / (132 : Int)) else (- ((- ((((32 : Int) * (x_9 / (32 : Int))) - x_10) + (131 : Int))) / (132 : Int)))))) (vc_h_4 : ((x_3 = true) ↔ (¬ (x_2 = true)))) (vc_h_5 : ((x_4 = true) ↔ ((x_3 = true) ∨ (x_2 = true)))) (vc_h_6 : ((x_5 = true) ↔ (((if ((0 : Int) ≤ x_11) then x_11 else (0 : Int)) + (1 : Int)) = ((if ((0 : Int) ≤ x_11) then x_11 else (0 : Int)) + (1 : Int))))) (vc_h_7 : ((x_6 = true) ↔ ((x_3 = true) ∨ (x_5 = true)))) (vc_h_8 : ((x_7 = true) ↔ ((x_4 = true) ∧ (x_6 = true)))) (vc_h_9 : (¬ (x_7 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_3 (x_0 : Bool) :
    let d_0 : Int := ((512 : Int) + (512 : Int))
    let d_1 : Int := (d_0 + (16384 : Int))
    let d_2 : Int := (d_1 + (16384 : Int))
    ((x_0 = true) ↔ (d_2 ≤ (1048575 : Int))) →
    (¬ (x_0 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_4 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (if (x_1 = true) then x_0 else (0 : Int))
    ((x_2 = true) ↔ (d_0 = d_0)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_5 (x_0 : Bool) :
    let d_0 : Int := ((512 : Int) + (512 : Int))
    let d_1 : Int := (d_0 + (16384 : Int))
    let d_2 : Int := (d_1 + (16384 : Int))
    ((x_0 = true) ↔ ((33792 : Int) = d_2)) →
    (¬ (x_0 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_6 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (if (x_1 = true) then x_0 else (0 : Int))
    let d_1 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_0 ≤ d_1)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_7 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_2 = true) ↔ ((if (x_1 = true) then x_0 else (0 : Int)) < (if (x_1 = true) then x_0 else (0 : Int))))) (vc_h_1 : ((x_3 = true) ↔ (((((if (x_2 = true) then (1 : Int) else (0 : Int)) + (if (x_2 = true) then (31 : Int) else (0 : Int))) + (if (x_2 = true) then (3 : Int) else (0 : Int))) + (if (x_2 = true) then (93 : Int) else (0 : Int))) < (128 : Int)))) (vc_h_2 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_8 (x_0 : Int) (x_1 : Int) (x_2 : Int) (f_0 : Int → Int) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_1 : ((x_5 = true) ↔ (x_0 < x_1))) (vc_h_2 : ((x_6 = true) ↔ (x_2 = (f_0 x_1)))) (vc_h_3 : ((x_7 = true) ↔ (x_1 = ((f_0 x_1) + ((0 : Int) - x_1))))) (vc_h_4 : ((x_8 = true) ↔ ((f_0 x_0) = ((2 : Int) * x_0)))) (vc_h_5 : ((x_9 = true) ↔ ((0 : Int) < x_1))) (vc_h_6 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_9 = true)))) (vc_h_7 : ((x_11 = true) ↔ ((f_0 x_0) < (if (x_10 = true) then x_2 else (0 : Int))))) (vc_h_8 : (x_3 = true)) (vc_h_9 : (x_4 = true)) (vc_h_10 : (x_5 = true)) (vc_h_11 : (x_6 = true)) (vc_h_12 : (x_7 = true)) (vc_h_13 : (x_8 = true)) (vc_h_14 : (¬ (x_11 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_9 (x_0 : Int) (x_1 : Int) (x_2 : Int) (f_0 : Int → Int) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_1 : ((x_5 = true) ↔ (x_0 < x_1))) (vc_h_2 : ((x_6 = true) ↔ (x_2 = (f_0 x_1)))) (vc_h_3 : ((x_7 = true) ↔ (x_1 = ((f_0 x_1) + ((0 : Int) - x_1))))) (vc_h_4 : ((x_8 = true) ↔ ((f_0 x_0) = ((2 : Int) * x_0)))) (vc_h_5 : ((x_9 = true) ↔ ((0 : Int) < x_1))) (vc_h_6 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_9 = true)))) (vc_h_7 : ((x_11 = true) ↔ (((f_0 x_0) + (1 : Int)) < (if (x_10 = true) then x_2 else (0 : Int))))) (vc_h_8 : (x_3 = true)) (vc_h_9 : (x_4 = true)) (vc_h_10 : (x_5 = true)) (vc_h_11 : (x_6 = true)) (vc_h_12 : (x_7 = true)) (vc_h_13 : (x_8 = true)) (vc_h_14 : (¬ (x_11 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_10 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := ((128 : Int) * x_0)
    let d_1 : Int := (if (x_1 = true) then d_0 else (0 : Int))
    ((x_2 = true) ↔ (d_1 = d_1)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_11 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Int) (x_7 : Int) (vc_h_0 : (x_6 = (if (((32 : Int) + (x_1 * (4 : Int))) < (0 : Int)) then (((32 : Int) + (x_1 * (4 : Int))) + (4294967296 : Int)) else ((32 : Int) + (x_1 * (4 : Int)))))) (vc_h_1 : (x_7 = (((((8 : Int) * x_0) - (1 : Int)) + (if (x_4 = true) then x_1 else (x_1 + (1 : Int)))) - ((x_6 / (4 : Int)) % (2 : Int))))) (vc_h_2 : ((x_2 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_3 : ((x_3 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (1 : Int)))) (vc_h_4 : ((x_4 = true) ↔ (((((8 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((8 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((x_7 - ((2 : Int) * (x_7 / (2 : Int)))) = (0 : Int)))) (vc_h_6 : (x_2 = true)) (vc_h_7 : (x_3 = true)) (vc_h_8 : (¬ (x_5 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_12 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Int) (x_7 : Int) (vc_h_0 : (x_6 = (if ((x_1 * (4 : Int)) < (0 : Int)) then ((x_1 * (4 : Int)) + (4294967296 : Int)) else (x_1 * (4 : Int))))) (vc_h_1 : (x_7 = (((((8 : Int) * x_0) - (1 : Int)) + (if (x_4 = true) then x_1 else (x_1 + (1 : Int)))) - ((x_6 / (4 : Int)) % (2 : Int))))) (vc_h_2 : ((x_2 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_3 : ((x_3 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (0 : Int)))) (vc_h_4 : ((x_4 = true) ↔ (((((8 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((8 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((x_7 - ((2 : Int) * (x_7 / (2 : Int)))) = (0 : Int)))) (vc_h_6 : (x_2 = true)) (vc_h_7 : (x_3 = true)) (vc_h_8 : (¬ (x_5 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_13 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Int) (x_7 : Int) (vc_h_0 : (x_6 = (if (((96 : Int) + (x_1 * (4 : Int))) < (0 : Int)) then (((96 : Int) + (x_1 * (4 : Int))) + (4294967296 : Int)) else ((96 : Int) + (x_1 * (4 : Int)))))) (vc_h_1 : (x_7 = (((((8 : Int) * x_0) - (1 : Int)) + (if (x_4 = true) then x_1 else (x_1 + (1 : Int)))) - ((x_6 / (4 : Int)) % (2 : Int))))) (vc_h_2 : ((x_2 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_3 : ((x_3 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (3 : Int)))) (vc_h_4 : ((x_4 = true) ↔ (((((8 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((8 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((x_7 - ((2 : Int) * (x_7 / (2 : Int)))) = (0 : Int)))) (vc_h_6 : (x_2 = true)) (vc_h_7 : (x_3 = true)) (vc_h_8 : (¬ (x_5 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_14 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((8 : Int) * d_0)
    let d_2 : Int := (d_1 - (1 : Int))
    let d_3 : Int := ((8 : Int) * x_0)
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (d_4 - ((2 : Int) * (d_4 / (2 : Int))))
    let d_6 : Int := (if (x_1 = true) then (7 : Int) else (8 : Int))
    let d_7 : Int := (d_4 + d_6)
    ((x_1 = true) ↔ (d_5 = (0 : Int))) →
    ((x_2 = true) ↔ (d_2 = d_7)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_15 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Int) (x_7 : Int) (vc_h_0 : (x_6 = (if (((64 : Int) + (x_1 * (4 : Int))) < (0 : Int)) then (((64 : Int) + (x_1 * (4 : Int))) + (4294967296 : Int)) else ((64 : Int) + (x_1 * (4 : Int)))))) (vc_h_1 : (x_7 = (((((8 : Int) * x_0) - (1 : Int)) + (if (x_4 = true) then x_1 else (x_1 + (1 : Int)))) - ((x_6 / (4 : Int)) % (2 : Int))))) (vc_h_2 : ((x_2 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_3 : ((x_3 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (2 : Int)))) (vc_h_4 : ((x_4 = true) ↔ (((((8 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((8 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((x_7 - ((2 : Int) * (x_7 / (2 : Int)))) = (0 : Int)))) (vc_h_6 : (x_2 = true)) (vc_h_7 : (x_3 = true)) (vc_h_8 : (¬ (x_5 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_16 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_2 : Int := (x_0 + d_1)
    ((x_2 = true) ↔ (d_0 = d_2)) →
    (x_1 = true) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_17 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((8 : Int) * d_0)
    let d_2 : Int := ((8 : Int) * x_0)
    let d_3 : Int := (d_2 + (8 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_18 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((2 : Int) * d_0)
    let d_2 : Int := ((2 : Int) * x_0)
    let d_3 : Int := (d_2 + (2 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_19 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((128 : Int) * d_0)
    let d_2 : Int := ((128 : Int) * x_0)
    let d_3 : Int := (d_2 + (128 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_20 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((32 : Int) * d_0)
    let d_2 : Int := ((32 : Int) * x_0)
    let d_3 : Int := (d_2 + (32 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first | omega | grind
theorem core_vc_21 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (vc_h_0 : ((x_2 = true) ↔ (((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) = ((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (¬ (x_2 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_22 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (1 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (1 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_23 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (2 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (2 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_24 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (3 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (3 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_25 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (4 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (4 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_26 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (5 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (5 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_27 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (7 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (7 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_28 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (6 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (6 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_29 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (9 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (9 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_30 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (8 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (8 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega
theorem core_vc_31 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((((((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (10 : Int)) = (((((((((((((((((x_0 + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + x_0) + (10 : Int)) + ((((((((((((((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (x_2 = true)) (vc_h_3 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega

end DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».DLF
