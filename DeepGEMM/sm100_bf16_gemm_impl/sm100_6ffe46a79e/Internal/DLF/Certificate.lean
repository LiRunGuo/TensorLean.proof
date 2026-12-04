import Reconstruct.DlfDrf.CertCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT/cvc5, zero `native_decide`,
zero `sorryAx`) Deadlock-Freedom (DLF) certificate for `sm100_bf16_gemm_impl` (`sm100`, `sm100_6ffe46a79e`).

- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm.sm100.sm100_bf16_gemm`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm/sm100/sm100_bf16_gemm.ptx`
- Unconditional obligations proved: `1035 / 1035`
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

namespace DeepGEMM.sm100_bf16_gemm_impl.«sm100_6ffe46a79e».DLF

private theorem core_vc_0 :
    (¬ True) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_1 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) :
    let d_0 : Int := ((if (x_1 ≥ (2147483648 : Int)) then (x_1 - (4294967296 : Int)) else x_1) + (255 : Int))
    let d_1 : Int := (if (d_0 < (0 : Int)) then (d_0 + (4294967296 : Int)) else d_0)
    let d_2 : Int := (d_1 / (256 : Int))
    let d_3 : Int := (d_2 * (32 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := ((- x_0) - (1 : Int))
    let d_6 : Int := (d_4 + d_5)
    let d_7 : Int := (if (d_6 < (0 : Int)) then (d_6 + (4294967296 : Int)) else d_6)
    let d_8 : Int := (d_7 / (4 : Int))
    let d_9 : Int := ((d_8 * (464320789 : Int)) / (4294967296 : Int))
    let d_10 : Int := (d_9 / (4 : Int))
    let d_11 : Int := (d_10 + (1 : Int))
    ((x_3 = true) ↔ (¬ (x_2 = true))) →
    ((x_4 = true) ↔ ((x_3 = true) ∨ (x_2 = true))) →
    ((x_5 = true) ↔ (d_11 = d_11)) →
    ((x_6 = true) ↔ ((x_3 = true) ∨ (x_5 = true))) →
    ((x_7 = true) ↔ ((x_4 = true) ∧ (x_6 = true))) →
    (¬ (x_7 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_2 (x_0 : Bool) :
    let d_0 : Int := ((32768 : Int) + (16384 : Int))
    ((x_0 = true) ↔ (d_0 ≤ (1048575 : Int))) →
    (¬ (x_0 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_3 (x_0 : Bool) :
    let d_0 : Int := ((32768 : Int) + (16384 : Int))
    ((x_0 = true) ↔ ((49152 : Int) = d_0)) →
    (¬ (x_0 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_4 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (if (x_1 = true) then x_0 else (0 : Int))
    ((x_2 = true) ↔ (d_0 = d_0)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_5 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) :
    let d_0 : Int := (if (x_1 = true) then x_0 else (0 : Int))
    let d_1 : Int := (if (x_2 = true) then (32 : Int) else (0 : Int))
    let d_2 : Int := (if (x_2 = true) then (96 : Int) else (0 : Int))
    let d_3 : Int := (d_1 + d_2)
    ((x_2 = true) ↔ (d_0 < d_0)) →
    ((x_3 = true) ↔ (d_3 < (128 : Int))) →
    (¬ (x_3 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_6 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (if (x_1 = true) then x_0 else (0 : Int))
    let d_1 : Int := (d_0 + (1 : Int))
    ((x_2 = true) ↔ (d_0 ≤ d_1)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_7 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Int) (x_19 : Int) (x_20 : Int) (x_21 : Int) (x_22 : Int) (vc_h_0 : (x_18 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_19 = ((if (x_18 < (0 : Int)) then (x_18 + (4294967296 : Int)) else x_18) / (256 : Int)))) (vc_h_2 : (x_20 = (if ((x_19 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_19 * (32 : Int)) - (4294967296 : Int)) else (x_19 * (32 : Int))))) (vc_h_3 : (x_21 = (if ((x_20 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_20 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_20 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_22 = ((((x_21 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_6 : ((x_7 = true) ↔ (x_0 < (x_22 + (1 : Int))))) (vc_h_7 : ((x_8 = true) ↔ (x_1 < (8 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((0 : Int) < (x_22 + (1 : Int))))) (vc_h_9 : ((x_10 = true) ↔ ((1 : Int) ≤ (x_22 + (1 : Int))))) (vc_h_10 : ((x_11 = true) ↔ (x_4 = ((f_0 (x_22 + (1 : Int))) + ((0 : Int) - ((if (x_9 = true) then (-17 : Int) else (0 : Int)) + (if (x_10 = true) then ((-16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))))) (vc_h_11 : ((x_12 = true) ↔ ((0 : Int) < x_0))) (vc_h_12 : ((x_13 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_13 : ((x_14 = true) ↔ ((f_0 x_0) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int)))))) (vc_h_14 : ((x_15 = true) ↔ ((f_0 (x_22 + (1 : Int))) = ((if (x_9 = true) then (15 : Int) else (0 : Int)) + (if (x_10 = true) then ((16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_15 : ((x_16 = true) ↔ ((x_6 = true) ∧ (x_9 = true)))) (vc_h_16 : ((x_17 = true) ↔ ((((f_0 x_0) + ((0 : Int) - ((if (x_12 = true) then (-17 : Int) else (0 : Int)) + (if (x_13 = true) then ((-16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) + (((x_1 + x_1) + x_1) + x_1)) < (if (x_16 = true) then x_4 else (0 : Int))))) (vc_h_17 : (x_5 = true)) (vc_h_18 : (x_6 = true)) (vc_h_19 : (x_7 = true)) (vc_h_20 : (x_8 = true)) (vc_h_21 : (x_11 = true)) (vc_h_22 : (x_14 = true)) (vc_h_23 : (x_15 = true)) (vc_h_24 : (¬ (x_17 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_8 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Int) (x_19 : Int) (x_20 : Int) (x_21 : Int) (x_22 : Int) (vc_h_0 : (x_18 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_19 = ((if (x_18 < (0 : Int)) then (x_18 + (4294967296 : Int)) else x_18) / (256 : Int)))) (vc_h_2 : (x_20 = (if ((x_19 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_19 * (32 : Int)) - (4294967296 : Int)) else (x_19 * (32 : Int))))) (vc_h_3 : (x_21 = (if ((x_20 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_20 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_20 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_22 = ((((x_21 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_6 : ((x_7 = true) ↔ (x_0 < (x_22 + (1 : Int))))) (vc_h_7 : ((x_8 = true) ↔ (x_1 < (8 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((0 : Int) < (x_22 + (1 : Int))))) (vc_h_9 : ((x_10 = true) ↔ ((1 : Int) ≤ (x_22 + (1 : Int))))) (vc_h_10 : ((x_11 = true) ↔ (x_4 = ((f_0 (x_22 + (1 : Int))) + ((0 : Int) - ((if (x_9 = true) then (-17 : Int) else (0 : Int)) + (if (x_10 = true) then ((-16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))))) (vc_h_11 : ((x_12 = true) ↔ ((0 : Int) < x_0))) (vc_h_12 : ((x_13 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_13 : ((x_14 = true) ↔ ((f_0 x_0) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int)))))) (vc_h_14 : ((x_15 = true) ↔ ((f_0 (x_22 + (1 : Int))) = ((if (x_9 = true) then (15 : Int) else (0 : Int)) + (if (x_10 = true) then ((16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_15 : ((x_16 = true) ↔ ((x_6 = true) ∧ (x_9 = true)))) (vc_h_16 : ((x_17 = true) ↔ ((((f_0 x_0) + ((0 : Int) - ((if (x_12 = true) then (-17 : Int) else (0 : Int)) + (if (x_13 = true) then ((-16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) + ((((x_1 + x_1) + x_1) + x_1) + (if (x_8 = true) then (1 : Int) else (0 : Int)))) < (if (x_16 = true) then x_4 else (0 : Int))))) (vc_h_17 : (x_5 = true)) (vc_h_18 : (x_6 = true)) (vc_h_19 : (x_7 = true)) (vc_h_20 : (x_8 = true)) (vc_h_21 : (x_11 = true)) (vc_h_22 : (x_14 = true)) (vc_h_23 : (x_15 = true)) (vc_h_24 : (¬ (x_17 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_9 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Int) (x_19 : Int) (x_20 : Int) (x_21 : Int) (x_22 : Int) (vc_h_0 : (x_18 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_19 = ((if (x_18 < (0 : Int)) then (x_18 + (4294967296 : Int)) else x_18) / (256 : Int)))) (vc_h_2 : (x_20 = (if ((x_19 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_19 * (32 : Int)) - (4294967296 : Int)) else (x_19 * (32 : Int))))) (vc_h_3 : (x_21 = (if ((x_20 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_20 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_20 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_22 = ((((x_21 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_6 : ((x_7 = true) ↔ (x_0 < (x_22 + (1 : Int))))) (vc_h_7 : ((x_8 = true) ↔ (x_1 < (8 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((0 : Int) < (x_22 + (1 : Int))))) (vc_h_9 : ((x_10 = true) ↔ ((1 : Int) ≤ (x_22 + (1 : Int))))) (vc_h_10 : ((x_11 = true) ↔ (x_4 = ((f_0 (x_22 + (1 : Int))) + ((0 : Int) - ((if (x_9 = true) then (-17 : Int) else (0 : Int)) + (if (x_10 = true) then ((-16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))))) (vc_h_11 : ((x_12 = true) ↔ ((0 : Int) < x_0))) (vc_h_12 : ((x_13 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_13 : ((x_14 = true) ↔ ((f_0 x_0) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int)))))) (vc_h_14 : ((x_15 = true) ↔ ((f_0 (x_22 + (1 : Int))) = ((if (x_9 = true) then (15 : Int) else (0 : Int)) + (if (x_10 = true) then ((16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_15 : ((x_16 = true) ↔ ((x_6 = true) ∧ (x_9 = true)))) (vc_h_16 : ((x_17 = true) ↔ ((((f_0 x_0) + ((0 : Int) - ((if (x_12 = true) then (-17 : Int) else (0 : Int)) + (if (x_13 = true) then ((-16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) + ((((((x_1 + x_1) + x_1) + x_1) + (if (x_8 = true) then (1 : Int) else (0 : Int))) + (if (x_8 = true) then (1 : Int) else (0 : Int))) + (if (x_8 = true) then (1 : Int) else (0 : Int)))) < (if (x_16 = true) then x_4 else (0 : Int))))) (vc_h_17 : (x_5 = true)) (vc_h_18 : (x_6 = true)) (vc_h_19 : (x_7 = true)) (vc_h_20 : (x_8 = true)) (vc_h_21 : (x_11 = true)) (vc_h_22 : (x_14 = true)) (vc_h_23 : (x_15 = true)) (vc_h_24 : (¬ (x_17 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_10 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Int) (x_19 : Int) (x_20 : Int) (x_21 : Int) (x_22 : Int) (vc_h_0 : (x_18 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_19 = ((if (x_18 < (0 : Int)) then (x_18 + (4294967296 : Int)) else x_18) / (256 : Int)))) (vc_h_2 : (x_20 = (if ((x_19 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_19 * (32 : Int)) - (4294967296 : Int)) else (x_19 * (32 : Int))))) (vc_h_3 : (x_21 = (if ((x_20 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_20 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_20 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_22 = ((((x_21 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_6 : ((x_7 = true) ↔ (x_0 < (x_22 + (1 : Int))))) (vc_h_7 : ((x_8 = true) ↔ (x_1 < (8 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((0 : Int) < (x_22 + (1 : Int))))) (vc_h_9 : ((x_10 = true) ↔ ((1 : Int) ≤ (x_22 + (1 : Int))))) (vc_h_10 : ((x_11 = true) ↔ (x_4 = ((f_0 (x_22 + (1 : Int))) + ((0 : Int) - ((if (x_9 = true) then (-17 : Int) else (0 : Int)) + (if (x_10 = true) then ((-16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))))) (vc_h_11 : ((x_12 = true) ↔ ((0 : Int) < x_0))) (vc_h_12 : ((x_13 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_13 : ((x_14 = true) ↔ ((f_0 x_0) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int)))))) (vc_h_14 : ((x_15 = true) ↔ ((f_0 (x_22 + (1 : Int))) = ((if (x_9 = true) then (15 : Int) else (0 : Int)) + (if (x_10 = true) then ((16 : Int) * ((x_22 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_15 : ((x_16 = true) ↔ ((x_6 = true) ∧ (x_9 = true)))) (vc_h_16 : ((x_17 = true) ↔ ((((f_0 x_0) + ((0 : Int) - ((if (x_12 = true) then (-17 : Int) else (0 : Int)) + (if (x_13 = true) then ((-16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) + (((((x_1 + x_1) + x_1) + x_1) + (if (x_8 = true) then (1 : Int) else (0 : Int))) + (if (x_8 = true) then (1 : Int) else (0 : Int)))) < (if (x_16 = true) then x_4 else (0 : Int))))) (vc_h_17 : (x_5 = true)) (vc_h_18 : (x_6 = true)) (vc_h_19 : (x_7 = true)) (vc_h_20 : (x_8 = true)) (vc_h_21 : (x_11 = true)) (vc_h_22 : (x_14 = true)) (vc_h_23 : (x_15 = true)) (vc_h_24 : (¬ (x_17 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_11 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (if (x_2 = true) then (15 : Int) else (0 : Int))
    let d_1 : Int := (x_0 - (1 : Int))
    let d_2 : Int := ((16 : Int) * d_1)
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (d_5 - ((2 : Int) * (d_5 / (2 : Int))))
    let d_7 : Int := ((2 : Int) * x_1)
    let d_8 : Int := (d_7 + (1 : Int))
    let d_9 : Int := (if (x_4 = true) then d_8 else d_7)
    let d_10 : Int := (d_5 + d_9)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) < x_0)) →
    ((x_3 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_4 = true) ↔ (d_6 = (0 : Int))) →
    ((x_5 = true) ↔ (d_12 = (0 : Int))) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_12 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((16 : Int) * x_0)
    let d_2 : Int := (if (x_2 = true) then d_1 else (0 : Int))
    let d_3 : Int := (d_2 + (14 : Int))
    let d_4 : Int := (if (x_3 = true) then (15 : Int) else (0 : Int))
    let d_5 : Int := (x_0 - (1 : Int))
    let d_6 : Int := ((16 : Int) * d_5)
    let d_7 : Int := (if (x_4 = true) then d_6 else (0 : Int))
    let d_8 : Int := (d_4 + d_7)
    let d_9 : Int := (d_8 - (1 : Int))
    let d_10 : Int := (d_9 - ((2 : Int) * (d_9 / (2 : Int))))
    let d_11 : Int := (if (x_5 = true) then (16 : Int) else (15 : Int))
    let d_12 : Int := (d_9 + d_11)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ ((1 : Int) ≤ d_0)) →
    ((x_3 = true) ↔ ((0 : Int) < x_0)) →
    ((x_4 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_10 = (0 : Int))) →
    ((x_6 = true) ↔ (d_3 = d_12)) →
    (x_1 = true) →
    (¬ (x_6 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_13 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (if (x_2 = true) then (15 : Int) else (0 : Int))
    let d_1 : Int := (x_0 - (1 : Int))
    let d_2 : Int := ((16 : Int) * d_1)
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (d_5 - ((2 : Int) * (d_5 / (2 : Int))))
    let d_7 : Int := ((2 : Int) * x_1)
    let d_8 : Int := (d_7 + (2 : Int))
    let d_9 : Int := (d_7 + (1 : Int))
    let d_10 : Int := (if (x_4 = true) then d_8 else d_9)
    let d_11 : Int := (d_5 + d_10)
    let d_12 : Int := (d_11 - (0 : Int))
    let d_13 : Int := (d_12 - ((2 : Int) * (d_12 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) < x_0)) →
    ((x_3 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_4 = true) ↔ (d_6 = (0 : Int))) →
    ((x_5 = true) ↔ (d_13 = (0 : Int))) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_14 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (vc_h_0 : ((x_2 = true) ↔ ((0 : Int) < (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_1 : ((x_3 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_2 : ((x_4 = true) ↔ (¬ (x_1 = true)))) (vc_h_3 : ((x_6 = true) ↔ ((x_1 = true) ∧ (x_2 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true)))) (vc_h_4 : ((x_7 = true) ↔ (((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_5 : ((x_8 = true) ↔ ((x_1 = true) ∧ (x_2 = true) ∧ (x_3 = true) ∧ (x_7 = true)))) (vc_h_6 : ((x_9 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_7 : ((x_10 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_8 : ((x_11 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_9 : ((x_13 = true) ↔ ((x_1 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_12 = true)))) (vc_h_10 : ((x_14 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_11 : ((x_15 = true) ↔ ((x_1 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_14 = true)))) (vc_h_12 : ((x_16 = true) ↔ (((2 : Int) * (x_0 + (1 : Int))) = (((2 : Int) * x_0) + ((((((if (x_6 = true) then (1 : Int) else (0 : Int)) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_8 = true) then (1 : Int) else (0 : Int))) + (if (x_13 = true) then (1 : Int) else (0 : Int))) + (if (x_13 = true) then (1 : Int) else (0 : Int))) + (if (x_15 = true) then (1 : Int) else (0 : Int))))))) (vc_h_13 : (x_1 = true)) (vc_h_14 : (¬ (x_16 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_15 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) < (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_1 : ((x_4 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_2 : ((x_5 = true) ↔ (¬ (x_1 = true)))) (vc_h_3 : ((x_7 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true)))) (vc_h_4 : ((x_8 = true) ↔ (((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_5 : ((x_9 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_8 = true)))) (vc_h_6 : ((x_10 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_7 : ((x_11 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_8 : ((x_12 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_9 : ((x_14 = true) ↔ ((x_1 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true)))) (vc_h_10 : ((x_15 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_11 : ((x_16 = true) ↔ ((x_1 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_15 = true)))) (vc_h_12 : ((x_19 = true) ↔ (¬ (x_2 = true)))) (vc_h_13 : ((x_21 = true) ↔ ((x_2 = true) ∧ (x_17 = true) ∧ (x_18 = true) ∧ (x_19 = true) ∧ (x_20 = true)))) (vc_h_14 : ((x_22 = true) ↔ (((2 : Int) * (x_0 + (1 : Int))) = (((2 : Int) * x_0) + ((((((if (x_7 = true) then (1 : Int) else (0 : Int)) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_16 = true) then (1 : Int) else (0 : Int))) + (if (x_21 = true) then (1 : Int) else (0 : Int))))))) (vc_h_15 : (x_1 = true)) (vc_h_16 : (x_2 = true)) (vc_h_17 : (¬ (x_22 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_16 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((16 : Int) * d_0)
    let d_2 : Int := ((16 : Int) * x_0)
    let d_3 : Int := (d_2 + (16 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_17 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_1 : ((x_4 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_2 : ((x_5 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_3 : ((x_6 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true)))) (vc_h_4 : ((x_7 = true) ↔ ((0 : Int) < (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_5 : ((x_8 = true) ↔ ((if (x_2 = true) then (1 : Int) else (0 : Int)) = (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_6 : ((x_9 = true) ↔ (¬ (x_2 = true)))) (vc_h_7 : ((x_11 = true) ↔ ((x_2 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true)))) (vc_h_8 : ((x_12 = true) ↔ (((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int)))))) (vc_h_9 : ((x_13 = true) ↔ ((x_2 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_12 = true)))) (vc_h_10 : ((x_16 = true) ↔ ((if (x_2 = true) then (1 : Int) else (0 : Int)) = ((if (x_2 = true) then (1 : Int) else (0 : Int)) + (if (x_2 = true) then (1 : Int) else (0 : Int)))))) (vc_h_11 : ((x_18 = true) ↔ ((x_2 = true) ∧ (x_14 = true) ∧ (x_15 = true) ∧ (x_16 = true) ∧ (x_17 = true)))) (vc_h_12 : ((x_19 = true) ↔ ((((2 : Int) * (x_0 + (1 : Int))) + (1 : Int)) = ((((2 : Int) * x_0) + (1 : Int)) + ((((((if (x_6 = true) then (1 : Int) else (0 : Int)) + (if (x_11 = true) then (1 : Int) else (0 : Int))) + (if (x_11 = true) then (1 : Int) else (0 : Int))) + (if (x_13 = true) then (1 : Int) else (0 : Int))) + (if (x_18 = true) then (1 : Int) else (0 : Int))) + (if (x_18 = true) then (1 : Int) else (0 : Int))))))) (vc_h_13 : (x_1 = true)) (vc_h_14 : (x_2 = true)) (vc_h_15 : (¬ (x_19 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_18 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_1 : ((x_4 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_2 : ((x_5 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_3 : ((x_7 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true)))) (vc_h_4 : ((x_8 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_5 : ((x_9 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_8 = true)))) (vc_h_6 : ((x_10 = true) ↔ ((0 : Int) < (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_7 : ((x_11 = true) ↔ ((if (x_2 = true) then (1 : Int) else (0 : Int)) = (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_8 : ((x_12 = true) ↔ (¬ (x_2 = true)))) (vc_h_9 : ((x_14 = true) ↔ ((x_2 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true)))) (vc_h_10 : ((x_15 = true) ↔ (((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int)))))) (vc_h_11 : ((x_16 = true) ↔ ((x_2 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_15 = true)))) (vc_h_12 : ((x_19 = true) ↔ ((if (x_2 = true) then (1 : Int) else (0 : Int)) = ((if (x_2 = true) then (1 : Int) else (0 : Int)) + (if (x_2 = true) then (1 : Int) else (0 : Int)))))) (vc_h_13 : ((x_21 = true) ↔ ((x_2 = true) ∧ (x_17 = true) ∧ (x_18 = true) ∧ (x_19 = true) ∧ (x_20 = true)))) (vc_h_14 : ((x_22 = true) ↔ ((((2 : Int) * (x_0 + (1 : Int))) + (1 : Int)) = ((((2 : Int) * x_0) + (1 : Int)) + ((((((if (x_7 = true) then (1 : Int) else (0 : Int)) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_16 = true) then (1 : Int) else (0 : Int))) + (if (x_21 = true) then (1 : Int) else (0 : Int))))))) (vc_h_15 : (x_1 = true)) (vc_h_16 : (x_2 = true)) (vc_h_17 : (¬ (x_22 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_19 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_1 : ((x_4 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_2 : ((x_5 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_3 : ((x_7 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true)))) (vc_h_4 : ((x_8 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_5 : ((x_9 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_8 = true)))) (vc_h_6 : ((x_10 = true) ↔ ((0 : Int) < (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_7 : ((x_11 = true) ↔ ((if (x_2 = true) then (1 : Int) else (0 : Int)) = (if (x_2 = true) then (1 : Int) else (0 : Int))))) (vc_h_8 : ((x_12 = true) ↔ (¬ (x_2 = true)))) (vc_h_9 : ((x_14 = true) ↔ ((x_2 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true)))) (vc_h_10 : ((x_15 = true) ↔ (((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int)))))) (vc_h_11 : ((x_16 = true) ↔ ((x_2 = true) ∧ (x_10 = true) ∧ (x_11 = true) ∧ (x_15 = true)))) (vc_h_12 : ((x_17 = true) ↔ ((((2 : Int) * (x_0 + (1 : Int))) + (1 : Int)) = ((((2 : Int) * x_0) + (1 : Int)) + ((((((if (x_7 = true) then (1 : Int) else (0 : Int)) + (if (x_7 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_16 = true) then (1 : Int) else (0 : Int))))))) (vc_h_13 : (x_1 = true)) (vc_h_14 : (x_2 = true)) (vc_h_15 : (¬ (x_17 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_20 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((0 : Int) < (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_1 : ((x_4 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = (if (x_1 = true) then (1 : Int) else (0 : Int))))) (vc_h_2 : ((x_5 = true) ↔ (((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_3 : ((x_6 = true) ↔ ((x_1 = true) ∧ (x_3 = true) ∧ (x_4 = true) ∧ (x_5 = true)))) (vc_h_4 : ((x_7 = true) ↔ ((0 : Int) < ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_5 : ((x_8 = true) ↔ (((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_6 : ((x_9 = true) ↔ ((if (x_1 = true) then (1 : Int) else (0 : Int)) = ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int)))))) (vc_h_7 : ((x_11 = true) ↔ ((x_1 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true)))) (vc_h_8 : ((x_12 = true) ↔ ((((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((49152 : Int) * (if (x_1 = true) then (1 : Int) else (0 : Int)))) = ((49152 : Int) * ((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))))))) (vc_h_9 : ((x_13 = true) ↔ ((x_1 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_12 = true)))) (vc_h_10 : ((x_16 = true) ↔ (¬ (x_2 = true)))) (vc_h_11 : ((x_18 = true) ↔ ((x_2 = true) ∧ (x_14 = true) ∧ (x_15 = true) ∧ (x_16 = true) ∧ (x_17 = true)))) (vc_h_12 : ((x_19 = true) ↔ (((2 : Int) * (x_0 + (1 : Int))) = (((2 : Int) * x_0) + ((((((if (x_6 = true) then (1 : Int) else (0 : Int)) + (if (x_11 = true) then (1 : Int) else (0 : Int))) + (if (x_11 = true) then (1 : Int) else (0 : Int))) + (if (x_13 = true) then (1 : Int) else (0 : Int))) + (if (x_18 = true) then (1 : Int) else (0 : Int))) + (if (x_18 = true) then (1 : Int) else (0 : Int))))))) (vc_h_13 : (x_1 = true)) (vc_h_14 : (x_2 = true)) (vc_h_15 : (¬ (x_19 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_21 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_3 : Int := (if (x_3 = true) then (1 : Int) else (0 : Int))
    let d_4 : Int := (d_1 + d_3)
    let d_5 : Int := (x_0 / (2 : Int))
    let d_6 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_7 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_8 : Int := (d_5 + d_7)
    let d_9 : Int := (x_0 * (2 : Int))
    let d_10 : Int := (d_9 - ((4 : Int) * (if (d_9 ≥ (0 : Int)) then (d_9 / (4 : Int)) else (- ((- d_9) / (4 : Int))))))
    let d_11 : Int := (d_10 * (8 : Int))
    let d_12 : Int := (if (d_11 ≥ (2147483648 : Int)) then (d_11 - (4294967296 : Int)) else d_11)
    let d_13 : Int := (d_12 + (204800 : Int))
    let d_14 : Int := (d_13 + (32 : Int))
    let d_15 : Int := (if (x_6 = true) then (1 : Int) else (0 : Int))
    let d_16 : Int := (d_8 + d_15)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) < d_2)) →
    ((x_4 = true) ↔ ((0 : Int) < d_6)) →
    ((x_5 = true) ↔ (d_14 = (204832 : Int))) →
    ((x_6 = true) ↔ ((x_2 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_4 = d_16)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_7 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_22 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (d_2 * (8 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := (d_4 + (204800 : Int))
    let d_6 : Int := ((16 : Int) * x_0)
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_9 : Int := (x_1 / (2 : Int))
    let d_10 : Int := (d_9 + (1 : Int))
    let d_11 : Int := (if (x_7 = true) then d_9 else d_10)
    let d_12 : Int := (d_7 + d_11)
    let d_13 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_14 : Int := (if (d_13 ≥ (0 : Int)) then (d_13 / (4 : Int)) else (- ((- d_13) / (4 : Int))))
    let d_15 : Int := (d_14 % (2 : Int))
    let d_16 : Int := (d_12 - d_15)
    let d_17 : Int := (d_16 - ((2 : Int) * (d_16 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (1 : Int))) →
    ((x_5 = true) ↔ (d_5 = (204800 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_8 = (0 : Int))) →
    ((x_8 = true) ↔ (d_17 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_23 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) :
    let d_0 : Int := (x_1 * (2 : Int))
    let d_1 : Int := (d_0 - ((4 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (4 : Int)) else (- ((- d_0) / (4 : Int))))))
    let d_2 : Int := (d_1 * (8 : Int))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (204800 : Int))
    let d_5 : Int := ((16 : Int) * x_0)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    let d_8 : Int := (x_1 / (2 : Int))
    let d_9 : Int := (d_8 + (1 : Int))
    let d_10 : Int := (if (x_6 = true) then d_8 else d_9)
    let d_11 : Int := (d_6 + d_10)
    let d_12 : Int := (d_0 - ((8 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (8 : Int)) else (- ((- d_0) / (8 : Int))))))
    let d_13 : Int := (if (d_12 ≥ (0 : Int)) then (d_12 / (4 : Int)) else (- ((- d_12) / (4 : Int))))
    let d_14 : Int := (d_13 % (2 : Int))
    let d_15 : Int := (d_11 - d_14)
    let d_16 : Int := (d_15 - ((2 : Int) * (d_15 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_4 = true) ↔ (d_4 = (204800 : Int))) →
    ((x_5 = true) ↔ ((x_3 = true) ∧ (x_4 = true))) →
    ((x_6 = true) ↔ (d_7 = (0 : Int))) →
    ((x_7 = true) ↔ (d_16 = (0 : Int))) →
    (x_2 = true) →
    (x_5 = true) →
    (¬ (x_7 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_24 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (d_2 * (8 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := (d_4 + (204800 : Int))
    let d_6 : Int := ((16 : Int) * x_0)
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_9 : Int := (x_1 / (2 : Int))
    let d_10 : Int := (d_9 + (1 : Int))
    let d_11 : Int := (if (x_7 = true) then d_9 else d_10)
    let d_12 : Int := (d_7 + d_11)
    let d_13 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_14 : Int := (if (d_13 ≥ (0 : Int)) then (d_13 / (4 : Int)) else (- ((- d_13) / (4 : Int))))
    let d_15 : Int := (d_14 % (2 : Int))
    let d_16 : Int := (d_12 - d_15)
    let d_17 : Int := (d_16 - ((2 : Int) * (d_16 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (2 : Int))) →
    ((x_5 = true) ↔ (d_5 = (204800 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_8 = (0 : Int))) →
    ((x_8 = true) ↔ (d_17 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_25 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (d_2 * (8 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := (d_4 + (204800 : Int))
    let d_6 : Int := ((16 : Int) * x_0)
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_9 : Int := (x_1 / (2 : Int))
    let d_10 : Int := (d_9 + (1 : Int))
    let d_11 : Int := (if (x_7 = true) then d_9 else d_10)
    let d_12 : Int := (d_7 + d_11)
    let d_13 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_14 : Int := (if (d_13 ≥ (0 : Int)) then (d_13 / (4 : Int)) else (- ((- d_13) / (4 : Int))))
    let d_15 : Int := (d_14 % (2 : Int))
    let d_16 : Int := (d_12 - d_15)
    let d_17 : Int := (d_16 - ((2 : Int) * (d_16 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (3 : Int))) →
    ((x_5 = true) ↔ (d_5 = (204800 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_8 = (0 : Int))) →
    ((x_8 = true) ↔ (d_17 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_26 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((16 : Int) * d_0)
    let d_2 : Int := (d_1 - (1 : Int))
    let d_3 : Int := ((16 : Int) * x_0)
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (d_4 - ((2 : Int) * (d_4 / (2 : Int))))
    let d_6 : Int := (if (x_1 = true) then (15 : Int) else (16 : Int))
    let d_7 : Int := (d_4 + d_6)
    ((x_1 = true) ↔ (d_5 = (0 : Int))) →
    ((x_2 = true) ↔ (d_2 = d_7)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_27 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_3 : Int := (if (x_3 = true) then (1 : Int) else (0 : Int))
    let d_4 : Int := (d_1 + d_3)
    let d_5 : Int := (x_0 / (2 : Int))
    let d_6 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_7 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_8 : Int := (d_5 + d_7)
    let d_9 : Int := (x_0 * (2 : Int))
    let d_10 : Int := (d_9 - ((4 : Int) * (if (d_9 ≥ (0 : Int)) then (d_9 / (4 : Int)) else (- ((- d_9) / (4 : Int))))))
    let d_11 : Int := (if (d_10 ≥ (2147483648 : Int)) then (d_10 - (4294967296 : Int)) else d_10)
    let d_12 : Int := (d_11 + (1 : Int))
    let d_13 : Int := (if (d_12 < (0 : Int)) then (d_12 + (4294967296 : Int)) else d_12)
    let d_14 : Int := ((8 : Int) * (d_13 % (4 : Int)))
    let d_15 : Int := d_14
    let d_16 : Int := (if (d_15 ≥ (2147483648 : Int)) then (d_15 - (4294967296 : Int)) else d_15)
    let d_17 : Int := (d_16 + (204800 : Int))
    let d_18 : Int := (d_17 + (32 : Int))
    let d_19 : Int := (if (x_6 = true) then (1 : Int) else (0 : Int))
    let d_20 : Int := (d_8 + d_19)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) < d_2)) →
    ((x_4 = true) ↔ ((0 : Int) < d_6)) →
    ((x_5 = true) ↔ (d_18 = (204840 : Int))) →
    ((x_6 = true) ↔ ((x_2 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_4 = d_20)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_7 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_28 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 / (2 : Int))
    let d_14 : Int := (d_13 + (1 : Int))
    let d_15 : Int := (if (x_7 = true) then d_13 else d_14)
    let d_16 : Int := (d_11 + d_15)
    let d_17 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_18 : Int := (if (d_17 ≥ (0 : Int)) then (d_17 / (4 : Int)) else (- ((- d_17) / (4 : Int))))
    let d_19 : Int := (d_18 % (2 : Int))
    let d_20 : Int := (d_2 % (4 : Int))
    let d_21 : Int := (if (d_20 ≥ (2147483648 : Int)) then (d_20 - (4294967296 : Int)) else d_20)
    let d_22 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_23 : Int := ((d_19 + d_22) % (2 : Int))
    let d_24 : Int := (d_16 - d_23)
    let d_25 : Int := (d_24 - ((2 : Int) * (d_24 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (0 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204808 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_8 = true) ↔ (d_21 = (3 : Int))) →
    ((x_9 = true) ↔ (d_25 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_29 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := (x_1 * (2 : Int))
    let d_1 : Int := (d_0 - ((4 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (4 : Int)) else (- ((- d_0) / (4 : Int))))))
    let d_2 : Int := (if (d_1 ≥ (2147483648 : Int)) then (d_1 - (4294967296 : Int)) else d_1)
    let d_3 : Int := (d_2 + (1 : Int))
    let d_4 : Int := (if (d_3 < (0 : Int)) then (d_3 + (4294967296 : Int)) else d_3)
    let d_5 : Int := ((8 : Int) * (d_4 % (4 : Int)))
    let d_6 : Int := d_5
    let d_7 : Int := (if (d_6 ≥ (2147483648 : Int)) then (d_6 - (4294967296 : Int)) else d_6)
    let d_8 : Int := (d_7 + (204800 : Int))
    let d_9 : Int := ((16 : Int) * x_0)
    let d_10 : Int := (d_9 - (1 : Int))
    let d_11 : Int := (d_10 - ((2 : Int) * (d_10 / (2 : Int))))
    let d_12 : Int := (x_1 / (2 : Int))
    let d_13 : Int := (d_12 + (1 : Int))
    let d_14 : Int := (if (x_6 = true) then d_12 else d_13)
    let d_15 : Int := (d_10 + d_14)
    let d_16 : Int := (d_0 - ((8 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (8 : Int)) else (- ((- d_0) / (8 : Int))))))
    let d_17 : Int := (if (d_16 ≥ (0 : Int)) then (d_16 / (4 : Int)) else (- ((- d_16) / (4 : Int))))
    let d_18 : Int := (d_17 % (2 : Int))
    let d_19 : Int := (d_1 % (4 : Int))
    let d_20 : Int := (if (d_19 ≥ (2147483648 : Int)) then (d_19 - (4294967296 : Int)) else d_19)
    let d_21 : Int := (if (x_7 = true) then (1 : Int) else (0 : Int))
    let d_22 : Int := ((d_18 + d_21) % (2 : Int))
    let d_23 : Int := (d_15 - d_22)
    let d_24 : Int := (d_23 - ((2 : Int) * (d_23 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_4 = true) ↔ (d_8 = (204808 : Int))) →
    ((x_5 = true) ↔ ((x_3 = true) ∧ (x_4 = true))) →
    ((x_6 = true) ↔ (d_11 = (0 : Int))) →
    ((x_7 = true) ↔ (d_20 = (3 : Int))) →
    ((x_8 = true) ↔ (d_24 = (0 : Int))) →
    (x_2 = true) →
    (x_5 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_30 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 / (2 : Int))
    let d_14 : Int := (d_13 + (1 : Int))
    let d_15 : Int := (if (x_7 = true) then d_13 else d_14)
    let d_16 : Int := (d_11 + d_15)
    let d_17 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_18 : Int := (if (d_17 ≥ (0 : Int)) then (d_17 / (4 : Int)) else (- ((- d_17) / (4 : Int))))
    let d_19 : Int := (d_18 % (2 : Int))
    let d_20 : Int := (d_2 % (4 : Int))
    let d_21 : Int := (if (d_20 ≥ (2147483648 : Int)) then (d_20 - (4294967296 : Int)) else d_20)
    let d_22 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_23 : Int := ((d_19 + d_22) % (2 : Int))
    let d_24 : Int := (d_16 - d_23)
    let d_25 : Int := (d_24 - ((2 : Int) * (d_24 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (2 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204808 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_8 = true) ↔ (d_21 = (3 : Int))) →
    ((x_9 = true) ↔ (d_25 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_31 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 / (2 : Int))
    let d_14 : Int := (d_13 + (1 : Int))
    let d_15 : Int := (if (x_7 = true) then d_13 else d_14)
    let d_16 : Int := (d_11 + d_15)
    let d_17 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_18 : Int := (if (d_17 ≥ (0 : Int)) then (d_17 / (4 : Int)) else (- ((- d_17) / (4 : Int))))
    let d_19 : Int := (d_18 % (2 : Int))
    let d_20 : Int := (d_2 % (4 : Int))
    let d_21 : Int := (if (d_20 ≥ (2147483648 : Int)) then (d_20 - (4294967296 : Int)) else d_20)
    let d_22 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_23 : Int := ((d_19 + d_22) % (2 : Int))
    let d_24 : Int := (d_16 - d_23)
    let d_25 : Int := (d_24 - ((2 : Int) * (d_24 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (3 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204808 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_8 = true) ↔ (d_21 = (3 : Int))) →
    ((x_9 = true) ↔ (d_25 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_32 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (x_0 * (2 : Int))
    let d_4 : Int := (d_3 - ((4 : Int) * (if (d_3 ≥ (0 : Int)) then (d_3 / (4 : Int)) else (- ((- d_3) / (4 : Int))))))
    let d_5 : Int := (d_4 * (8 : Int))
    let d_6 : Int := (if (d_5 ≥ (2147483648 : Int)) then (d_5 - (4294967296 : Int)) else d_5)
    let d_7 : Int := (d_6 + (204800 : Int))
    let d_8 : Int := (d_7 + (32 : Int))
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_2 + d_9)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ (d_8 = (204848 : Int))) →
    ((x_4 = true) ↔ ((x_2 = true) ∧ (x_3 = true))) →
    ((x_5 = true) ↔ (d_1 = d_10)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_33 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (d_2 * (8 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := (d_4 + (204800 : Int))
    let d_6 : Int := ((16 : Int) * x_0)
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_9 : Int := (x_1 - (1 : Int))
    let d_10 : Int := (d_9 / (2 : Int))
    let d_11 : Int := (if (x_8 = true) then d_10 else (0 : Int))
    let d_12 : Int := (x_1 / (2 : Int))
    let d_13 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_14 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_15 : Int := (d_12 + d_14)
    let d_16 : Int := (if (x_7 = true) then d_11 else d_15)
    let d_17 : Int := (d_7 + d_16)
    let d_18 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_19 : Int := (if (d_18 ≥ (0 : Int)) then (d_18 / (4 : Int)) else (- ((- d_18) / (4 : Int))))
    let d_20 : Int := (d_19 % (2 : Int))
    let d_21 : Int := (d_17 - d_20)
    let d_22 : Int := (d_21 - ((2 : Int) * (d_21 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (1 : Int))) →
    ((x_5 = true) ↔ (d_5 = (204816 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_8 = (0 : Int))) →
    ((x_9 = true) ↔ ((0 : Int) < d_13)) →
    ((x_10 = true) ↔ (d_22 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_10 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_34 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_1 * (2 : Int))
    let d_1 : Int := (d_0 - ((4 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (4 : Int)) else (- ((- d_0) / (4 : Int))))))
    let d_2 : Int := (d_1 * (8 : Int))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (204800 : Int))
    let d_5 : Int := ((16 : Int) * x_0)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    let d_8 : Int := (x_1 - (1 : Int))
    let d_9 : Int := (d_8 / (2 : Int))
    let d_10 : Int := (if (x_7 = true) then d_9 else (0 : Int))
    let d_11 : Int := (x_1 / (2 : Int))
    let d_12 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_13 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_11 + d_13)
    let d_15 : Int := (if (x_6 = true) then d_10 else d_14)
    let d_16 : Int := (d_6 + d_15)
    let d_17 : Int := (d_0 - ((8 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (8 : Int)) else (- ((- d_0) / (8 : Int))))))
    let d_18 : Int := (if (d_17 ≥ (0 : Int)) then (d_17 / (4 : Int)) else (- ((- d_17) / (4 : Int))))
    let d_19 : Int := (d_18 % (2 : Int))
    let d_20 : Int := (d_16 - d_19)
    let d_21 : Int := (d_20 - ((2 : Int) * (d_20 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_4 = true) ↔ (d_4 = (204816 : Int))) →
    ((x_5 = true) ↔ ((x_3 = true) ∧ (x_4 = true))) →
    ((x_6 = true) ↔ (d_7 = (0 : Int))) →
    ((x_8 = true) ↔ ((0 : Int) < d_12)) →
    ((x_9 = true) ↔ (d_21 = (0 : Int))) →
    (x_2 = true) →
    (x_5 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_35 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := (x_1 * (2 : Int))
    let d_1 : Int := (d_0 - ((4 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (4 : Int)) else (- ((- d_0) / (4 : Int))))))
    let d_2 : Int := (d_1 * (8 : Int))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (204800 : Int))
    let d_5 : Int := ((16 : Int) * x_0)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    let d_8 : Int := (x_1 - (1 : Int))
    let d_9 : Int := (d_8 / (2 : Int))
    let d_10 : Int := (if (x_7 = true) then d_9 else (0 : Int))
    let d_11 : Int := (x_1 / (2 : Int))
    let d_12 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_13 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_11 + d_13)
    let d_15 : Int := (if (x_6 = true) then d_10 else d_14)
    let d_16 : Int := (d_6 + d_15)
    let d_17 : Int := (d_0 - ((8 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (8 : Int)) else (- ((- d_0) / (8 : Int))))))
    let d_18 : Int := (if (d_17 ≥ (0 : Int)) then (d_17 / (4 : Int)) else (- ((- d_17) / (4 : Int))))
    let d_19 : Int := (d_18 % (2 : Int))
    let d_20 : Int := (d_16 - d_19)
    let d_21 : Int := (d_20 - ((2 : Int) * (d_20 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (x_1 < (32 : Int))) →
    ((x_4 = true) ↔ (d_4 = (204816 : Int))) →
    ((x_5 = true) ↔ ((x_3 = true) ∧ (x_4 = true))) →
    ((x_6 = true) ↔ (d_7 = (0 : Int))) →
    ((x_8 = true) ↔ ((0 : Int) < d_12)) →
    ((x_9 = true) ↔ (d_21 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_5 = true) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_36 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (d_2 * (8 : Int))
    let d_4 : Int := (if (d_3 ≥ (2147483648 : Int)) then (d_3 - (4294967296 : Int)) else d_3)
    let d_5 : Int := (d_4 + (204800 : Int))
    let d_6 : Int := ((16 : Int) * x_0)
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_9 : Int := (x_1 - (1 : Int))
    let d_10 : Int := (d_9 / (2 : Int))
    let d_11 : Int := (if (x_8 = true) then d_10 else (0 : Int))
    let d_12 : Int := (x_1 / (2 : Int))
    let d_13 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_14 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_15 : Int := (d_12 + d_14)
    let d_16 : Int := (if (x_7 = true) then d_11 else d_15)
    let d_17 : Int := (d_7 + d_16)
    let d_18 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_19 : Int := (if (d_18 ≥ (0 : Int)) then (d_18 / (4 : Int)) else (- ((- d_18) / (4 : Int))))
    let d_20 : Int := (d_19 % (2 : Int))
    let d_21 : Int := (d_17 - d_20)
    let d_22 : Int := (d_21 - ((2 : Int) * (d_21 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (3 : Int))) →
    ((x_5 = true) ↔ (d_5 = (204816 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_8 = (0 : Int))) →
    ((x_9 = true) ↔ ((0 : Int) < d_13)) →
    ((x_10 = true) ↔ (d_22 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_10 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_37 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (x_0 * (2 : Int))
    let d_4 : Int := (d_3 - ((4 : Int) * (if (d_3 ≥ (0 : Int)) then (d_3 / (4 : Int)) else (- ((- d_3) / (4 : Int))))))
    let d_5 : Int := (if (d_4 ≥ (2147483648 : Int)) then (d_4 - (4294967296 : Int)) else d_4)
    let d_6 : Int := (d_5 + (1 : Int))
    let d_7 : Int := (if (d_6 < (0 : Int)) then (d_6 + (4294967296 : Int)) else d_6)
    let d_8 : Int := ((8 : Int) * (d_7 % (4 : Int)))
    let d_9 : Int := d_8
    let d_10 : Int := (if (d_9 ≥ (2147483648 : Int)) then (d_9 - (4294967296 : Int)) else d_9)
    let d_11 : Int := (d_10 + (204800 : Int))
    let d_12 : Int := (d_11 + (32 : Int))
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_2 + d_13)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ (d_12 = (204856 : Int))) →
    ((x_4 = true) ↔ ((x_2 = true) ∧ (x_3 = true))) →
    ((x_5 = true) ↔ (d_1 = d_14)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_38 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) :
    let d_0 : Int := (x_1 * (2 : Int))
    let d_1 : Int := (d_0 - ((4 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (4 : Int)) else (- ((- d_0) / (4 : Int))))))
    let d_2 : Int := (if (d_1 ≥ (2147483648 : Int)) then (d_1 - (4294967296 : Int)) else d_1)
    let d_3 : Int := (d_2 + (1 : Int))
    let d_4 : Int := (if (d_3 < (0 : Int)) then (d_3 + (4294967296 : Int)) else d_3)
    let d_5 : Int := ((8 : Int) * (d_4 % (4 : Int)))
    let d_6 : Int := d_5
    let d_7 : Int := (if (d_6 ≥ (2147483648 : Int)) then (d_6 - (4294967296 : Int)) else d_6)
    let d_8 : Int := (d_7 + (204800 : Int))
    let d_9 : Int := ((16 : Int) * x_0)
    let d_10 : Int := (d_9 - (1 : Int))
    let d_11 : Int := (d_10 - ((2 : Int) * (d_10 / (2 : Int))))
    let d_12 : Int := (x_1 - (1 : Int))
    let d_13 : Int := (d_12 / (2 : Int))
    let d_14 : Int := (if (x_7 = true) then d_13 else (0 : Int))
    let d_15 : Int := (x_1 / (2 : Int))
    let d_16 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_17 : Int := (if (x_8 = true) then (1 : Int) else (0 : Int))
    let d_18 : Int := (d_15 + d_17)
    let d_19 : Int := (if (x_6 = true) then d_14 else d_18)
    let d_20 : Int := (d_10 + d_19)
    let d_21 : Int := (d_0 - ((8 : Int) * (if (d_0 ≥ (0 : Int)) then (d_0 / (8 : Int)) else (- ((- d_0) / (8 : Int))))))
    let d_22 : Int := (if (d_21 ≥ (0 : Int)) then (d_21 / (4 : Int)) else (- ((- d_21) / (4 : Int))))
    let d_23 : Int := (d_22 % (2 : Int))
    let d_24 : Int := (d_1 % (4 : Int))
    let d_25 : Int := (if (d_24 ≥ (2147483648 : Int)) then (d_24 - (4294967296 : Int)) else d_24)
    let d_26 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_27 : Int := ((d_23 + d_26) % (2 : Int))
    let d_28 : Int := (d_20 - d_27)
    let d_29 : Int := (d_28 - ((2 : Int) * (d_28 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_4 = true) ↔ (d_8 = (204824 : Int))) →
    ((x_5 = true) ↔ ((x_3 = true) ∧ (x_4 = true))) →
    ((x_6 = true) ↔ (d_11 = (0 : Int))) →
    ((x_8 = true) ↔ ((0 : Int) < d_16)) →
    ((x_9 = true) ↔ (d_25 = (3 : Int))) →
    ((x_10 = true) ↔ (d_29 = (0 : Int))) →
    (x_2 = true) →
    (x_5 = true) →
    (¬ (x_10 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_39 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 - (1 : Int))
    let d_14 : Int := (d_13 / (2 : Int))
    let d_15 : Int := (if (x_8 = true) then d_14 else (0 : Int))
    let d_16 : Int := (x_1 / (2 : Int))
    let d_17 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_18 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_19 : Int := (d_16 + d_18)
    let d_20 : Int := (if (x_7 = true) then d_15 else d_19)
    let d_21 : Int := (d_11 + d_20)
    let d_22 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_23 : Int := (if (d_22 ≥ (0 : Int)) then (d_22 / (4 : Int)) else (- ((- d_22) / (4 : Int))))
    let d_24 : Int := (d_23 % (2 : Int))
    let d_25 : Int := (d_2 % (4 : Int))
    let d_26 : Int := (if (d_25 ≥ (2147483648 : Int)) then (d_25 - (4294967296 : Int)) else d_25)
    let d_27 : Int := (if (x_10 = true) then (1 : Int) else (0 : Int))
    let d_28 : Int := ((d_24 + d_27) % (2 : Int))
    let d_29 : Int := (d_21 - d_28)
    let d_30 : Int := (d_29 - ((2 : Int) * (d_29 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (3 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204824 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_9 = true) ↔ ((0 : Int) < d_17)) →
    ((x_10 = true) ↔ (d_26 = (3 : Int))) →
    ((x_11 = true) ↔ (d_30 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_40 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 - (1 : Int))
    let d_14 : Int := (d_13 / (2 : Int))
    let d_15 : Int := (if (x_8 = true) then d_14 else (0 : Int))
    let d_16 : Int := (x_1 / (2 : Int))
    let d_17 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_18 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_19 : Int := (d_16 + d_18)
    let d_20 : Int := (if (x_7 = true) then d_15 else d_19)
    let d_21 : Int := (d_11 + d_20)
    let d_22 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_23 : Int := (if (d_22 ≥ (0 : Int)) then (d_22 / (4 : Int)) else (- ((- d_22) / (4 : Int))))
    let d_24 : Int := (d_23 % (2 : Int))
    let d_25 : Int := (d_2 % (4 : Int))
    let d_26 : Int := (if (d_25 ≥ (2147483648 : Int)) then (d_25 - (4294967296 : Int)) else d_25)
    let d_27 : Int := (if (x_10 = true) then (1 : Int) else (0 : Int))
    let d_28 : Int := ((d_24 + d_27) % (2 : Int))
    let d_29 : Int := (d_21 - d_28)
    let d_30 : Int := (d_29 - ((2 : Int) * (d_29 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (1 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204824 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_9 = true) ↔ ((0 : Int) < d_17)) →
    ((x_10 = true) ↔ (d_26 = (3 : Int))) →
    ((x_11 = true) ↔ (d_30 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_41 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_1 : Int := (x_1 * (2 : Int))
    let d_2 : Int := (d_1 - ((4 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (4 : Int)) else (- ((- d_1) / (4 : Int))))))
    let d_3 : Int := (if (d_2 ≥ (2147483648 : Int)) then (d_2 - (4294967296 : Int)) else d_2)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (d_4 < (0 : Int)) then (d_4 + (4294967296 : Int)) else d_4)
    let d_6 : Int := ((8 : Int) * (d_5 % (4 : Int)))
    let d_7 : Int := d_6
    let d_8 : Int := (if (d_7 ≥ (2147483648 : Int)) then (d_7 - (4294967296 : Int)) else d_7)
    let d_9 : Int := (d_8 + (204800 : Int))
    let d_10 : Int := ((16 : Int) * x_0)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (x_1 - (1 : Int))
    let d_14 : Int := (d_13 / (2 : Int))
    let d_15 : Int := (if (x_8 = true) then d_14 else (0 : Int))
    let d_16 : Int := (x_1 / (2 : Int))
    let d_17 : Int := (x_1 - ((2 : Int) * (x_1 / (2 : Int))))
    let d_18 : Int := (if (x_9 = true) then (1 : Int) else (0 : Int))
    let d_19 : Int := (d_16 + d_18)
    let d_20 : Int := (if (x_7 = true) then d_15 else d_19)
    let d_21 : Int := (d_11 + d_20)
    let d_22 : Int := (d_1 - ((8 : Int) * (if (d_1 ≥ (0 : Int)) then (d_1 / (8 : Int)) else (- ((- d_1) / (8 : Int))))))
    let d_23 : Int := (if (d_22 ≥ (0 : Int)) then (d_22 / (4 : Int)) else (- ((- d_22) / (4 : Int))))
    let d_24 : Int := (d_23 % (2 : Int))
    let d_25 : Int := (d_2 % (4 : Int))
    let d_26 : Int := (if (d_25 ≥ (2147483648 : Int)) then (d_25 - (4294967296 : Int)) else d_25)
    let d_27 : Int := (if (x_10 = true) then (1 : Int) else (0 : Int))
    let d_28 : Int := ((d_24 + d_27) % (2 : Int))
    let d_29 : Int := (d_21 - d_28)
    let d_30 : Int := (d_29 - ((2 : Int) * (d_29 / (2 : Int))))
    ((x_2 = true) ↔ ((0 : Int) ≤ x_1)) →
    ((x_3 = true) ↔ (d_0 = (2 : Int))) →
    ((x_5 = true) ↔ (d_9 = (204824 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∧ (x_5 = true))) →
    ((x_7 = true) ↔ (d_12 = (0 : Int))) →
    ((x_9 = true) ↔ ((0 : Int) < d_17)) →
    ((x_10 = true) ↔ (d_26 = (3 : Int))) →
    ((x_11 = true) ↔ (d_30 = (0 : Int))) →
    (x_2 = true) →
    (x_3 = true) →
    (x_6 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_42 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (x_0 - (1 : Int))
    let d_6 : Int := (d_5 / (2 : Int))
    let d_7 : Int := (if (x_4 = true) then d_6 else (0 : Int))
    let d_8 : Int := (d_7 - (1 : Int))
    let d_9 : Int := (d_7 - ((2 : Int) * (d_7 / (2 : Int))))
    let d_10 : Int := (d_8 + d_9)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (0 : Int))) →
    ((x_3 = true) ↔ ((1 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_4 = d_10)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_43 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (x_0 - (1 : Int))
    let d_6 : Int := (d_5 / (2 : Int))
    let d_7 : Int := (if (x_4 = true) then d_6 else (0 : Int))
    let d_8 : Int := (d_7 - (1 : Int))
    let d_9 : Int := (d_8 - ((2 : Int) * (d_8 / (2 : Int))))
    let d_10 : Int := (d_8 + d_9)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (2 : Int))) →
    ((x_3 = true) ↔ ((1 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_4 = d_10)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_44 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 - (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (if (x_1 = true) then d_1 else (0 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_2 - ((2 : Int) * (d_2 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_45 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 - (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (if (x_1 = true) then d_1 else (0 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_3 - ((2 : Int) * (d_3 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (0 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_46 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (x_0 - (1 : Int))
    let d_6 : Int := (d_5 / (2 : Int))
    let d_7 : Int := (if (x_4 = true) then d_6 else (0 : Int))
    let d_8 : Int := (d_7 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (1 : Int))) →
    ((x_3 = true) ↔ ((1 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_4 = d_8)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_47 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (x_0 - (1 : Int))
    let d_6 : Int := (d_5 / (2 : Int))
    let d_7 : Int := (if (x_4 = true) then d_6 else (0 : Int))
    let d_8 : Int := (d_7 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (3 : Int))) →
    ((x_3 = true) ↔ ((1 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((1 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_4 = d_8)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_48 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 - (2 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (if (x_1 = true) then d_1 else (0 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_2 - ((2 : Int) * (d_2 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_49 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 - (2 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (if (x_1 = true) then d_1 else (0 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_3 - ((2 : Int) * (d_3 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (0 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_50 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 - (1 : Int))
    let d_3 : Int := (d_2 / (2 : Int))
    let d_4 : Int := (if (x_2 = true) then d_3 else (0 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (x_0 - (2 : Int))
    let d_7 : Int := (d_6 / (2 : Int))
    let d_8 : Int := (if (x_3 = true) then d_7 else (0 : Int))
    let d_9 : Int := (d_8 - (1 : Int))
    ((x_1 = true) ↔ (d_1 = (0 : Int))) →
    ((x_2 = true) ↔ ((2 : Int) ≤ d_0)) →
    ((x_3 = true) ↔ ((2 : Int) ≤ x_0)) →
    ((x_4 = true) ↔ (d_5 = d_9)) →
    (x_1 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_51 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 - (1 : Int))
    let d_3 : Int := (d_2 / (2 : Int))
    let d_4 : Int := (if (x_3 = true) then d_3 else (0 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (x_0 - (2 : Int))
    let d_7 : Int := (d_6 / (2 : Int))
    let d_8 : Int := (if (x_4 = true) then d_7 else (0 : Int))
    let d_9 : Int := (d_8 - (1 : Int))
    let d_10 : Int := (d_8 - ((2 : Int) * (d_8 / (2 : Int))))
    let d_11 : Int := (d_9 + d_10)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (1 : Int))) →
    ((x_3 = true) ↔ ((2 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((2 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_5 = d_11)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_52 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 - (1 : Int))
    let d_3 : Int := (d_2 / (2 : Int))
    let d_4 : Int := (if (x_2 = true) then d_3 else (0 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (x_0 - (2 : Int))
    let d_7 : Int := (d_6 / (2 : Int))
    let d_8 : Int := (if (x_3 = true) then d_7 else (0 : Int))
    let d_9 : Int := (d_8 - (1 : Int))
    ((x_1 = true) ↔ (d_1 = (2 : Int))) →
    ((x_2 = true) ↔ ((2 : Int) ≤ d_0)) →
    ((x_3 = true) ↔ ((2 : Int) ≤ x_0)) →
    ((x_4 = true) ↔ (d_5 = d_9)) →
    (x_1 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_53 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (x_0 - (1 : Int))
    let d_3 : Int := (d_2 / (2 : Int))
    let d_4 : Int := (if (x_3 = true) then d_3 else (0 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (x_0 - (2 : Int))
    let d_7 : Int := (d_6 / (2 : Int))
    let d_8 : Int := (if (x_4 = true) then d_7 else (0 : Int))
    let d_9 : Int := (d_8 - (1 : Int))
    let d_10 : Int := (d_9 - ((2 : Int) * (d_9 / (2 : Int))))
    let d_11 : Int := (d_9 + d_10)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (d_1 = (3 : Int))) →
    ((x_3 = true) ↔ ((2 : Int) ≤ d_0)) →
    ((x_4 = true) ↔ ((2 : Int) ≤ x_0)) →
    ((x_5 = true) ↔ (d_5 = d_11)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_5 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_54 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (32 : Int))
    let d_2 : Int := (x_0 / (32 : Int))
    let d_3 : Int := (x_0 * (2 : Int))
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_2 + d_4)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (x_0 < (32 : Int))) →
    ((x_3 = true) ↔ (¬ (d_3 = (62 : Int)))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ ((x_4 = true) ∧ (x_2 = true))) →
    ((x_6 = true) ↔ (d_1 = d_5)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_6 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_55 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_3 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_4 : Int := (d_1 + d_3)
    let d_5 : Int := (x_0 / (2 : Int))
    let d_6 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_7 : Int := (if (x_2 = true) then (1 : Int) else (0 : Int))
    let d_8 : Int := (d_5 + d_7)
    let d_9 : Int := (if (x_3 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    ((x_1 = true) ↔ ((0 : Int) < d_2)) →
    ((x_2 = true) ↔ ((0 : Int) < d_6)) →
    ((x_3 = true) ↔ (d_6 = (0 : Int))) →
    ((x_4 = true) ↔ (d_4 = d_10)) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_56 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (2 : Int))
    let d_2 : Int := (x_0 / (2 : Int))
    let d_3 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_4 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_2 + d_4)
    ((x_1 = true) ↔ (d_3 = (1 : Int))) →
    ((x_2 = true) ↔ (d_1 = d_5)) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_57 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 / (8 : Int))
    let d_2 : Int := (x_0 / (8 : Int))
    let d_3 : Int := (x_0 * (2 : Int))
    let d_4 : Int := ((-16 : Int) + d_3)
    let d_5 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_6 : Int := (d_2 + d_5)
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_2 = true) ↔ (x_0 < (8 : Int))) →
    ((x_3 = true) ↔ (¬ (d_4 = (-2 : Int)))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ ((x_4 = true) ∧ (x_2 = true))) →
    ((x_6 = true) ↔ (d_1 = d_6)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_6 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_58 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_3 - ((2 : Int) * (d_3 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (0 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_59 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (d_2 - ((2 : Int) * (d_2 / (2 : Int))))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (d_6 - ((2 : Int) * (d_6 / (2 : Int))))
    ((x_2 = true) ↔ (d_7 = (0 : Int))) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_60 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 * (4 : Int))
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := ((2 : Int) * x_0)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (d_4 + (0 : Int))
    let d_6 : Int := (if (x_3 = true) then d_5 else (0 : Int))
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (if (x_2 = true) then d_4 else (0 : Int))
    let d_9 : Int := (d_8 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) ≤ d_2)) →
    ((x_4 = true) ↔ (d_7 = d_9)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_61 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (d_0 / (2 : Int))
    let d_3 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_4 : Int := (if (x_2 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_2 + d_4)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (x_0 / (2 : Int))
    let d_8 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_9 : Int := (if (x_3 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_7 + d_9)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_11 - ((2 : Int) * (d_11 / (2 : Int))))
    let d_13 : Int := (d_11 + d_12)
    ((x_1 = true) ↔ (d_1 = (0 : Int))) →
    ((x_2 = true) ↔ ((0 : Int) < d_3)) →
    ((x_3 = true) ↔ ((0 : Int) < d_8)) →
    ((x_4 = true) ↔ (d_6 = d_13)) →
    (x_1 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_62 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (d_0 / (2 : Int))
    let d_3 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_4 : Int := (if (x_2 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_2 + d_4)
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (x_0 / (2 : Int))
    let d_8 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_9 : Int := (if (x_3 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_7 + d_9)
    let d_11 : Int := (d_10 - (1 : Int))
    let d_12 : Int := (d_10 - ((2 : Int) * (d_10 / (2 : Int))))
    let d_13 : Int := (d_11 + d_12)
    ((x_1 = true) ↔ (d_1 = (2 : Int))) →
    ((x_2 = true) ↔ ((0 : Int) < d_3)) →
    ((x_3 = true) ↔ ((0 : Int) < d_8)) →
    ((x_4 = true) ↔ (d_6 = d_13)) →
    (x_1 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_63 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 * (4 : Int))
    let d_1 : Int := (d_0 + (3 : Int))
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := ((2 : Int) * x_0)
    let d_4 : Int := (d_3 + (2 : Int))
    let d_5 : Int := (d_4 + (0 : Int))
    let d_6 : Int := (if (x_3 = true) then d_5 else (0 : Int))
    let d_7 : Int := (d_6 - (1 : Int))
    let d_8 : Int := (d_3 + (1 : Int))
    let d_9 : Int := (d_8 + (1 : Int))
    let d_10 : Int := (if (x_2 = true) then d_9 else (0 : Int))
    let d_11 : Int := (d_10 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) ≤ d_2)) →
    ((x_4 = true) ↔ (d_7 = d_11)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_64 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (d_0 - (1 : Int))
    let d_2 : Int := (d_1 - ((2 : Int) * (d_1 / (2 : Int))))
    let d_3 : Int := (d_1 + d_2)
    let d_4 : Int := (d_3 - (0 : Int))
    let d_5 : Int := (d_4 - ((2 : Int) * (d_4 / (2 : Int))))
    ((x_1 = true) ↔ (d_5 = (0 : Int))) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_65 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 * (4 : Int))
    let d_1 : Int := (d_0 + (1 : Int))
    let d_2 : Int := ((2 : Int) * x_0)
    let d_3 : Int := (if (x_3 = true) then d_2 else (0 : Int))
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (if (x_2 = true) then d_2 else (0 : Int))
    let d_6 : Int := (d_5 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) ≤ d_1)) →
    ((x_4 = true) ↔ (d_4 = d_6)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_66 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (d_0 - (1 : Int))
    let d_2 : Int := (d_0 - ((2 : Int) * (d_0 / (2 : Int))))
    let d_3 : Int := (d_1 + d_2)
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (d_4 - ((2 : Int) * (d_4 / (2 : Int))))
    ((x_1 = true) ↔ (d_5 = (0 : Int))) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_67 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (d_0 / (2 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (x_0 / (2 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (d_5 - ((2 : Int) * (d_5 / (2 : Int))))
    let d_7 : Int := (d_5 + d_6)
    ((x_1 = true) ↔ (d_1 = (1 : Int))) →
    ((x_2 = true) ↔ (d_3 = d_7)) →
    (x_1 = true) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_68 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) :
    let d_0 : Int := (x_0 * (4 : Int))
    let d_1 : Int := (d_0 + (2 : Int))
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := ((2 : Int) * x_0)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (if (x_3 = true) then d_4 else (0 : Int))
    let d_6 : Int := (d_5 - (1 : Int))
    let d_7 : Int := (if (x_2 = true) then d_4 else (0 : Int))
    let d_8 : Int := (d_7 - (1 : Int))
    ((x_1 = true) ↔ ((0 : Int) ≤ x_0)) →
    ((x_3 = true) ↔ ((0 : Int) ≤ d_2)) →
    ((x_4 = true) ↔ (d_6 = d_8)) →
    (x_1 = true) →
    (x_2 = true) →
    (¬ (x_4 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_69 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (x_0 - ((4 : Int) * (x_0 / (4 : Int))))
    let d_2 : Int := (d_0 / (2 : Int))
    let d_3 : Int := (d_2 - (1 : Int))
    let d_4 : Int := (x_0 / (2 : Int))
    let d_5 : Int := (d_4 - (1 : Int))
    let d_6 : Int := (d_4 - ((2 : Int) * (d_4 / (2 : Int))))
    let d_7 : Int := (d_5 + d_6)
    ((x_1 = true) ↔ (d_1 = (3 : Int))) →
    ((x_2 = true) ↔ (d_3 = d_7)) →
    (x_1 = true) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_70 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := (d_0 + d_0)
    let d_2 : Int := (d_1 + d_0)
    let d_3 : Int := (d_2 + d_0)
    let d_4 : Int := (x_0 + x_0)
    let d_5 : Int := (d_4 + x_0)
    let d_6 : Int := (d_5 + x_0)
    let d_7 : Int := (if (x_1 = true) then (1 : Int) else (0 : Int))
    let d_8 : Int := (d_7 + d_7)
    let d_9 : Int := (d_8 + d_7)
    let d_10 : Int := (d_9 + d_7)
    let d_11 : Int := (d_6 + d_10)
    ((x_2 = true) ↔ (d_3 = d_11)) →
    (x_1 = true) →
    (¬ (x_2 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_71 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) = (((((x_0 + x_0) + x_0) + x_0) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_72 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ (((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) = ((((((x_0 + x_0) + x_0) + x_0) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_73 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (vc_h_0 : ((x_3 = true) ↔ ((((((((x_0 + (1 : Int)) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (x_0 + (1 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) = (((((((x_0 + x_0) + x_0) + x_0) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + (if (x_1 = true) then (1 : Int) else (0 : Int))) + ((((if (x_1 = true) then (1 : Int) else (0 : Int)) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))) + (if (x_2 = true) then (1 : Int) else (0 : Int))))))) (vc_h_1 : (x_1 = true)) (vc_h_2 : (¬ (x_3 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_74 (x_0 : Int) (x_1 : Bool) :
    let d_0 : Int := (x_0 + (1 : Int))
    let d_1 : Int := ((32 : Int) * d_0)
    let d_2 : Int := ((32 : Int) * x_0)
    let d_3 : Int := (d_2 + (32 : Int))
    ((x_1 = true) ↔ (d_1 = d_3)) →
    (¬ (x_1 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_75 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Int) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (x_74 : Int) (x_75 : Int) (x_76 : Int) (x_77 : Int) (x_78 : Int) (vc_h_0 : (x_56 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_57 = ((if (x_56 < (0 : Int)) then (x_56 + (4294967296 : Int)) else x_56) / (256 : Int)))) (vc_h_2 : (x_58 = (if ((x_57 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_57 * (32 : Int)) - (4294967296 : Int)) else (x_57 * (32 : Int))))) (vc_h_3 : (x_59 = (if ((x_58 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_58 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_58 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_60 = ((((x_59 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_61 = ((if (x_13 = true) then (15 : Int) else (0 : Int)) + (if (x_14 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_62 = ((x_61 - (1 : Int)) + (if (x_15 = true) then (((2 : Int) * x_1) + (1 : Int)) else ((2 : Int) * x_1))))) (vc_h_7 : (x_63 = (x_62 + ((-16 : Int) * (if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_64 = (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) * (2 : Int)))) (vc_h_9 : (x_65 = ((-16 : Int) * (if (x_29 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_10 : (x_66 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_65)) then ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_65) else (0 : Int)))) (vc_h_11 : (x_67 = (((((2 : Int) * x_66) + (1 : Int)) * (2 : Int)) - ((4 : Int) * (((((2 : Int) * x_66) + (1 : Int)) * (2 : Int)) / (4 : Int)))))) (vc_h_12 : (x_68 = (if (x_67 ≥ (2147483648 : Int)) then (x_67 - (4294967296 : Int)) else x_67))) (vc_h_13 : (x_69 = (if ((x_68 + (1 : Int)) < (0 : Int)) then ((x_68 + (1 : Int)) + (4294967296 : Int)) else (x_68 + (1 : Int))))) (vc_h_14 : (x_70 = ((((2 : Int) * x_66) * (2 : Int)) - ((4 : Int) * ((((2 : Int) * x_66) * (2 : Int)) / (4 : Int)))))) (vc_h_15 : (x_71 = (((((2 : Int) * x_66) + ((2 : Int) * x_66)) + ((2 : Int) * x_66)) + ((2 : Int) * x_66)))) (vc_h_16 : (x_72 = (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_17 : (x_73 = (x_72 + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_18 : (x_74 = (x_73 + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_19 : (x_75 = ((129 : Int) * (if (x_29 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_20 : (x_76 = (((129 : Int) * (if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (1 : Int)))) (vc_h_21 : (x_77 = (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) / (32 : Int)))) (vc_h_22 : (x_78 = (((x_74 + x_77) + (if (x_21 = true) then (1 : Int) else (0 : Int))) + (if (x_21 = true) then (1 : Int) else (0 : Int))))) (vc_h_23 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_24 : ((x_5 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_25 : ((x_7 = true) ↔ (x_0 < (x_60 + (1 : Int))))) (vc_h_26 : ((x_8 = true) ↔ (x_1 < (8 : Int)))) (vc_h_27 : ((x_9 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true)))) (vc_h_28 : ((x_12 = true) ↔ ((x_10 = true) ∧ (x_11 = true)))) (vc_h_29 : ((x_13 = true) ↔ ((0 : Int) < x_0))) (vc_h_30 : ((x_14 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_31 : ((x_15 = true) ↔ (((x_61 - (1 : Int)) - ((2 : Int) * ((x_61 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_32 : ((x_17 = true) ↔ ((x_62 + (1 : Int)) ≤ (0 : Int)))) (vc_h_33 : ((x_18 = true) ↔ ((if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int))) < (x_60 + (1 : Int))))) (vc_h_34 : ((x_19 = true) ↔ ((0 : Int) ≤ (if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))))) (vc_h_35 : ((x_20 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) < (if (x_19 = true) then (32 : Int) else (0 : Int))))) (vc_h_36 : ((x_21 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) < (32 : Int)))) (vc_h_37 : ((x_22 = true) ↔ ((((if (((x_64 - ((4 : Int) * (x_64 / (4 : Int)))) * (8 : Int)) ≥ (2147483648 : Int)) then (((x_64 - ((4 : Int) * (x_64 / (4 : Int)))) * (8 : Int)) - (4294967296 : Int)) else ((x_64 - ((4 : Int) * (x_64 / (4 : Int)))) * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204832 : Int)))) (vc_h_38 : ((x_23 = true) ↔ ((0 : Int) < (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) / (2 : Int))))))) (vc_h_39 : ((x_24 = true) ↔ ((((16 : Int) * (if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (if (x_19 = true) then ((((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) / (2 : Int)) + (if (x_23 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) = (x_62 + (1 : Int))))) (vc_h_40 : ((x_29 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) ≤ (0 : Int)))) (vc_h_41 : ((x_30 = true) ↔ ((if (x_29 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int))) < (x_60 + (1 : Int))))) (vc_h_42 : ((x_31 = true) ↔ ((0 : Int) ≤ (if (x_29 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_43 : ((x_32 = true) ↔ ((((2 : Int) * x_66) + (1 : Int)) < (if (x_31 = true) then (32 : Int) else (0 : Int))))) (vc_h_44 : ((x_33 = true) ↔ ((((2 : Int) * x_66) + (1 : Int)) < (32 : Int)))) (vc_h_45 : ((x_35 = true) ↔ (((if (((8 : Int) * (x_69 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_69 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_69 % (4 : Int)))) + (204800 : Int)) = (204824 : Int)))) (vc_h_46 : ((x_37 = true) ↔ (((2 : Int) * x_66) < (if (x_31 = true) then (32 : Int) else (0 : Int))))) (vc_h_47 : ((x_38 = true) ↔ (((2 : Int) * x_66) < (32 : Int)))) (vc_h_48 : ((x_40 = true) ↔ (((if ((x_70 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_70 * (8 : Int)) - (4294967296 : Int)) else (x_70 * (8 : Int))) + (204800 : Int)) = (204800 : Int)))) (vc_h_49 : ((x_41 = true) ↔ (((((128 : Int) * (if (x_29 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))) + (1 : Int)) + (if (x_31 = true) then x_71 else (0 : Int))) < ((((128 : Int) * (if (x_17 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_19 = true) then ((x_74 + (if (x_21 = true) then (1 : Int) else (0 : Int))) + (if (x_21 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_50 : ((x_42 = true) ↔ ((x_30 = true) ∧ (x_37 = true) ∧ (x_6 = true) ∧ (x_31 = true) ∧ (x_38 = true) ∧ (x_40 = true) ∧ (x_41 = true)))) (vc_h_51 : ((x_48 = true) ↔ (((x_75 + (1 : Int)) + (if (x_31 = true) then (((((((((2 : Int) * x_66) + (1 : Int)) + (((2 : Int) * x_66) + (1 : Int))) + (((2 : Int) * x_66) + (1 : Int))) + (((2 : Int) * x_66) + (1 : Int))) + ((((2 : Int) * x_66) + (1 : Int)) / (32 : Int))) + (if (x_33 = true) then (1 : Int) else (0 : Int))) + (if (x_33 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_76 + (if (x_19 = true) then x_78 else (0 : Int)))))) (vc_h_52 : ((x_49 = true) ↔ ((x_30 = true) ∧ (x_32 = true) ∧ (x_6 = true) ∧ (x_31 = true) ∧ (x_33 = true) ∧ (x_35 = true) ∧ (x_48 = true)))) (vc_h_53 : ((x_51 = true) ↔ (((x_75 + (1 : Int)) + (if (x_31 = true) then (x_71 + (((2 : Int) * x_66) / (32 : Int))) else (0 : Int))) < (x_76 + (if (x_19 = true) then x_78 else (0 : Int)))))) (vc_h_54 : ((x_52 = true) ↔ ((x_30 = true) ∧ (x_37 = true) ∧ (x_6 = true) ∧ (x_31 = true) ∧ (x_38 = true) ∧ (x_40 = true) ∧ (x_51 = true)))) (vc_h_55 : ((x_53 = true) ↔ ((x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_34 = true) ∨ (x_36 = true) ∨ (x_39 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_52 = true)))) (vc_h_56 : ((x_54 = true) ↔ ((x_10 = true) ∧ (x_11 = true) ∧ (x_18 = true) ∧ (x_20 = true) ∧ (x_6 = true) ∧ (x_19 = true) ∧ (x_21 = true) ∧ (x_22 = true) ∧ (x_24 = true) ∧ (x_53 = true)))) (vc_h_57 : ((x_55 = true) ↔ ((x_16 = true) ∨ (x_54 = true)))) (vc_h_58 : (x_4 = true)) (vc_h_59 : (x_5 = true)) (vc_h_60 : (x_6 = true)) (vc_h_61 : (x_7 = true)) (vc_h_62 : (x_9 = true)) (vc_h_63 : (x_12 = true)) (vc_h_64 : (¬ (x_55 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_76 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (vc_h_0 : (x_57 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_58 = ((if (x_57 < (0 : Int)) then (x_57 + (4294967296 : Int)) else x_57) / (256 : Int)))) (vc_h_2 : (x_59 = (if ((x_58 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_58 * (32 : Int)) - (4294967296 : Int)) else (x_58 * (32 : Int))))) (vc_h_3 : (x_60 = (if ((x_59 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_59 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_59 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_61 = ((((x_60 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_62 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_63 = ((x_62 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (2 : Int)) else (((2 : Int) * x_1) + (1 : Int)))))) (vc_h_7 : (x_64 = (x_63 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_65 = (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) * (2 : Int)))) (vc_h_9 : (x_66 = ((-16 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_10 : (x_67 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_66)) then ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_66) else (0 : Int)))) (vc_h_11 : (x_68 = ((((2 : Int) * x_67) * (2 : Int)) - ((4 : Int) * ((((2 : Int) * x_67) * (2 : Int)) / (4 : Int)))))) (vc_h_12 : (x_69 = (((((2 : Int) * x_67) + ((2 : Int) * x_67)) + ((2 : Int) * x_67)) + ((2 : Int) * x_67)))) (vc_h_13 : (x_70 = (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) + ((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int)))))) (vc_h_14 : (x_71 = (x_70 + ((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int)))))) (vc_h_15 : (x_72 = (x_71 + ((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int)))))) (vc_h_16 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_17 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_18 : ((x_8 = true) ↔ (x_0 < (x_61 + (1 : Int))))) (vc_h_19 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_20 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_21 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_22 : ((x_14 = true) ↔ ((0 : Int) < (x_61 + (1 : Int))))) (vc_h_23 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_61 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_24 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_61 + (1 : Int))))) (vc_h_25 : ((x_17 = true) ↔ ((f_0 (x_61 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_61 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_26 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_27 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_28 : ((x_20 = true) ↔ (((x_62 - (1 : Int)) - ((2 : Int) * ((x_62 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_29 : ((x_21 = true) ↔ ((x_63 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_30 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_31 : ((x_23 = true) ↔ ((x_63 + (1 : Int)) ≤ (0 : Int)))) (vc_h_32 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int))) < (x_61 + (1 : Int))))) (vc_h_33 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))))) (vc_h_34 : ((x_26 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_35 : ((x_27 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) < (32 : Int)))) (vc_h_36 : ((x_28 = true) ↔ ((((if (((x_65 - ((4 : Int) * (x_65 / (4 : Int)))) * (8 : Int)) ≥ (2147483648 : Int)) then (((x_65 - ((4 : Int) * (x_65 / (4 : Int)))) * (8 : Int)) - (4294967296 : Int)) else ((x_65 - ((4 : Int) * (x_65 / (4 : Int)))) * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204832 : Int)))) (vc_h_37 : ((x_29 = true) ↔ ((0 : Int) < (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) / (2 : Int))))))) (vc_h_38 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then ((((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) / (2 : Int)) + (if (x_29 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) = (x_63 + (1 : Int))))) (vc_h_39 : ((x_35 = true) ↔ (((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int)) < (x_61 + (1 : Int))))) (vc_h_40 : ((x_36 = true) ↔ ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_41 : ((x_39 = true) ↔ (((2 : Int) * x_67) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_42 : ((x_40 = true) ↔ (((2 : Int) * x_67) < (32 : Int)))) (vc_h_43 : ((x_42 = true) ↔ (((if ((x_68 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_68 * (8 : Int)) - (4294967296 : Int)) else (x_68 * (8 : Int))) + (204800 : Int)) = (204800 : Int)))) (vc_h_44 : ((x_43 = true) ↔ (((((128 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))) + (1 : Int)) + (if (x_36 = true) then x_69 else (0 : Int))) < ((((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then ((x_72 + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_45 : ((x_44 = true) ↔ ((x_35 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_36 = true) ∧ (x_40 = true) ∧ (x_42 = true) ∧ (x_43 = true)))) (vc_h_46 : ((x_52 = true) ↔ (((((129 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))) + (1 : Int)) + (if (x_36 = true) then (x_69 + (((2 : Int) * x_67) / (32 : Int))) else (0 : Int))) < ((((129 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (((x_72 + (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) / (32 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_47 : ((x_53 = true) ↔ ((x_35 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_36 = true) ∧ (x_40 = true) ∧ (x_42 = true) ∧ (x_52 = true)))) (vc_h_48 : ((x_54 = true) ↔ ((x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_41 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_53 = true)))) (vc_h_49 : ((x_55 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_54 = true)))) (vc_h_50 : ((x_56 = true) ↔ ((x_22 = true) ∨ (x_55 = true)))) (vc_h_51 : (x_5 = true)) (vc_h_52 : (x_6 = true)) (vc_h_53 : (x_7 = true)) (vc_h_54 : (x_8 = true)) (vc_h_55 : (x_10 = true)) (vc_h_56 : (x_13 = true)) (vc_h_57 : (x_15 = true)) (vc_h_58 : (x_17 = true)) (vc_h_59 : (¬ (x_56 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_77 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) :
    let d_0 : Int := ((16 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_3)
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := ((16 : Int) * x_0)
    let d_4 : Int := ((2 : Int) * x_2)
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_2 - (1 : Int))
    ((x_4 = true) ↔ (d_5 = d_6)) →
    (x_4 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_78 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Int) (x_90 : Int) (vc_h_0 : (x_89 = ((x_2 * (2 : Int)) - ((4 : Int) * (if ((x_2 * (2 : Int)) ≥ (0 : Int)) then ((x_2 * (2 : Int)) / (4 : Int)) else (- ((- (x_2 * (2 : Int))) / (4 : Int)))))))) (vc_h_1 : (x_90 = ((x_3 * (2 : Int)) - ((4 : Int) * (if ((x_3 * (2 : Int)) ≥ (0 : Int)) then ((x_3 * (2 : Int)) / (4 : Int)) else (- ((- (x_3 * (2 : Int))) / (4 : Int)))))))) (vc_h_2 : ((x_4 = true) ↔ ((0 : Int) ≤ x_2))) (vc_h_3 : ((x_5 = true) ↔ ((0 : Int) ≤ x_3))) (vc_h_4 : ((x_9 = true) ↔ ((((if ((x_89 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_89 * (8 : Int)) - (4294967296 : Int)) else (x_89 * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204832 : Int)))) (vc_h_5 : ((x_10 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_6 : ((x_13 = true) ↔ ((((if ((x_90 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_90 * (8 : Int)) - (4294967296 : Int)) else (x_90 * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204832 : Int)))) (vc_h_7 : ((x_14 = true) ↔ ((x_6 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true)))) (vc_h_8 : ((x_15 = true) ↔ ((0 : Int) < (x_3 - ((2 : Int) * (x_3 / (2 : Int))))))) (vc_h_9 : ((x_16 = true) ↔ ((0 : Int) < (x_2 - ((2 : Int) * (x_2 / (2 : Int))))))) (vc_h_10 : ((x_17 = true) ↔ ((((16 : Int) * x_0) + ((x_2 / (2 : Int)) + (if (x_16 = true) then (1 : Int) else (0 : Int)))) = ((((16 : Int) * x_1) + ((x_3 / (2 : Int)) + (if (x_15 = true) then (1 : Int) else (0 : Int)))) - (1 : Int))))) (vc_h_11 : ((x_85 = true) ↔ (((((128 : Int) * x_0) + (1 : Int)) + (((((x_2 + x_2) + x_2) + x_2) + (if (x_8 = true) then (1 : Int) else (0 : Int))) + (if (x_8 = true) then (1 : Int) else (0 : Int)))) < ((((128 : Int) * x_1) + (1 : Int)) + (((((x_3 + x_3) + x_3) + x_3) + (if (x_12 = true) then (1 : Int) else (0 : Int))) + (if (x_12 = true) then (1 : Int) else (0 : Int))))))) (vc_h_12 : ((x_88 = true) ↔ ((x_18 = true) ∨ (x_20 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_21 = true) ∨ (x_19 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_87 = true)))) (vc_h_13 : (x_4 = true)) (vc_h_14 : (x_5 = true)) (vc_h_15 : (x_10 = true)) (vc_h_16 : (x_14 = true)) (vc_h_17 : (x_17 = true)) (vc_h_18 : (¬ (x_88 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_79 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) :
    let d_0 : Int := ((16 : Int) * x_3)
    let d_1 : Int := ((2 : Int) * x_5)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 + d_2)
    let d_4 : Int := ((16 : Int) * x_2)
    let d_5 : Int := ((2 : Int) * x_4)
    let d_6 : Int := (d_4 + d_5)
    let d_7 : Int := (d_3 - (1 : Int))
    ((0 : Int) ≤ x_0) →
    ((0 : Int) ≤ x_1) →
    ((x_6 = true) ↔ ((0 : Int) ≤ x_4)) →
    ((x_9 = true) ↔ (x_5 < (8 : Int))) →
    ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true))) →
    ((x_11 = true) ↔ (x_0 ≤ (0 : Int))) →
    ((x_12 = true) ↔ (x_1 ≤ (0 : Int))) →
    ((x_13 = true) ↔ (d_6 = d_7)) →
    ((x_14 = true) ↔ (x_0 = x_1)) →
    ((x_15 = true) ↔ (x_2 < x_3)) →
    ((x_16 = true) ↔ (x_2 = x_3)) →
    ((x_17 = true) ↔ (x_4 < x_5)) →
    ((x_18 = true) ↔ (x_4 = x_5)) →
    ((x_19 = true) ↔ ((x_17 = true) ∨ (x_18 = true))) →
    ((x_20 = true) ↔ ((x_16 = true) ∧ (x_19 = true))) →
    ((x_21 = true) ↔ ((x_15 = true) ∨ (x_20 = true))) →
    ((x_22 = true) ↔ ((x_14 = true) ∧ (x_21 = true))) →
    ((x_37 = true) ↔ ((x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true))) →
    (x_6 = true) →
    (x_10 = true) →
    (x_11 = true) →
    (x_12 = true) →
    (x_13 = true) →
    (¬ (x_37 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_80 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) :
    let d_0 : Int := ((16 : Int) * x_3)
    let d_1 : Int := ((2 : Int) * x_5)
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := ((16 : Int) * x_2)
    let d_4 : Int := ((2 : Int) * x_4)
    let d_5 : Int := (d_4 + (1 : Int))
    let d_6 : Int := (d_3 + d_5)
    let d_7 : Int := (d_2 - (1 : Int))
    ((0 : Int) ≤ x_0) →
    ((0 : Int) ≤ x_1) →
    ((x_6 = true) ↔ ((0 : Int) ≤ x_4)) →
    ((x_9 = true) ↔ (x_5 < (8 : Int))) →
    ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true))) →
    ((x_11 = true) ↔ (x_0 ≤ (0 : Int))) →
    ((x_12 = true) ↔ (x_1 ≤ (0 : Int))) →
    ((x_13 = true) ↔ (d_6 = d_7)) →
    ((x_14 = true) ↔ (x_0 = x_1)) →
    ((x_15 = true) ↔ (x_2 < x_3)) →
    ((x_16 = true) ↔ (x_2 = x_3)) →
    ((x_17 = true) ↔ (x_4 < x_5)) →
    ((x_18 = true) ↔ ((x_16 = true) ∧ (x_17 = true))) →
    ((x_19 = true) ↔ ((x_15 = true) ∨ (x_18 = true))) →
    ((x_20 = true) ↔ ((x_14 = true) ∧ (x_19 = true))) →
    ((x_35 = true) ↔ ((x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true))) →
    (x_6 = true) →
    (x_10 = true) →
    (x_11 = true) →
    (x_12 = true) →
    (x_13 = true) →
    (¬ (x_35 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_81 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) :
    let d_0 : Int := ((16 : Int) * x_1)
    let d_1 : Int := ((2 : Int) * x_3)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 + d_2)
    let d_4 : Int := ((16 : Int) * x_0)
    let d_5 : Int := ((2 : Int) * x_2)
    let d_6 : Int := (d_5 + (1 : Int))
    let d_7 : Int := (d_4 + d_6)
    let d_8 : Int := (d_3 - (1 : Int))
    ((x_4 = true) ↔ (d_7 = d_8)) →
    (x_4 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_82 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (x_56 : Int) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (vc_h_0 : (x_52 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_53 = ((if (x_52 < (0 : Int)) then (x_52 + (4294967296 : Int)) else x_52) / (256 : Int)))) (vc_h_2 : (x_54 = (if ((x_53 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_53 * (32 : Int)) - (4294967296 : Int)) else (x_53 * (32 : Int))))) (vc_h_3 : (x_55 = (if ((x_54 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_54 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_54 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_56 = ((((x_55 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_57 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_58 = ((((16 : Int) * x_0) - (1 : Int)) + (if (x_20 = true) then (x_1 / (2 : Int)) else ((x_1 / (2 : Int)) + (1 : Int)))))) (vc_h_7 : (x_59 = ((x_58 + (1 : Int)) - ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_60 = (if (x_32 = true) then ((16 : Int) * ((if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int))) - (1 : Int))) else (0 : Int)))) (vc_h_9 : ((0 : Int) ≤ x_5)) (vc_h_10 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_11 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_12 : ((x_9 = true) ↔ (x_0 < (x_56 + (1 : Int))))) (vc_h_13 : ((x_11 = true) ↔ (((if ((x_57 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_57 * (8 : Int)) - (4294967296 : Int)) else (x_57 * (8 : Int))) + (204800 : Int)) = (204800 : Int)))) (vc_h_14 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_15 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_16 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_17 : ((x_16 = true) ↔ ((0 : Int) < (x_56 + (1 : Int))))) (vc_h_18 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_56 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_19 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_56 + (1 : Int))))) (vc_h_20 : ((x_19 = true) ↔ ((f_0 (x_56 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_56 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_21 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_22 : ((x_21 = true) ↔ ((x_58 + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_23 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_24 : ((x_23 = true) ↔ ((x_58 + (1 : Int)) ≤ (0 : Int)))) (vc_h_25 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int))) < (x_56 + (1 : Int))))) (vc_h_26 : ((x_25 = true) ↔ (x_59 ≤ (0 : Int)))) (vc_h_27 : ((x_26 = true) ↔ ((0 : Int) ≤ (if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int)))))) (vc_h_28 : ((x_27 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int)))))) (vc_h_29 : ((x_28 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_30 : ((x_29 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int))) < (8 : Int)))) (vc_h_31 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int)))) else (0 : Int))) = (x_58 + (1 : Int))))) (vc_h_32 : ((x_31 = true) ↔ ((0 : Int) < (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int)))))) (vc_h_33 : ((x_32 = true) ↔ ((1 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int)))))) (vc_h_34 : ((x_33 = true) ↔ (((((if (x_31 = true) then (15 : Int) else (0 : Int)) + x_60) - (1 : Int)) - ((2 : Int) * ((((if (x_31 = true) then (15 : Int) else (0 : Int)) + x_60) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_35 : ((x_35 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_36 : ((x_36 = true) ↔ ((((16 : Int) * x_0) + ((x_1 / (2 : Int)) + (if (x_35 = true) then (1 : Int) else (0 : Int)))) < ((if (x_27 = true) then ((((if (x_31 = true) then (15 : Int) else (0 : Int)) + x_60) - (1 : Int)) + (if (x_33 = true) then (((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_59 + (1 : Int)) / (2 : Int)))))) else (0 : Int)) + (1 : Int))))) (vc_h_37 : ((x_39 = true) ↔ ((x_34 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true)))) (vc_h_38 : ((x_40 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_29 = true) ∧ (x_30 = true) ∧ (x_39 = true)))) (vc_h_39 : ((x_41 = true) ↔ ((x_59 - (1 : Int)) ≤ (0 : Int)))) (vc_h_40 : ((x_42 = true) ↔ ((0 : Int) ≤ (if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int)))))) (vc_h_41 : ((x_43 = true) ↔ ((if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_42 : ((x_44 = true) ↔ ((if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int))) < (8 : Int)))) (vc_h_43 : ((x_45 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_58 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then (((2 : Int) * (if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int)))) + (1 : Int)) else (0 : Int))) = (x_58 + (1 : Int))))) (vc_h_44 : ((x_47 = true) ↔ ((((16 : Int) * x_0) + ((x_1 / (2 : Int)) + (if (x_35 = true) then (1 : Int) else (0 : Int)))) < ((if (x_27 = true) then ((((if (x_31 = true) then (15 : Int) else (0 : Int)) + x_60) - (1 : Int)) + (if (x_33 = true) then (((2 : Int) * (if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int)))) + (2 : Int)) else (((2 : Int) * (if (x_41 = true) then (0 : Int) else (x_59 / (2 : Int)))) + (1 : Int)))) else (0 : Int)) + (1 : Int))))) (vc_h_45 : ((x_49 = true) ↔ ((x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_38 = true)))) (vc_h_46 : ((x_50 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_42 = true) ∧ (x_43 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_44 = true) ∧ (x_45 = true) ∧ (x_49 = true)))) (vc_h_47 : ((x_51 = true) ↔ ((x_22 = true) ∨ (x_40 = true) ∨ (x_50 = true)))) (vc_h_48 : (x_6 = true)) (vc_h_49 : (x_7 = true)) (vc_h_50 : (x_8 = true)) (vc_h_51 : (x_9 = true)) (vc_h_52 : (x_12 = true)) (vc_h_53 : (x_15 = true)) (vc_h_54 : (x_17 = true)) (vc_h_55 : (x_19 = true)) (vc_h_56 : (¬ (x_51 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_83 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (x_74 : Int) (x_75 : Int) (x_76 : Int) (x_77 : Int) (x_78 : Int) (x_79 : Int) (x_80 : Int) (vc_h_0 : (x_58 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_59 = ((if (x_58 < (0 : Int)) then (x_58 + (4294967296 : Int)) else x_58) / (256 : Int)))) (vc_h_2 : (x_60 = (if ((x_59 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (32 : Int)) - (4294967296 : Int)) else (x_59 * (32 : Int))))) (vc_h_3 : (x_61 = (if ((x_60 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_60 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_60 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_62 = ((((x_61 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_63 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_64 = ((x_63 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (1 : Int)) else ((2 : Int) * x_1))))) (vc_h_7 : (x_65 = (x_64 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_66 = (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) * (2 : Int)))) (vc_h_9 : (x_67 = (if ((x_66 - ((4 : Int) * (x_66 / (4 : Int)))) ≥ (2147483648 : Int)) then ((x_66 - ((4 : Int) * (x_66 / (4 : Int)))) - (4294967296 : Int)) else (x_66 - ((4 : Int) * (x_66 / (4 : Int))))))) (vc_h_10 : (x_68 = (if ((x_67 + (1 : Int)) < (0 : Int)) then ((x_67 + (1 : Int)) + (4294967296 : Int)) else (x_67 + (1 : Int))))) (vc_h_11 : (x_69 = ((-16 : Int) * (if (x_34 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_12 : (x_70 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_69)) then ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_69) else (0 : Int)))) (vc_h_13 : (x_71 = ((((2 : Int) * x_70) * (2 : Int)) - ((4 : Int) * ((((2 : Int) * x_70) * (2 : Int)) / (4 : Int)))))) (vc_h_14 : (x_72 = (if (x_71 ≥ (2147483648 : Int)) then (x_71 - (4294967296 : Int)) else x_71))) (vc_h_15 : (x_73 = (if ((x_72 + (1 : Int)) < (0 : Int)) then ((x_72 + (1 : Int)) + (4294967296 : Int)) else (x_72 + (1 : Int))))) (vc_h_16 : (x_74 = ((128 : Int) * (if (x_34 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_17 : (x_75 = (((((2 : Int) * x_70) + ((2 : Int) * x_70)) + ((2 : Int) * x_70)) + ((2 : Int) * x_70)))) (vc_h_18 : (x_76 = (if (x_36 = true) then ((x_75 + (if (x_40 = true) then (1 : Int) else (0 : Int))) + (if (x_40 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))) (vc_h_19 : (x_77 = (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) + ((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int)))))) (vc_h_20 : (x_78 = (x_77 + ((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int)))))) (vc_h_21 : (x_79 = (x_78 + ((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int)))))) (vc_h_22 : (x_80 = (((x_79 + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))))) (vc_h_23 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_24 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_25 : ((x_8 = true) ↔ (x_0 < (x_62 + (1 : Int))))) (vc_h_26 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_27 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_28 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_29 : ((x_14 = true) ↔ ((0 : Int) < (x_62 + (1 : Int))))) (vc_h_30 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_62 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_31 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_62 + (1 : Int))))) (vc_h_32 : ((x_17 = true) ↔ ((f_0 (x_62 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_62 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_33 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_34 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_35 : ((x_20 = true) ↔ (((x_63 - (1 : Int)) - ((2 : Int) * ((x_63 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_36 : ((x_21 = true) ↔ ((x_64 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_37 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_38 : ((x_23 = true) ↔ ((x_64 + (1 : Int)) ≤ (0 : Int)))) (vc_h_39 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_40 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))))) (vc_h_41 : ((x_26 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_42 : ((x_27 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) < (32 : Int)))) (vc_h_43 : ((x_28 = true) ↔ ((((if (((8 : Int) * (x_68 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_68 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_68 % (4 : Int)))) + (204800 : Int)) + (32 : Int)) = (204840 : Int)))) (vc_h_44 : ((x_29 = true) ↔ ((0 : Int) < (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) / (2 : Int))))))) (vc_h_45 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then ((((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) / (2 : Int)) + (if (x_29 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) = (x_64 + (1 : Int))))) (vc_h_46 : ((x_34 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) ≤ (0 : Int)))) (vc_h_47 : ((x_35 = true) ↔ ((if (x_34 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_48 : ((x_36 = true) ↔ ((0 : Int) ≤ (if (x_34 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_49 : ((x_39 = true) ↔ (((2 : Int) * x_70) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_50 : ((x_40 = true) ↔ (((2 : Int) * x_70) < (32 : Int)))) (vc_h_51 : ((x_41 = true) ↔ (((if (((8 : Int) * (x_73 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_73 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_73 % (4 : Int)))) + (204800 : Int)) = (204808 : Int)))) (vc_h_52 : ((x_42 = true) ↔ (((x_74 + (1 : Int)) + x_76) < ((((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (x_80 + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_53 : ((x_43 = true) ↔ ((x_35 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_36 = true) ∧ (x_40 = true) ∧ (x_41 = true) ∧ (x_42 = true)))) (vc_h_54 : ((x_47 = true) ↔ ((x_74 + x_76) < (((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then x_80 else (0 : Int)))))) (vc_h_55 : ((x_48 = true) ↔ ((x_35 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_36 = true) ∧ (x_40 = true) ∧ (x_41 = true) ∧ (x_47 = true)))) (vc_h_56 : ((x_52 = true) ↔ (((((129 : Int) * (if (x_34 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))) + (1 : Int)) + (if (x_36 = true) then (((x_75 + (((2 : Int) * x_70) / (32 : Int))) + (if (x_40 = true) then (1 : Int) else (0 : Int))) + (if (x_40 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < ((((129 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (((((x_79 + (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) / (32 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_57 : ((x_53 = true) ↔ ((x_35 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_36 = true) ∧ (x_40 = true) ∧ (x_41 = true) ∧ (x_52 = true)))) (vc_h_58 : ((x_55 = true) ↔ ((x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_53 = true) ∨ (x_54 = true)))) (vc_h_59 : ((x_56 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_55 = true)))) (vc_h_60 : ((x_57 = true) ↔ ((x_22 = true) ∨ (x_56 = true)))) (vc_h_61 : (x_5 = true)) (vc_h_62 : (x_6 = true)) (vc_h_63 : (x_7 = true)) (vc_h_64 : (x_8 = true)) (vc_h_65 : (x_10 = true)) (vc_h_66 : (x_13 = true)) (vc_h_67 : (x_15 = true)) (vc_h_68 : (x_17 = true)) (vc_h_69 : (¬ (x_57 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_84 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) (x_99 : Bool) (x_100 : Bool) (x_101 : Bool) (x_102 : Bool) (x_103 : Bool) (x_104 : Bool) (x_105 : Bool) (x_106 : Bool) (x_107 : Bool) (x_108 : Bool) (x_109 : Bool) (x_110 : Bool) (x_111 : Bool) (x_112 : Bool) (x_113 : Bool) (x_114 : Bool) (x_115 : Bool) (x_116 : Bool) (x_117 : Bool) (x_118 : Bool) (x_119 : Bool) (x_120 : Bool) (x_121 : Bool) (x_122 : Bool) (x_123 : Bool) (x_124 : Bool) (x_125 : Bool) (x_126 : Bool) (x_127 : Bool) (x_128 : Bool) (x_129 : Bool) (x_130 : Bool) (x_131 : Bool) (x_132 : Bool) (x_133 : Bool) (x_134 : Bool) (x_135 : Bool) (x_136 : Bool) (x_137 : Bool) (x_138 : Bool) (x_139 : Bool) (x_140 : Bool) (x_141 : Bool) (x_142 : Bool) (x_143 : Bool) (x_144 : Bool) (x_145 : Bool) (x_146 : Bool) (x_147 : Bool) (x_148 : Bool) (x_149 : Bool) (x_150 : Bool) (x_151 : Bool) (x_152 : Bool) (x_153 : Bool) (x_154 : Bool) (x_155 : Bool) (x_156 : Bool) (x_157 : Bool) (x_158 : Bool) (x_159 : Bool) (x_160 : Bool) (x_161 : Bool) (x_162 : Bool) (x_163 : Bool) (x_164 : Bool) (x_165 : Bool) (x_166 : Bool) (x_167 : Bool) (x_168 : Bool) (x_169 : Bool) (x_170 : Bool) (x_171 : Bool) (x_172 : Bool) (x_173 : Bool) (x_174 : Bool) (x_175 : Bool) (x_176 : Bool) (x_177 : Bool) (x_178 : Bool) (x_179 : Bool) (x_180 : Bool) (x_181 : Bool) (x_182 : Bool) (x_183 : Bool) (x_184 : Bool) (x_185 : Bool) (x_186 : Bool) (x_187 : Bool) (x_188 : Bool) (x_189 : Bool) (x_190 : Bool) (x_191 : Bool) (x_192 : Bool) (x_193 : Bool) (x_194 : Bool) (x_195 : Bool) (x_196 : Bool) (x_197 : Bool) (x_198 : Bool) (x_199 : Bool) (x_200 : Bool) (x_201 : Bool) (x_202 : Bool) (x_203 : Bool) (x_204 : Bool) (x_205 : Bool) (x_206 : Bool) (x_207 : Bool) (x_208 : Bool) (x_209 : Bool) (x_210 : Bool) (x_211 : Bool) (x_212 : Bool) (x_213 : Bool) (x_214 : Bool) (x_215 : Bool) (x_216 : Int) (x_217 : Int) (x_218 : Int) (x_219 : Int) (x_220 : Int) (x_221 : Int) (x_222 : Int) (x_223 : Int) (x_224 : Int) (x_225 : Int) (x_226 : Int) (x_227 : Int) (x_228 : Int) (x_229 : Int) (x_230 : Int) (x_231 : Int) (x_232 : Int) (x_233 : Int) (x_234 : Int) (x_235 : Int) (x_236 : Int) (x_237 : Int) (x_238 : Int) (x_239 : Int) (x_240 : Int) (x_241 : Int) (x_242 : Int) (x_243 : Int) (x_244 : Int) (x_245 : Int) (vc_h_0 : (x_216 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_217 = ((if (x_216 < (0 : Int)) then (x_216 + (4294967296 : Int)) else x_216) / (256 : Int)))) (vc_h_2 : (x_218 = (if ((x_217 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_217 * (32 : Int)) - (4294967296 : Int)) else (x_217 * (32 : Int))))) (vc_h_3 : (x_219 = (if ((x_218 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_218 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_218 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_220 = ((((x_219 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_221 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_222 = ((((16 : Int) * x_0) - (1 : Int)) + (if (x_20 = true) then (x_1 / (2 : Int)) else ((x_1 / (2 : Int)) + (1 : Int)))))) (vc_h_7 : (x_223 = ((x_222 + (1 : Int)) - ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_224 = ((((129 : Int) * x_0) + (1 : Int)) + ((((x_1 + x_1) + x_1) + x_1) + (x_1 / (32 : Int)))))) (vc_h_9 : (x_225 = ((x_224 - (1 : Int)) - ((129 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int))))))) (vc_h_10 : (x_226 = ((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) - ((2 : Int) * ((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) / (2 : Int)))))) (vc_h_11 : (x_227 = (if (x_45 = true) then ((16 : Int) * ((if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int))) - (1 : Int))) else (0 : Int)))) (vc_h_12 : (x_228 = ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) / (128 : Int)))) (vc_h_13 : (x_229 = ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) - ((128 : Int) * (if (x_70 = true) then (0 : Int) else x_228))))) (vc_h_14 : (x_230 = ((if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int))) - ((2 : Int) * ((if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int))) / (2 : Int)))))) (vc_h_15 : (x_231 = (((((128 : Int) * x_0) + (1 : Int)) + (((x_1 + x_1) + x_1) + x_1)) - (1 : Int)))) (vc_h_16 : (x_232 = ((x_231 - ((128 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))))) / (4 : Int)))) (vc_h_17 : (x_233 = ((x_231 - ((128 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))))) + (2 : Int)))) (vc_h_18 : (x_234 = ((if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int)))) - ((2 : Int) * ((if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int)))) / (2 : Int)))))) (vc_h_19 : (x_235 = (if (x_46 = true) then (((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))))))) (vc_h_20 : (x_236 = (if (x_27 = true) then ((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) + x_235) else (0 : Int)))) (vc_h_21 : (x_237 = ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) / (2 : Int)))) (vc_h_22 : (x_238 = (((16 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))) + (if (x_36 = true) then (x_237 + (if (x_109 = true) then (1 : Int) else (0 : Int))) else (0 : Int))))) (vc_h_23 : (x_239 = (((if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int))) / (2 : Int)) + (if (x_113 = true) then (1 : Int) else (0 : Int))))) (vc_h_24 : (x_240 = (((16 : Int) * (if (x_70 = true) then (0 : Int) else x_228)) + (if (x_74 = true) then (x_239 + (if (x_115 = true) then (1 : Int) else (0 : Int))) else (0 : Int))))) (vc_h_25 : (x_241 = ((if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int)))) / (2 : Int)))) (vc_h_26 : (x_242 = (if (x_46 = true) then (((2 : Int) * (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int))))))) (vc_h_27 : (x_243 = (if (x_27 = true) then ((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) + x_242) else (0 : Int)))) (vc_h_28 : (x_244 = (if (x_46 = true) then (((2 : Int) * (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int)))) + (2 : Int)) else (((2 : Int) * (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int)))) + (1 : Int))))) (vc_h_29 : (x_245 = (if (x_27 = true) then ((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) + x_244) else (0 : Int)))) (vc_h_30 : ((0 : Int) ≤ x_5)) (vc_h_31 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_32 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_33 : ((x_9 = true) ↔ (x_0 < (x_220 + (1 : Int))))) (vc_h_34 : ((x_10 = true) ↔ (x_1 < (32 : Int)))) (vc_h_35 : ((x_11 = true) ↔ (((if ((x_221 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_221 * (8 : Int)) - (4294967296 : Int)) else (x_221 * (8 : Int))) + (204800 : Int)) = (204800 : Int)))) (vc_h_36 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_37 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_38 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_39 : ((x_16 = true) ↔ ((0 : Int) < (x_220 + (1 : Int))))) (vc_h_40 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_220 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_41 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_220 + (1 : Int))))) (vc_h_42 : ((x_19 = true) ↔ ((f_0 (x_220 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_220 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_43 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_44 : ((x_21 = true) ↔ ((x_222 + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_45 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_46 : ((x_23 = true) ↔ ((x_222 + (1 : Int)) ≤ (0 : Int)))) (vc_h_47 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int))) < (x_220 + (1 : Int))))) (vc_h_48 : ((x_25 = true) ↔ (x_223 ≤ (0 : Int)))) (vc_h_49 : ((x_26 = true) ↔ ((0 : Int) ≤ (if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int)))))) (vc_h_50 : ((x_27 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int)))))) (vc_h_51 : ((x_28 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_52 : ((x_29 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) < (8 : Int)))) (vc_h_53 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int)))) else (0 : Int))) = (x_222 + (1 : Int))))) (vc_h_54 : ((x_32 = true) ↔ ((x_224 - (1 : Int)) ≤ (0 : Int)))) (vc_h_55 : ((x_33 = true) ↔ ((if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int))) < (x_220 + (1 : Int))))) (vc_h_56 : ((x_34 = true) ↔ ((x_225 - (128 : Int)) ≤ (0 : Int)))) (vc_h_57 : ((x_35 = true) ↔ ((0 : Int) ≤ (((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int))))) (vc_h_58 : ((x_36 = true) ↔ ((0 : Int) ≤ (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))))) (vc_h_59 : ((x_37 = true) ↔ ((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_60 : ((x_38 = true) ↔ (¬ (((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_61 : ((x_39 = true) ↔ (¬ (x_38 = true)))) (vc_h_62 : ((x_40 = true) ↔ ((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) < (32 : Int)))) (vc_h_63 : ((x_41 = true) ↔ (x_226 = (1 : Int)))) (vc_h_64 : ((x_42 = true) ↔ ((x_35 = true) ∧ (x_41 = true)))) (vc_h_65 : ((x_43 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) = (0 : Int)))) (vc_h_66 : ((x_44 = true) ↔ ((0 : Int) < (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int)))))) (vc_h_67 : ((x_45 = true) ↔ ((1 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int)))))) (vc_h_68 : ((x_46 = true) ↔ (((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) - ((2 : Int) * ((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_69 : ((x_48 = true) ↔ ((x_225 - (3 : Int)) ≤ (0 : Int)))) (vc_h_70 : ((x_49 = true) ↔ ((124 : Int) < (x_225 - (3 : Int))))) (vc_h_71 : ((x_50 = true) ↔ ((0 : Int) ≤ (if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int))))))) (vc_h_72 : ((x_51 = true) ↔ ((if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int)))) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_73 : ((x_52 = true) ↔ ((if (x_48 = true) then (0 : Int) else (if (x_49 = true) then (32 : Int) else (x_225 / (4 : Int)))) < (32 : Int)))) (vc_h_74 : ((x_54 = true) ↔ ((x_225 - (2 : Int)) ≤ (0 : Int)))) (vc_h_75 : ((x_56 = true) ↔ ((0 : Int) ≤ (if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int))))))) (vc_h_76 : ((x_57 = true) ↔ ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int)))) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_77 : ((x_58 = true) ↔ ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_78 : ((x_60 = true) ↔ ((x_225 - (1 : Int)) ≤ (0 : Int)))) (vc_h_79 : ((x_61 = true) ↔ ((124 : Int) < (x_225 - (1 : Int))))) (vc_h_80 : ((x_62 = true) ↔ ((0 : Int) ≤ (if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int))))))) (vc_h_81 : ((x_63 = true) ↔ ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) < (if (x_36 = true) then (32 : Int) else (0 : Int))))) (vc_h_82 : ((x_64 = true) ↔ ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_83 : ((x_66 = true) ↔ (x_225 ≤ (0 : Int)))) (vc_h_84 : ((x_67 = true) ↔ ((124 : Int) < x_225))) (vc_h_85 : ((x_70 = true) ↔ ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) ≤ (0 : Int)))) (vc_h_86 : ((x_71 = true) ↔ ((if (x_70 = true) then (0 : Int) else x_228) < (x_220 + (1 : Int))))) (vc_h_87 : ((x_72 = true) ↔ ((x_229 - (3 : Int)) ≤ (0 : Int)))) (vc_h_88 : ((x_73 = true) ↔ ((0 : Int) ≤ (if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int)))))) (vc_h_89 : ((x_74 = true) ↔ ((0 : Int) ≤ (if (x_70 = true) then (0 : Int) else x_228)))) (vc_h_90 : ((x_75 = true) ↔ ((if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int))) < (if (x_74 = true) then (32 : Int) else (0 : Int))))) (vc_h_91 : ((x_76 = true) ↔ ((if (x_72 = true) then (0 : Int) else (x_229 / (4 : Int))) < (32 : Int)))) (vc_h_92 : ((x_77 = true) ↔ (x_230 = (1 : Int)))) (vc_h_93 : ((x_78 = true) ↔ ((x_73 = true) ∧ (x_77 = true)))) (vc_h_94 : ((x_80 = true) ↔ ((x_229 - (2 : Int)) ≤ (0 : Int)))) (vc_h_95 : ((x_82 = true) ↔ ((x_229 - (1 : Int)) ≤ (0 : Int)))) (vc_h_96 : ((x_85 = true) ↔ (x_231 ≤ (0 : Int)))) (vc_h_97 : ((x_86 = true) ↔ ((if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))) < (x_220 + (1 : Int))))) (vc_h_98 : ((x_87 = true) ↔ (((x_231 - ((128 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))))) - (3 : Int)) ≤ (0 : Int)))) (vc_h_99 : ((x_88 = true) ↔ ((0 : Int) ≤ (if (x_87 = true) then (0 : Int) else x_232)))) (vc_h_100 : ((x_89 = true) ↔ ((0 : Int) ≤ (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int)))))) (vc_h_101 : ((x_90 = true) ↔ ((if (x_87 = true) then (0 : Int) else x_232) < (if (x_89 = true) then (32 : Int) else (0 : Int))))) (vc_h_102 : ((x_91 = true) ↔ ((if (x_87 = true) then (0 : Int) else x_232) < (32 : Int)))) (vc_h_103 : ((x_92 = true) ↔ ((((16 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int)))) + (if (x_89 = true) then ((if (x_87 = true) then (0 : Int) else x_232) / (2 : Int)) else (0 : Int))) < ((if (x_27 = true) then (if (x_43 = true) then (((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) else ((((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int)) + (if (x_46 = true) then (((2 : Int) * ((if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) - (1 : Int))) + (2 : Int)) else (((2 : Int) * ((if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) - (1 : Int))) + (1 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_104 : ((x_93 = true) ↔ ((x_86 = true) ∧ (x_88 = true) ∧ (x_90 = true) ∧ (x_8 = true) ∧ (x_89 = true) ∧ (x_91 = true) ∧ (x_92 = true)))) (vc_h_105 : ((x_94 = true) ↔ (((x_231 - ((128 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))))) - (2 : Int)) ≤ (0 : Int)))) (vc_h_106 : ((x_96 = true) ↔ (((x_231 - ((128 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int))))) - (1 : Int)) ≤ (0 : Int)))) (vc_h_107 : ((x_97 = true) ↔ ((0 : Int) ≤ (if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int)))))) (vc_h_108 : ((x_98 = true) ↔ ((if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int))) < (if (x_89 = true) then (32 : Int) else (0 : Int))))) (vc_h_109 : ((x_99 = true) ↔ ((if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int))) < (32 : Int)))) (vc_h_110 : ((x_102 = true) ↔ ((0 : Int) < x_226))) (vc_h_111 : ((x_103 = true) ↔ (x_226 = (0 : Int)))) (vc_h_112 : ((x_104 = true) ↔ ((x_35 = true) ∧ (x_103 = true)))) (vc_h_113 : ((x_106 = true) ↔ ((0 : Int) < x_234))) (vc_h_114 : ((x_109 = true) ↔ ((0 : Int) < ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) - ((2 : Int) * ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) / (2 : Int))))))) (vc_h_115 : ((x_111 = true) ↔ ((0 : Int) < ((if (x_66 = true) then (0 : Int) else (if (x_67 = true) then (32 : Int) else ((x_225 + (3 : Int)) / (4 : Int)))) - ((2 : Int) * ((if (x_66 = true) then (0 : Int) else (if (x_67 = true) then (32 : Int) else ((x_225 + (3 : Int)) / (4 : Int)))) / (2 : Int))))))) (vc_h_116 : ((x_113 = true) ↔ ((0 : Int) < x_230))) (vc_h_117 : ((x_114 = true) ↔ (x_230 = (0 : Int)))) (vc_h_118 : ((x_115 = true) ↔ ((x_73 = true) ∧ (x_114 = true)))) (vc_h_119 : ((x_120 = true) ↔ ((0 : Int) < ((if (x_87 = true) then (0 : Int) else x_232) - ((2 : Int) * ((if (x_87 = true) then (0 : Int) else x_232) / (2 : Int))))))) (vc_h_120 : ((x_123 = true) ↔ ((0 : Int) < ((if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int))) - ((2 : Int) * ((if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int))) / (2 : Int))))))) (vc_h_121 : ((x_126 = true) ↔ ((((16 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))) + (if (x_36 = true) then ((((((32 : Int) * (if (x_34 = true) then (0 : Int) else (x_225 / (129 : Int)))) + (31 : Int)) / (2 : Int)) + (if (x_102 = true) then (1 : Int) else (0 : Int))) + (if (x_104 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_236 + (1 : Int))))) (vc_h_122 : ((x_127 = true) ↔ ((x_33 = true) ∧ (x_35 = true) ∧ (x_37 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_39 = true) ∧ (x_40 = true) ∧ (x_126 = true)))) (vc_h_123 : ((x_128 = true) ↔ (x_234 = (0 : Int)))) (vc_h_124 : ((x_129 = true) ↔ ((x_50 = true) ∧ (x_128 = true)))) (vc_h_125 : ((x_132 = true) ↔ (x_238 < (x_236 + (1 : Int))))) (vc_h_126 : ((x_133 = true) ↔ ((x_33 = true) ∧ (x_62 = true) ∧ (x_63 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_64 = true) ∧ (x_132 = true)))) (vc_h_127 : ((x_136 = true) ↔ (x_240 < (x_236 + (1 : Int))))) (vc_h_128 : ((x_137 = true) ↔ ((x_71 = true) ∧ (x_73 = true) ∧ (x_75 = true) ∧ (x_8 = true) ∧ (x_74 = true) ∧ (x_76 = true) ∧ (x_136 = true)))) (vc_h_129 : ((x_143 = true) ↔ ((((16 : Int) * (if (x_85 = true) then (0 : Int) else (x_231 / (128 : Int)))) + (if (x_89 = true) then (((if (x_96 = true) then (0 : Int) else (x_233 / (4 : Int))) / (2 : Int)) + (if (x_123 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_236 + (1 : Int))))) (vc_h_130 : ((x_144 = true) ↔ ((x_86 = true) ∧ (x_97 = true) ∧ (x_98 = true) ∧ (x_8 = true) ∧ (x_89 = true) ∧ (x_99 = true) ∧ (x_143 = true)))) (vc_h_131 : ((x_147 = true) ↔ (((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int)))) - ((2 : Int) * ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int)))) / (2 : Int)))) = (1 : Int)))) (vc_h_132 : ((x_148 = true) ↔ ((x_56 = true) ∧ (x_147 = true)))) (vc_h_133 : ((x_154 = true) ↔ ((x_31 = true) ∨ (x_47 = true) ∨ (x_53 = true) ∨ (x_59 = true) ∨ (x_65 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_79 = true) ∨ (x_81 = true) ∨ (x_83 = true) ∨ (x_84 = true) ∨ (x_93 = true) ∨ (x_95 = true) ∨ (x_100 = true) ∨ (x_101 = true) ∨ (x_105 = true) ∨ (x_107 = true) ∨ (x_108 = true) ∨ (x_110 = true) ∨ (x_112 = true) ∨ (x_116 = true) ∨ (x_117 = true) ∨ (x_118 = true) ∨ (x_119 = true) ∨ (x_121 = true) ∨ (x_122 = true) ∨ (x_124 = true) ∨ (x_125 = true) ∨ (x_127 = true) ∨ (x_130 = true) ∨ (x_131 = true) ∨ (x_133 = true) ∨ (x_134 = true) ∨ (x_135 = true) ∨ (x_137 = true) ∨ (x_138 = true) ∨ (x_139 = true) ∨ (x_140 = true) ∨ (x_141 = true) ∨ (x_142 = true) ∨ (x_144 = true) ∨ (x_145 = true) ∨ (x_146 = true) ∨ (x_149 = true) ∨ (x_150 = true) ∨ (x_151 = true) ∨ (x_152 = true) ∨ (x_153 = true)))) (vc_h_134 : ((x_155 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_29 = true) ∧ (x_30 = true) ∧ (x_154 = true)))) (vc_h_135 : ((x_156 = true) ↔ ((x_223 - (1 : Int)) ≤ (0 : Int)))) (vc_h_136 : ((x_157 = true) ↔ ((0 : Int) ≤ (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int)))))) (vc_h_137 : ((x_158 = true) ↔ ((if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_138 : ((x_159 = true) ↔ ((if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int))) < (8 : Int)))) (vc_h_139 : ((x_160 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_222 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then (((2 : Int) * (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int)))) + (1 : Int)) else (0 : Int))) = (x_222 + (1 : Int))))) (vc_h_140 : ((x_162 = true) ↔ ((((16 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))) + (if (x_36 = true) then x_241 else (0 : Int))) < (x_243 + (1 : Int))))) (vc_h_141 : ((x_163 = true) ↔ ((x_33 = true) ∧ (x_50 = true) ∧ (x_51 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_52 = true) ∧ (x_162 = true)))) (vc_h_142 : ((x_190 = true) ↔ ((((16 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))) + (if (x_36 = true) then ((x_241 + (if (x_106 = true) then (1 : Int) else (0 : Int))) + (if (x_129 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_245 + (1 : Int))))) (vc_h_143 : ((x_191 = true) ↔ ((x_33 = true) ∧ (x_50 = true) ∧ (x_51 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_52 = true) ∧ (x_190 = true)))) (vc_h_144 : ((x_193 = true) ↔ (x_238 < (x_245 + (1 : Int))))) (vc_h_145 : ((x_194 = true) ↔ ((x_33 = true) ∧ (x_62 = true) ∧ (x_63 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_64 = true) ∧ (x_193 = true)))) (vc_h_146 : ((x_197 = true) ↔ (x_240 < (x_245 + (1 : Int))))) (vc_h_147 : ((x_198 = true) ↔ ((x_71 = true) ∧ (x_73 = true) ∧ (x_75 = true) ∧ (x_8 = true) ∧ (x_74 = true) ∧ (x_76 = true) ∧ (x_197 = true)))) (vc_h_148 : ((x_207 = true) ↔ ((((16 : Int) * (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int)))) + (if (x_36 = true) then (((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_225 + (1 : Int)) / (4 : Int)))) / (2 : Int)) + (if (x_148 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_243 + (1 : Int))))) (vc_h_149 : ((x_208 = true) ↔ ((x_33 = true) ∧ (x_56 = true) ∧ (x_57 = true) ∧ (x_8 = true) ∧ (x_36 = true) ∧ (x_58 = true) ∧ (x_207 = true)))) (vc_h_150 : ((x_213 = true) ↔ ((x_31 = true) ∨ (x_161 = true) ∨ (x_163 = true) ∨ (x_164 = true) ∨ (x_165 = true) ∨ (x_166 = true) ∨ (x_167 = true) ∨ (x_168 = true) ∨ (x_169 = true) ∨ (x_170 = true) ∨ (x_171 = true) ∨ (x_172 = true) ∨ (x_173 = true) ∨ (x_174 = true) ∨ (x_175 = true) ∨ (x_176 = true) ∨ (x_177 = true) ∨ (x_178 = true) ∨ (x_179 = true) ∨ (x_180 = true) ∨ (x_181 = true) ∨ (x_182 = true) ∨ (x_183 = true) ∨ (x_184 = true) ∨ (x_185 = true) ∨ (x_186 = true) ∨ (x_187 = true) ∨ (x_188 = true) ∨ (x_189 = true) ∨ (x_191 = true) ∨ (x_192 = true) ∨ (x_194 = true) ∨ (x_195 = true) ∨ (x_196 = true) ∨ (x_198 = true) ∨ (x_199 = true) ∨ (x_200 = true) ∨ (x_201 = true) ∨ (x_202 = true) ∨ (x_203 = true) ∨ (x_204 = true) ∨ (x_205 = true) ∨ (x_206 = true) ∨ (x_208 = true) ∨ (x_209 = true) ∨ (x_210 = true) ∨ (x_211 = true) ∨ (x_212 = true)))) (vc_h_151 : ((x_214 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_157 = true) ∧ (x_158 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_159 = true) ∧ (x_160 = true) ∧ (x_213 = true)))) (vc_h_152 : ((x_215 = true) ↔ ((x_22 = true) ∨ (x_155 = true) ∨ (x_214 = true)))) (vc_h_153 : (x_6 = true)) (vc_h_154 : (x_7 = true)) (vc_h_155 : (x_8 = true)) (vc_h_156 : (x_9 = true)) (vc_h_157 : (x_12 = true)) (vc_h_158 : (x_15 = true)) (vc_h_159 : (x_17 = true)) (vc_h_160 : (x_19 = true)) (vc_h_161 : (¬ (x_215 = true))) :
    False := by
  have h6 := vc_h_31.mp vc_h_153
  have h7 := vc_h_32.mp vc_h_154
  have h9 := vc_h_33.mp vc_h_156
  have h12 := vc_h_36.mp vc_h_157
  have h10 := vc_h_34.mp h12.2.2.1
  have h11 := vc_h_35.mp h12.2.2.2
  have h15 := vc_h_38.mp vc_h_158
  have h13 := h15.1
  have h14 := h15.2
  have hx1_even : x_1 % 2 = 0 := by clear * - h7 h10 vc_h_5 h11; omega
  have h16 : x_16 = true := vc_h_39.mpr (by clear * - h6 h9; omega)
  have h18 : x_18 = true := vc_h_41.mpr (by clear * - h6 h9; omega)
  have hx4 : x_4 = 16 * (x_220 + 1) := by
    have h17 := vc_h_40.mp vc_h_159
    have h19 := vc_h_42.mp vc_h_160
    simp only [h16, h18, ite_true] at h17 h19
    clear * - h17 h19; omega
  have hn22 : ¬ (x_22 = true) := fun h => vc_h_161 (vc_h_152.mpr (Or.inl h))
  have hn155 : ¬ (x_155 = true) := fun h => vc_h_161 (vc_h_152.mpr (Or.inr (Or.inl h)))
  have hn214 : ¬ (x_214 = true) := fun h => vc_h_161 (vc_h_152.mpr (Or.inr (Or.inr h)))
  have h21 : (x_222 + 1) < x_4 := by
    have h := vc_h_44.mp (Classical.byContradiction fun hn => hn22 (vc_h_45.mpr hn))
    simp only [vc_h_155, ite_true] at h; exact h
  have hn20 : ¬ (x_20 = true) := fun h => by
    have h' := vc_h_43.mp h; clear * - h'; omega
  have hx222 : x_222 = 16 * x_0 + x_1 / 2 := by
    have h := vc_h_6; simp only [eq_false hn20, ite_false] at h
    clear * - h; omega
  have hn23 : ¬ (x_23 = true) := fun h => by
    have h' := vc_h_46.mp h; clear * - h6 h7 hx222 h'; omega
  have hx223 : x_223 = (x_222 + 1) - 16 * ((x_222 + 1) / 16) := by
    have h := vc_h_7; simp only [eq_false hn23, ite_false] at h; exact h
  have h24 : x_24 = true := vc_h_47.mpr (by
    simp only [eq_false hn23, ite_false]; clear * - h6 h7 hx222 hx4 h21; omega)
  have h27 : x_27 = true := vc_h_50.mpr (by
    simp only [eq_false hn23, ite_false]; clear * - h6 h7 hx222; omega)
  have hx224 : x_224 = 129 * x_0 + 4 * x_1 + 1 := by
    clear * - h7 h10 vc_h_8; omega
  have hq32 : (if (x_32 = true) then (0 : Int) else ((x_224 - (1 : Int)) / (129 : Int))) = x_0 := by
    by_cases h32 : x_32 = true
    · have h32' := vc_h_54.mp h32; simp only [h32, ite_true]; clear * - h6 h7 hx224 h32'; omega
    · simp only [eq_false h32, ite_false]; clear * - h6 h7 h10 hx224; omega
  have h33 : x_33 = true := vc_h_55.mpr (by rw [hq32]; exact h9)
  have h36 : x_36 = true := vc_h_58.mpr (by rw [hq32]; exact h6)
  have hx225 : x_225 = 4 * x_1 := by
    have h := vc_h_9; rw [hq32] at h; clear * - h hx224; omega
  have hn61 : ¬ (x_61 = true) := fun h => by
    have h' := vc_h_79.mp h; clear * - h7 h10 hx225 h'; omega
  have hu : (if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_225 + (2 : Int)) / (4 : Int)))) = x_1 := by
    simp only [eq_false hn61, ite_false]
    by_cases h60 : x_60 = true
    · have h60' := vc_h_78.mp h60; simp only [h60, ite_true]; clear * - h7 hx225 h60'; omega
    · simp only [eq_false h60, ite_false]; clear * - h7 hx225; omega
  have h62 : x_62 = true := vc_h_80.mpr (by rw [hu]; exact h7)
  have h63 : x_63 = true := vc_h_81.mpr (by rw [hu]; simp only [h36, ite_true]; exact h10)
  have h64 : x_64 = true := vc_h_82.mpr (by rw [hu]; exact h10)
  have hn109 : ¬ (x_109 = true) := fun h => by
    have h' := vc_h_114.mp h; rw [hu] at h'; clear * - hx1_even h'; omega
  have hx237 : x_237 = x_1 / 2 := by
    have h := vc_h_21; rw [hu] at h; exact h
  have hx238 : x_238 = x_222 := by
    have h := vc_h_22; rw [hq32] at h
    simp only [h36, eq_false hn109, ite_true, ite_false] at h
    clear * - h hx237 hx222; omega
  have h4445 : ((if (x_44 = true) then (15 : Int) else (0 : Int)) + x_227) - (1 : Int) = 16 * ((x_222 + 1) / 16) - (if (x_46 = true) then 2 else 1) := by
    by_cases hq : (x_222 + 1) / 16 = 0
    · have hn44 : ¬ (x_44 = true) := fun h => by
        have h' := vc_h_66.mp h; simp only [eq_false hn23, ite_false, hq] at h'; omega
      have hn45 : ¬ (x_45 = true) := fun h => by
        have h' := vc_h_67.mp h; simp only [eq_false hn23, ite_false, hq] at h'; omega
      have hx227 : x_227 = 0 := by have h := vc_h_11; simp only [eq_false hn45, ite_false] at h; exact h
      have hn46 : ¬ (x_46 = true) := fun h => by
        have h' := vc_h_68.mp h; simp only [eq_false hn44, ite_false, hx227] at h'; clear * - h'; omega
      simp only [eq_false hn44, eq_false hn46, ite_false, hx227, hq]; omega
    · have hqpos : 1 ≤ (x_222 + 1) / 16 := by clear * - h6 h7 hx222 hq; omega
      have h44 : x_44 = true := vc_h_66.mpr (by simp only [eq_false hn23, ite_false]; omega)
      have h45 : x_45 = true := vc_h_67.mpr (by simp only [eq_false hn23, ite_false]; omega)
      have hx227 : x_227 = 16 * ((x_222 + 1) / 16 - 1) := by
        have h := vc_h_11; simp only [h45, eq_false hn23, ite_true, ite_false] at h; exact h
      have h46 : x_46 = true := vc_h_68.mpr (by
        simp only [h44, ite_true, hx227]; clear * - hqpos; omega)
      simp only [h44, h46, ite_true, hx227]; clear * - hqpos; omega
  by_cases hr : x_223 % 2 = 0
  · have hm : (if (x_25 = true) then (0 : Int) else ((x_223 + (1 : Int)) / (2 : Int))) = x_223 / 2 := by
      by_cases h25 : x_25 = true
      · have h25' := vc_h_48.mp h25; simp only [h25, ite_true]; clear * - hx223 h25'; omega
      · simp only [eq_false h25, ite_false]; clear * - hx223 hr; omega
    have h26 : x_26 = true := vc_h_49.mpr (by rw [hm]; clear * - hx223; omega)
    have h28 : x_28 = true := vc_h_51.mpr (by rw [hm]; simp only [h27, ite_true]; clear * - hx223; omega)
    have h29 : x_29 = true := vc_h_52.mpr (by rw [hm]; clear * - hx223; omega)
    have h30 : x_30 = true := vc_h_53.mpr (by
      simp only [eq_false hn23, h27, ite_true, ite_false]; rw [hm]; clear * - hx223 hr; omega)
    have hx236 : x_236 = x_222 := by
      have h := vc_h_20; simp only [h27, ite_true] at h
      have h5 := vc_h_19; rw [hm] at h5
      rw [h4445, h5] at h
      by_cases h46 : x_46 = true
      · simp only [h46, ite_true] at h; clear * - h hx223 hr; omega
      · simp only [eq_false h46, ite_false] at h; clear * - h hx223 hr; omega
    have h132 : x_132 = true := vc_h_125.mpr (by rw [hx238, hx236]; omega)
    have h133 : x_133 = true := vc_h_126.mpr ⟨h33, h62, h63, vc_h_155, h36, h64, h132⟩
    have h154 : x_154 = true := vc_h_133.mpr (by or_pick 31 h133)
    exact hn155 (vc_h_134.mpr ⟨h13, h14, h24, h26, h28, vc_h_155, h27, h29, h30, h154⟩)
  · have hm2 : (if (x_156 = true) then (0 : Int) else (x_223 / (2 : Int))) = x_223 / 2 := by
      by_cases h156 : x_156 = true
      · have h156' := vc_h_135.mp h156; simp only [h156, ite_true]; clear * - hx223 hr h156'; omega
      · simp only [eq_false h156, ite_false]
    have h157 : x_157 = true := vc_h_136.mpr (by rw [hm2]; clear * - hx223; omega)
    have h158 : x_158 = true := vc_h_137.mpr (by rw [hm2]; simp only [h27, ite_true]; clear * - hx223; omega)
    have h159 : x_159 = true := vc_h_138.mpr (by rw [hm2]; clear * - hx223; omega)
    have h160 : x_160 = true := vc_h_139.mpr (by
      simp only [eq_false hn23, h27, ite_true, ite_false]; rw [hm2]; clear * - hx223 hr; omega)
    have hx245 : x_245 = x_222 := by
      have h := vc_h_29; simp only [h27, ite_true] at h
      have h4 := vc_h_28; rw [hm2] at h4
      rw [h4445, h4] at h
      by_cases h46 : x_46 = true
      · simp only [h46, ite_true] at h; clear * - h hx223 hr; omega
      · simp only [eq_false h46, ite_false] at h; clear * - h hx223 hr; omega
    have h193 : x_193 = true := vc_h_144.mpr (by rw [hx238, hx245]; omega)
    have h194 : x_194 = true := vc_h_145.mpr ⟨h33, h62, h63, vc_h_155, h36, h64, h193⟩
    have h213 : x_213 = true := vc_h_150.mpr (by or_pick 31 h194)
    exact hn214 (vc_h_151.mpr ⟨h13, h14, h24, h157, h158, vc_h_155, h27, h159, h160, h213⟩)

private theorem core_vc_85 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) :
    let d_0 : Int := ((16 : Int) * x_3)
    let d_1 : Int := (x_5 / (2 : Int))
    let d_2 : Int := (x_5 - ((2 : Int) * (x_5 / (2 : Int))))
    let d_3 : Int := (if (x_17 = true) then (1 : Int) else (0 : Int))
    let d_4 : Int := (d_1 + d_3)
    let d_5 : Int := (d_0 + d_4)
    let d_6 : Int := ((16 : Int) * x_2)
    let d_7 : Int := (x_4 / (2 : Int))
    let d_8 : Int := (x_4 - ((2 : Int) * (x_4 / (2 : Int))))
    let d_9 : Int := (if (x_22 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_7 + d_9)
    let d_11 : Int := (d_6 + d_10)
    let d_12 : Int := (d_5 - (1 : Int))
    ((x_6 = true) ↔ ((0 : Int) ≤ x_4)) →
    ((x_7 = true) ↔ ((0 : Int) ≤ x_5)) →
    ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true))) →
    ((x_14 = true) ↔ (x_5 < (32 : Int))) →
    ((x_16 = true) ↔ ((x_8 = true) ∧ (x_13 = true) ∧ (x_14 = true) ∧ (x_15 = true))) →
    ((x_17 = true) ↔ ((0 : Int) < d_2)) →
    ((x_18 = true) ↔ ((32 : Int) ≤ x_0)) →
    ((x_19 = true) ↔ (x_0 ≤ (32 : Int))) →
    ((x_20 = true) ↔ ((32 : Int) ≤ x_1)) →
    ((x_21 = true) ↔ (x_1 ≤ (32 : Int))) →
    ((x_22 = true) ↔ ((0 : Int) < d_8)) →
    ((x_23 = true) ↔ (d_11 = d_12)) →
    ((x_24 = true) ↔ (x_0 = x_1)) →
    ((x_25 = true) ↔ (x_2 < x_3)) →
    ((x_26 = true) ↔ (x_2 = x_3)) →
    ((x_27 = true) ↔ (x_4 < x_5)) →
    ((x_28 = true) ↔ ((x_26 = true) ∧ (x_27 = true))) →
    ((x_29 = true) ↔ ((x_25 = true) ∨ (x_28 = true))) →
    ((x_30 = true) ↔ ((x_24 = true) ∧ (x_29 = true))) →
    ((x_98 = true) ↔ ((x_30 = true) ∨ (x_32 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_33 = true) ∨ (x_31 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_87 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true) ∨ (x_92 = true) ∨ (x_93 = true) ∨ (x_94 = true) ∨ (x_95 = true) ∨ (x_96 = true) ∨ (x_97 = true))) →
    (x_6 = true) →
    (x_7 = true) →
    (x_12 = true) →
    (x_16 = true) →
    (x_18 = true) →
    (x_19 = true) →
    (x_20 = true) →
    (x_21 = true) →
    (x_23 = true) →
    (¬ (x_98 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_86 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Int) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (x_74 : Int) (x_75 : Int) (x_76 : Int) (x_77 : Int) (vc_h_0 : (x_56 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_57 = ((if (x_56 < (0 : Int)) then (x_56 + (4294967296 : Int)) else x_56) / (256 : Int)))) (vc_h_2 : (x_58 = (if ((x_57 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_57 * (32 : Int)) - (4294967296 : Int)) else (x_57 * (32 : Int))))) (vc_h_3 : (x_59 = (if ((x_58 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_58 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_58 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_60 = ((((x_59 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_61 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_62 = ((x_61 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (2 : Int)) else (((2 : Int) * x_1) + (1 : Int)))))) (vc_h_7 : (x_63 = (x_62 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_64 = (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) * (2 : Int)))) (vc_h_9 : (x_65 = (if ((x_64 - ((4 : Int) * (x_64 / (4 : Int)))) ≥ (2147483648 : Int)) then ((x_64 - ((4 : Int) * (x_64 / (4 : Int)))) - (4294967296 : Int)) else (x_64 - ((4 : Int) * (x_64 / (4 : Int))))))) (vc_h_10 : (x_66 = (if ((x_65 + (1 : Int)) < (0 : Int)) then ((x_65 + (1 : Int)) + (4294967296 : Int)) else (x_65 + (1 : Int))))) (vc_h_11 : (x_67 = ((-16 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_12 : (x_68 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_67)) then ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_67) else (0 : Int)))) (vc_h_13 : (x_69 = ((((2 : Int) * x_68) * (2 : Int)) - ((4 : Int) * ((((2 : Int) * x_68) * (2 : Int)) / (4 : Int)))))) (vc_h_14 : (x_70 = (if (x_69 ≥ (2147483648 : Int)) then (x_69 - (4294967296 : Int)) else x_69))) (vc_h_15 : (x_71 = (if ((x_70 + (1 : Int)) < (0 : Int)) then ((x_70 + (1 : Int)) + (4294967296 : Int)) else (x_70 + (1 : Int))))) (vc_h_16 : (x_72 = (((((2 : Int) * x_68) + ((2 : Int) * x_68)) + ((2 : Int) * x_68)) + ((2 : Int) * x_68)))) (vc_h_17 : (x_73 = (if (x_35 = true) then ((x_72 + (if (x_39 = true) then (1 : Int) else (0 : Int))) + (if (x_39 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))) (vc_h_18 : (x_74 = (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_19 : (x_75 = (x_74 + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_20 : (x_76 = (x_75 + ((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int)))))) (vc_h_21 : (x_77 = (((x_76 + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))))) (vc_h_22 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_23 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_24 : ((x_8 = true) ↔ (x_0 < (x_60 + (1 : Int))))) (vc_h_25 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_26 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_27 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_28 : ((x_14 = true) ↔ ((0 : Int) < (x_60 + (1 : Int))))) (vc_h_29 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_60 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_30 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_60 + (1 : Int))))) (vc_h_31 : ((x_17 = true) ↔ ((f_0 (x_60 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_60 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_32 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_33 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_34 : ((x_20 = true) ↔ (((x_61 - (1 : Int)) - ((2 : Int) * ((x_61 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_35 : ((x_21 = true) ↔ ((x_62 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_36 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_37 : ((x_23 = true) ↔ ((x_62 + (1 : Int)) ≤ (0 : Int)))) (vc_h_38 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int))) < (x_60 + (1 : Int))))) (vc_h_39 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))))) (vc_h_40 : ((x_26 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_41 : ((x_27 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) < (32 : Int)))) (vc_h_42 : ((x_28 = true) ↔ ((((if (((8 : Int) * (x_66 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_66 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_66 % (4 : Int)))) + (204800 : Int)) + (32 : Int)) = (204840 : Int)))) (vc_h_43 : ((x_29 = true) ↔ ((0 : Int) < (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) / (2 : Int))))))) (vc_h_44 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then ((((2 : Int) * (if ((0 : Int) ≤ (x_63 + (1 : Int))) then (x_63 + (1 : Int)) else (0 : Int))) / (2 : Int)) + (if (x_29 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) = (x_62 + (1 : Int))))) (vc_h_45 : ((x_34 = true) ↔ (((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int)) < (x_60 + (1 : Int))))) (vc_h_46 : ((x_35 = true) ↔ ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_47 : ((x_38 = true) ↔ (((2 : Int) * x_68) < (if (x_35 = true) then (32 : Int) else (0 : Int))))) (vc_h_48 : ((x_39 = true) ↔ (((2 : Int) * x_68) < (32 : Int)))) (vc_h_49 : ((x_40 = true) ↔ (((if (((8 : Int) * (x_71 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_71 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_71 % (4 : Int)))) + (204800 : Int)) = (204808 : Int)))) (vc_h_50 : ((x_41 = true) ↔ (((((128 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))) + (1 : Int)) + x_73) < ((((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (x_77 + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_51 : ((x_42 = true) ↔ ((x_34 = true) ∧ (x_38 = true) ∧ (x_7 = true) ∧ (x_35 = true) ∧ (x_39 = true) ∧ (x_40 = true) ∧ (x_41 = true)))) (vc_h_52 : ((x_46 = true) ↔ ((((128 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))) + x_73) < (((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_62 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then x_77 else (0 : Int)))))) (vc_h_53 : ((x_47 = true) ↔ ((x_34 = true) ∧ (x_38 = true) ∧ (x_7 = true) ∧ (x_35 = true) ∧ (x_39 = true) ∧ (x_40 = true) ∧ (x_46 = true)))) (vc_h_54 : ((x_53 = true) ↔ ((x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true)))) (vc_h_55 : ((x_54 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_53 = true)))) (vc_h_56 : ((x_55 = true) ↔ ((x_22 = true) ∨ (x_54 = true)))) (vc_h_57 : (x_5 = true)) (vc_h_58 : (x_6 = true)) (vc_h_59 : (x_7 = true)) (vc_h_60 : (x_8 = true)) (vc_h_61 : (x_10 = true)) (vc_h_62 : (x_13 = true)) (vc_h_63 : (x_15 = true)) (vc_h_64 : (x_17 = true)) (vc_h_65 : (¬ (x_55 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_87 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (vc_h_0 : ((x_8 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_1 : ((x_12 = true) ↔ ((x_4 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_2 : ((x_13 = true) ↔ ((0 : Int) < (x_3 - ((2 : Int) * (x_3 / (2 : Int))))))) (vc_h_3 : ((x_14 = true) ↔ ((0 : Int) < (x_2 - ((2 : Int) * (x_2 / (2 : Int))))))) (vc_h_4 : ((x_15 = true) ↔ ((((16 : Int) * x_0) + ((x_2 / (2 : Int)) + (if (x_14 = true) then (1 : Int) else (0 : Int)))) = ((((16 : Int) * x_1) + ((x_3 / (2 : Int)) + (if (x_13 = true) then (1 : Int) else (0 : Int)))) - (1 : Int))))) (vc_h_5 : ((x_81 = true) ↔ (((((128 : Int) * x_0) + (1 : Int)) + (((((((x_2 + x_2) + x_2) + x_2) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int)))) < ((((128 : Int) * x_1) + (1 : Int)) + (((((((x_3 + x_3) + x_3) + x_3) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))))) (vc_h_6 : ((x_84 = true) ↔ ((x_16 = true) ∨ (x_18 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_19 = true) ∨ (x_17 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true)))) (vc_h_7 : (x_8 = true)) (vc_h_8 : (x_12 = true)) (vc_h_9 : (x_15 = true)) (vc_h_10 : (¬ (x_84 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_88 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) :
    let d_0 : Int := ((16 : Int) * x_3)
    let d_1 : Int := ((2 : Int) * x_5)
    let d_2 : Int := (d_1 + (1 : Int))
    let d_3 : Int := (d_0 + d_2)
    let d_4 : Int := ((16 : Int) * x_2)
    let d_5 : Int := ((2 : Int) * x_4)
    let d_6 : Int := (d_4 + d_5)
    let d_7 : Int := (d_3 - (1 : Int))
    ((0 : Int) ≤ x_0) →
    ((0 : Int) ≤ x_1) →
    ((x_6 = true) ↔ ((0 : Int) ≤ x_4)) →
    ((x_9 = true) ↔ (x_5 < (8 : Int))) →
    ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true))) →
    ((x_11 = true) ↔ (x_0 ≤ (0 : Int))) →
    ((x_12 = true) ↔ (x_1 ≤ (0 : Int))) →
    ((x_13 = true) ↔ (d_6 = d_7)) →
    ((x_14 = true) ↔ (x_0 = x_1)) →
    ((x_15 = true) ↔ (x_2 < x_3)) →
    ((x_16 = true) ↔ (x_2 = x_3)) →
    ((x_17 = true) ↔ (x_4 < x_5)) →
    ((x_18 = true) ↔ (x_4 = x_5)) →
    ((x_19 = true) ↔ ((x_17 = true) ∨ (x_18 = true))) →
    ((x_20 = true) ↔ ((x_16 = true) ∧ (x_19 = true))) →
    ((x_21 = true) ↔ ((x_15 = true) ∨ (x_20 = true))) →
    ((x_22 = true) ↔ ((x_14 = true) ∧ (x_21 = true))) →
    ((x_35 = true) ↔ ((x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true))) →
    (x_6 = true) →
    (x_10 = true) →
    (x_11 = true) →
    (x_12 = true) →
    (x_13 = true) →
    (¬ (x_35 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_89 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) :
    let d_0 : Int := ((16 : Int) * x_3)
    let d_1 : Int := ((2 : Int) * x_5)
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := ((16 : Int) * x_2)
    let d_4 : Int := ((2 : Int) * x_4)
    let d_5 : Int := (d_4 + (1 : Int))
    let d_6 : Int := (d_3 + d_5)
    let d_7 : Int := (d_2 - (1 : Int))
    ((0 : Int) ≤ x_0) →
    ((0 : Int) ≤ x_1) →
    ((x_6 = true) ↔ ((0 : Int) ≤ x_4)) →
    ((x_9 = true) ↔ (x_5 < (8 : Int))) →
    ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true))) →
    ((x_11 = true) ↔ (x_0 ≤ (0 : Int))) →
    ((x_12 = true) ↔ (x_1 ≤ (0 : Int))) →
    ((x_13 = true) ↔ (d_6 = d_7)) →
    ((x_14 = true) ↔ (x_0 = x_1)) →
    ((x_15 = true) ↔ (x_2 < x_3)) →
    ((x_16 = true) ↔ (x_2 = x_3)) →
    ((x_17 = true) ↔ (x_4 < x_5)) →
    ((x_18 = true) ↔ ((x_16 = true) ∧ (x_17 = true))) →
    ((x_19 = true) ↔ ((x_15 = true) ∨ (x_18 = true))) →
    ((x_20 = true) ↔ ((x_14 = true) ∧ (x_19 = true))) →
    ((x_33 = true) ↔ ((x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true))) →
    (x_6 = true) →
    (x_10 = true) →
    (x_11 = true) →
    (x_12 = true) →
    (x_13 = true) →
    (¬ (x_33 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_90 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (vc_h_0 : (x_58 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_59 = ((if (x_58 < (0 : Int)) then (x_58 + (4294967296 : Int)) else x_58) / (256 : Int)))) (vc_h_2 : (x_60 = (if ((x_59 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (32 : Int)) - (4294967296 : Int)) else (x_59 * (32 : Int))))) (vc_h_3 : (x_61 = (if ((x_60 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_60 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_60 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_62 = ((((x_61 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_63 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_64 = (if (x_63 ≥ (2147483648 : Int)) then (x_63 - (4294967296 : Int)) else x_63))) (vc_h_7 : (x_65 = (if ((x_64 + (1 : Int)) < (0 : Int)) then ((x_64 + (1 : Int)) + (4294967296 : Int)) else (x_64 + (1 : Int))))) (vc_h_8 : (x_66 = ((((16 : Int) * x_0) - (1 : Int)) + (if (x_20 = true) then (x_1 / (2 : Int)) else ((x_1 / (2 : Int)) + (1 : Int)))))) (vc_h_9 : (x_67 = ((x_66 + (1 : Int)) - ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int))))))) (vc_h_10 : (x_68 = (if (x_34 = true) then ((16 : Int) * ((if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int))) - (1 : Int))) else (0 : Int)))) (vc_h_11 : ((0 : Int) ≤ x_5)) (vc_h_12 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_13 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_14 : ((x_9 = true) ↔ (x_0 < (x_62 + (1 : Int))))) (vc_h_15 : ((x_11 = true) ↔ (((if (((8 : Int) * (x_65 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_65 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_65 % (4 : Int)))) + (204800 : Int)) = (204808 : Int)))) (vc_h_16 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_17 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_18 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_19 : ((x_16 = true) ↔ ((0 : Int) < (x_62 + (1 : Int))))) (vc_h_20 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_62 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_21 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_62 + (1 : Int))))) (vc_h_22 : ((x_19 = true) ↔ ((f_0 (x_62 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_62 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_24 : ((x_21 = true) ↔ ((x_66 + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_25 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_26 : ((x_23 = true) ↔ ((x_66 + (1 : Int)) ≤ (0 : Int)))) (vc_h_27 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_28 : ((x_25 = true) ↔ (x_67 ≤ (0 : Int)))) (vc_h_29 : ((x_26 = true) ↔ ((0 : Int) ≤ (if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int)))))) (vc_h_30 : ((x_27 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int)))))) (vc_h_31 : ((x_28 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_32 : ((x_29 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int))) < (8 : Int)))) (vc_h_33 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int)))) else (0 : Int))) = (x_66 + (1 : Int))))) (vc_h_34 : ((x_31 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (1 : Int)))) (vc_h_35 : ((x_32 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int))) = (0 : Int)))) (vc_h_36 : ((x_33 = true) ↔ ((0 : Int) < (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int)))))) (vc_h_37 : ((x_34 = true) ↔ ((1 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int)))))) (vc_h_38 : ((x_35 = true) ↔ (((((if (x_33 = true) then (15 : Int) else (0 : Int)) + x_68) - (1 : Int)) - ((2 : Int) * ((((if (x_33 = true) then (15 : Int) else (0 : Int)) + x_68) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_39 : ((x_37 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_40 : ((x_38 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (0 : Int)))) (vc_h_41 : ((x_41 = true) ↔ ((((16 : Int) * x_0) + ((x_1 / (2 : Int)) + (if (x_37 = true) then (1 : Int) else (0 : Int)))) < ((if (x_27 = true) then ((((if (x_33 = true) then (15 : Int) else (0 : Int)) + x_68) - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (2 : Int)))))) else (0 : Int)) + (1 : Int))))) (vc_h_42 : ((x_44 = true) ↔ ((x_36 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true)))) (vc_h_43 : ((x_45 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_29 = true) ∧ (x_30 = true) ∧ (x_44 = true)))) (vc_h_44 : ((x_46 = true) ↔ ((x_67 - (1 : Int)) ≤ (0 : Int)))) (vc_h_45 : ((x_47 = true) ↔ ((0 : Int) ≤ (if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int)))))) (vc_h_46 : ((x_48 = true) ↔ ((if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_47 : ((x_49 = true) ↔ ((if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int))) < (8 : Int)))) (vc_h_48 : ((x_50 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_66 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then (((2 : Int) * (if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int)))) + (1 : Int)) else (0 : Int))) = (x_66 + (1 : Int))))) (vc_h_49 : ((x_54 = true) ↔ ((((16 : Int) * x_0) + ((x_1 / (2 : Int)) + (if (x_37 = true) then (1 : Int) else (0 : Int)))) < ((if (x_27 = true) then ((((if (x_33 = true) then (15 : Int) else (0 : Int)) + x_68) - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * (if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int)))) + (2 : Int)) else (((2 : Int) * (if (x_46 = true) then (0 : Int) else (x_67 / (2 : Int)))) + (1 : Int)))) else (0 : Int)) + (1 : Int))))) (vc_h_50 : ((x_55 = true) ↔ ((x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_42 = true) ∨ (x_43 = true)))) (vc_h_51 : ((x_56 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_47 = true) ∧ (x_48 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_49 = true) ∧ (x_50 = true) ∧ (x_55 = true)))) (vc_h_52 : ((x_57 = true) ↔ ((x_22 = true) ∨ (x_45 = true) ∨ (x_56 = true)))) (vc_h_53 : (x_6 = true)) (vc_h_54 : (x_7 = true)) (vc_h_55 : (x_8 = true)) (vc_h_56 : (x_9 = true)) (vc_h_57 : (x_12 = true)) (vc_h_58 : (x_15 = true)) (vc_h_59 : (x_17 = true)) (vc_h_60 : (x_19 = true)) (vc_h_61 : (¬ (x_57 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_91 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (vc_h_0 : (x_61 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_62 = ((if (x_61 < (0 : Int)) then (x_61 + (4294967296 : Int)) else x_61) / (256 : Int)))) (vc_h_2 : (x_63 = (if ((x_62 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_62 * (32 : Int)) - (4294967296 : Int)) else (x_62 * (32 : Int))))) (vc_h_3 : (x_64 = (if ((x_63 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_63 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_63 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_65 = ((((x_64 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_66 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_67 = ((x_66 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (1 : Int)) else ((2 : Int) * x_1))))) (vc_h_7 : (x_68 = (x_67 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_69 = (((2 : Int) * (if ((0 : Int) ≤ (x_68 + (1 : Int))) then (x_68 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_9 : (x_70 = (if (x_25 = true) then ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int)))) else (0 : Int)))) (vc_h_10 : (x_71 = ((-16 : Int) * (if (x_39 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_11 : (x_72 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_71)) then ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_71) else (0 : Int)))) (vc_h_12 : (x_73 = (((((2 : Int) * x_72) + (1 : Int)) * (2 : Int)) - ((4 : Int) * (((((2 : Int) * x_72) + (1 : Int)) * (2 : Int)) / (4 : Int)))))) (vc_h_13 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_14 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_15 : ((x_8 = true) ↔ (x_0 < (x_65 + (1 : Int))))) (vc_h_16 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_17 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_18 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_19 : ((x_14 = true) ↔ ((0 : Int) < (x_65 + (1 : Int))))) (vc_h_20 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_65 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_21 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_65 + (1 : Int))))) (vc_h_22 : ((x_17 = true) ↔ ((f_0 (x_65 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_65 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_24 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_25 : ((x_20 = true) ↔ (((x_66 - (1 : Int)) - ((2 : Int) * ((x_66 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_26 : ((x_21 = true) ↔ ((x_67 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_27 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_28 : ((x_23 = true) ↔ ((x_67 + (1 : Int)) ≤ (0 : Int)))) (vc_h_29 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int))) < (x_65 + (1 : Int))))) (vc_h_30 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int)))))) (vc_h_31 : ((x_26 = true) ↔ (x_69 < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_32 : ((x_27 = true) ↔ (x_69 < (32 : Int)))) (vc_h_33 : ((x_28 = true) ↔ ((((if ((((x_69 * (2 : Int)) - ((4 : Int) * ((x_69 * (2 : Int)) / (4 : Int)))) * (8 : Int)) ≥ (2147483648 : Int)) then ((((x_69 * (2 : Int)) - ((4 : Int) * ((x_69 * (2 : Int)) / (4 : Int)))) * (8 : Int)) - (4294967296 : Int)) else (((x_69 * (2 : Int)) - ((4 : Int) * ((x_69 * (2 : Int)) / (4 : Int)))) * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204848 : Int)))) (vc_h_34 : ((x_29 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then (x_69 / (2 : Int)) else (0 : Int))) = (x_67 + (1 : Int))))) (vc_h_35 : ((x_30 = true) ↔ (((x_70 - (1 : Int)) - ((2 : Int) * ((x_70 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_36 : ((x_32 = true) ↔ ((0 : Int) < (x_69 - ((2 : Int) * (x_69 / (2 : Int))))))) (vc_h_37 : ((x_33 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) < ((if (x_25 = true) then ((x_70 - (1 : Int)) + (if (x_30 = true) then (if (x_31 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_68 + (1 : Int))) then (x_68 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int)) else ((x_69 / (2 : Int)) + (if (x_32 = true) then (1 : Int) else (0 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_38 : ((x_35 = true) ↔ (x_69 = (0 : Int)))) (vc_h_39 : ((x_36 = true) ↔ ((0 : Int) < (((2 : Int) * (if ((0 : Int) ≤ (x_68 + (1 : Int))) then (x_68 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_68 + (1 : Int))) then (x_68 + (1 : Int)) else (0 : Int))) / (2 : Int))))))) (vc_h_40 : ((x_39 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) ≤ (0 : Int)))) (vc_h_41 : ((x_40 = true) ↔ ((if (x_39 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int))) < (x_65 + (1 : Int))))) (vc_h_42 : ((x_41 = true) ↔ ((0 : Int) ≤ (if (x_39 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_43 : ((x_42 = true) ↔ ((((2 : Int) * x_72) + (1 : Int)) < (if (x_41 = true) then (32 : Int) else (0 : Int))))) (vc_h_44 : ((x_43 = true) ↔ ((((2 : Int) * x_72) + (1 : Int)) < (32 : Int)))) (vc_h_45 : ((x_44 = true) ↔ (((if ((x_73 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_73 * (8 : Int)) - (4294967296 : Int)) else (x_73 * (8 : Int))) + (204800 : Int)) = (204816 : Int)))) (vc_h_46 : ((x_45 = true) ↔ (((((128 : Int) * (if (x_39 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))) + (1 : Int)) + (if (x_41 = true) then ((((((2 : Int) * x_72) + (1 : Int)) + (((2 : Int) * x_72) + (1 : Int))) + (((2 : Int) * x_72) + (1 : Int))) + (((2 : Int) * x_72) + (1 : Int))) else (0 : Int))) < ((((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_67 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (((((x_69 + x_69) + x_69) + x_69) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_47 : ((x_46 = true) ↔ ((x_40 = true) ∧ (x_42 = true) ∧ (x_7 = true) ∧ (x_41 = true) ∧ (x_43 = true) ∧ (x_44 = true) ∧ (x_45 = true)))) (vc_h_48 : ((x_58 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true)))) (vc_h_49 : ((x_59 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_29 = true) ∧ (x_58 = true)))) (vc_h_50 : ((x_60 = true) ↔ ((x_22 = true) ∨ (x_59 = true)))) (vc_h_51 : (x_5 = true)) (vc_h_52 : (x_6 = true)) (vc_h_53 : (x_7 = true)) (vc_h_54 : (x_8 = true)) (vc_h_55 : (x_10 = true)) (vc_h_56 : (x_13 = true)) (vc_h_57 : (x_15 = true)) (vc_h_58 : (x_17 = true)) (vc_h_59 : (¬ (x_60 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_92 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) (x_99 : Bool) (x_100 : Bool) (x_101 : Bool) (x_102 : Bool) (x_103 : Bool) (x_104 : Bool) (x_105 : Bool) (x_106 : Bool) (x_107 : Bool) (x_108 : Bool) (x_109 : Bool) (x_110 : Bool) (x_111 : Bool) (x_112 : Bool) (x_113 : Bool) (x_114 : Bool) (x_115 : Bool) (x_116 : Bool) (x_117 : Bool) (x_118 : Bool) (x_119 : Bool) (x_120 : Bool) (x_121 : Bool) (x_122 : Bool) (x_123 : Bool) (x_124 : Bool) (x_125 : Bool) (x_126 : Bool) (x_127 : Bool) (x_128 : Bool) (x_129 : Bool) (x_130 : Bool) (x_131 : Bool) (x_132 : Bool) (x_133 : Bool) (x_134 : Bool) (x_135 : Bool) (x_136 : Bool) (x_137 : Bool) (x_138 : Bool) (x_139 : Bool) (x_140 : Bool) (x_141 : Bool) (x_142 : Bool) (x_143 : Bool) (x_144 : Bool) (x_145 : Bool) (x_146 : Bool) (x_147 : Bool) (x_148 : Bool) (x_149 : Bool) (x_150 : Bool) (x_151 : Bool) (x_152 : Bool) (x_153 : Bool) (x_154 : Bool) (x_155 : Bool) (x_156 : Bool) (x_157 : Bool) (x_158 : Bool) (x_159 : Bool) (x_160 : Bool) (x_161 : Bool) (x_162 : Bool) (x_163 : Bool) (x_164 : Bool) (x_165 : Bool) (x_166 : Bool) (x_167 : Bool) (x_168 : Bool) (x_169 : Bool) (x_170 : Bool) (x_171 : Bool) (x_172 : Bool) (x_173 : Bool) (x_174 : Bool) (x_175 : Bool) (x_176 : Bool) (x_177 : Bool) (x_178 : Bool) (x_179 : Bool) (x_180 : Bool) (x_181 : Bool) (x_182 : Bool) (x_183 : Bool) (x_184 : Bool) (x_185 : Bool) (x_186 : Bool) (x_187 : Bool) (x_188 : Bool) (x_189 : Bool) (x_190 : Bool) (x_191 : Bool) (x_192 : Bool) (x_193 : Bool) (x_194 : Bool) (x_195 : Int) (x_196 : Int) (x_197 : Int) (x_198 : Int) (x_199 : Int) (x_200 : Int) (x_201 : Int) (x_202 : Int) (x_203 : Int) (x_204 : Int) (x_205 : Int) (x_206 : Int) (x_207 : Int) (x_208 : Int) (x_209 : Int) (x_210 : Int) (x_211 : Int) (x_212 : Int) (x_213 : Int) (x_214 : Int) (x_215 : Int) (x_216 : Int) (x_217 : Int) (x_218 : Int) (x_219 : Int) (x_220 : Int) (x_221 : Int) (x_222 : Int) (x_223 : Int) (x_224 : Int) (x_225 : Int) (x_226 : Int) (x_227 : Int) (x_228 : Int) (x_229 : Int) (x_230 : Int) (x_231 : Int) (vc_h_0 : (x_195 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_196 = ((if (x_195 < (0 : Int)) then (x_195 + (4294967296 : Int)) else x_195) / (256 : Int)))) (vc_h_2 : (x_197 = (if ((x_196 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_196 * (32 : Int)) - (4294967296 : Int)) else (x_196 * (32 : Int))))) (vc_h_3 : (x_198 = (if ((x_197 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_197 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_197 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_199 = ((((x_198 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_200 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_201 = (if (x_200 ≥ (2147483648 : Int)) then (x_200 - (4294967296 : Int)) else x_200))) (vc_h_7 : (x_202 = (if ((x_201 + (1 : Int)) < (0 : Int)) then ((x_201 + (1 : Int)) + (4294967296 : Int)) else (x_201 + (1 : Int))))) (vc_h_8 : (x_203 = ((((16 : Int) * x_0) - (1 : Int)) + (if (x_20 = true) then (x_1 / (2 : Int)) else ((x_1 / (2 : Int)) + (1 : Int)))))) (vc_h_9 : (x_204 = ((x_203 + (1 : Int)) - ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int))))))) (vc_h_10 : (x_205 = (((((x_1 + x_1) + x_1) + x_1) + (x_1 / (32 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))) (vc_h_11 : (x_206 = (((((129 : Int) * x_0) + (1 : Int)) + (x_205 + (if (x_10 = true) then (1 : Int) else (0 : Int)))) - (1 : Int)))) (vc_h_12 : (x_207 = ((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) / (129 : Int)))) (vc_h_13 : (x_208 = ((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) - ((2 : Int) * ((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) / (2 : Int)))))) (vc_h_14 : (x_209 = (if (x_46 = true) then ((16 : Int) * ((if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int))) - (1 : Int))) else (0 : Int)))) (vc_h_15 : (x_210 = ((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) - (3 : Int)))) (vc_h_16 : (x_211 = ((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) / (4 : Int)))) (vc_h_17 : (x_212 = (if (x_37 = true) then ((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) / (2 : Int)) else (0 : Int)))) (vc_h_18 : (x_213 = ((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) - (2 : Int)))) (vc_h_19 : (x_214 = ((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) + (1 : Int)))) (vc_h_20 : (x_215 = (((((x_1 + x_1) + x_1) + x_1) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))) (vc_h_21 : (x_216 = ((128 : Int) * (if (x_65 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_215) / (128 : Int)))))) (vc_h_22 : (x_217 = (if (x_66 = true) then (0 : Int) else (((((128 : Int) * x_0) + x_215) - x_216) / (4 : Int))))) (vc_h_23 : (x_218 = (if (x_72 = true) then (0 : Int) else ((((((128 : Int) * x_0) + x_215) - x_216) + (1 : Int)) / (4 : Int))))) (vc_h_24 : (x_219 = (if (x_75 = true) then (0 : Int) else ((((((128 : Int) * x_0) + x_215) - x_216) + (2 : Int)) / (4 : Int))))) (vc_h_25 : (x_220 = (if (x_79 = true) then (0 : Int) else ((((((128 : Int) * x_0) + (1 : Int)) + x_215) - (1 : Int)) / (128 : Int))))) (vc_h_26 : (x_221 = ((((((128 : Int) * x_0) + (1 : Int)) + x_215) - (1 : Int)) - ((128 : Int) * x_220)))) (vc_h_27 : (x_222 = ((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) - ((2 : Int) * ((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) / (2 : Int)))))) (vc_h_28 : (x_223 = (((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) / (2 : Int)) + (if (x_96 = true) then (1 : Int) else (0 : Int))))) (vc_h_29 : (x_224 = (((16 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (if (x_37 = true) then x_223 else (0 : Int))))) (vc_h_30 : (x_225 = (if (x_47 = true) then (((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))))))) (vc_h_31 : (x_226 = (if (x_27 = true) then ((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) + x_225) else (0 : Int)))) (vc_h_32 : (x_227 = ((if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int)))) - ((2 : Int) * ((if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int)))) / (2 : Int)))))) (vc_h_33 : (x_228 = (if (x_47 = true) then (((2 : Int) * (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int))))))) (vc_h_34 : (x_229 = (if (x_27 = true) then ((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) + x_228) else (0 : Int)))) (vc_h_35 : (x_230 = (if (x_47 = true) then (((2 : Int) * (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int)))) + (2 : Int)) else (((2 : Int) * (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int)))) + (1 : Int))))) (vc_h_36 : (x_231 = (if (x_27 = true) then ((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) + x_230) else (0 : Int)))) (vc_h_37 : ((0 : Int) ≤ x_5)) (vc_h_38 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_39 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_40 : ((x_9 = true) ↔ (x_0 < (x_199 + (1 : Int))))) (vc_h_41 : ((x_10 = true) ↔ (x_1 < (32 : Int)))) (vc_h_42 : ((x_11 = true) ↔ (((if (((8 : Int) * (x_202 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_202 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_202 % (4 : Int)))) + (204800 : Int)) = (204808 : Int)))) (vc_h_43 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_44 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_45 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_46 : ((x_16 = true) ↔ ((0 : Int) < (x_199 + (1 : Int))))) (vc_h_47 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_199 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_48 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_199 + (1 : Int))))) (vc_h_49 : ((x_19 = true) ↔ ((f_0 (x_199 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_199 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_50 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_51 : ((x_21 = true) ↔ ((x_203 + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_52 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_53 : ((x_23 = true) ↔ ((x_203 + (1 : Int)) ≤ (0 : Int)))) (vc_h_54 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int))) < (x_199 + (1 : Int))))) (vc_h_55 : ((x_25 = true) ↔ (x_204 ≤ (0 : Int)))) (vc_h_56 : ((x_26 = true) ↔ ((0 : Int) ≤ (if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int)))))) (vc_h_57 : ((x_27 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int)))))) (vc_h_58 : ((x_28 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_59 : ((x_29 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) < (8 : Int)))) (vc_h_60 : ((x_30 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then ((2 : Int) * (if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int)))) else (0 : Int))) = (x_203 + (1 : Int))))) (vc_h_61 : ((x_33 = true) ↔ (x_206 ≤ (0 : Int)))) (vc_h_62 : ((x_34 = true) ↔ ((if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))) < (x_199 + (1 : Int))))) (vc_h_63 : ((x_35 = true) ↔ (((x_206 - ((129 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))))) - (128 : Int)) ≤ (0 : Int)))) (vc_h_64 : ((x_36 = true) ↔ ((0 : Int) ≤ (((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int))))) (vc_h_65 : ((x_37 = true) ↔ ((0 : Int) ≤ (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))))) (vc_h_66 : ((x_38 = true) ↔ ((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) < (if (x_37 = true) then (32 : Int) else (0 : Int))))) (vc_h_67 : ((x_39 = true) ↔ (¬ (((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_68 : ((x_40 = true) ↔ (¬ (x_39 = true)))) (vc_h_69 : ((x_41 = true) ↔ ((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) < (32 : Int)))) (vc_h_70 : ((x_42 = true) ↔ (x_208 = (1 : Int)))) (vc_h_71 : ((x_43 = true) ↔ ((x_36 = true) ∧ (x_42 = true)))) (vc_h_72 : ((x_44 = true) ↔ ((if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) = (0 : Int)))) (vc_h_73 : ((x_45 = true) ↔ ((0 : Int) < (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int)))))) (vc_h_74 : ((x_46 = true) ↔ ((1 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int)))))) (vc_h_75 : ((x_47 = true) ↔ (((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) - ((2 : Int) * ((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_76 : ((x_49 = true) ↔ (x_210 ≤ (0 : Int)))) (vc_h_77 : ((x_50 = true) ↔ ((124 : Int) < x_210))) (vc_h_78 : ((x_51 = true) ↔ ((0 : Int) ≤ (if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211))))) (vc_h_79 : ((x_52 = true) ↔ ((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) < (if (x_37 = true) then (32 : Int) else (0 : Int))))) (vc_h_80 : ((x_53 = true) ↔ ((if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) < (32 : Int)))) (vc_h_81 : ((x_54 = true) ↔ ((((16 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))) + x_212) < ((if (x_27 = true) then (if (x_44 = true) then (((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) else ((((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int)) + (if (x_47 = true) then (((2 : Int) * ((if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) - (1 : Int))) + (2 : Int)) else (((2 : Int) * ((if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) - (1 : Int))) + (1 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_82 : ((x_55 = true) ↔ ((x_34 = true) ∧ (x_51 = true) ∧ (x_52 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_53 = true) ∧ (x_54 = true)))) (vc_h_83 : ((x_56 = true) ↔ (x_213 ≤ (0 : Int)))) (vc_h_84 : ((x_57 = true) ↔ ((124 : Int) < x_213))) (vc_h_85 : ((x_58 = true) ↔ ((0 : Int) ≤ (if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int))))))) (vc_h_86 : ((x_59 = true) ↔ ((if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int)))) < (if (x_37 = true) then (32 : Int) else (0 : Int))))) (vc_h_87 : ((x_60 = true) ↔ ((if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int)))) < (32 : Int)))) (vc_h_88 : ((x_65 = true) ↔ ((((128 : Int) * x_0) + x_215) ≤ (0 : Int)))) (vc_h_89 : ((x_66 = true) ↔ ((((((128 : Int) * x_0) + x_215) - x_216) - (3 : Int)) ≤ (0 : Int)))) (vc_h_90 : ((x_67 = true) ↔ ((0 : Int) ≤ x_217))) (vc_h_91 : ((x_68 = true) ↔ ((0 : Int) ≤ (if (x_65 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_215) / (128 : Int)))))) (vc_h_92 : ((x_69 = true) ↔ ((x_217 - ((2 : Int) * (x_217 / (2 : Int)))) = (1 : Int)))) (vc_h_93 : ((x_70 = true) ↔ ((x_67 = true) ∧ (x_69 = true)))) (vc_h_94 : ((x_72 = true) ↔ ((((((128 : Int) * x_0) + x_215) - x_216) - (2 : Int)) ≤ (0 : Int)))) (vc_h_95 : ((x_73 = true) ↔ ((0 : Int) ≤ x_218))) (vc_h_96 : ((x_75 = true) ↔ ((((((128 : Int) * x_0) + x_215) - x_216) - (1 : Int)) ≤ (0 : Int)))) (vc_h_97 : ((x_76 = true) ↔ ((0 : Int) ≤ x_219))) (vc_h_98 : ((x_79 = true) ↔ ((((((128 : Int) * x_0) + (1 : Int)) + x_215) - (1 : Int)) ≤ (0 : Int)))) (vc_h_99 : ((x_80 = true) ↔ (x_220 < (x_199 + (1 : Int))))) (vc_h_100 : ((x_81 = true) ↔ ((x_221 - (3 : Int)) ≤ (0 : Int)))) (vc_h_101 : ((x_82 = true) ↔ ((0 : Int) ≤ (if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int)))))) (vc_h_102 : ((x_83 = true) ↔ ((0 : Int) ≤ x_220))) (vc_h_103 : ((x_84 = true) ↔ ((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) < (if (x_83 = true) then (32 : Int) else (0 : Int))))) (vc_h_104 : ((x_85 = true) ↔ ((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) < (32 : Int)))) (vc_h_105 : ((x_87 = true) ↔ ((x_221 - (2 : Int)) ≤ (0 : Int)))) (vc_h_106 : ((x_92 = true) ↔ ((0 : Int) < x_208))) (vc_h_107 : ((x_93 = true) ↔ (x_208 = (0 : Int)))) (vc_h_108 : ((x_94 = true) ↔ ((x_36 = true) ∧ (x_93 = true)))) (vc_h_109 : ((x_96 = true) ↔ ((0 : Int) < x_222))) (vc_h_110 : ((x_97 = true) ↔ (x_224 < (x_226 + (1 : Int))))) (vc_h_111 : ((x_98 = true) ↔ ((x_34 = true) ∧ (x_51 = true) ∧ (x_52 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_53 = true) ∧ (x_97 = true)))) (vc_h_112 : ((x_99 = true) ↔ ((0 : Int) < x_227))) (vc_h_113 : ((x_106 = true) ↔ ((0 : Int) < (x_219 - ((2 : Int) * (x_219 / (2 : Int))))))) (vc_h_114 : ((x_109 = true) ↔ ((0 : Int) < ((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) - ((2 : Int) * ((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) / (2 : Int))))))) (vc_h_115 : ((x_110 = true) ↔ ((((16 : Int) * x_220) + (if (x_83 = true) then (((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) / (2 : Int)) + (if (x_109 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_226 + (1 : Int))))) (vc_h_116 : ((x_111 = true) ↔ ((x_80 = true) ∧ (x_82 = true) ∧ (x_84 = true) ∧ (x_8 = true) ∧ (x_83 = true) ∧ (x_85 = true) ∧ (x_110 = true)))) (vc_h_117 : ((x_117 = true) ↔ (x_227 = (0 : Int)))) (vc_h_118 : ((x_118 = true) ↔ ((x_58 = true) ∧ (x_117 = true)))) (vc_h_119 : ((x_124 = true) ↔ (x_222 = (1 : Int)))) (vc_h_120 : ((x_125 = true) ↔ ((x_51 = true) ∧ (x_124 = true)))) (vc_h_121 : ((x_127 = true) ↔ (x_227 = (1 : Int)))) (vc_h_122 : ((x_128 = true) ↔ ((x_58 = true) ∧ (x_127 = true)))) (vc_h_123 : ((x_130 = true) ↔ ((x_218 - ((2 : Int) * (x_218 / (2 : Int)))) = (1 : Int)))) (vc_h_124 : ((x_131 = true) ↔ ((x_73 = true) ∧ (x_130 = true)))) (vc_h_125 : ((x_133 = true) ↔ ((x_219 - ((2 : Int) * (x_219 / (2 : Int)))) = (1 : Int)))) (vc_h_126 : ((x_134 = true) ↔ ((x_76 = true) ∧ (x_133 = true)))) (vc_h_127 : ((x_138 = true) ↔ ((x_31 = true) ∨ (x_32 = true) ∨ (x_48 = true) ∨ (x_55 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_71 = true) ∨ (x_74 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_86 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true) ∨ (x_95 = true) ∨ (x_98 = true) ∨ (x_100 = true) ∨ (x_101 = true) ∨ (x_102 = true) ∨ (x_103 = true) ∨ (x_104 = true) ∨ (x_105 = true) ∨ (x_107 = true) ∨ (x_108 = true) ∨ (x_111 = true) ∨ (x_112 = true) ∨ (x_113 = true) ∨ (x_114 = true) ∨ (x_115 = true) ∨ (x_116 = true) ∨ (x_119 = true) ∨ (x_120 = true) ∨ (x_121 = true) ∨ (x_122 = true) ∨ (x_123 = true) ∨ (x_126 = true) ∨ (x_129 = true) ∨ (x_132 = true) ∨ (x_135 = true) ∨ (x_136 = true) ∨ (x_137 = true)))) (vc_h_128 : ((x_139 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_29 = true) ∧ (x_30 = true) ∧ (x_138 = true)))) (vc_h_129 : ((x_140 = true) ↔ ((x_204 - (1 : Int)) ≤ (0 : Int)))) (vc_h_130 : ((x_141 = true) ↔ ((0 : Int) ≤ (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int)))))) (vc_h_131 : ((x_142 = true) ↔ ((if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int))) < (if (x_27 = true) then (8 : Int) else (0 : Int))))) (vc_h_132 : ((x_143 = true) ↔ ((if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int))) < (8 : Int)))) (vc_h_133 : ((x_144 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_203 + (1 : Int)) / (16 : Int)))) + (if (x_27 = true) then (((2 : Int) * (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int)))) + (1 : Int)) else (0 : Int))) = (x_203 + (1 : Int))))) (vc_h_134 : ((x_146 = true) ↔ ((((16 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))) + x_212) < (x_229 + (1 : Int))))) (vc_h_135 : ((x_147 = true) ↔ ((x_34 = true) ∧ (x_51 = true) ∧ (x_52 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_53 = true) ∧ (x_146 = true)))) (vc_h_136 : ((x_156 = true) ↔ ((((16 : Int) * x_220) + (if (x_83 = true) then ((if (x_81 = true) then (0 : Int) else (x_221 / (4 : Int))) / (2 : Int)) else (0 : Int))) < (x_229 + (1 : Int))))) (vc_h_137 : ((x_157 = true) ↔ ((x_80 = true) ∧ (x_82 = true) ∧ (x_84 = true) ∧ (x_8 = true) ∧ (x_83 = true) ∧ (x_85 = true) ∧ (x_156 = true)))) (vc_h_138 : ((x_162 = true) ↔ ((((16 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (if (x_37 = true) then ((((((32 : Int) * (if (x_35 = true) then (0 : Int) else x_207)) + (31 : Int)) / (2 : Int)) + (if (x_92 = true) then (1 : Int) else (0 : Int))) + (if (x_94 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_231 + (1 : Int))))) (vc_h_139 : ((x_163 = true) ↔ ((x_34 = true) ∧ (x_36 = true) ∧ (x_38 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_40 = true) ∧ (x_41 = true) ∧ (x_162 = true)))) (vc_h_140 : ((x_164 = true) ↔ (x_224 < (x_231 + (1 : Int))))) (vc_h_141 : ((x_165 = true) ↔ ((x_34 = true) ∧ (x_51 = true) ∧ (x_52 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_53 = true) ∧ (x_164 = true)))) (vc_h_142 : ((x_166 = true) ↔ ((((16 : Int) * (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (if (x_37 = true) then (((if (x_56 = true) then (0 : Int) else (if (x_57 = true) then (32 : Int) else (x_214 / (4 : Int)))) / (2 : Int)) + (if (x_99 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (x_231 + (1 : Int))))) (vc_h_143 : ((x_167 = true) ↔ ((x_34 = true) ∧ (x_58 = true) ∧ (x_59 = true) ∧ (x_8 = true) ∧ (x_37 = true) ∧ (x_60 = true) ∧ (x_166 = true)))) (vc_h_144 : ((x_192 = true) ↔ ((x_31 = true) ∨ (x_32 = true) ∨ (x_145 = true) ∨ (x_147 = true) ∨ (x_148 = true) ∨ (x_149 = true) ∨ (x_150 = true) ∨ (x_151 = true) ∨ (x_152 = true) ∨ (x_153 = true) ∨ (x_154 = true) ∨ (x_155 = true) ∨ (x_157 = true) ∨ (x_158 = true) ∨ (x_159 = true) ∨ (x_160 = true) ∨ (x_161 = true) ∨ (x_163 = true) ∨ (x_165 = true) ∨ (x_167 = true) ∨ (x_168 = true) ∨ (x_169 = true) ∨ (x_170 = true) ∨ (x_171 = true) ∨ (x_172 = true) ∨ (x_173 = true) ∨ (x_174 = true) ∨ (x_175 = true) ∨ (x_176 = true) ∨ (x_177 = true) ∨ (x_178 = true) ∨ (x_179 = true) ∨ (x_180 = true) ∨ (x_181 = true) ∨ (x_182 = true) ∨ (x_183 = true) ∨ (x_184 = true) ∨ (x_185 = true) ∨ (x_186 = true) ∨ (x_187 = true) ∨ (x_188 = true) ∨ (x_189 = true) ∨ (x_190 = true) ∨ (x_191 = true)))) (vc_h_145 : ((x_193 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_24 = true) ∧ (x_141 = true) ∧ (x_142 = true) ∧ (x_8 = true) ∧ (x_27 = true) ∧ (x_143 = true) ∧ (x_144 = true) ∧ (x_192 = true)))) (vc_h_146 : ((x_194 = true) ↔ ((x_22 = true) ∨ (x_139 = true) ∨ (x_193 = true)))) (vc_h_147 : (x_6 = true)) (vc_h_148 : (x_7 = true)) (vc_h_149 : (x_8 = true)) (vc_h_150 : (x_9 = true)) (vc_h_151 : (x_12 = true)) (vc_h_152 : (x_15 = true)) (vc_h_153 : (x_17 = true)) (vc_h_154 : (x_19 = true)) (vc_h_155 : (¬ (x_194 = true))) :
    False := by
  have h6 := vc_h_38.mp vc_h_147
  have h7 := vc_h_39.mp vc_h_148
  have h9 := vc_h_40.mp vc_h_150
  have h12 := vc_h_43.mp vc_h_151
  have h10 := vc_h_41.mp h12.2.2.1
  have h11 := vc_h_42.mp h12.2.2.2
  have h15 := vc_h_45.mp vc_h_152
  have h13 := h15.1
  have h14 := h15.2
  have hx1_even : x_1 % 2 = 0 := by clear * - h7 h10 vc_h_5 vc_h_6 vc_h_7 h11; omega
  have h16 : x_16 = true := vc_h_46.mpr (by clear * - h6 h9; omega)
  have h18 : x_18 = true := vc_h_48.mpr (by clear * - h6 h9; omega)
  have hx4 : x_4 = 16 * (x_199 + 1) := by
    have h17 := vc_h_47.mp vc_h_153
    have h19 := vc_h_49.mp vc_h_154
    simp only [h16, h18, ite_true] at h17 h19
    clear * - h17 h19; omega
  have hn22 : ¬ (x_22 = true) := fun h => vc_h_155 (vc_h_146.mpr (Or.inl h))
  have hn139 : ¬ (x_139 = true) := fun h => vc_h_155 (vc_h_146.mpr (Or.inr (Or.inl h)))
  have hn193 : ¬ (x_193 = true) := fun h => vc_h_155 (vc_h_146.mpr (Or.inr (Or.inr h)))
  have h21 : (x_203 + 1) < x_4 := by
    have h := vc_h_51.mp (Classical.byContradiction fun hn => hn22 (vc_h_52.mpr hn))
    simp only [vc_h_149, ite_true] at h; exact h
  have hn20 : ¬ (x_20 = true) := fun h => by
    have h' := vc_h_50.mp h; clear * - h'; omega
  have hx203 : x_203 = 16 * x_0 + x_1 / 2 := by
    have h := vc_h_8; simp only [eq_false hn20, ite_false] at h
    clear * - h; omega
  have hn23 : ¬ (x_23 = true) := fun h => by
    have h' := vc_h_53.mp h; clear * - h6 h7 hx203 h'; omega
  have hx204 : x_204 = (x_203 + 1) - 16 * ((x_203 + 1) / 16) := by
    have h := vc_h_9; simp only [eq_false hn23, ite_false] at h; exact h
  have h24 : x_24 = true := vc_h_54.mpr (by
    simp only [eq_false hn23, ite_false]; clear * - h6 h7 hx203 hx4 h21; omega)
  have h27 : x_27 = true := vc_h_57.mpr (by
    simp only [eq_false hn23, ite_false]; clear * - h6 h7 hx203; omega)
  have hx205 : x_205 = 4 * x_1 + 1 := by
    have h := vc_h_10; simp only [h12.2.2.1, ite_true] at h; clear * - h7 h10 h; omega
  have hx206 : x_206 = 129 * x_0 + 4 * x_1 + 2 := by
    have h := vc_h_11; simp only [h12.2.2.1, ite_true] at h; clear * - h hx205; omega
  have hn33 : ¬ (x_33 = true) := fun h => by
    have h' := vc_h_61.mp h; clear * - h6 h7 hx206 h'; omega
  have hq33 : (if (x_33 = true) then (0 : Int) else (x_206 / (129 : Int))) = x_0 := by
    simp only [eq_false hn33, ite_false]; clear * - h6 h7 h10 hx206; omega
  have h34 : x_34 = true := vc_h_62.mpr (by rw [hq33]; exact h9)
  have h37 : x_37 = true := vc_h_65.mpr (by rw [hq33]; exact h6)
  have hx210 : x_210 = 4 * x_1 - 1 := by
    have h := vc_h_15; rw [hq33] at h; clear * - h hx206; omega
  have hx211 : x_211 = x_1 := by
    have h := vc_h_16; rw [hq33] at h; clear * - h hx206; omega
  have hn50 : ¬ (x_50 = true) := fun h => by
    have h' := vc_h_77.mp h; clear * - h7 h10 hx210 h'; omega
  have hu : (if (x_49 = true) then (0 : Int) else (if (x_50 = true) then (32 : Int) else x_211)) = x_1 := by
    simp only [eq_false hn50, ite_false]
    by_cases h49 : x_49 = true
    · have h49' := vc_h_76.mp h49; simp only [h49, ite_true]; clear * - h7 hx210 h49'; omega
    · simp only [eq_false h49, ite_false, hx211]
  have h51 : x_51 = true := vc_h_78.mpr (by rw [hu]; exact h7)
  have h52 : x_52 = true := vc_h_79.mpr (by rw [hu]; simp only [h37, ite_true]; exact h10)
  have h53 : x_53 = true := vc_h_80.mpr (by rw [hu]; exact h10)
  have hx222 : x_222 = 0 := by
    have h := vc_h_27; rw [hu] at h; clear * - h hx1_even; omega
  have hn96 : ¬ (x_96 = true) := fun h => by
    have h' := vc_h_109.mp h; rw [hx222] at h'; omega
  have hx223 : x_223 = x_1 / 2 := by
    have h := vc_h_28; rw [hu] at h; simp only [eq_false hn96, ite_false] at h; omega
  have hx224 : x_224 = x_203 := by
    have h := vc_h_29; rw [hq33] at h; simp only [h37, ite_true] at h
    clear * - h hx223 hx203; omega
  have h4546 : ((if (x_45 = true) then (15 : Int) else (0 : Int)) + x_209) - (1 : Int) = 16 * ((x_203 + 1) / 16) - (if (x_47 = true) then 2 else 1) := by
    by_cases hq : (x_203 + 1) / 16 = 0
    · have hn45 : ¬ (x_45 = true) := fun h => by
        have h' := vc_h_73.mp h; simp only [eq_false hn23, ite_false, hq] at h'; omega
      have hn46 : ¬ (x_46 = true) := fun h => by
        have h' := vc_h_74.mp h; simp only [eq_false hn23, ite_false, hq] at h'; omega
      have hx209 : x_209 = 0 := by have h := vc_h_14; simp only [eq_false hn46, ite_false] at h; exact h
      have hn47 : ¬ (x_47 = true) := fun h => by
        have h' := vc_h_75.mp h; simp only [eq_false hn45, ite_false, hx209] at h'; clear * - h'; omega
      simp only [eq_false hn45, eq_false hn47, ite_false, hx209, hq]; omega
    · have hqpos : 1 ≤ (x_203 + 1) / 16 := by clear * - h6 h7 hx203 hq; omega
      have h45 : x_45 = true := vc_h_73.mpr (by simp only [eq_false hn23, ite_false]; omega)
      have h46 : x_46 = true := vc_h_74.mpr (by simp only [eq_false hn23, ite_false]; omega)
      have hx209 : x_209 = 16 * ((x_203 + 1) / 16 - 1) := by
        have h := vc_h_14; simp only [h46, eq_false hn23, ite_true, ite_false] at h; exact h
      have h47 : x_47 = true := vc_h_75.mpr (by
        simp only [h45, ite_true, hx209]; clear * - hqpos; omega)
      simp only [h45, h47, ite_true, hx209]; clear * - hqpos; omega
  by_cases hr : x_204 % 2 = 0
  · have hm : (if (x_25 = true) then (0 : Int) else ((x_204 + (1 : Int)) / (2 : Int))) = x_204 / 2 := by
      by_cases h25 : x_25 = true
      · have h25' := vc_h_55.mp h25; simp only [h25, ite_true]; clear * - hx204 h25'; omega
      · simp only [eq_false h25, ite_false]; clear * - hx204 hr; omega
    have h26 : x_26 = true := vc_h_56.mpr (by rw [hm]; clear * - hx204; omega)
    have h28 : x_28 = true := vc_h_58.mpr (by rw [hm]; simp only [h27, ite_true]; clear * - hx204; omega)
    have h29 : x_29 = true := vc_h_59.mpr (by rw [hm]; clear * - hx204; omega)
    have h30 : x_30 = true := vc_h_60.mpr (by
      simp only [eq_false hn23, h27, ite_true, ite_false]; rw [hm]; clear * - hx204 hr; omega)
    have hx226 : x_226 = x_203 := by
      have h := vc_h_31; simp only [h27, ite_true] at h
      have h5 := vc_h_30; rw [hm] at h5
      rw [h4546, h5] at h
      by_cases h47 : x_47 = true
      · simp only [h47, ite_true] at h; clear * - h hx204 hr; omega
      · simp only [eq_false h47, ite_false] at h; clear * - h hx204 hr; omega
    have h97 : x_97 = true := vc_h_110.mpr (by rw [hx224, hx226]; omega)
    have h98 : x_98 = true := vc_h_111.mpr ⟨h34, h51, h52, vc_h_149, h37, h53, h97⟩
    have h138 : x_138 = true := vc_h_127.mpr (by or_pick 18 h98)
    exact hn139 (vc_h_128.mpr ⟨h13, h14, h24, h26, h28, vc_h_149, h27, h29, h30, h138⟩)
  · have hm2 : (if (x_140 = true) then (0 : Int) else (x_204 / (2 : Int))) = x_204 / 2 := by
      by_cases h140 : x_140 = true
      · have h140' := vc_h_129.mp h140; simp only [h140, ite_true]; clear * - hx204 hr h140'; omega
      · simp only [eq_false h140, ite_false]
    have h141 : x_141 = true := vc_h_130.mpr (by rw [hm2]; clear * - hx204; omega)
    have h142 : x_142 = true := vc_h_131.mpr (by rw [hm2]; simp only [h27, ite_true]; clear * - hx204; omega)
    have h143 : x_143 = true := vc_h_132.mpr (by rw [hm2]; clear * - hx204; omega)
    have h144 : x_144 = true := vc_h_133.mpr (by
      simp only [eq_false hn23, h27, ite_true, ite_false]; rw [hm2]; clear * - hx204 hr; omega)
    have hx231 : x_231 = x_203 := by
      have h := vc_h_36; simp only [h27, ite_true] at h
      have h4 := vc_h_35; rw [hm2] at h4
      rw [h4546, h4] at h
      by_cases h47 : x_47 = true
      · simp only [h47, ite_true] at h; clear * - h hx204 hr; omega
      · simp only [eq_false h47, ite_false] at h; clear * - h hx204 hr; omega
    have h164 : x_164 = true := vc_h_140.mpr (by rw [hx224, hx231]; omega)
    have h165 : x_165 = true := vc_h_141.mpr ⟨h34, h51, h52, vc_h_149, h37, h53, h164⟩
    have h192 : x_192 = true := vc_h_144.mpr (by or_pick 18 h165)
    exact hn193 (vc_h_145.mpr ⟨h13, h14, h24, h141, h142, vc_h_149, h27, h143, h144, h192⟩)

private theorem core_vc_93 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) :
    let d_0 : Int := ((16 : Int) * x_1)
    let d_1 : Int := (x_3 / (2 : Int))
    let d_2 : Int := (d_0 + d_1)
    let d_3 : Int := ((16 : Int) * x_0)
    let d_4 : Int := (x_2 / (2 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_2 - (1 : Int))
    let d_7 : Int := ((128 : Int) * x_0)
    let d_8 : Int := (d_7 + (1 : Int))
    let d_9 : Int := (x_2 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (if (x_6 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_13 + d_12)
    let d_15 : Int := (d_8 + d_14)
    let d_16 : Int := ((128 : Int) * x_1)
    let d_17 : Int := (d_16 + (1 : Int))
    let d_18 : Int := (x_3 + x_3)
    let d_19 : Int := (d_18 + x_3)
    let d_20 : Int := (d_19 + x_3)
    let d_21 : Int := (if (x_10 = true) then (1 : Int) else (0 : Int))
    let d_22 : Int := (d_20 + d_21)
    let d_23 : Int := (d_22 + d_21)
    let d_24 : Int := (d_17 + d_23)
    ((x_8 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true))) →
    ((x_12 = true) ↔ ((x_4 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true))) →
    ((x_13 = true) ↔ (d_5 = d_6)) →
    ((x_81 = true) ↔ (d_15 < d_24)) →
    ((x_84 = true) ↔ ((x_14 = true) ∨ (x_16 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_17 = true) ∨ (x_15 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true))) →
    (x_8 = true) →
    (x_12 = true) →
    (x_13 = true) →
    (¬ (x_84 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_94 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (vc_h_0 : (x_58 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_59 = ((if (x_58 < (0 : Int)) then (x_58 + (4294967296 : Int)) else x_58) / (256 : Int)))) (vc_h_2 : (x_60 = (if ((x_59 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (32 : Int)) - (4294967296 : Int)) else (x_59 * (32 : Int))))) (vc_h_3 : (x_61 = (if ((x_60 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_60 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_60 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_62 = ((((x_61 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_63 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_64 = ((x_63 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (2 : Int)) else (((2 : Int) * x_1) + (1 : Int)))))) (vc_h_7 : (x_65 = (x_64 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_66 = (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_9 : (x_67 = (if (x_25 = true) then ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) else (0 : Int)))) (vc_h_10 : (x_68 = ((-16 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) / (16 : Int))))) (vc_h_11 : (x_69 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) + x_68)) then ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) + x_68) else (0 : Int)))) (vc_h_12 : (x_70 = ((((2 : Int) * x_69) * (2 : Int)) - ((4 : Int) * ((((2 : Int) * x_69) * (2 : Int)) / (4 : Int)))))) (vc_h_13 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_14 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_15 : ((x_8 = true) ↔ (x_0 < (x_62 + (1 : Int))))) (vc_h_16 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_17 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_18 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_19 : ((x_14 = true) ↔ ((0 : Int) < (x_62 + (1 : Int))))) (vc_h_20 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_62 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_21 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_62 + (1 : Int))))) (vc_h_22 : ((x_17 = true) ↔ ((f_0 (x_62 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_62 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_24 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_25 : ((x_20 = true) ↔ (((x_63 - (1 : Int)) - ((2 : Int) * ((x_63 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_26 : ((x_21 = true) ↔ ((x_64 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_27 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_28 : ((x_23 = true) ↔ ((x_64 + (1 : Int)) ≤ (0 : Int)))) (vc_h_29 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_30 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))))) (vc_h_31 : ((x_26 = true) ↔ (x_66 < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_32 : ((x_27 = true) ↔ (x_66 < (32 : Int)))) (vc_h_33 : ((x_28 = true) ↔ ((((if ((((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int)))) * (8 : Int)) ≥ (2147483648 : Int)) then ((((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int)))) * (8 : Int)) - (4294967296 : Int)) else (((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int)))) * (8 : Int))) + (204800 : Int)) + (32 : Int)) = (204848 : Int)))) (vc_h_34 : ((x_29 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then (x_66 / (2 : Int)) else (0 : Int))) = (x_64 + (1 : Int))))) (vc_h_35 : ((x_30 = true) ↔ (((x_67 - (1 : Int)) - ((2 : Int) * ((x_67 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_36 : ((x_32 = true) ↔ ((0 : Int) < (x_66 - ((2 : Int) * (x_66 / (2 : Int))))))) (vc_h_37 : ((x_33 = true) ↔ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) < ((if (x_25 = true) then ((x_67 - (1 : Int)) + (if (x_30 = true) then (if (x_31 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int)) else ((x_66 / (2 : Int)) + (if (x_32 = true) then (1 : Int) else (0 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_38 : ((x_39 = true) ↔ (((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) / (16 : Int)) < (x_62 + (1 : Int))))) (vc_h_39 : ((x_40 = true) ↔ ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) / (16 : Int))))) (vc_h_40 : ((x_41 = true) ↔ (((2 : Int) * x_69) < (if (x_40 = true) then (32 : Int) else (0 : Int))))) (vc_h_41 : ((x_42 = true) ↔ (((2 : Int) * x_69) < (32 : Int)))) (vc_h_42 : ((x_44 = true) ↔ (((if ((x_70 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_70 * (8 : Int)) - (4294967296 : Int)) else (x_70 * (8 : Int))) + (204800 : Int)) = (204800 : Int)))) (vc_h_43 : ((x_49 = true) ↔ ((((128 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (2 : Int))) / (16 : Int))) + (if (x_40 = true) then (((((2 : Int) * x_69) + ((2 : Int) * x_69)) + ((2 : Int) * x_69)) + ((2 : Int) * x_69)) else (0 : Int))) < (((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then ((((x_66 + x_66) + x_66) + x_66) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_44 : ((x_50 = true) ↔ ((x_39 = true) ∧ (x_41 = true) ∧ (x_7 = true) ∧ (x_40 = true) ∧ (x_42 = true) ∧ (x_44 = true) ∧ (x_49 = true)))) (vc_h_45 : ((x_55 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_43 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true)))) (vc_h_46 : ((x_56 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_29 = true) ∧ (x_55 = true)))) (vc_h_47 : ((x_57 = true) ↔ ((x_22 = true) ∨ (x_56 = true)))) (vc_h_48 : (x_5 = true)) (vc_h_49 : (x_6 = true)) (vc_h_50 : (x_7 = true)) (vc_h_51 : (x_8 = true)) (vc_h_52 : (x_10 = true)) (vc_h_53 : (x_13 = true)) (vc_h_54 : (x_15 = true)) (vc_h_55 : (x_17 = true)) (vc_h_56 : (¬ (x_57 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_95 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Int) (x_55 : Int) (x_56 : Int) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (vc_h_0 : (x_54 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_55 = ((if (x_54 < (0 : Int)) then (x_54 + (4294967296 : Int)) else x_54) / (256 : Int)))) (vc_h_2 : (x_56 = (if ((x_55 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_55 * (32 : Int)) - (4294967296 : Int)) else (x_55 * (32 : Int))))) (vc_h_3 : (x_57 = (if ((x_56 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_56 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_56 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_58 = ((((x_57 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_59 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_60 = (if (x_20 = true) then (if (x_21 = true) then ((x_1 - (1 : Int)) / (2 : Int)) else (0 : Int)) else ((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int)))))) (vc_h_7 : (x_61 = (if (x_25 = true) then (0 : Int) else ((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) / (16 : Int))))) (vc_h_8 : (x_62 = (((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) - ((16 : Int) * x_61)) + (1 : Int)))) (vc_h_9 : (x_63 = ((if (x_33 = true) then (15 : Int) else (0 : Int)) + (if (x_34 = true) then ((16 : Int) * (x_61 - (1 : Int))) else (0 : Int))))) (vc_h_10 : (x_64 = (((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) - ((16 : Int) * x_61)) / (2 : Int)))) (vc_h_11 : ((0 : Int) ≤ x_5)) (vc_h_12 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_13 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_14 : ((x_9 = true) ↔ (x_0 < (x_58 + (1 : Int))))) (vc_h_15 : ((x_11 = true) ↔ (((if ((x_59 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (8 : Int)) - (4294967296 : Int)) else (x_59 * (8 : Int))) + (204800 : Int)) = (204816 : Int)))) (vc_h_16 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_17 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_18 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_19 : ((x_16 = true) ↔ ((0 : Int) < (x_58 + (1 : Int))))) (vc_h_20 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_58 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_21 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_58 + (1 : Int))))) (vc_h_22 : ((x_19 = true) ↔ ((f_0 (x_58 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_58 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_24 : ((x_22 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_25 : ((x_23 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_26 : ((x_24 = true) ↔ (¬ (x_23 = true)))) (vc_h_27 : ((x_25 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) ≤ (0 : Int)))) (vc_h_28 : ((x_26 = true) ↔ (x_61 < (x_58 + (1 : Int))))) (vc_h_29 : ((x_27 = true) ↔ (((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) - ((16 : Int) * x_61)) ≤ (0 : Int)))) (vc_h_30 : ((x_28 = true) ↔ ((0 : Int) ≤ (if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int)))))) (vc_h_31 : ((x_29 = true) ↔ ((0 : Int) ≤ x_61))) (vc_h_32 : ((x_30 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int))) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_33 : ((x_31 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int))) < (8 : Int)))) (vc_h_34 : ((x_32 = true) ↔ ((((16 : Int) * x_61) + (if (x_29 = true) then ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int)))) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int))))) (vc_h_35 : ((x_33 = true) ↔ ((0 : Int) < x_61))) (vc_h_36 : ((x_34 = true) ↔ ((1 : Int) ≤ x_61))) (vc_h_37 : ((x_35 = true) ↔ (((x_63 - (1 : Int)) - ((2 : Int) * ((x_63 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_38 : ((x_36 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then ((x_63 - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int)))))) else (0 : Int)) + (1 : Int))))) (vc_h_39 : ((x_38 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int))) = (0 : Int)))) (vc_h_40 : ((x_39 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then (if (x_38 = true) then (x_63 - (1 : Int)) else ((x_63 - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * ((if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int))) - (1 : Int))) + (2 : Int)) else (((2 : Int) * ((if (x_27 = true) then (0 : Int) else (x_62 / (2 : Int))) - (1 : Int))) + (1 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_41 : ((x_41 = true) ↔ ((x_36 = true) ∨ (x_37 = true) ∨ (x_39 = true) ∨ (x_40 = true)))) (vc_h_42 : ((x_42 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_41 = true)))) (vc_h_43 : ((x_43 = true) ↔ ((((((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int)) - ((16 : Int) * x_61)) - (1 : Int)) ≤ (0 : Int)))) (vc_h_44 : ((x_44 = true) ↔ ((0 : Int) ≤ (if (x_43 = true) then (0 : Int) else x_64)))) (vc_h_45 : ((x_45 = true) ↔ ((if (x_43 = true) then (0 : Int) else x_64) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_46 : ((x_46 = true) ↔ ((if (x_43 = true) then (0 : Int) else x_64) < (8 : Int)))) (vc_h_47 : ((x_47 = true) ↔ ((((16 : Int) * x_61) + (if (x_29 = true) then (((2 : Int) * (if (x_43 = true) then (0 : Int) else x_64)) + (1 : Int)) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_60) + (1 : Int))))) (vc_h_48 : ((x_48 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then ((x_63 - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * (if (x_43 = true) then (0 : Int) else x_64)) + (2 : Int)) else (((2 : Int) * (if (x_43 = true) then (0 : Int) else x_64)) + (1 : Int)))) else (0 : Int)) + (1 : Int))))) (vc_h_49 : ((x_50 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then ((x_63 - (1 : Int)) + (if (x_35 = true) then (((2 : Int) * (if (x_43 = true) then (0 : Int) else x_64)) + (1 : Int)) else ((2 : Int) * (if (x_43 = true) then (0 : Int) else x_64)))) else (0 : Int)) + (1 : Int))))) (vc_h_50 : ((x_51 = true) ↔ ((x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_40 = true)))) (vc_h_51 : ((x_52 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_44 = true) ∧ (x_45 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_46 = true) ∧ (x_47 = true) ∧ (x_51 = true)))) (vc_h_52 : ((x_53 = true) ↔ ((x_24 = true) ∨ (x_42 = true) ∨ (x_52 = true)))) (vc_h_53 : (x_6 = true)) (vc_h_54 : (x_7 = true)) (vc_h_55 : (x_8 = true)) (vc_h_56 : (x_9 = true)) (vc_h_57 : (x_12 = true)) (vc_h_58 : (x_15 = true)) (vc_h_59 : (x_17 = true)) (vc_h_60 : (x_19 = true)) (vc_h_61 : (¬ (x_53 = true))) :
    False := by
  have hx0 : 0 ≤ x_0 := vc_h_12.mp vc_h_53
  have hx1 : 0 ≤ x_1 := vc_h_13.mp vc_h_54
  have hx0_lt : x_0 < x_58 + 1 := vc_h_14.mp vc_h_56
  have hx11 : x_11 = true := (vc_h_16.mp vc_h_57).2.2.2
  have hx13 : x_13 = true := (vc_h_18.mp vc_h_58).1
  have hx14 : x_14 = true := (vc_h_18.mp vc_h_58).2
  have hx16 : x_16 = true := vc_h_19.mpr (by omega)
  have hx18 : x_18 = true := vc_h_21.mpr (by omega)
  have hf0 : f_0 (x_58 + 1) = 15 + 16 * x_58 := by
    have h := vc_h_22.mp vc_h_60; simp [hx16, hx18] at h; exact h
  have hx4 : x_4 = 16 * (x_58 + 1) := by
    have h := vc_h_20.mp vc_h_59; simp [hx16, hf0] at h; omega
  have hx59 : x_59 = 2 := by have h := vc_h_15.mp hx11; have h5 := vc_h_5; clear * - hx1 h h5; omega
  have hx22 : x_22 = true := vc_h_24.mpr (by have h5 := vc_h_5; clear * - hx1 hx59 h5; omega)
  have hx20 : ¬ (x_20 = true) := fun h => by have := vc_h_23.mp h; omega
  have hx60 : x_60 = x_1 / 2 + 1 := by simp [hx20, hx22] at vc_h_6; exact vc_h_6
  have hnot53 : ¬ (x_24 = true) ∧ ¬ (x_42 = true) ∧ ¬ (x_52 = true) := by
    refine ⟨fun h => vc_h_61 (vc_h_52.mpr (Or.inl h)),
            fun h => vc_h_61 (vc_h_52.mpr (Or.inr (Or.inl h))),
            fun h => vc_h_61 (vc_h_52.mpr (Or.inr (Or.inr h)))⟩
  have hx23 : x_23 = true := Classical.byContradiction fun h => hnot53.1 (vc_h_26.mpr h)
  have hlt_x4 : 16 * x_0 + x_60 < 16 * (x_58 + 1) := by
    have h := vc_h_25.mp hx23; simp [vc_h_55, hx4] at h; omega
  have hx25 : ¬ (x_25 = true) := fun h => by have := vc_h_27.mp h; omega
  have hx61 : x_61 = (16 * x_0 + x_60) / 16 := by simp [hx25] at vc_h_7; omega
  have hx29 : x_29 = true := vc_h_31.mpr (by omega)
  have hx26 : x_26 = true := vc_h_28.mpr (by omega)
  have hx62 : x_62 = 16 * x_0 + x_60 - 16 * x_61 + 1 := by omega
  have hx64 : x_64 = (16 * x_0 + x_60 - 16 * x_61) / 2 := by omega
  clear vc_h_0 vc_h_1 vc_h_2 vc_h_3 vc_h_4 vc_h_5 vc_h_6 vc_h_7 vc_h_8 vc_h_10 vc_h_11 vc_h_15 vc_h_16 vc_h_18 vc_h_19 vc_h_20 vc_h_21 vc_h_22 vc_h_23 vc_h_24 vc_h_25
  have hcase61 : x_61 = 0 ∨ 1 ≤ x_61 := by omega
  rcases hcase61 with h61z | h61p
  · have hx33 : ¬ (x_33 = true) := fun h => by have := vc_h_35.mp h; omega
    have hx34 : ¬ (x_34 = true) := fun h => by have := vc_h_36.mp h; omega
    have hx63 : x_63 = 0 := by simp [hx33, hx34] at vc_h_9; exact vc_h_9
    have hx35 : ¬ (x_35 = true) := fun h => by have := vc_h_37.mp h; omega
    by_cases hpar : (16 * x_0 + x_60 - 16 * x_61) % 2 = 0
    · have hx27 : ¬ (x_27 = true) := fun h => by have := vc_h_29.mp h; omega
      have hx28 : x_28 = true := vc_h_30.mpr (by simp [hx27]; omega)
      have hx30 : x_30 = true := vc_h_32.mpr (by simp [hx27, hx29]; omega)
      have hx31 : x_31 = true := vc_h_33.mpr (by simp [hx27]; omega)
      have hx32 : x_32 = true := vc_h_34.mpr (by simp [hx27, hx29]; omega)
      have hx36 : x_36 = true := vc_h_38.mpr (by simp [hx27, hx29, hx35, hx63]; omega)
      exact hnot53.2.1 (vc_h_42.mpr ⟨hx13, hx14, hx26, hx28, hx30, vc_h_55, hx29, hx31, hx32, vc_h_41.mpr (Or.inl hx36)⟩)
    · by_cases hx43 : x_43 = true
      · have hx44 : x_44 = true := vc_h_44.mpr (by simp [hx43])
        have hx45 : x_45 = true := vc_h_45.mpr (by simp [hx43, hx29])
        have hx46 : x_46 = true := vc_h_46.mpr (by simp [hx43])
        have hx47 : x_47 = true := vc_h_47.mpr (by have := vc_h_43.mp hx43; simp [hx43, hx29]; omega)
        have hx48 : x_48 = true := vc_h_48.mpr (by have := vc_h_43.mp hx43; simp [hx43, hx29, hx35, hx63]; omega)
        exact hnot53.2.2 (vc_h_51.mpr ⟨hx13, hx14, hx26, hx44, hx45, vc_h_55, hx29, hx46, hx47, vc_h_50.mpr (Or.inl hx48)⟩)
      · have hx44 : x_44 = true := vc_h_44.mpr (by simp [hx43]; omega)
        have hx45 : x_45 = true := vc_h_45.mpr (by simp [hx43, hx29]; omega)
        have hx46 : x_46 = true := vc_h_46.mpr (by simp [hx43]; omega)
        have hx47 : x_47 = true := vc_h_47.mpr (by simp [hx43, hx29]; omega)
        have hx48 : x_48 = true := vc_h_48.mpr (by simp [hx43, hx29, hx35, hx63]; omega)
        exact hnot53.2.2 (vc_h_51.mpr ⟨hx13, hx14, hx26, hx44, hx45, vc_h_55, hx29, hx46, hx47, vc_h_50.mpr (Or.inl hx48)⟩)
  · have hx33 : x_33 = true := vc_h_35.mpr (by omega)
    have hx34 : x_34 = true := vc_h_36.mpr (by omega)
    have hx63 : x_63 = 16 * x_61 - 1 := by simp [hx33, hx34] at vc_h_9; omega
    have hx35 : x_35 = true := vc_h_37.mpr (by omega)
    by_cases hpar : (16 * x_0 + x_60 - 16 * x_61) % 2 = 0
    · by_cases hx27 : x_27 = true
      · have hr0 : 16 * x_0 + x_60 - 16 * x_61 = 0 := by have := vc_h_29.mp hx27; omega
        have hx28 : x_28 = true := vc_h_30.mpr (by simp [hx27])
        have hx30 : x_30 = true := vc_h_32.mpr (by simp [hx27, hx29])
        have hx31 : x_31 = true := vc_h_33.mpr (by simp [hx27])
        have hx32 : x_32 = true := vc_h_34.mpr (by simp [hx27, hx29]; omega)
        have hx36 : x_36 = true := vc_h_38.mpr (by simp [hx27, hx29, hx35, hx63]; omega)
        exact hnot53.2.1 (vc_h_42.mpr ⟨hx13, hx14, hx26, hx28, hx30, vc_h_55, hx29, hx31, hx32, vc_h_41.mpr (Or.inl hx36)⟩)
      · have hx28 : x_28 = true := vc_h_30.mpr (by simp [hx27]; omega)
        have hx30 : x_30 = true := vc_h_32.mpr (by simp [hx27, hx29]; omega)
        have hx31 : x_31 = true := vc_h_33.mpr (by simp [hx27]; omega)
        have hx32 : x_32 = true := vc_h_34.mpr (by simp [hx27, hx29]; omega)
        have hx36 : x_36 = true := vc_h_38.mpr (by simp [hx27, hx29, hx35, hx63]; omega)
        exact hnot53.2.1 (vc_h_42.mpr ⟨hx13, hx14, hx26, hx28, hx30, vc_h_55, hx29, hx31, hx32, vc_h_41.mpr (Or.inl hx36)⟩)
    · by_cases hx43 : x_43 = true
      · have hx44 : x_44 = true := vc_h_44.mpr (by simp [hx43])
        have hx45 : x_45 = true := vc_h_45.mpr (by simp [hx43, hx29])
        have hx46 : x_46 = true := vc_h_46.mpr (by simp [hx43])
        have hx47 : x_47 = true := vc_h_47.mpr (by have := vc_h_43.mp hx43; simp [hx43, hx29]; omega)
        have hx48 : x_48 = true := vc_h_48.mpr (by have := vc_h_43.mp hx43; simp [hx43, hx29, hx35, hx63]; omega)
        exact hnot53.2.2 (vc_h_51.mpr ⟨hx13, hx14, hx26, hx44, hx45, vc_h_55, hx29, hx46, hx47, vc_h_50.mpr (Or.inl hx48)⟩)
      · have hx44 : x_44 = true := vc_h_44.mpr (by simp [hx43]; omega)
        have hx45 : x_45 = true := vc_h_45.mpr (by simp [hx43, hx29]; omega)
        have hx46 : x_46 = true := vc_h_46.mpr (by simp [hx43]; omega)
        have hx47 : x_47 = true := vc_h_47.mpr (by simp [hx43, hx29]; omega)
        have hx48 : x_48 = true := vc_h_48.mpr (by simp [hx43, hx29, hx35, hx63]; omega)
        exact hnot53.2.2 (vc_h_51.mpr ⟨hx13, hx14, hx26, hx44, hx45, vc_h_55, hx29, hx46, hx47, vc_h_50.mpr (Or.inl hx48)⟩)

private theorem core_vc_96 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (x_74 : Int) (vc_h_0 : (x_58 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_59 = ((if (x_58 < (0 : Int)) then (x_58 + (4294967296 : Int)) else x_58) / (256 : Int)))) (vc_h_2 : (x_60 = (if ((x_59 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (32 : Int)) - (4294967296 : Int)) else (x_59 * (32 : Int))))) (vc_h_3 : (x_61 = (if ((x_60 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_60 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_60 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_62 = ((((x_61 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_63 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_64 = ((x_63 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (1 : Int)) else ((2 : Int) * x_1))))) (vc_h_7 : (x_65 = (x_64 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_66 = (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_9 : (x_67 = (if (((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int)))) ≥ (2147483648 : Int)) then (((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int)))) - (4294967296 : Int)) else ((x_66 * (2 : Int)) - ((4 : Int) * ((x_66 * (2 : Int)) / (4 : Int))))))) (vc_h_10 : (x_68 = (if ((x_67 + (1 : Int)) < (0 : Int)) then ((x_67 + (1 : Int)) + (4294967296 : Int)) else (x_67 + (1 : Int))))) (vc_h_11 : (x_69 = (if (x_25 = true) then ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) else (0 : Int)))) (vc_h_12 : (x_70 = ((-16 : Int) * (if (x_37 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_13 : (x_71 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_70)) then ((((16 : Int) * x_0) + ((2 : Int) * x_1)) + x_70) else (0 : Int)))) (vc_h_14 : (x_72 = (((((2 : Int) * x_71) + (1 : Int)) * (2 : Int)) - ((4 : Int) * (((((2 : Int) * x_71) + (1 : Int)) * (2 : Int)) / (4 : Int)))))) (vc_h_15 : (x_73 = (if (x_72 ≥ (2147483648 : Int)) then (x_72 - (4294967296 : Int)) else x_72))) (vc_h_16 : (x_74 = (if ((x_73 + (1 : Int)) < (0 : Int)) then ((x_73 + (1 : Int)) + (4294967296 : Int)) else (x_73 + (1 : Int))))) (vc_h_17 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_18 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_19 : ((x_8 = true) ↔ (x_0 < (x_62 + (1 : Int))))) (vc_h_20 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_21 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_22 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_23 : ((x_14 = true) ↔ ((0 : Int) < (x_62 + (1 : Int))))) (vc_h_24 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_62 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_25 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_62 + (1 : Int))))) (vc_h_26 : ((x_17 = true) ↔ ((f_0 (x_62 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_62 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_27 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_28 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_29 : ((x_20 = true) ↔ (((x_63 - (1 : Int)) - ((2 : Int) * ((x_63 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_30 : ((x_21 = true) ↔ ((x_64 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_31 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_32 : ((x_23 = true) ↔ ((x_64 + (1 : Int)) ≤ (0 : Int)))) (vc_h_33 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_34 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))))) (vc_h_35 : ((x_26 = true) ↔ (x_66 < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_36 : ((x_27 = true) ↔ (x_66 < (32 : Int)))) (vc_h_37 : ((x_28 = true) ↔ ((((if (((8 : Int) * (x_68 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_68 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_68 % (4 : Int)))) + (204800 : Int)) + (32 : Int)) = (204856 : Int)))) (vc_h_38 : ((x_29 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then (x_66 / (2 : Int)) else (0 : Int))) = (x_64 + (1 : Int))))) (vc_h_39 : ((x_30 = true) ↔ (((x_69 - (1 : Int)) - ((2 : Int) * ((x_69 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_40 : ((x_32 = true) ↔ ((0 : Int) < (x_66 - ((2 : Int) * (x_66 / (2 : Int))))))) (vc_h_41 : ((x_35 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) < ((if (x_25 = true) then ((x_69 - (1 : Int)) + (if (x_30 = true) then (if (x_31 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_65 + (1 : Int))) then (x_65 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int)) else ((x_66 / (2 : Int)) + (if (x_32 = true) then (1 : Int) else (0 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_42 : ((x_37 = true) ↔ ((((16 : Int) * x_0) + ((2 : Int) * x_1)) ≤ (0 : Int)))) (vc_h_43 : ((x_38 = true) ↔ ((if (x_37 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int))) < (x_62 + (1 : Int))))) (vc_h_44 : ((x_39 = true) ↔ ((0 : Int) ≤ (if (x_37 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))))) (vc_h_45 : ((x_40 = true) ↔ ((((2 : Int) * x_71) + (1 : Int)) < (if (x_39 = true) then (32 : Int) else (0 : Int))))) (vc_h_46 : ((x_41 = true) ↔ ((((2 : Int) * x_71) + (1 : Int)) < (32 : Int)))) (vc_h_47 : ((x_42 = true) ↔ (((if (((8 : Int) * (x_74 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_74 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_74 % (4 : Int)))) + (204800 : Int)) = (204824 : Int)))) (vc_h_48 : ((x_43 = true) ↔ (((((128 : Int) * (if (x_37 = true) then (0 : Int) else ((((16 : Int) * x_0) + ((2 : Int) * x_1)) / (16 : Int)))) + (1 : Int)) + (if (x_39 = true) then ((((((((2 : Int) * x_71) + (1 : Int)) + (((2 : Int) * x_71) + (1 : Int))) + (((2 : Int) * x_71) + (1 : Int))) + (((2 : Int) * x_71) + (1 : Int))) + (if (x_41 = true) then (1 : Int) else (0 : Int))) + (if (x_41 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < ((((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_64 + (1 : Int)) / (16 : Int)))) + (1 : Int)) + (if (x_25 = true) then (((((((x_66 + x_66) + x_66) + x_66) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_49 : ((x_44 = true) ↔ ((x_38 = true) ∧ (x_40 = true) ∧ (x_7 = true) ∧ (x_39 = true) ∧ (x_41 = true) ∧ (x_42 = true) ∧ (x_43 = true)))) (vc_h_50 : ((x_55 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true)))) (vc_h_51 : ((x_56 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_29 = true) ∧ (x_55 = true)))) (vc_h_52 : ((x_57 = true) ↔ ((x_22 = true) ∨ (x_56 = true)))) (vc_h_53 : (x_5 = true)) (vc_h_54 : (x_6 = true)) (vc_h_55 : (x_7 = true)) (vc_h_56 : (x_8 = true)) (vc_h_57 : (x_10 = true)) (vc_h_58 : (x_13 = true)) (vc_h_59 : (x_15 = true)) (vc_h_60 : (x_17 = true)) (vc_h_61 : (¬ (x_57 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_97 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) (x_99 : Bool) (x_100 : Bool) (x_101 : Bool) (x_102 : Bool) (x_103 : Bool) (x_104 : Bool) (x_105 : Bool) (x_106 : Bool) (x_107 : Bool) (x_108 : Bool) (x_109 : Bool) (x_110 : Bool) (x_111 : Bool) (x_112 : Bool) (x_113 : Bool) (x_114 : Bool) (x_115 : Bool) (x_116 : Bool) (x_117 : Bool) (x_118 : Bool) (x_119 : Bool) (x_120 : Bool) (x_121 : Bool) (x_122 : Bool) (x_123 : Bool) (x_124 : Bool) (x_125 : Bool) (x_126 : Bool) (x_127 : Bool) (x_128 : Bool) (x_129 : Bool) (x_130 : Bool) (x_131 : Bool) (x_132 : Bool) (x_133 : Bool) (x_134 : Bool) (x_135 : Bool) (x_136 : Bool) (x_137 : Bool) (x_138 : Bool) (x_139 : Bool) (x_140 : Bool) (x_141 : Bool) (x_142 : Bool) (x_143 : Bool) (x_144 : Bool) (x_145 : Bool) (x_146 : Bool) (x_147 : Bool) (x_148 : Bool) (x_149 : Bool) (x_150 : Bool) (x_151 : Bool) (x_152 : Bool) (x_153 : Bool) (x_154 : Bool) (x_155 : Bool) (x_156 : Bool) (x_157 : Bool) (x_158 : Bool) (x_159 : Bool) (x_160 : Bool) (x_161 : Bool) (x_162 : Bool) (x_163 : Bool) (x_164 : Bool) (x_165 : Bool) (x_166 : Bool) (x_167 : Bool) (x_168 : Bool) (x_169 : Bool) (x_170 : Bool) (x_171 : Bool) (x_172 : Bool) (x_173 : Bool) (x_174 : Bool) (x_175 : Bool) (x_176 : Bool) (x_177 : Bool) (x_178 : Bool) (x_179 : Bool) (x_180 : Bool) (x_181 : Bool) (x_182 : Bool) (x_183 : Bool) (x_184 : Bool) (x_185 : Bool) (x_186 : Bool) (x_187 : Bool) (x_188 : Bool) (x_189 : Bool) (x_190 : Bool) (x_191 : Bool) (x_192 : Bool) (x_193 : Bool) (x_194 : Bool) (x_195 : Bool) (x_196 : Int) (x_197 : Int) (x_198 : Int) (x_199 : Int) (x_200 : Int) (x_201 : Int) (x_202 : Int) (x_203 : Int) (x_204 : Int) (x_205 : Int) (x_206 : Int) (x_207 : Int) (x_208 : Int) (x_209 : Int) (x_210 : Int) (x_211 : Int) (x_212 : Int) (x_213 : Int) (x_214 : Int) (x_215 : Int) (x_216 : Int) (x_217 : Int) (x_218 : Int) (vc_h_0 : (x_196 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_197 = ((if (x_196 < (0 : Int)) then (x_196 + (4294967296 : Int)) else x_196) / (256 : Int)))) (vc_h_2 : (x_198 = (if ((x_197 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_197 * (32 : Int)) - (4294967296 : Int)) else (x_197 * (32 : Int))))) (vc_h_3 : (x_199 = (if ((x_198 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_198 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_198 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_200 = ((((x_199 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_201 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_202 = (if (x_20 = true) then (if (x_21 = true) then ((x_1 - (1 : Int)) / (2 : Int)) else (0 : Int)) else ((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int)))))) (vc_h_7 : (x_203 = (if (x_25 = true) then (0 : Int) else ((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) / (16 : Int))))) (vc_h_8 : (x_204 = (((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) - ((16 : Int) * x_203)) + (1 : Int)))) (vc_h_9 : (x_205 = ((((129 : Int) * x_0) + (1 : Int)) + ((((x_1 + x_1) + x_1) + x_1) + (x_1 / (32 : Int)))))) (vc_h_10 : (x_206 = ((x_205 - (1 : Int)) - ((129 : Int) * (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int))))))) (vc_h_11 : (x_207 = ((((32 : Int) * (if (x_36 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (31 : Int)) - ((2 : Int) * ((((32 : Int) * (if (x_36 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (31 : Int)) / (2 : Int)))))) (vc_h_12 : (x_208 = ((if (x_42 = true) then (15 : Int) else (0 : Int)) + (if (x_43 = true) then ((16 : Int) * (x_203 - (1 : Int))) else (0 : Int))))) (vc_h_13 : (x_209 = ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) / (128 : Int)))) (vc_h_14 : (x_210 = ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) - ((128 : Int) * (if (x_67 = true) then (0 : Int) else x_209))))) (vc_h_15 : (x_211 = ((if (x_68 = true) then (0 : Int) else (x_210 / (4 : Int))) - ((2 : Int) * ((if (x_68 = true) then (0 : Int) else (x_210 / (4 : Int))) / (2 : Int)))))) (vc_h_16 : (x_212 = (((((128 : Int) * x_0) + (1 : Int)) + (((x_1 + x_1) + x_1) + x_1)) - (1 : Int)))) (vc_h_17 : (x_213 = ((x_212 - ((128 : Int) * (if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int))))) / (4 : Int)))) (vc_h_18 : (x_214 = (if (x_44 = true) then (((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int))))))) (vc_h_19 : (x_215 = ((if (x_81 = true) then (0 : Int) else x_213) - ((2 : Int) * ((if (x_81 = true) then (0 : Int) else x_213) / (2 : Int)))))) (vc_h_20 : (x_216 = ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_206 + (2 : Int)) / (4 : Int)))) / (2 : Int)))) (vc_h_21 : (x_217 = (((16 : Int) * (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int)))) + (if (x_38 = true) then x_216 else (0 : Int))))) (vc_h_22 : (x_218 = (((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) - ((16 : Int) * x_203)) / (2 : Int)))) (vc_h_23 : ((0 : Int) ≤ x_5)) (vc_h_24 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_25 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_26 : ((x_9 = true) ↔ (x_0 < (x_200 + (1 : Int))))) (vc_h_27 : ((x_10 = true) ↔ (x_1 < (32 : Int)))) (vc_h_28 : ((x_11 = true) ↔ (((if ((x_201 * (8 : Int)) ≥ (2147483648 : Int)) then ((x_201 * (8 : Int)) - (4294967296 : Int)) else (x_201 * (8 : Int))) + (204800 : Int)) = (204816 : Int)))) (vc_h_29 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_30 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_31 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_32 : ((x_16 = true) ↔ ((0 : Int) < (x_200 + (1 : Int))))) (vc_h_33 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_200 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_34 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_200 + (1 : Int))))) (vc_h_35 : ((x_19 = true) ↔ ((f_0 (x_200 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_200 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_36 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_37 : ((x_22 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_38 : ((x_23 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_39 : ((x_24 = true) ↔ (¬ (x_23 = true)))) (vc_h_40 : ((x_25 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) ≤ (0 : Int)))) (vc_h_41 : ((x_26 = true) ↔ (x_203 < (x_200 + (1 : Int))))) (vc_h_42 : ((x_27 = true) ↔ (((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) - ((16 : Int) * x_203)) ≤ (0 : Int)))) (vc_h_43 : ((x_28 = true) ↔ ((0 : Int) ≤ (if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int)))))) (vc_h_44 : ((x_29 = true) ↔ ((0 : Int) ≤ x_203))) (vc_h_45 : ((x_30 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int))) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_46 : ((x_31 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int))) < (8 : Int)))) (vc_h_47 : ((x_32 = true) ↔ ((((16 : Int) * x_203) + (if (x_29 = true) then ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int)))) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int))))) (vc_h_48 : ((x_34 = true) ↔ ((x_205 - (1 : Int)) ≤ (0 : Int)))) (vc_h_49 : ((x_35 = true) ↔ ((if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int))) < (x_200 + (1 : Int))))) (vc_h_50 : ((x_36 = true) ↔ ((x_206 - (128 : Int)) ≤ (0 : Int)))) (vc_h_51 : ((x_37 = true) ↔ ((0 : Int) ≤ (((32 : Int) * (if (x_36 = true) then (0 : Int) else (x_206 / (129 : Int)))) + (31 : Int))))) (vc_h_52 : ((x_38 = true) ↔ ((0 : Int) ≤ (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int)))))) (vc_h_53 : ((x_39 = true) ↔ (x_207 = (1 : Int)))) (vc_h_54 : ((x_40 = true) ↔ ((x_37 = true) ∧ (x_39 = true)))) (vc_h_55 : ((x_41 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int))) = (0 : Int)))) (vc_h_56 : ((x_42 = true) ↔ ((0 : Int) < x_203))) (vc_h_57 : ((x_43 = true) ↔ ((1 : Int) ≤ x_203))) (vc_h_58 : ((x_44 = true) ↔ (((x_208 - (1 : Int)) - ((2 : Int) * ((x_208 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_59 : ((x_46 = true) ↔ ((x_206 - (3 : Int)) ≤ (0 : Int)))) (vc_h_60 : ((x_47 = true) ↔ ((124 : Int) < (x_206 - (3 : Int))))) (vc_h_61 : ((x_48 = true) ↔ ((0 : Int) ≤ (if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int))))))) (vc_h_62 : ((x_49 = true) ↔ ((if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int)))) < (if (x_38 = true) then (32 : Int) else (0 : Int))))) (vc_h_63 : ((x_50 = true) ↔ ((if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int)))) < (32 : Int)))) (vc_h_64 : ((x_52 = true) ↔ ((x_206 - (2 : Int)) ≤ (0 : Int)))) (vc_h_65 : ((x_54 = true) ↔ ((x_206 - (1 : Int)) ≤ (0 : Int)))) (vc_h_66 : ((x_55 = true) ↔ ((124 : Int) < (x_206 - (1 : Int))))) (vc_h_67 : ((x_56 = true) ↔ ((0 : Int) ≤ (if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_206 + (2 : Int)) / (4 : Int))))))) (vc_h_68 : ((x_57 = true) ↔ ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_206 + (2 : Int)) / (4 : Int)))) < (if (x_38 = true) then (32 : Int) else (0 : Int))))) (vc_h_69 : ((x_58 = true) ↔ ((if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_206 + (2 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_70 : ((x_60 = true) ↔ (x_206 ≤ (0 : Int)))) (vc_h_71 : ((x_61 = true) ↔ ((124 : Int) < x_206))) (vc_h_72 : ((x_62 = true) ↔ ((0 : Int) ≤ (if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_206 + (3 : Int)) / (4 : Int))))))) (vc_h_73 : ((x_63 = true) ↔ ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_206 + (3 : Int)) / (4 : Int)))) < (if (x_38 = true) then (32 : Int) else (0 : Int))))) (vc_h_74 : ((x_64 = true) ↔ ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_206 + (3 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_75 : ((x_67 = true) ↔ ((((128 : Int) * x_0) + (((x_1 + x_1) + x_1) + x_1)) ≤ (0 : Int)))) (vc_h_76 : ((x_68 = true) ↔ ((x_210 - (3 : Int)) ≤ (0 : Int)))) (vc_h_77 : ((x_69 = true) ↔ ((0 : Int) ≤ (if (x_68 = true) then (0 : Int) else (x_210 / (4 : Int)))))) (vc_h_78 : ((x_70 = true) ↔ ((0 : Int) ≤ (if (x_67 = true) then (0 : Int) else x_209)))) (vc_h_79 : ((x_71 = true) ↔ (x_211 = (1 : Int)))) (vc_h_80 : ((x_72 = true) ↔ ((x_69 = true) ∧ (x_71 = true)))) (vc_h_81 : ((x_74 = true) ↔ ((x_210 - (2 : Int)) ≤ (0 : Int)))) (vc_h_82 : ((x_77 = true) ↔ (x_210 ≤ (0 : Int)))) (vc_h_83 : ((x_79 = true) ↔ (x_212 ≤ (0 : Int)))) (vc_h_84 : ((x_80 = true) ↔ ((if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int))) < (x_200 + (1 : Int))))) (vc_h_85 : ((x_81 = true) ↔ (((x_212 - ((128 : Int) * (if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int))))) - (3 : Int)) ≤ (0 : Int)))) (vc_h_86 : ((x_82 = true) ↔ ((0 : Int) ≤ (if (x_81 = true) then (0 : Int) else x_213)))) (vc_h_87 : ((x_83 = true) ↔ ((0 : Int) ≤ (if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int)))))) (vc_h_88 : ((x_84 = true) ↔ ((if (x_81 = true) then (0 : Int) else x_213) < (if (x_83 = true) then (32 : Int) else (0 : Int))))) (vc_h_89 : ((x_85 = true) ↔ ((if (x_81 = true) then (0 : Int) else x_213) < (32 : Int)))) (vc_h_90 : ((x_89 = true) ↔ ((x_212 - ((128 : Int) * (if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int))))) ≤ (0 : Int)))) (vc_h_91 : ((x_91 = true) ↔ ((0 : Int) < x_207))) (vc_h_92 : ((x_92 = true) ↔ (x_207 = (0 : Int)))) (vc_h_93 : ((x_93 = true) ↔ ((x_37 = true) ∧ (x_92 = true)))) (vc_h_94 : ((x_95 = true) ↔ ((0 : Int) < ((if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int)))) - ((2 : Int) * ((if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int)))) / (2 : Int))))))) (vc_h_95 : ((x_96 = true) ↔ ((((16 : Int) * (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int)))) + (if (x_38 = true) then (((if (x_46 = true) then (0 : Int) else (if (x_47 = true) then (32 : Int) else (x_206 / (4 : Int)))) / (2 : Int)) + (if (x_95 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < ((if (x_29 = true) then ((x_208 - (1 : Int)) + x_214) else (0 : Int)) + (1 : Int))))) (vc_h_96 : ((x_97 = true) ↔ ((x_35 = true) ∧ (x_48 = true) ∧ (x_49 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_50 = true) ∧ (x_96 = true)))) (vc_h_97 : ((x_102 = true) ↔ ((0 : Int) < x_211))) (vc_h_98 : ((x_103 = true) ↔ (x_211 = (0 : Int)))) (vc_h_99 : ((x_104 = true) ↔ ((x_69 = true) ∧ (x_103 = true)))) (vc_h_100 : ((x_109 = true) ↔ ((0 : Int) < x_215))) (vc_h_101 : ((x_118 = true) ↔ (x_215 = (0 : Int)))) (vc_h_102 : ((x_119 = true) ↔ ((x_82 = true) ∧ (x_118 = true)))) (vc_h_103 : ((x_125 = true) ↔ (x_217 < ((if (x_29 = true) then ((x_208 - (1 : Int)) + x_214) else (0 : Int)) + (1 : Int))))) (vc_h_104 : ((x_126 = true) ↔ ((x_35 = true) ∧ (x_56 = true) ∧ (x_57 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_58 = true) ∧ (x_125 = true)))) (vc_h_105 : ((x_127 = true) ↔ ((((16 : Int) * (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int)))) + (if (x_38 = true) then ((if (x_60 = true) then (0 : Int) else (if (x_61 = true) then (32 : Int) else ((x_206 + (3 : Int)) / (4 : Int)))) / (2 : Int)) else (0 : Int))) < ((if (x_29 = true) then ((x_208 - (1 : Int)) + x_214) else (0 : Int)) + (1 : Int))))) (vc_h_106 : ((x_128 = true) ↔ ((x_35 = true) ∧ (x_62 = true) ∧ (x_63 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_64 = true) ∧ (x_127 = true)))) (vc_h_107 : ((x_137 = true) ↔ ((x_33 = true) ∨ (x_45 = true) ∨ (x_51 = true) ∨ (x_53 = true) ∨ (x_59 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_73 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_78 = true) ∨ (x_86 = true) ∨ (x_87 = true) ∨ (x_88 = true) ∨ (x_90 = true) ∨ (x_94 = true) ∨ (x_97 = true) ∨ (x_98 = true) ∨ (x_99 = true) ∨ (x_100 = true) ∨ (x_101 = true) ∨ (x_105 = true) ∨ (x_106 = true) ∨ (x_107 = true) ∨ (x_108 = true) ∨ (x_110 = true) ∨ (x_111 = true) ∨ (x_112 = true) ∨ (x_113 = true) ∨ (x_114 = true) ∨ (x_115 = true) ∨ (x_116 = true) ∨ (x_117 = true) ∨ (x_120 = true) ∨ (x_121 = true) ∨ (x_122 = true) ∨ (x_123 = true) ∨ (x_124 = true) ∨ (x_126 = true) ∨ (x_128 = true) ∨ (x_129 = true) ∨ (x_130 = true) ∨ (x_131 = true) ∨ (x_132 = true) ∨ (x_133 = true) ∨ (x_134 = true) ∨ (x_135 = true) ∨ (x_136 = true)))) (vc_h_108 : ((x_138 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_137 = true)))) (vc_h_109 : ((x_139 = true) ↔ ((((((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int)) - ((16 : Int) * x_203)) - (1 : Int)) ≤ (0 : Int)))) (vc_h_110 : ((x_140 = true) ↔ ((0 : Int) ≤ (if (x_139 = true) then (0 : Int) else x_218)))) (vc_h_111 : ((x_141 = true) ↔ ((if (x_139 = true) then (0 : Int) else x_218) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_112 : ((x_142 = true) ↔ ((if (x_139 = true) then (0 : Int) else x_218) < (8 : Int)))) (vc_h_113 : ((x_143 = true) ↔ ((((16 : Int) * x_203) + (if (x_29 = true) then (((2 : Int) * (if (x_139 = true) then (0 : Int) else x_218)) + (1 : Int)) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int))))) (vc_h_114 : ((x_154 = true) ↔ ((((16 : Int) * (if (x_79 = true) then (0 : Int) else (x_212 / (128 : Int)))) + (if (x_83 = true) then ((if (x_81 = true) then (0 : Int) else x_213) / (2 : Int)) else (0 : Int))) < ((if (x_29 = true) then ((x_208 - (1 : Int)) + (if (x_44 = true) then (((2 : Int) * (if (x_139 = true) then (0 : Int) else x_218)) + (1 : Int)) else ((2 : Int) * (if (x_139 = true) then (0 : Int) else x_218)))) else (0 : Int)) + (1 : Int))))) (vc_h_115 : ((x_155 = true) ↔ ((x_80 = true) ∧ (x_82 = true) ∧ (x_84 = true) ∧ (x_8 = true) ∧ (x_83 = true) ∧ (x_85 = true) ∧ (x_154 = true)))) (vc_h_116 : ((x_182 = true) ↔ (x_217 < ((if (x_29 = true) then ((x_208 - (1 : Int)) + (if (x_44 = true) then (((2 : Int) * (if (x_139 = true) then (0 : Int) else x_218)) + (2 : Int)) else (((2 : Int) * (if (x_139 = true) then (0 : Int) else x_218)) + (1 : Int)))) else (0 : Int)) + (1 : Int))))) (vc_h_117 : ((x_183 = true) ↔ ((x_35 = true) ∧ (x_56 = true) ∧ (x_57 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_58 = true) ∧ (x_182 = true)))) (vc_h_118 : ((x_193 = true) ↔ ((x_33 = true) ∨ (x_144 = true) ∨ (x_145 = true) ∨ (x_146 = true) ∨ (x_147 = true) ∨ (x_148 = true) ∨ (x_149 = true) ∨ (x_150 = true) ∨ (x_151 = true) ∨ (x_152 = true) ∨ (x_153 = true) ∨ (x_155 = true) ∨ (x_156 = true) ∨ (x_157 = true) ∨ (x_158 = true) ∨ (x_159 = true) ∨ (x_160 = true) ∨ (x_161 = true) ∨ (x_162 = true) ∨ (x_163 = true) ∨ (x_164 = true) ∨ (x_165 = true) ∨ (x_166 = true) ∨ (x_167 = true) ∨ (x_168 = true) ∨ (x_169 = true) ∨ (x_170 = true) ∨ (x_171 = true) ∨ (x_172 = true) ∨ (x_173 = true) ∨ (x_174 = true) ∨ (x_175 = true) ∨ (x_176 = true) ∨ (x_177 = true) ∨ (x_178 = true) ∨ (x_179 = true) ∨ (x_180 = true) ∨ (x_181 = true) ∨ (x_183 = true) ∨ (x_184 = true) ∨ (x_185 = true) ∨ (x_186 = true) ∨ (x_187 = true) ∨ (x_188 = true) ∨ (x_189 = true) ∨ (x_190 = true) ∨ (x_191 = true) ∨ (x_192 = true)))) (vc_h_119 : ((x_194 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_140 = true) ∧ (x_141 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_142 = true) ∧ (x_143 = true) ∧ (x_193 = true)))) (vc_h_120 : ((x_195 = true) ↔ ((x_24 = true) ∨ (x_138 = true) ∨ (x_194 = true)))) (vc_h_121 : (x_6 = true)) (vc_h_122 : (x_7 = true)) (vc_h_123 : (x_8 = true)) (vc_h_124 : (x_9 = true)) (vc_h_125 : (x_12 = true)) (vc_h_126 : (x_15 = true)) (vc_h_127 : (x_17 = true)) (vc_h_128 : (x_19 = true)) (vc_h_129 : (¬ (x_195 = true))) :
    False := by
  have h6 := vc_h_24.mp vc_h_121
  have h7 := vc_h_25.mp vc_h_122
  have h9 := vc_h_26.mp vc_h_124
  have h12 := vc_h_29.mp vc_h_125
  have h10 := vc_h_27.mp h12.2.2.1
  have h11 := vc_h_28.mp h12.2.2.2
  have h15 := vc_h_31.mp vc_h_126
  have h13 := h15.1
  have h14 := h15.2
  have hx1_odd : x_1 % 2 = 1 := by clear * - h7 h10 vc_h_5 h11; omega
  have h16 : x_16 = true := vc_h_32.mpr (by clear * - h6 h9; omega)
  have h18 : x_18 = true := vc_h_34.mpr (by clear * - h6 h9; omega)
  have hx4 : x_4 = 16 * (x_200 + 1) := by
    have h17 := vc_h_33.mp vc_h_127
    have h19 := vc_h_35.mp vc_h_128
    simp only [h16, h18, ite_true] at h17 h19
    clear * - h17 h19; omega
  have hn24 : ¬ (x_24 = true) := fun h => vc_h_129 (vc_h_120.mpr (Or.inl h))
  have hn138 : ¬ (x_138 = true) := fun h => vc_h_129 (vc_h_120.mpr (Or.inr (Or.inl h)))
  have hn194 : ¬ (x_194 = true) := fun h => vc_h_129 (vc_h_120.mpr (Or.inr (Or.inr h)))
  have hn20 : ¬ (x_20 = true) := fun h => by
    have h' := vc_h_36.mp h; clear * - h'; omega
  have h22 : x_22 = true := vc_h_37.mpr (by clear * - hx1_odd; omega)
  have hx202 : x_202 = x_1 / 2 + 1 := by
    have h := vc_h_6; simp only [eq_false hn20, h22, ite_true, ite_false] at h; exact h
  have h23 : ((((16 : Int) * x_0) - (1 : Int)) + x_202) + (1 : Int) < x_4 := by
    have h := vc_h_38.mp (Classical.byContradiction fun hn => hn24 (vc_h_39.mpr hn))
    simp only [vc_h_123, ite_true] at h; exact h
  have hn25 : ¬ (x_25 = true) := fun h => by
    have h' := vc_h_40.mp h; clear * - h6 h7 hx202 h'; omega
  have hx203 : x_203 = (16 * x_0 + x_1 / 2 + 1) / 16 := by
    have h := vc_h_7; simp only [eq_false hn25, ite_false] at h
    clear * - h hx202; omega
  have h26 : x_26 = true := vc_h_41.mpr (by clear * - h6 h7 hx202 hx203 hx4 h23; omega)
  have h29 : x_29 = true := vc_h_44.mpr (by clear * - h6 h7 hx203; omega)
  have hx204 : x_204 = (16 * x_0 + x_1 / 2 + 1) - 16 * x_203 + 1 := by
    clear * - vc_h_8 hx202; omega
  have hx205 : x_205 = 129 * x_0 + 4 * x_1 + 1 := by
    clear * - h7 h10 vc_h_9; omega
  have hn34 : ¬ (x_34 = true) := fun h => by
    have h' := vc_h_48.mp h; clear * - h6 h7 hx1_odd hx205 h'; omega
  have hq34 : (if (x_34 = true) then (0 : Int) else ((x_205 - (1 : Int)) / (129 : Int))) = x_0 := by
    simp only [eq_false hn34, ite_false]; clear * - h6 h7 h10 hx205; omega
  have h35 : x_35 = true := vc_h_49.mpr (by rw [hq34]; exact h9)
  have h38 : x_38 = true := vc_h_52.mpr (by rw [hq34]; exact h6)
  have hx206 : x_206 = 4 * x_1 := by
    have h := vc_h_10; rw [hq34] at h; clear * - h hx205; omega
  have hn54 : ¬ (x_54 = true) := fun h => by
    have h' := vc_h_65.mp h; clear * - h7 hx1_odd hx206 h'; omega
  have hn55 : ¬ (x_55 = true) := fun h => by
    have h' := vc_h_66.mp h; clear * - h7 h10 hx206 h'; omega
  have hu : (if (x_54 = true) then (0 : Int) else (if (x_55 = true) then (32 : Int) else ((x_206 + (2 : Int)) / (4 : Int)))) = x_1 := by
    simp only [eq_false hn54, eq_false hn55, ite_false]; clear * - hx206; omega
  have h56 : x_56 = true := vc_h_67.mpr (by rw [hu]; exact h7)
  have h57 : x_57 = true := vc_h_68.mpr (by rw [hu]; simp only [h38, ite_true]; exact h10)
  have h58 : x_58 = true := vc_h_69.mpr (by rw [hu]; exact h10)
  have hx216 : x_216 = x_1 / 2 := by
    have h := vc_h_20; rw [hu] at h; exact h
  have hx217 : x_217 = 16 * x_0 + x_1 / 2 := by
    have h := vc_h_21; rw [hq34] at h; simp only [h38, ite_true] at h
    clear * - h hx216; omega
  have h4243 : x_208 - (1 : Int) = 16 * x_203 - (if (x_44 = true) then 2 else 1) := by
    by_cases hq : x_203 = 0
    · have hn42 : ¬ (x_42 = true) := fun h => by have h' := vc_h_56.mp h; omega
      have hn43 : ¬ (x_43 = true) := fun h => by have h' := vc_h_57.mp h; omega
      have hx208 : x_208 = 0 := by have h := vc_h_12; simp only [eq_false hn42, eq_false hn43, ite_false] at h; exact h
      have hn44 : ¬ (x_44 = true) := fun h => by
        have h' := vc_h_58.mp h; rw [hx208] at h'; clear * - h'; omega
      simp only [eq_false hn44, ite_false, hx208, hq]; omega
    · have hqpos : 1 ≤ x_203 := by clear * - h6 h7 hx203 hq; omega
      have h42 : x_42 = true := vc_h_56.mpr (by omega)
      have h43 : x_43 = true := vc_h_57.mpr (by omega)
      have hx208 : x_208 = 15 + 16 * (x_203 - 1) := by
        have h := vc_h_12; simp only [h42, h43, ite_true] at h; exact h
      have h44 : x_44 = true := vc_h_58.mpr (by rw [hx208]; clear * - hqpos; omega)
      simp only [h44, ite_true, hx208]; clear * - hqpos; omega
  by_cases hr : ((16 * x_0 + x_1 / 2 + 1) - 16 * x_203) % 2 = 0
  · have hm : (if (x_27 = true) then (0 : Int) else (x_204 / (2 : Int))) = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_203) / 2 := by
      by_cases h27 : x_27 = true
      · have h27' := vc_h_42.mp h27; simp only [h27, ite_true]; clear * - hx202 hx203 h27'; omega
      · simp only [eq_false h27, ite_false]; clear * - hx203 hx204 hr; omega
    have h28 : x_28 = true := vc_h_43.mpr (by rw [hm]; clear * - hx203; omega)
    have h30 : x_30 = true := vc_h_45.mpr (by rw [hm]; simp only [h29, ite_true]; clear * - hx203; omega)
    have h31 : x_31 = true := vc_h_46.mpr (by rw [hm]; clear * - hx203; omega)
    have h32 : x_32 = true := vc_h_47.mpr (by
      simp only [h29, ite_true]; rw [hm]; clear * - hx202 hx203 hr; omega)
    have h125 : x_125 = true := vc_h_103.mpr (by
      simp only [h29, ite_true]
      have h14 := vc_h_18; rw [hm] at h14
      rw [hx217, h4243, h14]
      by_cases h44 : x_44 = true
      · simp only [h44, ite_true]; clear * - hx203 hr; omega
      · simp only [eq_false h44, ite_false]; clear * - hx203 hr; omega)
    have h126 : x_126 = true := vc_h_104.mpr ⟨h35, h56, h57, vc_h_123, h38, h58, h125⟩
    have h137 : x_137 = true := vc_h_107.mpr (by or_pick 38 h126)
    exact hn138 (vc_h_108.mpr ⟨h13, h14, h26, h28, h30, vc_h_123, h29, h31, h32, h137⟩)
  · have hx218 : x_218 = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_203) / 2 := by
      clear * - vc_h_22 hx202; omega
    have hm2 : (if (x_139 = true) then (0 : Int) else x_218) = x_218 := by
      by_cases h139 : x_139 = true
      · have h139' := vc_h_109.mp h139; simp only [h139, ite_true]; clear * - hx202 hx203 hx218 hr h139'; omega
      · simp only [eq_false h139, ite_false]
    have h140 : x_140 = true := vc_h_110.mpr (by rw [hm2]; clear * - hx203 hx218; omega)
    have h141 : x_141 = true := vc_h_111.mpr (by rw [hm2]; simp only [h29, ite_true]; clear * - hx203 hx218; omega)
    have h142 : x_142 = true := vc_h_112.mpr (by rw [hm2]; clear * - hx203 hx218; omega)
    have h143 : x_143 = true := vc_h_113.mpr (by
      simp only [h29, ite_true]; rw [hm2]; clear * - hx202 hx203 hx218 hr; omega)
    have h182 : x_182 = true := vc_h_116.mpr (by
      simp only [h29, ite_true]; rw [hm2, hx217, h4243]
      by_cases h44 : x_44 = true
      · simp only [h44, ite_true]; clear * - hx203 hx218 hr; omega
      · simp only [eq_false h44, ite_false]; clear * - hx203 hx218 hr; omega)
    have h183 : x_183 = true := vc_h_117.mpr ⟨h35, h56, h57, vc_h_123, h38, h58, h182⟩
    have h193 : x_193 = true := vc_h_118.mpr (by or_pick 38 h183)
    exact hn194 (vc_h_119.mpr ⟨h13, h14, h26, h140, h141, vc_h_123, h29, h142, h143, h193⟩)

private theorem core_vc_98 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (vc_h_0 : ((x_8 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_1 : ((x_12 = true) ↔ ((x_4 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_2 : ((x_13 = true) ↔ ((((16 : Int) * x_0) + (x_2 / (2 : Int))) = ((((16 : Int) * x_1) + (x_3 / (2 : Int))) - (1 : Int))))) (vc_h_3 : ((x_79 = true) ↔ (((((128 : Int) * x_0) + (1 : Int)) + (((((((x_2 + x_2) + x_2) + x_2) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (1 : Int) else (0 : Int)))) < ((((128 : Int) * x_1) + (1 : Int)) + (((((((x_3 + x_3) + x_3) + x_3) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))))) (vc_h_4 : ((x_82 = true) ↔ ((x_14 = true) ∨ (x_16 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_17 = true) ∨ (x_15 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true)))) (vc_h_5 : (x_8 = true)) (vc_h_6 : (x_12 = true)) (vc_h_7 : (x_13 = true)) (vc_h_8 : (¬ (x_82 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_99 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (x_73 : Int) (vc_h_0 : (x_57 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_58 = ((if (x_57 < (0 : Int)) then (x_57 + (4294967296 : Int)) else x_57) / (256 : Int)))) (vc_h_2 : (x_59 = (if ((x_58 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_58 * (32 : Int)) - (4294967296 : Int)) else (x_58 * (32 : Int))))) (vc_h_3 : (x_60 = (if ((x_59 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_59 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_59 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_61 = ((((x_60 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_62 = ((if (x_18 = true) then (15 : Int) else (0 : Int)) + (if (x_19 = true) then ((16 : Int) * (x_0 - (1 : Int))) else (0 : Int))))) (vc_h_6 : (x_63 = ((x_62 - (1 : Int)) + (if (x_20 = true) then (((2 : Int) * x_1) + (2 : Int)) else (((2 : Int) * x_1) + (1 : Int)))))) (vc_h_7 : (x_64 = (x_63 + ((-16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int))))))) (vc_h_8 : (x_65 = (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_9 : (x_66 = (if (((x_65 * (2 : Int)) - ((4 : Int) * ((x_65 * (2 : Int)) / (4 : Int)))) ≥ (2147483648 : Int)) then (((x_65 * (2 : Int)) - ((4 : Int) * ((x_65 * (2 : Int)) / (4 : Int)))) - (4294967296 : Int)) else ((x_65 * (2 : Int)) - ((4 : Int) * ((x_65 * (2 : Int)) / (4 : Int))))))) (vc_h_10 : (x_67 = (if ((x_66 + (1 : Int)) < (0 : Int)) then ((x_66 + (1 : Int)) + (4294967296 : Int)) else (x_66 + (1 : Int))))) (vc_h_11 : (x_68 = (if (x_25 = true) then ((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) else (0 : Int)))) (vc_h_12 : (x_69 = ((-16 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_13 : (x_70 = (if ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_69)) then ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) + x_69) else (0 : Int)))) (vc_h_14 : (x_71 = (((((2 : Int) * x_70) + (1 : Int)) * (2 : Int)) - ((4 : Int) * (((((2 : Int) * x_70) + (1 : Int)) * (2 : Int)) / (4 : Int)))))) (vc_h_15 : (x_72 = (if (x_71 ≥ (2147483648 : Int)) then (x_71 - (4294967296 : Int)) else x_71))) (vc_h_16 : (x_73 = (if ((x_72 + (1 : Int)) < (0 : Int)) then ((x_72 + (1 : Int)) + (4294967296 : Int)) else (x_72 + (1 : Int))))) (vc_h_17 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_18 : ((x_6 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_19 : ((x_8 = true) ↔ (x_0 < (x_61 + (1 : Int))))) (vc_h_20 : ((x_9 = true) ↔ (x_1 < (8 : Int)))) (vc_h_21 : ((x_10 = true) ↔ ((x_7 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_22 : ((x_13 = true) ↔ ((x_11 = true) ∧ (x_12 = true)))) (vc_h_23 : ((x_14 = true) ↔ ((0 : Int) < (x_61 + (1 : Int))))) (vc_h_24 : ((x_15 = true) ↔ (x_4 = ((f_0 (x_61 + (1 : Int))) + ((0 : Int) - (if (x_14 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_25 : ((x_16 = true) ↔ ((1 : Int) ≤ (x_61 + (1 : Int))))) (vc_h_26 : ((x_17 = true) ↔ ((f_0 (x_61 + (1 : Int))) = ((if (x_14 = true) then (15 : Int) else (0 : Int)) + (if (x_16 = true) then ((16 : Int) * ((x_61 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_27 : ((x_18 = true) ↔ ((0 : Int) < x_0))) (vc_h_28 : ((x_19 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_29 : ((x_20 = true) ↔ (((x_62 - (1 : Int)) - ((2 : Int) * ((x_62 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_30 : ((x_21 = true) ↔ ((x_63 + (1 : Int)) < (if (x_7 = true) then x_4 else (0 : Int))))) (vc_h_31 : ((x_22 = true) ↔ (¬ (x_21 = true)))) (vc_h_32 : ((x_23 = true) ↔ ((x_63 + (1 : Int)) ≤ (0 : Int)))) (vc_h_33 : ((x_24 = true) ↔ ((if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int))) < (x_61 + (1 : Int))))) (vc_h_34 : ((x_25 = true) ↔ ((0 : Int) ≤ (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))))) (vc_h_35 : ((x_26 = true) ↔ (x_65 < (if (x_25 = true) then (32 : Int) else (0 : Int))))) (vc_h_36 : ((x_27 = true) ↔ (x_65 < (32 : Int)))) (vc_h_37 : ((x_28 = true) ↔ ((((if (((8 : Int) * (x_67 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_67 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_67 % (4 : Int)))) + (204800 : Int)) + (32 : Int)) = (204856 : Int)))) (vc_h_38 : ((x_29 = true) ↔ ((((16 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then (x_65 / (2 : Int)) else (0 : Int))) = (x_63 + (1 : Int))))) (vc_h_39 : ((x_30 = true) ↔ (((x_68 - (1 : Int)) - ((2 : Int) * ((x_68 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_40 : ((x_32 = true) ↔ ((0 : Int) < (x_65 - ((2 : Int) * (x_65 / (2 : Int))))))) (vc_h_41 : ((x_35 = true) ↔ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) < ((if (x_25 = true) then ((x_68 - (1 : Int)) + (if (x_30 = true) then (if (x_31 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_64 + (1 : Int))) then (x_64 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int)) else ((x_65 / (2 : Int)) + (if (x_32 = true) then (1 : Int) else (0 : Int))))) else (0 : Int)) + (1 : Int))))) (vc_h_42 : ((x_37 = true) ↔ (((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int)) < (x_61 + (1 : Int))))) (vc_h_43 : ((x_38 = true) ↔ ((0 : Int) ≤ ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))))) (vc_h_44 : ((x_39 = true) ↔ ((((2 : Int) * x_70) + (1 : Int)) < (if (x_38 = true) then (32 : Int) else (0 : Int))))) (vc_h_45 : ((x_40 = true) ↔ ((((2 : Int) * x_70) + (1 : Int)) < (32 : Int)))) (vc_h_46 : ((x_41 = true) ↔ (((if (((8 : Int) * (x_73 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_73 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_73 % (4 : Int)))) + (204800 : Int)) = (204824 : Int)))) (vc_h_47 : ((x_46 = true) ↔ ((((128 : Int) * ((((16 : Int) * x_0) + (((2 : Int) * x_1) + (1 : Int))) / (16 : Int))) + (if (x_38 = true) then ((((((((2 : Int) * x_70) + (1 : Int)) + (((2 : Int) * x_70) + (1 : Int))) + (((2 : Int) * x_70) + (1 : Int))) + (((2 : Int) * x_70) + (1 : Int))) + (if (x_40 = true) then (1 : Int) else (0 : Int))) + (if (x_40 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < (((128 : Int) * (if (x_23 = true) then (0 : Int) else ((x_63 + (1 : Int)) / (16 : Int)))) + (if (x_25 = true) then ((((((x_65 + x_65) + x_65) + x_65) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_27 = true) then (1 : Int) else (0 : Int))) else (0 : Int)))))) (vc_h_48 : ((x_47 = true) ↔ ((x_37 = true) ∧ (x_39 = true) ∧ (x_7 = true) ∧ (x_38 = true) ∧ (x_40 = true) ∧ (x_41 = true) ∧ (x_46 = true)))) (vc_h_49 : ((x_54 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true)))) (vc_h_50 : ((x_55 = true) ↔ ((x_11 = true) ∧ (x_12 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_7 = true) ∧ (x_25 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_29 = true) ∧ (x_54 = true)))) (vc_h_51 : ((x_56 = true) ↔ ((x_22 = true) ∨ (x_55 = true)))) (vc_h_52 : (x_5 = true)) (vc_h_53 : (x_6 = true)) (vc_h_54 : (x_7 = true)) (vc_h_55 : (x_8 = true)) (vc_h_56 : (x_10 = true)) (vc_h_57 : (x_13 = true)) (vc_h_58 : (x_15 = true)) (vc_h_59 : (x_17 = true)) (vc_h_60 : (¬ (x_56 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_100 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ (((-16 : Int) + (x_2 * (2 : Int))) = (-2 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (8 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_8 : ((x_17 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_9 : ((x_18 = true) ↔ ((((x_0 / (2 : Int)) + (if (x_17 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (x_2 / (8 : Int)) else (0 : Int))) = ((((x_1 / (2 : Int)) + (if (x_16 = true) then (1 : Int) else (0 : Int))) + (if (x_12 = true) then (x_3 / (8 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_10 : ((x_20 = true) ↔ ((((32 : Int) * x_0) + ((((((x_2 + x_2) + x_2) + x_2) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int)))) < (((32 : Int) * x_1) + ((((((x_3 + x_3) + x_3) + x_3) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))))))) (vc_h_11 : ((x_26 = true) ↔ ((x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true)))) (vc_h_12 : (x_10 = true)) (vc_h_13 : (x_15 = true)) (vc_h_14 : (x_18 = true)) (vc_h_15 : (¬ (x_26 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_101 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (x_63 : Int) (x_64 : Int) (x_65 : Int) (x_66 : Int) (x_67 : Int) (x_68 : Int) (x_69 : Int) (x_70 : Int) (x_71 : Int) (x_72 : Int) (vc_h_0 : (x_58 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_59 = ((if (x_58 < (0 : Int)) then (x_58 + (4294967296 : Int)) else x_58) / (256 : Int)))) (vc_h_2 : (x_60 = (if ((x_59 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_59 * (32 : Int)) - (4294967296 : Int)) else (x_59 * (32 : Int))))) (vc_h_3 : (x_61 = (if ((x_60 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_60 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_60 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_62 = ((((x_61 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_63 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_64 = (if (x_63 ≥ (2147483648 : Int)) then (x_63 - (4294967296 : Int)) else x_63))) (vc_h_7 : (x_65 = (if ((x_64 + (1 : Int)) < (0 : Int)) then ((x_64 + (1 : Int)) + (4294967296 : Int)) else (x_64 + (1 : Int))))) (vc_h_8 : (x_66 = (if (x_20 = true) then (if (x_21 = true) then ((x_1 - (1 : Int)) / (2 : Int)) else (0 : Int)) else ((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int)))))) (vc_h_9 : (x_67 = (if (x_25 = true) then (0 : Int) else ((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) / (16 : Int))))) (vc_h_10 : (x_68 = (((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) - ((16 : Int) * x_67)) + (1 : Int)))) (vc_h_11 : (x_69 = ((if (x_34 = true) then (15 : Int) else (0 : Int)) + (if (x_35 = true) then ((16 : Int) * (x_67 - (1 : Int))) else (0 : Int))))) (vc_h_12 : (x_70 = (if (x_36 = true) then (((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int))))))) (vc_h_13 : (x_71 = (((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) - ((16 : Int) * x_67)) / (2 : Int)))) (vc_h_14 : (x_72 = (if (x_36 = true) then (((2 : Int) * (if (x_46 = true) then (0 : Int) else x_71)) + (2 : Int)) else (((2 : Int) * (if (x_46 = true) then (0 : Int) else x_71)) + (1 : Int))))) (vc_h_15 : ((0 : Int) ≤ x_5)) (vc_h_16 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_17 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_18 : ((x_9 = true) ↔ (x_0 < (x_62 + (1 : Int))))) (vc_h_19 : ((x_11 = true) ↔ (((if (((8 : Int) * (x_65 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_65 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_65 % (4 : Int)))) + (204800 : Int)) = (204824 : Int)))) (vc_h_20 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_21 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_22 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_23 : ((x_16 = true) ↔ ((0 : Int) < (x_62 + (1 : Int))))) (vc_h_24 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_62 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_25 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_62 + (1 : Int))))) (vc_h_26 : ((x_19 = true) ↔ ((f_0 (x_62 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_62 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_27 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_28 : ((x_22 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_29 : ((x_23 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_30 : ((x_24 = true) ↔ (¬ (x_23 = true)))) (vc_h_31 : ((x_25 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) ≤ (0 : Int)))) (vc_h_32 : ((x_26 = true) ↔ (x_67 < (x_62 + (1 : Int))))) (vc_h_33 : ((x_27 = true) ↔ (((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) - ((16 : Int) * x_67)) ≤ (0 : Int)))) (vc_h_34 : ((x_28 = true) ↔ ((0 : Int) ≤ (if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int)))))) (vc_h_35 : ((x_29 = true) ↔ ((0 : Int) ≤ x_67))) (vc_h_36 : ((x_30 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int))) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_37 : ((x_31 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int))) < (8 : Int)))) (vc_h_38 : ((x_32 = true) ↔ ((((16 : Int) * x_67) + (if (x_29 = true) then ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int)))) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int))))) (vc_h_39 : ((x_33 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (1 : Int)))) (vc_h_40 : ((x_34 = true) ↔ ((0 : Int) < x_67))) (vc_h_41 : ((x_35 = true) ↔ ((1 : Int) ≤ x_67))) (vc_h_42 : ((x_36 = true) ↔ (((x_69 - (1 : Int)) - ((2 : Int) * ((x_69 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_43 : ((x_38 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (0 : Int)))) (vc_h_44 : ((x_40 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then ((x_69 - (1 : Int)) + x_70) else (0 : Int)) + (1 : Int))))) (vc_h_45 : ((x_41 = true) ↔ ((((16 : Int) * x_0) + ((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int)))) < ((if (x_29 = true) then ((x_69 - (1 : Int)) + x_70) else (0 : Int)) + (1 : Int))))) (vc_h_46 : ((x_44 = true) ↔ ((x_37 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true)))) (vc_h_47 : ((x_45 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_44 = true)))) (vc_h_48 : ((x_46 = true) ↔ ((((((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int)) - ((16 : Int) * x_67)) - (1 : Int)) ≤ (0 : Int)))) (vc_h_49 : ((x_47 = true) ↔ ((0 : Int) ≤ (if (x_46 = true) then (0 : Int) else x_71)))) (vc_h_50 : ((x_48 = true) ↔ ((if (x_46 = true) then (0 : Int) else x_71) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_51 : ((x_49 = true) ↔ ((if (x_46 = true) then (0 : Int) else x_71) < (8 : Int)))) (vc_h_52 : ((x_50 = true) ↔ ((((16 : Int) * x_67) + (if (x_29 = true) then (((2 : Int) * (if (x_46 = true) then (0 : Int) else x_71)) + (1 : Int)) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int))))) (vc_h_53 : ((x_52 = true) ↔ ((((16 : Int) * x_0) + (((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int))) + (if (x_38 = true) then (1 : Int) else (0 : Int)))) < ((if (x_29 = true) then ((x_69 - (1 : Int)) + x_72) else (0 : Int)) + (1 : Int))))) (vc_h_54 : ((x_53 = true) ↔ ((((16 : Int) * x_0) + (x_1 / (2 : Int))) < ((if (x_29 = true) then ((x_69 - (1 : Int)) + x_72) else (0 : Int)) + (1 : Int))))) (vc_h_55 : ((x_55 = true) ↔ ((x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_42 = true) ∨ (x_43 = true)))) (vc_h_56 : ((x_56 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_47 = true) ∧ (x_48 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_49 = true) ∧ (x_50 = true) ∧ (x_55 = true)))) (vc_h_57 : ((x_57 = true) ↔ ((x_24 = true) ∨ (x_45 = true) ∨ (x_56 = true)))) (vc_h_58 : (x_6 = true)) (vc_h_59 : (x_7 = true)) (vc_h_60 : (x_8 = true)) (vc_h_61 : (x_9 = true)) (vc_h_62 : (x_12 = true)) (vc_h_63 : (x_15 = true)) (vc_h_64 : (x_17 = true)) (vc_h_65 : (x_19 = true)) (vc_h_66 : (¬ (x_57 = true))) :
    False := by
  have h6 : 0 ≤ x_0 := vc_h_16.mp vc_h_58
  have h7 : 0 ≤ x_1 := vc_h_17.mp vc_h_59
  have h9 : x_0 < x_62 + 1 := vc_h_18.mp vc_h_61
  obtain ⟨_, _, _, h11⟩ := vc_h_20.mp vc_h_62
  have h11' := vc_h_19.mp h11
  have hx1_odd : x_1 - 2 * (x_1 / 2) = 1 := by clear * - h7 h11' vc_h_5 vc_h_6 vc_h_7; omega
  obtain ⟨h13, h14⟩ := vc_h_22.mp vc_h_63
  have h16 : x_16 = true := vc_h_23.mpr (by clear * - h6 h9; omega)
  have h18 : x_18 = true := vc_h_25.mpr (by clear * - h6 h9; omega)
  have hx4 : x_4 = 16 * (x_62 + 1) := by
    have h17 := vc_h_24.mp vc_h_64
    have h19 := vc_h_26.mp vc_h_65
    simp only [h16, h18, ite_true] at h17 h19
    clear * - h17 h19; omega
  have hn24 : ¬ (x_24 = true) := fun h => vc_h_66 (vc_h_57.mpr (Or.inl h))
  have hn45 : ¬ (x_45 = true) := fun h => vc_h_66 (vc_h_57.mpr (Or.inr (Or.inl h)))
  have hn56 : ¬ (x_56 = true) := fun h => vc_h_66 (vc_h_57.mpr (Or.inr (Or.inr h)))
  have hn20 : ¬ (x_20 = true) := fun h => by have h' := vc_h_27.mp h; clear * - h'; omega
  have h22 : x_22 = true := vc_h_28.mpr (by clear * - hx1_odd; omega)
  have hx66 : x_66 = x_1 / 2 + 1 := by
    have h := vc_h_8; simp only [eq_false hn20, h22, ite_true, ite_false] at h; exact h
  have h23 : ((((16 : Int) * x_0) - (1 : Int)) + x_66) + (1 : Int) < x_4 := by
    have h := vc_h_29.mp (Classical.byContradiction fun hn => hn24 (vc_h_30.mpr hn))
    simp only [vc_h_60, ite_true] at h; exact h
  have hn25 : ¬ (x_25 = true) := fun h => by
    have h' := vc_h_31.mp h; clear * - h6 h7 hx66 h'; omega
  have hx67 : x_67 = (16 * x_0 + x_1 / 2 + 1) / 16 := by
    have h := vc_h_9; simp only [eq_false hn25, ite_false] at h; clear * - h hx66; omega
  have h26 : x_26 = true := vc_h_32.mpr (by clear * - h6 h7 hx66 hx67 hx4 h23; omega)
  have h29 : x_29 = true := vc_h_35.mpr (by clear * - h6 h7 hx67; omega)
  have hx68 : x_68 = (16 * x_0 + x_1 / 2 + 1) - 16 * x_67 + 1 := by clear * - vc_h_10 hx66; omega
  have h3435 : x_69 - (1 : Int) = 16 * x_67 - (if (x_36 = true) then 2 else 1) := by
    by_cases hq : x_67 = 0
    · have hn34 : ¬ (x_34 = true) := fun h => by have h' := vc_h_40.mp h; omega
      have hn35 : ¬ (x_35 = true) := fun h => by have h' := vc_h_41.mp h; omega
      have hx69 : x_69 = 0 := by have h := vc_h_11; simp only [eq_false hn34, eq_false hn35, ite_false] at h; exact h
      have hn36 : ¬ (x_36 = true) := fun h => by have h' := vc_h_42.mp h; rw [hx69] at h'; clear * - h'; omega
      simp only [eq_false hn36, ite_false, hx69, hq]; omega
    · have hqpos : 1 ≤ x_67 := by clear * - h6 h7 hx67 hq; omega
      have h34 : x_34 = true := vc_h_40.mpr (by omega)
      have h35 : x_35 = true := vc_h_41.mpr (by omega)
      have hx69 : x_69 = 15 + 16 * (x_67 - 1) := by have h := vc_h_11; simp only [h34, h35, ite_true] at h; exact h
      have h36 : x_36 = true := vc_h_42.mpr (by rw [hx69]; clear * - hqpos; omega)
      simp only [h36, ite_true, hx69]; clear * - hqpos; omega
  by_cases hr : ((16 * x_0 + x_1 / 2 + 1) - 16 * x_67) % 2 = 0
  · have hm : (if (x_27 = true) then (0 : Int) else (x_68 / (2 : Int))) = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_67) / 2 := by
      by_cases h27 : x_27 = true
      · have h27' := vc_h_33.mp h27; simp only [h27, ite_true]; clear * - hx66 hx67 h27'; omega
      · simp only [eq_false h27, ite_false]; clear * - hx67 hx68 hr; omega
    have h28 : x_28 = true := vc_h_34.mpr (by rw [hm]; clear * - hx67; omega)
    have h30 : x_30 = true := vc_h_36.mpr (by rw [hm]; simp only [h29, ite_true]; clear * - hx67; omega)
    have h31 : x_31 = true := vc_h_37.mpr (by rw [hm]; clear * - hx67; omega)
    have h32 : x_32 = true := vc_h_38.mpr (by simp only [h29, ite_true]; rw [hm]; clear * - hx66 hx67 hr; omega)
    have h40 : x_40 = true := vc_h_44.mpr (by
      simp only [h29, ite_true]
      have h12 := vc_h_12; rw [hm] at h12; rw [h3435, h12]
      by_cases h36 : x_36 = true
      · simp only [h36, ite_true]; clear * - hx67 hr; omega
      · simp only [eq_false h36, ite_false]; clear * - hx67 hr; omega)
    have h44 : x_44 = true := vc_h_46.mpr (Or.inr (Or.inr (Or.inl h40)))
    exact hn45 (vc_h_47.mpr ⟨h13, h14, h26, h28, h30, vc_h_60, h29, h31, h32, h44⟩)
  · have hx71 : x_71 = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_67) / 2 := by clear * - vc_h_13 hx66; omega
    have hm2 : (if (x_46 = true) then (0 : Int) else x_71) = x_71 := by
      by_cases h46 : x_46 = true
      · have h46' := vc_h_48.mp h46; simp only [h46, ite_true]; clear * - hx66 hx67 hx71 hr h46'; omega
      · simp only [eq_false h46, ite_false]
    have h47 : x_47 = true := vc_h_49.mpr (by rw [hm2]; clear * - hx67 hx71; omega)
    have h48 : x_48 = true := vc_h_50.mpr (by rw [hm2]; simp only [h29, ite_true]; clear * - hx67 hx71; omega)
    have h49 : x_49 = true := vc_h_51.mpr (by rw [hm2]; clear * - hx67 hx71; omega)
    have h50 : x_50 = true := vc_h_52.mpr (by simp only [h29, ite_true]; rw [hm2]; clear * - hx66 hx67 hx71 hr; omega)
    have h53 : x_53 = true := vc_h_54.mpr (by
      simp only [h29, ite_true]
      have h14' := vc_h_14; rw [hm2] at h14'; rw [h3435, h14']
      by_cases h36 : x_36 = true
      · simp only [h36, ite_true]; clear * - hx67 hx71 hr; omega
      · simp only [eq_false h36, ite_false]; clear * - hx67 hx71 hr; omega)
    have h55 : x_55 = true := vc_h_55.mpr (Or.inr (Or.inr (Or.inl h53)))
    exact hn56 (vc_h_56.mpr ⟨h13, h14, h26, h47, h48, vc_h_60, h29, h49, h50, h55⟩)

private theorem core_vc_102 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ (((-16 : Int) + (x_1 * (2 : Int))) = (-2 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_2 - ((2 : Int) * (x_2 / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (8 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ ((0 : Int) < (x_2 - ((2 : Int) * (x_2 / (2 : Int))))))) (vc_h_8 : ((x_17 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_9 : ((x_18 = true) ↔ ((((x_0 / (2 : Int)) + (if (x_17 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (x_1 / (8 : Int)) else (0 : Int))) = ((((x_2 / (2 : Int)) + (if (x_16 = true) then (1 : Int) else (0 : Int))) + (if (x_12 = true) then (x_3 / (8 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_10 : ((x_19 = true) ↔ ((((32 : Int) * x_0) + ((((((x_1 + x_1) + x_1) + x_1) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int)))) < (((32 : Int) * x_2) + ((((((x_3 + x_3) + x_3) + x_3) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))))))) (vc_h_11 : ((x_24 = true) ↔ ((x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true)))) (vc_h_12 : (x_10 = true)) (vc_h_13 : (x_15 = true)) (vc_h_14 : (x_18 = true)) (vc_h_15 : (¬ (x_24 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_103 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ (((-16 : Int) + (x_2 * (2 : Int))) = (-2 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (1 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (8 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ (((x_0 / (2 : Int)) + (if (x_6 = true) then (x_2 / (8 : Int)) else (0 : Int))) = (((x_1 / (2 : Int)) + (if (x_12 = true) then (x_3 / (8 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_8 : ((x_18 = true) ↔ ((((32 : Int) * x_0) + ((((((x_2 + x_2) + x_2) + x_2) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int)))) < (((32 : Int) * x_1) + ((((((x_3 + x_3) + x_3) + x_3) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))))))) (vc_h_9 : ((x_24 = true) ↔ ((x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true) ∨ (x_22 = true) ∨ (x_23 = true)))) (vc_h_10 : (x_10 = true)) (vc_h_11 : (x_15 = true)) (vc_h_12 : (x_16 = true)) (vc_h_13 : (¬ (x_24 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_104 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Int) (x_44 : Int) (x_45 : Int) (x_46 : Int) (x_47 : Int) (x_48 : Int) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (vc_h_0 : (x_43 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_44 = ((if (x_43 < (0 : Int)) then (x_43 + (4294967296 : Int)) else x_43) / (256 : Int)))) (vc_h_2 : (x_45 = (if ((x_44 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_44 * (32 : Int)) - (4294967296 : Int)) else (x_44 * (32 : Int))))) (vc_h_3 : (x_46 = (if ((x_45 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_45 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_45 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_47 = ((((x_46 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_48 = ((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - ((2 : Int) * ((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) / (2 : Int)))))) (vc_h_6 : (x_49 = (((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) - ((2 : Int) * (((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_7 : (x_50 = (if (x_24 = true) then (((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_49) else (0 : Int)))) (vc_h_8 : (x_51 = (if (x_22 = true) then (((if (x_23 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_48) else x_50))) (vc_h_9 : (x_52 = (((2 : Int) * (if ((0 : Int) ≤ (x_51 + (1 : Int))) then (x_51 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_53 = (if ((0 : Int) ≤ ((x_51 + ((-1 : Int) * (x_52 / (2 : Int)))) + (1 : Int))) then ((x_51 + ((-1 : Int) * (x_52 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : (x_54 = (((2 : Int) * (if ((0 : Int) ≤ (x_51 + (1 : Int))) then (x_51 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_51 + (1 : Int))) then (x_51 + (1 : Int)) else (0 : Int))) / (2 : Int)))))) (vc_h_12 : (x_55 = (((2 : Int) * (if ((0 : Int) ≤ (x_51 + (1 : Int))) then (x_51 + (1 : Int)) else (0 : Int))) / (2 : Int)))) (vc_h_13 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_14 : ((x_7 = true) ↔ (x_0 < (x_47 + (1 : Int))))) (vc_h_15 : ((x_8 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_16 : ((x_9 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true)))) (vc_h_17 : ((x_11 = true) ↔ (x_4 ≤ (159 : Int)))) (vc_h_18 : ((x_12 = true) ↔ ((x_10 = true) ∧ (x_11 = true)))) (vc_h_19 : ((x_13 = true) ↔ ((160 : Int) ≤ x_4))) (vc_h_20 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_21 : ((x_16 = true) ↔ ((x_12 = true) ∨ (x_15 = true)))) (vc_h_22 : ((x_17 = true) ↔ ((0 : Int) < (x_47 + (1 : Int))))) (vc_h_23 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_47 + (1 : Int))))) (vc_h_24 : ((x_19 = true) ↔ ((0 : Int) < (((x_47 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_47 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_25 : ((x_20 = true) ↔ (x_3 = ((f_0 (x_47 + (1 : Int))) + ((0 : Int) - ((if (x_17 = true) then (14 : Int) else (0 : Int)) + (if (x_18 = true) then (((31 : Int) * (((x_47 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_19 = true) then (16 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_26 : ((x_21 = true) ↔ ((f_0 (x_47 + (1 : Int))) = ((if (x_17 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_47 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_27 : ((x_22 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (0 : Int)))) (vc_h_28 : ((x_23 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_29 : ((x_24 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (2 : Int)))) (vc_h_30 : ((x_25 = true) ↔ ((x_51 + (1 : Int)) < (if (x_6 = true) then x_3 else (0 : Int))))) (vc_h_31 : ((x_26 = true) ↔ (¬ (x_25 = true)))) (vc_h_32 : ((x_27 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_51 + (1 : Int))) then (x_51 + (1 : Int)) else (0 : Int))) < (x_47 + (1 : Int))))) (vc_h_33 : ((x_28 = true) ↔ ((((8 : Int) * x_53) + (7 : Int)) < (8 : Int)))) (vc_h_34 : ((x_29 = true) ↔ (x_54 = (0 : Int)))) (vc_h_35 : ((x_30 = true) ↔ (¬ (((-16 : Int) + ((((8 : Int) * x_53) + (7 : Int)) * (2 : Int))) = (-2 : Int))))) (vc_h_36 : ((x_31 = true) ↔ (¬ (x_30 = true)))) (vc_h_37 : ((x_32 = true) ↔ ((0 : Int) < x_54))) (vc_h_38 : ((x_33 = true) ↔ (((x_55 + (if (x_32 = true) then (1 : Int) else (0 : Int))) + (if (x_29 = true) then ((((8 : Int) * x_53) + (7 : Int)) / (8 : Int)) else (0 : Int))) = (x_51 + (1 : Int))))) (vc_h_39 : ((x_34 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_40 : ((x_35 = true) ↔ (((x_0 / (2 : Int)) + (if (x_34 = true) then (1 : Int) else (0 : Int))) < (x_55 + (1 : Int))))) (vc_h_41 : ((x_39 = true) ↔ ((x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true)))) (vc_h_42 : ((x_40 = true) ↔ ((x_10 = true) ∧ (x_11 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_6 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_33 = true) ∧ (x_39 = true)))) (vc_h_43 : ((x_41 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_6 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_33 = true) ∧ (x_39 = true)))) (vc_h_44 : ((x_42 = true) ↔ ((x_26 = true) ∨ (x_40 = true) ∨ (x_41 = true)))) (vc_h_45 : (x_5 = true)) (vc_h_46 : (x_6 = true)) (vc_h_47 : (x_7 = true)) (vc_h_48 : (x_9 = true)) (vc_h_49 : (x_16 = true)) (vc_h_50 : (x_20 = true)) (vc_h_51 : (x_21 = true)) (vc_h_52 : (¬ (x_42 = true))) :
    False := by
  have h5 : 0 ≤ x_0 := vc_h_13.mp vc_h_45
  have h7 : x_0 < x_47 + 1 := vc_h_14.mp vc_h_47
  obtain ⟨_, _, h8b⟩ := vc_h_16.mp vc_h_48
  have h8 : x_0 - 2 * (x_0 / 2) = 0 := vc_h_15.mp h8b
  have hn40 : ¬ (x_40 = true) := fun h => vc_h_52 (vc_h_44.mpr (Or.inr (Or.inl h)))
  have hn41 : ¬ (x_41 = true) := fun h => vc_h_52 (vc_h_44.mpr (Or.inr (Or.inr h)))
  have hx51 : x_51 + 1 = x_0 / 2 := by
    by_cases h0 : x_0 = 0
    · have h22 : x_22 = true := vc_h_27.mpr (by omega)
      have hn23 : ¬ (x_23 = true) := fun h => by have := vc_h_28.mp h; omega
      have h48 := vc_h_5; have h51 := vc_h_8
      simp only [h22, eq_false hn23, ite_true, ite_false] at h48 h51
      clear * - h0 h48 h51; omega
    · have h23 : x_23 = true := vc_h_28.mpr (by clear * - h5 h0; omega)
      by_cases hm4 : x_0 - 4 * (x_0 / 4) = 0
      · have h22 : x_22 = true := vc_h_27.mpr hm4
        have h48 := vc_h_5; have h51 := vc_h_8
        simp only [h22, h23, ite_true] at h48 h51
        clear * - h5 h0 h8 hm4 h48 h51; omega
      · have hn22 : ¬ (x_22 = true) := fun h => hm4 (vc_h_27.mp h)
        have h24 : x_24 = true := vc_h_29.mpr (by clear * - h8 hm4; omega)
        have h49 := vc_h_6; have h50 := vc_h_7; have h51 := vc_h_8
        simp only [eq_false hn22, h23, h24, ite_true, ite_false] at h49 h50 h51
        clear * - h5 h0 h8 hm4 h49 h50 h51; omega
  have hx52 : x_52 = 2 * (x_0 / 2) + 1 := by clear * - h5 hx51 vc_h_9; omega
  have hx53 : x_53 = 0 := by clear * - h5 hx51 hx52 vc_h_10; omega
  have hx54 : x_54 = 0 := by clear * - h5 hx51 vc_h_11; omega
  have hx55 : x_55 = x_0 / 2 := by clear * - h5 hx51 vc_h_12; omega
  have h27 : x_27 = true := vc_h_32.mpr (by clear * - h5 h7 h8 hx51; omega)
  have h28 : x_28 = true := vc_h_33.mpr (by rw [hx53]; decide)
  have h29 : x_29 = true := vc_h_34.mpr hx54
  have hn30 : ¬ (x_30 = true) := fun h => by have := vc_h_35.mp h; rw [hx53] at this; omega
  have h31 : x_31 = true := vc_h_36.mpr hn30
  have hn32 : ¬ (x_32 = true) := fun h => by have := vc_h_37.mp h; omega
  have h33 : x_33 = true := vc_h_38.mpr (by simp only [eq_false hn32, h29, ite_true, ite_false, hx53, hx55, hx51]; omega)
  have hn34 : ¬ (x_34 = true) := fun h => by have := vc_h_39.mp h; clear * - h8 this; omega
  have h35 : x_35 = true := vc_h_40.mpr (by simp only [eq_false hn34, ite_false, hx55]; omega)
  have h39 : x_39 = true := vc_h_41.mpr (Or.inl h35)
  rcases vc_h_21.mp vc_h_49 with h12 | h15
  · obtain ⟨h10, h11⟩ := vc_h_18.mp h12
    exact hn40 (vc_h_42.mpr ⟨h10, h11, h27, h28, vc_h_46, h29, h31, h33, h39⟩)
  · obtain ⟨h13, h14⟩ := vc_h_20.mp h15
    exact hn41 (vc_h_43.mpr ⟨h13, h14, h27, h28, vc_h_46, h29, h31, h33, h39⟩)

private theorem core_vc_105 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ (((-16 : Int) + (x_1 * (2 : Int))) = (-2 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_2 - ((2 : Int) * (x_2 / (2 : Int)))) = (1 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (8 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ (((x_0 / (2 : Int)) + (if (x_6 = true) then (x_1 / (8 : Int)) else (0 : Int))) = (((x_2 / (2 : Int)) + (if (x_12 = true) then (x_3 / (8 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_8 : ((x_17 = true) ↔ ((((32 : Int) * x_0) + ((((((x_1 + x_1) + x_1) + x_1) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int)))) < (((32 : Int) * x_2) + ((((((x_3 + x_3) + x_3) + x_3) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))))))) (vc_h_9 : ((x_22 = true) ↔ ((x_17 = true) ∨ (x_18 = true) ∨ (x_19 = true) ∨ (x_20 = true) ∨ (x_21 = true)))) (vc_h_10 : (x_10 = true)) (vc_h_11 : (x_15 = true)) (vc_h_12 : (x_16 = true)) (vc_h_13 : (¬ (x_22 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_106 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Int) (x_46 : Int) (x_47 : Int) (x_48 : Int) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (x_56 : Int) (vc_h_0 : (x_45 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_46 = ((if (x_45 < (0 : Int)) then (x_45 + (4294967296 : Int)) else x_45) / (256 : Int)))) (vc_h_2 : (x_47 = (if ((x_46 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_46 * (32 : Int)) - (4294967296 : Int)) else (x_46 * (32 : Int))))) (vc_h_3 : (x_48 = (if ((x_47 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_47 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_47 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_49 = ((((x_48 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_50 = (((x_49 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_49 + (1 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_6 : (x_51 = ((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - ((2 : Int) * ((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) / (2 : Int)))))) (vc_h_7 : (x_52 = (((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) - ((2 : Int) * (((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_8 : (x_53 = (if (x_27 = true) then (((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_52) else (0 : Int)))) (vc_h_9 : (x_54 = (if (x_25 = true) then (((if (x_26 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_51) else x_53))) (vc_h_10 : (x_55 = (((2 : Int) * (if ((0 : Int) ≤ (x_54 + (1 : Int))) then (x_54 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_11 : (x_56 = (if ((0 : Int) ≤ ((x_54 + ((-1 : Int) * (x_55 / (2 : Int)))) + (1 : Int))) then ((x_54 + ((-1 : Int) * (x_55 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_12 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_13 : ((x_6 = true) ↔ (x_0 < (x_49 + (1 : Int))))) (vc_h_14 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_15 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_16 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_17 : ((x_14 = true) ↔ ((x_12 = true) ∧ (x_13 = true)))) (vc_h_18 : ((x_15 = true) ↔ ((x_11 = true) ∨ (x_14 = true)))) (vc_h_19 : ((x_17 = true) ↔ ((1 : Int) ≤ (x_49 + (1 : Int))))) (vc_h_20 : ((x_18 = true) ↔ ((0 : Int) < x_50))) (vc_h_21 : ((x_19 = true) ↔ (x_3 = ((f_0 (x_49 + (1 : Int))) + ((0 : Int) - ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_17 = true) then (((31 : Int) * (((x_49 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_18 = true) then (15 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_22 : ((x_20 = true) ↔ ((f_0 (x_49 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_17 = true) then ((16 : Int) * ((x_49 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_21 = true) ↔ (x_50 = (0 : Int)))) (vc_h_24 : ((x_22 = true) ↔ ((x_17 = true) ∧ (x_21 = true)))) (vc_h_25 : ((x_23 = true) ↔ (x_50 = (1 : Int)))) (vc_h_26 : ((x_24 = true) ↔ ((x_17 = true) ∧ (x_23 = true)))) (vc_h_27 : ((x_25 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (1 : Int)))) (vc_h_28 : ((x_26 = true) ↔ ((2 : Int) ≤ x_0))) (vc_h_29 : ((x_27 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (3 : Int)))) (vc_h_30 : ((x_28 = true) ↔ ((x_54 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_31 : ((x_29 = true) ↔ (¬ (x_28 = true)))) (vc_h_32 : ((x_30 = true) ↔ (x_55 < (x_49 + (1 : Int))))) (vc_h_33 : ((x_31 = true) ↔ ((((8 : Int) * x_56) + (7 : Int)) < (8 : Int)))) (vc_h_34 : ((x_32 = true) ↔ ((x_55 - ((2 : Int) * (x_55 / (2 : Int)))) = (1 : Int)))) (vc_h_35 : ((x_33 = true) ↔ (¬ (((-16 : Int) + ((((8 : Int) * x_56) + (7 : Int)) * (2 : Int))) = (-2 : Int))))) (vc_h_36 : ((x_34 = true) ↔ (¬ (x_33 = true)))) (vc_h_37 : ((x_35 = true) ↔ (((x_55 / (2 : Int)) + (if (x_32 = true) then ((((8 : Int) * x_56) + (7 : Int)) / (8 : Int)) else (0 : Int))) = (x_54 + (1 : Int))))) (vc_h_38 : ((x_37 = true) ↔ ((0 : Int) < (x_55 - ((2 : Int) * (x_55 / (2 : Int))))))) (vc_h_39 : ((x_38 = true) ↔ ((x_0 / (2 : Int)) < ((x_55 / (2 : Int)) + (if (x_37 = true) then (1 : Int) else (0 : Int)))))) (vc_h_40 : ((x_41 = true) ↔ ((x_36 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true)))) (vc_h_41 : ((x_42 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_30 = true) ∧ (x_31 = true) ∧ (x_5 = true) ∧ (x_32 = true) ∧ (x_34 = true) ∧ (x_35 = true) ∧ (x_41 = true)))) (vc_h_42 : ((x_43 = true) ↔ ((x_12 = true) ∧ (x_13 = true) ∧ (x_30 = true) ∧ (x_31 = true) ∧ (x_5 = true) ∧ (x_32 = true) ∧ (x_34 = true) ∧ (x_35 = true) ∧ (x_41 = true)))) (vc_h_43 : ((x_44 = true) ↔ ((x_29 = true) ∨ (x_42 = true) ∨ (x_43 = true)))) (vc_h_44 : (x_4 = true)) (vc_h_45 : (x_5 = true)) (vc_h_46 : (x_6 = true)) (vc_h_47 : (x_8 = true)) (vc_h_48 : (x_15 = true)) (vc_h_49 : (x_19 = true)) (vc_h_50 : (x_20 = true)) (vc_h_51 : (¬ (x_44 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_107 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (f_0 : Int → Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) (x_99 : Bool) (x_100 : Bool) (x_101 : Bool) (x_102 : Bool) (x_103 : Bool) (x_104 : Bool) (x_105 : Bool) (x_106 : Bool) (x_107 : Bool) (x_108 : Bool) (x_109 : Bool) (x_110 : Bool) (x_111 : Bool) (x_112 : Bool) (x_113 : Bool) (x_114 : Bool) (x_115 : Bool) (x_116 : Bool) (x_117 : Bool) (x_118 : Bool) (x_119 : Bool) (x_120 : Bool) (x_121 : Bool) (x_122 : Bool) (x_123 : Bool) (x_124 : Bool) (x_125 : Bool) (x_126 : Bool) (x_127 : Bool) (x_128 : Bool) (x_129 : Bool) (x_130 : Bool) (x_131 : Bool) (x_132 : Bool) (x_133 : Bool) (x_134 : Bool) (x_135 : Bool) (x_136 : Bool) (x_137 : Bool) (x_138 : Bool) (x_139 : Bool) (x_140 : Bool) (x_141 : Bool) (x_142 : Bool) (x_143 : Bool) (x_144 : Bool) (x_145 : Bool) (x_146 : Bool) (x_147 : Bool) (x_148 : Bool) (x_149 : Bool) (x_150 : Bool) (x_151 : Bool) (x_152 : Bool) (x_153 : Bool) (x_154 : Bool) (x_155 : Bool) (x_156 : Bool) (x_157 : Bool) (x_158 : Bool) (x_159 : Bool) (x_160 : Bool) (x_161 : Bool) (x_162 : Bool) (x_163 : Bool) (x_164 : Bool) (x_165 : Bool) (x_166 : Bool) (x_167 : Bool) (x_168 : Bool) (x_169 : Bool) (x_170 : Bool) (x_171 : Bool) (x_172 : Bool) (x_173 : Bool) (x_174 : Bool) (x_175 : Bool) (x_176 : Bool) (x_177 : Bool) (x_178 : Bool) (x_179 : Bool) (x_180 : Bool) (x_181 : Bool) (x_182 : Bool) (x_183 : Bool) (x_184 : Int) (x_185 : Int) (x_186 : Int) (x_187 : Int) (x_188 : Int) (x_189 : Int) (x_190 : Int) (x_191 : Int) (x_192 : Int) (x_193 : Int) (x_194 : Int) (x_195 : Int) (x_196 : Int) (x_197 : Int) (x_198 : Int) (x_199 : Int) (x_200 : Int) (x_201 : Int) (x_202 : Int) (x_203 : Int) (x_204 : Int) (x_205 : Int) (x_206 : Int) (x_207 : Int) (x_208 : Int) (x_209 : Int) (x_210 : Int) (x_211 : Int) (x_212 : Int) (x_213 : Int) (x_214 : Int) (x_215 : Int) (x_216 : Int) (x_217 : Int) (vc_h_0 : (x_184 = ((if (x_3 ≥ (2147483648 : Int)) then (x_3 - (4294967296 : Int)) else x_3) + (255 : Int)))) (vc_h_1 : (x_185 = ((if (x_184 < (0 : Int)) then (x_184 + (4294967296 : Int)) else x_184) / (256 : Int)))) (vc_h_2 : (x_186 = (if ((x_185 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_185 * (32 : Int)) - (4294967296 : Int)) else (x_185 * (32 : Int))))) (vc_h_3 : (x_187 = (if ((x_186 + ((- x_2) - (1 : Int))) < (0 : Int)) then ((x_186 + ((- x_2) - (1 : Int))) + (4294967296 : Int)) else (x_186 + ((- x_2) - (1 : Int)))))) (vc_h_4 : (x_188 = ((((x_187 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_189 = ((x_1 * (2 : Int)) - ((4 : Int) * (if ((x_1 * (2 : Int)) ≥ (0 : Int)) then ((x_1 * (2 : Int)) / (4 : Int)) else (- ((- (x_1 * (2 : Int))) / (4 : Int)))))))) (vc_h_6 : (x_190 = (if (x_189 ≥ (2147483648 : Int)) then (x_189 - (4294967296 : Int)) else x_189))) (vc_h_7 : (x_191 = (if ((x_190 + (1 : Int)) < (0 : Int)) then ((x_190 + (1 : Int)) + (4294967296 : Int)) else (x_190 + (1 : Int))))) (vc_h_8 : (x_192 = (if (x_20 = true) then (if (x_21 = true) then ((x_1 - (1 : Int)) / (2 : Int)) else (0 : Int)) else ((x_1 / (2 : Int)) + (if (x_22 = true) then (1 : Int) else (0 : Int)))))) (vc_h_9 : (x_193 = (if (x_25 = true) then (0 : Int) else ((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) / (16 : Int))))) (vc_h_10 : (x_194 = (((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) - ((16 : Int) * x_193)) + (1 : Int)))) (vc_h_11 : (x_195 = (((((x_1 + x_1) + x_1) + x_1) + (x_1 / (32 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))) (vc_h_12 : (x_196 = (((((129 : Int) * x_0) + (1 : Int)) + (x_195 + (if (x_10 = true) then (1 : Int) else (0 : Int)))) - (1 : Int)))) (vc_h_13 : (x_197 = ((if (x_39 = true) then (15 : Int) else (0 : Int)) + (if (x_40 = true) then ((16 : Int) * (x_193 - (1 : Int))) else (0 : Int))))) (vc_h_14 : (x_198 = ((x_196 - ((129 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))))) - (3 : Int)))) (vc_h_15 : (x_199 = ((x_196 - ((129 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))))) / (4 : Int)))) (vc_h_16 : (x_200 = (if (x_38 = true) then ((if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) / (2 : Int)) else (0 : Int)))) (vc_h_17 : (x_201 = (if (x_41 = true) then (((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int)))) + (1 : Int)) else ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int))))))) (vc_h_18 : (x_202 = ((x_196 - ((129 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))))) - (2 : Int)))) (vc_h_19 : (x_203 = ((x_196 - ((129 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))))) + (1 : Int)))) (vc_h_20 : (x_204 = (((((x_1 + x_1) + x_1) + x_1) + (if (x_10 = true) then (1 : Int) else (0 : Int))) + (if (x_10 = true) then (1 : Int) else (0 : Int))))) (vc_h_21 : (x_205 = ((128 : Int) * (if (x_57 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_204) / (128 : Int)))))) (vc_h_22 : (x_206 = (if (x_59 = true) then (0 : Int) else (((((128 : Int) * x_0) + x_204) - x_205) / (4 : Int))))) (vc_h_23 : (x_207 = ((16 : Int) * (if (x_57 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_204) / (128 : Int)))))) (vc_h_24 : (x_208 = (if (x_68 = true) then (0 : Int) else ((((((128 : Int) * x_0) + x_204) - x_205) + (1 : Int)) / (4 : Int))))) (vc_h_25 : (x_209 = (if (x_74 = true) then (0 : Int) else ((((((128 : Int) * x_0) + x_204) - x_205) + (2 : Int)) / (4 : Int))))) (vc_h_26 : (x_210 = (if (x_78 = true) then (0 : Int) else ((((((128 : Int) * x_0) + (1 : Int)) + x_204) - (1 : Int)) / (128 : Int))))) (vc_h_27 : (x_211 = ((((((128 : Int) * x_0) + (1 : Int)) + x_204) - (1 : Int)) - ((128 : Int) * x_210)))) (vc_h_28 : (x_212 = (if (x_82 = true) then ((if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int))) / (2 : Int)) else (0 : Int)))) (vc_h_29 : (x_213 = ((if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) - ((2 : Int) * ((if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) / (2 : Int)))))) (vc_h_30 : (x_214 = ((if (x_50 = true) then (0 : Int) else (if (x_51 = true) then (32 : Int) else (x_203 / (4 : Int)))) - ((2 : Int) * ((if (x_50 = true) then (0 : Int) else (if (x_51 = true) then (32 : Int) else (x_203 / (4 : Int)))) / (2 : Int)))))) (vc_h_31 : (x_215 = ((if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int))) - ((2 : Int) * ((if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int))) / (2 : Int)))))) (vc_h_32 : (x_216 = (((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) - ((16 : Int) * x_193)) / (2 : Int)))) (vc_h_33 : (x_217 = (if (x_41 = true) then (((2 : Int) * (if (x_134 = true) then (0 : Int) else x_216)) + (2 : Int)) else (((2 : Int) * (if (x_134 = true) then (0 : Int) else x_216)) + (1 : Int))))) (vc_h_34 : ((0 : Int) ≤ x_5)) (vc_h_35 : ((x_6 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_36 : ((x_7 = true) ↔ ((0 : Int) ≤ x_1))) (vc_h_37 : ((x_9 = true) ↔ (x_0 < (x_188 + (1 : Int))))) (vc_h_38 : ((x_10 = true) ↔ (x_1 < (32 : Int)))) (vc_h_39 : ((x_11 = true) ↔ (((if (((8 : Int) * (x_191 % (4 : Int))) ≥ (2147483648 : Int)) then (((8 : Int) * (x_191 % (4 : Int))) - (4294967296 : Int)) else ((8 : Int) * (x_191 % (4 : Int)))) + (204800 : Int)) = (204824 : Int)))) (vc_h_40 : ((x_12 = true) ↔ ((x_8 = true) ∧ (x_9 = true) ∧ (x_10 = true) ∧ (x_11 = true)))) (vc_h_41 : ((x_13 = true) ↔ ((0 : Int) ≤ x_5))) (vc_h_42 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_43 : ((x_16 = true) ↔ ((0 : Int) < (x_188 + (1 : Int))))) (vc_h_44 : ((x_17 = true) ↔ (x_4 = ((f_0 (x_188 + (1 : Int))) + ((0 : Int) - (if (x_16 = true) then (-1 : Int) else (0 : Int))))))) (vc_h_45 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_188 + (1 : Int))))) (vc_h_46 : ((x_19 = true) ↔ ((f_0 (x_188 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_188 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_47 : ((x_20 = true) ↔ (((((16 : Int) * x_0) - (1 : Int)) - ((2 : Int) * ((((16 : Int) * x_0) - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_48 : ((x_22 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_49 : ((x_23 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) < (if (x_8 = true) then x_4 else (0 : Int))))) (vc_h_50 : ((x_24 = true) ↔ (¬ (x_23 = true)))) (vc_h_51 : ((x_25 = true) ↔ ((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) ≤ (0 : Int)))) (vc_h_52 : ((x_26 = true) ↔ (x_193 < (x_188 + (1 : Int))))) (vc_h_53 : ((x_27 = true) ↔ (((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) - ((16 : Int) * x_193)) ≤ (0 : Int)))) (vc_h_54 : ((x_28 = true) ↔ ((0 : Int) ≤ (if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int)))))) (vc_h_55 : ((x_29 = true) ↔ ((0 : Int) ≤ x_193))) (vc_h_56 : ((x_30 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int))) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_57 : ((x_31 = true) ↔ ((if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int))) < (8 : Int)))) (vc_h_58 : ((x_32 = true) ↔ ((((16 : Int) * x_193) + (if (x_29 = true) then ((2 : Int) * (if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int)))) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int))))) (vc_h_59 : ((x_35 = true) ↔ (x_196 ≤ (0 : Int)))) (vc_h_60 : ((x_36 = true) ↔ ((if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))) < (x_188 + (1 : Int))))) (vc_h_61 : ((x_37 = true) ↔ (((x_196 - ((129 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))))) - (128 : Int)) ≤ (0 : Int)))) (vc_h_62 : ((x_38 = true) ↔ ((0 : Int) ≤ (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int)))))) (vc_h_63 : ((x_39 = true) ↔ ((0 : Int) < x_193))) (vc_h_64 : ((x_40 = true) ↔ ((1 : Int) ≤ x_193))) (vc_h_65 : ((x_41 = true) ↔ (((x_197 - (1 : Int)) - ((2 : Int) * ((x_197 - (1 : Int)) / (2 : Int)))) = (0 : Int)))) (vc_h_66 : ((x_43 = true) ↔ (x_198 ≤ (0 : Int)))) (vc_h_67 : ((x_44 = true) ↔ ((124 : Int) < x_198))) (vc_h_68 : ((x_45 = true) ↔ ((0 : Int) ≤ (if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199))))) (vc_h_69 : ((x_46 = true) ↔ ((if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) < (if (x_38 = true) then (32 : Int) else (0 : Int))))) (vc_h_70 : ((x_47 = true) ↔ ((if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) < (32 : Int)))) (vc_h_71 : ((x_48 = true) ↔ ((((16 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int)))) + x_200) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_201) else (0 : Int)) + (1 : Int))))) (vc_h_72 : ((x_49 = true) ↔ ((x_36 = true) ∧ (x_45 = true) ∧ (x_46 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_47 = true) ∧ (x_48 = true)))) (vc_h_73 : ((x_50 = true) ↔ (x_202 ≤ (0 : Int)))) (vc_h_74 : ((x_51 = true) ↔ ((124 : Int) < x_202))) (vc_h_75 : ((x_52 = true) ↔ ((0 : Int) ≤ (if (x_50 = true) then (0 : Int) else (if (x_51 = true) then (32 : Int) else (x_203 / (4 : Int))))))) (vc_h_76 : ((x_57 = true) ↔ ((((128 : Int) * x_0) + x_204) ≤ (0 : Int)))) (vc_h_77 : ((x_58 = true) ↔ ((if (x_57 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_204) / (128 : Int))) < (x_188 + (1 : Int))))) (vc_h_78 : ((x_59 = true) ↔ ((((((128 : Int) * x_0) + x_204) - x_205) - (3 : Int)) ≤ (0 : Int)))) (vc_h_79 : ((x_60 = true) ↔ ((0 : Int) ≤ x_206))) (vc_h_80 : ((x_61 = true) ↔ ((0 : Int) ≤ (if (x_57 = true) then (0 : Int) else ((((128 : Int) * x_0) + x_204) / (128 : Int)))))) (vc_h_81 : ((x_62 = true) ↔ (x_206 < (if (x_61 = true) then (32 : Int) else (0 : Int))))) (vc_h_82 : ((x_63 = true) ↔ (x_206 < (32 : Int)))) (vc_h_83 : ((x_64 = true) ↔ ((x_206 - ((2 : Int) * (x_206 / (2 : Int)))) = (1 : Int)))) (vc_h_84 : ((x_65 = true) ↔ ((x_60 = true) ∧ (x_64 = true)))) (vc_h_85 : ((x_66 = true) ↔ ((x_207 + (if (x_61 = true) then ((x_206 / (2 : Int)) + (if (x_65 = true) then (1 : Int) else (0 : Int))) else (0 : Int))) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_201) else (0 : Int)) + (1 : Int))))) (vc_h_86 : ((x_67 = true) ↔ ((x_58 = true) ∧ (x_60 = true) ∧ (x_62 = true) ∧ (x_8 = true) ∧ (x_61 = true) ∧ (x_63 = true) ∧ (x_66 = true)))) (vc_h_87 : ((x_68 = true) ↔ ((((((128 : Int) * x_0) + x_204) - x_205) - (2 : Int)) ≤ (0 : Int)))) (vc_h_88 : ((x_69 = true) ↔ ((0 : Int) ≤ x_208))) (vc_h_89 : ((x_70 = true) ↔ (x_208 < (if (x_61 = true) then (32 : Int) else (0 : Int))))) (vc_h_90 : ((x_71 = true) ↔ (x_208 < (32 : Int)))) (vc_h_91 : ((x_72 = true) ↔ ((x_207 + (if (x_61 = true) then (x_208 / (2 : Int)) else (0 : Int))) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_201) else (0 : Int)) + (1 : Int))))) (vc_h_92 : ((x_73 = true) ↔ ((x_58 = true) ∧ (x_69 = true) ∧ (x_70 = true) ∧ (x_8 = true) ∧ (x_61 = true) ∧ (x_71 = true) ∧ (x_72 = true)))) (vc_h_93 : ((x_74 = true) ↔ ((((((128 : Int) * x_0) + x_204) - x_205) - (1 : Int)) ≤ (0 : Int)))) (vc_h_94 : ((x_75 = true) ↔ ((0 : Int) ≤ x_209))) (vc_h_95 : ((x_78 = true) ↔ ((((((128 : Int) * x_0) + (1 : Int)) + x_204) - (1 : Int)) ≤ (0 : Int)))) (vc_h_96 : ((x_79 = true) ↔ (x_210 < (x_188 + (1 : Int))))) (vc_h_97 : ((x_80 = true) ↔ ((x_211 - (3 : Int)) ≤ (0 : Int)))) (vc_h_98 : ((x_81 = true) ↔ ((0 : Int) ≤ (if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int)))))) (vc_h_99 : ((x_82 = true) ↔ ((0 : Int) ≤ x_210))) (vc_h_100 : ((x_83 = true) ↔ ((if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int))) < (if (x_82 = true) then (32 : Int) else (0 : Int))))) (vc_h_101 : ((x_84 = true) ↔ ((if (x_80 = true) then (0 : Int) else (x_211 / (4 : Int))) < (32 : Int)))) (vc_h_102 : ((x_85 = true) ↔ ((((16 : Int) * x_210) + x_212) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_201) else (0 : Int)) + (1 : Int))))) (vc_h_103 : ((x_86 = true) ↔ ((x_79 = true) ∧ (x_81 = true) ∧ (x_83 = true) ∧ (x_8 = true) ∧ (x_82 = true) ∧ (x_84 = true) ∧ (x_85 = true)))) (vc_h_104 : ((x_87 = true) ↔ ((x_211 - (2 : Int)) ≤ (0 : Int)))) (vc_h_105 : ((x_93 = true) ↔ ((0 : Int) < x_213))) (vc_h_106 : ((x_95 = true) ↔ ((0 : Int) < x_214))) (vc_h_107 : ((x_99 = true) ↔ ((0 : Int) < (x_206 - ((2 : Int) * (x_206 / (2 : Int))))))) (vc_h_108 : ((x_100 = true) ↔ ((x_206 - ((2 : Int) * (x_206 / (2 : Int)))) = (0 : Int)))) (vc_h_109 : ((x_101 = true) ↔ ((x_60 = true) ∧ (x_100 = true)))) (vc_h_110 : ((x_104 = true) ↔ ((0 : Int) < (x_209 - ((2 : Int) * (x_209 / (2 : Int))))))) (vc_h_111 : ((x_107 = true) ↔ ((0 : Int) < x_215))) (vc_h_112 : ((x_112 = true) ↔ (x_213 = (0 : Int)))) (vc_h_113 : ((x_113 = true) ↔ ((x_45 = true) ∧ (x_112 = true)))) (vc_h_114 : ((x_115 = true) ↔ (x_214 = (0 : Int)))) (vc_h_115 : ((x_116 = true) ↔ ((x_52 = true) ∧ (x_115 = true)))) (vc_h_116 : ((x_119 = true) ↔ ((x_209 - ((2 : Int) * (x_209 / (2 : Int)))) = (0 : Int)))) (vc_h_117 : ((x_120 = true) ↔ ((x_75 = true) ∧ (x_119 = true)))) (vc_h_118 : ((x_122 = true) ↔ (x_215 = (0 : Int)))) (vc_h_119 : ((x_123 = true) ↔ ((x_81 = true) ∧ (x_122 = true)))) (vc_h_120 : ((x_132 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_42 = true) ∨ (x_49 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_67 = true) ∨ (x_73 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_86 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true) ∨ (x_92 = true) ∨ (x_94 = true) ∨ (x_96 = true) ∨ (x_97 = true) ∨ (x_98 = true) ∨ (x_102 = true) ∨ (x_103 = true) ∨ (x_105 = true) ∨ (x_106 = true) ∨ (x_108 = true) ∨ (x_109 = true) ∨ (x_110 = true) ∨ (x_111 = true) ∨ (x_114 = true) ∨ (x_117 = true) ∨ (x_118 = true) ∨ (x_121 = true) ∨ (x_124 = true) ∨ (x_125 = true) ∨ (x_126 = true) ∨ (x_127 = true) ∨ (x_128 = true) ∨ (x_129 = true) ∨ (x_130 = true) ∨ (x_131 = true)))) (vc_h_121 : ((x_133 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_132 = true)))) (vc_h_122 : ((x_134 = true) ↔ ((((((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int)) - ((16 : Int) * x_193)) - (1 : Int)) ≤ (0 : Int)))) (vc_h_123 : ((x_135 = true) ↔ ((0 : Int) ≤ (if (x_134 = true) then (0 : Int) else x_216)))) (vc_h_124 : ((x_136 = true) ↔ ((if (x_134 = true) then (0 : Int) else x_216) < (if (x_29 = true) then (8 : Int) else (0 : Int))))) (vc_h_125 : ((x_137 = true) ↔ ((if (x_134 = true) then (0 : Int) else x_216) < (8 : Int)))) (vc_h_126 : ((x_138 = true) ↔ ((((16 : Int) * x_193) + (if (x_29 = true) then (((2 : Int) * (if (x_134 = true) then (0 : Int) else x_216)) + (1 : Int)) else (0 : Int))) = (((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int))))) (vc_h_127 : ((x_140 = true) ↔ ((((16 : Int) * (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int)))) + x_200) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_217) else (0 : Int)) + (1 : Int))))) (vc_h_128 : ((x_141 = true) ↔ ((x_36 = true) ∧ (x_45 = true) ∧ (x_46 = true) ∧ (x_8 = true) ∧ (x_38 = true) ∧ (x_47 = true) ∧ (x_140 = true)))) (vc_h_129 : ((x_150 = true) ↔ ((((16 : Int) * x_210) + x_212) < ((if (x_29 = true) then ((x_197 - (1 : Int)) + x_217) else (0 : Int)) + (1 : Int))))) (vc_h_130 : ((x_151 = true) ↔ ((x_79 = true) ∧ (x_81 = true) ∧ (x_83 = true) ∧ (x_8 = true) ∧ (x_82 = true) ∧ (x_84 = true) ∧ (x_150 = true)))) (vc_h_131 : ((x_181 = true) ↔ ((x_33 = true) ∨ (x_34 = true) ∨ (x_139 = true) ∨ (x_141 = true) ∨ (x_142 = true) ∨ (x_143 = true) ∨ (x_144 = true) ∨ (x_145 = true) ∨ (x_146 = true) ∨ (x_147 = true) ∨ (x_148 = true) ∨ (x_149 = true) ∨ (x_151 = true) ∨ (x_152 = true) ∨ (x_153 = true) ∨ (x_154 = true) ∨ (x_155 = true) ∨ (x_156 = true) ∨ (x_157 = true) ∨ (x_158 = true) ∨ (x_159 = true) ∨ (x_160 = true) ∨ (x_161 = true) ∨ (x_162 = true) ∨ (x_163 = true) ∨ (x_164 = true) ∨ (x_165 = true) ∨ (x_166 = true) ∨ (x_167 = true) ∨ (x_168 = true) ∨ (x_169 = true) ∨ (x_170 = true) ∨ (x_171 = true) ∨ (x_172 = true) ∨ (x_173 = true) ∨ (x_174 = true) ∨ (x_175 = true) ∨ (x_176 = true) ∨ (x_177 = true) ∨ (x_178 = true) ∨ (x_179 = true) ∨ (x_180 = true)))) (vc_h_132 : ((x_182 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_26 = true) ∧ (x_135 = true) ∧ (x_136 = true) ∧ (x_8 = true) ∧ (x_29 = true) ∧ (x_137 = true) ∧ (x_138 = true) ∧ (x_181 = true)))) (vc_h_133 : ((x_183 = true) ↔ ((x_24 = true) ∨ (x_133 = true) ∨ (x_182 = true)))) (vc_h_134 : (x_6 = true)) (vc_h_135 : (x_7 = true)) (vc_h_136 : (x_8 = true)) (vc_h_137 : (x_9 = true)) (vc_h_138 : (x_12 = true)) (vc_h_139 : (x_15 = true)) (vc_h_140 : (x_17 = true)) (vc_h_141 : (x_19 = true)) (vc_h_142 : (¬ (x_183 = true))) :
    False := by
  have h6 := vc_h_35.mp vc_h_134
  have h7 := vc_h_36.mp vc_h_135
  have h9 := vc_h_37.mp vc_h_137
  have h12 := vc_h_40.mp vc_h_138
  have h10 := vc_h_38.mp h12.2.2.1
  have h11 := vc_h_39.mp h12.2.2.2
  have h15 := vc_h_42.mp vc_h_139
  have h13 := h15.1
  have h14 := h15.2
  have hx1_odd : x_1 % 2 = 1 := by clear * - h7 h10 vc_h_5 vc_h_6 vc_h_7 h11; omega
  have h16 : x_16 = true := vc_h_43.mpr (by clear * - h6 h9; omega)
  have h18 : x_18 = true := vc_h_45.mpr (by clear * - h6 h9; omega)
  have hx4 : x_4 = 16 * (x_188 + 1) := by
    have h17 := vc_h_44.mp vc_h_140
    have h19 := vc_h_46.mp vc_h_141
    simp only [h16, h18, ite_true] at h17 h19
    clear * - h17 h19; omega
  have hn24 : ¬ (x_24 = true) := fun h => vc_h_142 (vc_h_133.mpr (Or.inl h))
  have hn133 : ¬ (x_133 = true) := fun h => vc_h_142 (vc_h_133.mpr (Or.inr (Or.inl h)))
  have hn182 : ¬ (x_182 = true) := fun h => vc_h_142 (vc_h_133.mpr (Or.inr (Or.inr h)))
  have hn20 : ¬ (x_20 = true) := fun h => by
    have h' := vc_h_47.mp h; clear * - h'; omega
  have h22 : x_22 = true := vc_h_48.mpr (by clear * - hx1_odd; omega)
  have hx192 : x_192 = x_1 / 2 + 1 := by
    have h := vc_h_8; simp only [eq_false hn20, h22, ite_true, ite_false] at h; exact h
  have h23 : ((((16 : Int) * x_0) - (1 : Int)) + x_192) + (1 : Int) < x_4 := by
    have h := vc_h_49.mp (Classical.byContradiction fun hn => hn24 (vc_h_50.mpr hn))
    simp only [vc_h_136, ite_true] at h; exact h
  have hn25 : ¬ (x_25 = true) := fun h => by
    have h' := vc_h_51.mp h; clear * - h6 h7 hx192 h'; omega
  have hx193 : x_193 = (16 * x_0 + x_1 / 2 + 1) / 16 := by
    have h := vc_h_9; simp only [eq_false hn25, ite_false] at h
    clear * - h hx192; omega
  have h26 : x_26 = true := vc_h_52.mpr (by clear * - h6 h7 hx192 hx193 hx4 h23; omega)
  have h29 : x_29 = true := vc_h_55.mpr (by clear * - h6 h7 hx193; omega)
  have hx194 : x_194 = (16 * x_0 + x_1 / 2 + 1) - 16 * x_193 + 1 := by
    clear * - vc_h_10 hx192; omega
  have hx195 : x_195 = 4 * x_1 + 1 := by
    have h := vc_h_11; simp only [h12.2.2.1, ite_true] at h; clear * - h7 h10 h; omega
  have hx196 : x_196 = 129 * x_0 + 4 * x_1 + 2 := by
    have h := vc_h_12; simp only [h12.2.2.1, ite_true] at h; clear * - h hx195; omega
  have hn35 : ¬ (x_35 = true) := fun h => by
    have h' := vc_h_59.mp h; clear * - h6 h7 hx196 h'; omega
  have hq35 : (if (x_35 = true) then (0 : Int) else (x_196 / (129 : Int))) = x_0 := by
    simp only [eq_false hn35, ite_false]; clear * - h6 h7 h10 hx196; omega
  have h36 : x_36 = true := vc_h_60.mpr (by rw [hq35]; exact h9)
  have h38 : x_38 = true := vc_h_62.mpr (by rw [hq35]; exact h6)
  have hx198 : x_198 = 4 * x_1 - 1 := by
    have h := vc_h_14; rw [hq35] at h; clear * - h hx196; omega
  have hx199 : x_199 = x_1 := by
    have h := vc_h_15; rw [hq35] at h; clear * - h hx196; omega
  have hn43 : ¬ (x_43 = true) := fun h => by
    have h' := vc_h_66.mp h; clear * - h7 hx1_odd hx198 h'; omega
  have hn44 : ¬ (x_44 = true) := fun h => by
    have h' := vc_h_67.mp h; clear * - h7 h10 hx198 h'; omega
  have hu : (if (x_43 = true) then (0 : Int) else (if (x_44 = true) then (32 : Int) else x_199)) = x_1 := by
    simp only [eq_false hn43, eq_false hn44, ite_false, hx199]
  have h45 : x_45 = true := vc_h_68.mpr (by rw [hu]; exact h7)
  have h46 : x_46 = true := vc_h_69.mpr (by rw [hu]; simp only [h38, ite_true]; exact h10)
  have h47 : x_47 = true := vc_h_70.mpr (by rw [hu]; exact h10)
  have hx200 : x_200 = x_1 / 2 := by
    have h := vc_h_16; simp only [h38, ite_true] at h; rw [hu] at h; exact h
  have h3940 : x_197 - (1 : Int) = 16 * x_193 - (if (x_41 = true) then 2 else 1) := by
    by_cases hq : x_193 = 0
    · have hn39 : ¬ (x_39 = true) := fun h => by have h' := vc_h_63.mp h; omega
      have hn40 : ¬ (x_40 = true) := fun h => by have h' := vc_h_64.mp h; omega
      have hx197 : x_197 = 0 := by have h := vc_h_13; simp only [eq_false hn39, eq_false hn40, ite_false] at h; exact h
      have hn41 : ¬ (x_41 = true) := fun h => by
        have h' := vc_h_65.mp h; rw [hx197] at h'; clear * - h'; omega
      simp only [eq_false hn41, ite_false, hx197, hq]; omega
    · have hqpos : 1 ≤ x_193 := by clear * - h6 h7 hx193 hq; omega
      have h39 : x_39 = true := vc_h_63.mpr (by omega)
      have h40 : x_40 = true := vc_h_64.mpr (by omega)
      have hx197 : x_197 = 15 + 16 * (x_193 - 1) := by
        have h := vc_h_13; simp only [h39, h40, ite_true] at h; exact h
      have h41 : x_41 = true := vc_h_65.mpr (by rw [hx197]; clear * - hqpos; omega)
      simp only [h41, ite_true, hx197]; clear * - hqpos; omega
  by_cases hr : ((16 * x_0 + x_1 / 2 + 1) - 16 * x_193) % 2 = 0
  · have hm : (if (x_27 = true) then (0 : Int) else (x_194 / (2 : Int))) = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_193) / 2 := by
      by_cases h27 : x_27 = true
      · have h27' := vc_h_53.mp h27; simp only [h27, ite_true]; clear * - hx192 hx193 h27'; omega
      · simp only [eq_false h27, ite_false]; clear * - hx193 hx194 hr; omega
    have h28 : x_28 = true := vc_h_54.mpr (by rw [hm]; clear * - hx193; omega)
    have h30 : x_30 = true := vc_h_56.mpr (by rw [hm]; simp only [h29, ite_true]; clear * - hx193; omega)
    have h31 : x_31 = true := vc_h_57.mpr (by rw [hm]; clear * - hx193; omega)
    have h32 : x_32 = true := vc_h_58.mpr (by
      simp only [h29, ite_true]; rw [hm]; clear * - hx192 hx193 hr; omega)
    have h48 : x_48 = true := vc_h_71.mpr (by
      simp only [h29, ite_true]; rw [hq35, hx200, h3940]
      have h1 := vc_h_17; rw [hm] at h1; rw [h1]
      by_cases h41 : x_41 = true
      · simp only [h41, ite_true]; clear * - hx193 hr; omega
      · simp only [eq_false h41, ite_false]; clear * - hx193 hr; omega)
    have h49 : x_49 = true := vc_h_72.mpr ⟨h36, h45, h46, vc_h_136, h38, h47, h48⟩
    have h132 : x_132 = true := vc_h_120.mpr (by or_pick 3 h49)
    exact hn133 (vc_h_121.mpr ⟨h13, h14, h26, h28, h30, vc_h_136, h29, h31, h32, h132⟩)
  · have hx216 : x_216 = ((16 * x_0 + x_1 / 2 + 1) - 16 * x_193) / 2 := by
      clear * - vc_h_32 hx192; omega
    have hm2 : (if (x_134 = true) then (0 : Int) else x_216) = x_216 := by
      by_cases h134 : x_134 = true
      · have h134' := vc_h_122.mp h134; simp only [h134, ite_true]; clear * - hx192 hx193 hx216 hr h134'; omega
      · simp only [eq_false h134, ite_false]
    have h135 : x_135 = true := vc_h_123.mpr (by rw [hm2]; clear * - hx193 hx216; omega)
    have h136 : x_136 = true := vc_h_124.mpr (by rw [hm2]; simp only [h29, ite_true]; clear * - hx193 hx216; omega)
    have h137 : x_137 = true := vc_h_125.mpr (by rw [hm2]; clear * - hx193 hx216; omega)
    have h138 : x_138 = true := vc_h_126.mpr (by
      simp only [h29, ite_true]; rw [hm2]; clear * - hx192 hx193 hx216 hr; omega)
    have h140 : x_140 = true := vc_h_127.mpr (by
      simp only [h29, ite_true]; rw [hq35, hx200, h3940]
      have h7' := vc_h_33; rw [hm2] at h7'; rw [h7']
      by_cases h41 : x_41 = true
      · simp only [h41, ite_true]; clear * - hx193 hx216 hr; omega
      · simp only [eq_false h41, ite_false]; clear * - hx193 hx216 hr; omega)
    have h141 : x_141 = true := vc_h_128.mpr ⟨h36, h45, h46, vc_h_136, h38, h47, h140⟩
    have h181 : x_181 = true := vc_h_131.mpr (by or_pick 3 h141)
    exact hn182 (vc_h_132.mpr ⟨h13, h14, h26, h135, h136, vc_h_136, h29, h137, h138, h181⟩)

private theorem core_vc_108 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) (x_93 : Bool) (x_94 : Bool) (x_95 : Bool) (x_96 : Bool) (x_97 : Bool) (x_98 : Bool) (x_99 : Bool) (x_100 : Bool) (x_101 : Bool) (x_102 : Int) (x_103 : Int) (x_104 : Int) (x_105 : Int) (x_106 : Int) (x_107 : Int) (x_108 : Int) (x_109 : Int) (x_110 : Int) (x_111 : Int) (x_112 : Int) (x_113 : Int) (x_114 : Int) (x_115 : Int) (x_116 : Int) (x_117 : Int) (x_118 : Int) (x_119 : Int) (vc_h_0 : (x_102 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_103 = ((if (x_102 < (0 : Int)) then (x_102 + (4294967296 : Int)) else x_102) / (256 : Int)))) (vc_h_2 : (x_104 = (if ((x_103 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_103 * (32 : Int)) - (4294967296 : Int)) else (x_103 * (32 : Int))))) (vc_h_3 : (x_105 = (if ((x_104 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_104 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_104 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_106 = ((((x_105 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_107 = ((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - ((2 : Int) * ((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) / (2 : Int)))))) (vc_h_6 : (x_108 = (((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) - ((2 : Int) * (((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_7 : (x_109 = (if (x_23 = true) then (((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_108) else (0 : Int)))) (vc_h_8 : (x_110 = (if (x_21 = true) then (((if (x_22 = true) then ((x_0 - (1 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_107) else x_109))) (vc_h_9 : (x_111 = (((2 : Int) * (if ((0 : Int) ≤ (x_110 + (1 : Int))) then (x_110 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_112 = (if ((0 : Int) ≤ ((x_110 + ((-1 : Int) * (x_111 / (2 : Int)))) + (1 : Int))) then ((x_110 + ((-1 : Int) * (x_111 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : (x_113 = (((2 : Int) * (if ((0 : Int) ≤ (x_110 + (1 : Int))) then (x_110 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_110 + (1 : Int))) then (x_110 + (1 : Int)) else (0 : Int))) / (2 : Int)))))) (vc_h_12 : (x_114 = (((2 : Int) * (if ((0 : Int) ≤ (x_110 + (1 : Int))) then (x_110 + (1 : Int)) else (0 : Int))) / (2 : Int)))) (vc_h_13 : (x_115 = (((32 : Int) * x_0) + ((-32 : Int) * (if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))))))) (vc_h_14 : (x_116 = ((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) - ((2 : Int) * ((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) / (2 : Int)))))) (vc_h_15 : (x_117 = (((129 : Int) * x_0) - ((129 : Int) * (if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))))))) (vc_h_16 : (x_118 = ((if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) - ((2 : Int) * ((if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) / (2 : Int)))))) (vc_h_17 : (x_119 = (((if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) / (2 : Int)) + (if (x_51 = true) then (1 : Int) else (0 : Int))))) (vc_h_18 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_19 : ((x_6 = true) ↔ (x_0 < (x_106 + (1 : Int))))) (vc_h_20 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_21 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_22 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_23 : ((x_14 = true) ↔ ((x_12 = true) ∧ (x_13 = true)))) (vc_h_24 : ((x_15 = true) ↔ ((x_11 = true) ∨ (x_14 = true)))) (vc_h_25 : ((x_16 = true) ↔ ((0 : Int) < (x_106 + (1 : Int))))) (vc_h_26 : ((x_17 = true) ↔ ((1 : Int) ≤ (x_106 + (1 : Int))))) (vc_h_27 : ((x_18 = true) ↔ ((0 : Int) < (((x_106 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_106 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_28 : ((x_19 = true) ↔ (x_3 = ((f_0 (x_106 + (1 : Int))) + ((0 : Int) - ((if (x_16 = true) then (14 : Int) else (0 : Int)) + (if (x_17 = true) then (((31 : Int) * (((x_106 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_18 = true) then (16 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_29 : ((x_20 = true) ↔ ((f_0 (x_106 + (1 : Int))) = ((if (x_16 = true) then (15 : Int) else (0 : Int)) + (if (x_17 = true) then ((16 : Int) * ((x_106 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_30 : ((x_21 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (0 : Int)))) (vc_h_31 : ((x_22 = true) ↔ ((1 : Int) ≤ x_0))) (vc_h_32 : ((x_23 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (2 : Int)))) (vc_h_33 : ((x_24 = true) ↔ ((x_110 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_34 : ((x_25 = true) ↔ (¬ (x_24 = true)))) (vc_h_35 : ((x_26 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_110 + (1 : Int))) then (x_110 + (1 : Int)) else (0 : Int))) < (x_106 + (1 : Int))))) (vc_h_36 : ((x_27 = true) ↔ ((((8 : Int) * x_112) + (7 : Int)) < (8 : Int)))) (vc_h_37 : ((x_28 = true) ↔ (x_113 = (0 : Int)))) (vc_h_38 : ((x_29 = true) ↔ (¬ (((-16 : Int) + ((((8 : Int) * x_112) + (7 : Int)) * (2 : Int))) = (-2 : Int))))) (vc_h_39 : ((x_30 = true) ↔ (¬ (x_29 = true)))) (vc_h_40 : ((x_31 = true) ↔ ((0 : Int) < x_113))) (vc_h_41 : ((x_32 = true) ↔ (((x_114 + (if (x_31 = true) then (1 : Int) else (0 : Int))) + (if (x_28 = true) then ((((8 : Int) * x_112) + (7 : Int)) / (8 : Int)) else (0 : Int))) = (x_110 + (1 : Int))))) (vc_h_42 : ((x_33 = true) ↔ (((128 : Int) * x_0) ≤ (0 : Int)))) (vc_h_43 : ((x_34 = true) ↔ ((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) < (x_106 + (1 : Int))))) (vc_h_44 : ((x_35 = true) ↔ ((0 : Int) ≤ (if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int)))))) (vc_h_45 : ((x_36 = true) ↔ ((if ((0 : Int) ≤ x_115) then x_115 else (0 : Int)) < (if (x_35 = true) then (32 : Int) else (0 : Int))))) (vc_h_46 : ((x_37 = true) ↔ ((if ((0 : Int) ≤ x_115) then x_115 else (0 : Int)) < (32 : Int)))) (vc_h_47 : ((x_38 = true) ↔ ((0 : Int) < x_116))) (vc_h_48 : ((x_39 = true) ↔ (x_116 = (0 : Int)))) (vc_h_49 : ((x_40 = true) ↔ ((x_35 = true) ∧ (x_39 = true)))) (vc_h_50 : ((x_43 = true) ↔ (((129 : Int) * x_0) ≤ (0 : Int)))) (vc_h_51 : ((x_44 = true) ↔ ((if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) < (x_106 + (1 : Int))))) (vc_h_52 : ((x_45 = true) ↔ (x_117 ≤ (0 : Int)))) (vc_h_53 : ((x_46 = true) ↔ ((124 : Int) < x_117))) (vc_h_54 : ((x_47 = true) ↔ ((0 : Int) ≤ (if (x_45 = true) then (0 : Int) else (if (x_46 = true) then (32 : Int) else ((x_117 + (3 : Int)) / (4 : Int))))))) (vc_h_55 : ((x_48 = true) ↔ ((0 : Int) ≤ (if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int)))))) (vc_h_56 : ((x_49 = true) ↔ ((if (x_45 = true) then (0 : Int) else (if (x_46 = true) then (32 : Int) else ((x_117 + (3 : Int)) / (4 : Int)))) < (if (x_48 = true) then (32 : Int) else (0 : Int))))) (vc_h_57 : ((x_50 = true) ↔ ((if (x_45 = true) then (0 : Int) else (if (x_46 = true) then (32 : Int) else ((x_117 + (3 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_58 : ((x_51 = true) ↔ ((0 : Int) < x_118))) (vc_h_59 : ((x_52 = true) ↔ (x_118 = (0 : Int)))) (vc_h_60 : ((x_53 = true) ↔ ((x_48 = true) ∧ (x_52 = true)))) (vc_h_61 : ((x_55 = true) ↔ ((x_117 - (1 : Int)) ≤ (0 : Int)))) (vc_h_62 : ((x_57 = true) ↔ ((0 : Int) ≤ (if (x_55 = true) then (0 : Int) else (if (x_56 = true) then (32 : Int) else ((x_117 + (2 : Int)) / (4 : Int))))))) (vc_h_63 : ((x_58 = true) ↔ ((if (x_55 = true) then (0 : Int) else (if (x_56 = true) then (32 : Int) else ((x_117 + (2 : Int)) / (4 : Int)))) < (if (x_48 = true) then (32 : Int) else (0 : Int))))) (vc_h_64 : ((x_59 = true) ↔ ((if (x_55 = true) then (0 : Int) else (if (x_56 = true) then (32 : Int) else ((x_117 + (2 : Int)) / (4 : Int)))) < (32 : Int)))) (vc_h_65 : ((x_61 = true) ↔ ((x_117 - (2 : Int)) ≤ (0 : Int)))) (vc_h_66 : ((x_63 = true) ↔ ((x_117 - (3 : Int)) ≤ (0 : Int)))) (vc_h_67 : ((x_65 = true) ↔ ((0 : Int) ≤ (if (x_63 = true) then (0 : Int) else (if (x_64 = true) then (32 : Int) else (x_117 / (4 : Int))))))) (vc_h_68 : ((x_66 = true) ↔ ((if (x_63 = true) then (0 : Int) else (if (x_64 = true) then (32 : Int) else (x_117 / (4 : Int)))) < (if (x_48 = true) then (32 : Int) else (0 : Int))))) (vc_h_69 : ((x_67 = true) ↔ ((if (x_63 = true) then (0 : Int) else (if (x_64 = true) then (32 : Int) else (x_117 / (4 : Int)))) < (32 : Int)))) (vc_h_70 : ((x_72 = true) ↔ (x_118 = (1 : Int)))) (vc_h_71 : ((x_73 = true) ↔ ((x_48 = true) ∧ (x_72 = true)))) (vc_h_72 : ((x_80 = true) ↔ ((x_119 + (if (x_53 = true) then ((if (x_63 = true) then (0 : Int) else (if (x_64 = true) then (32 : Int) else (x_117 / (4 : Int)))) / (32 : Int)) else (0 : Int))) < (x_114 + (1 : Int))))) (vc_h_73 : ((x_81 = true) ↔ ((x_44 = true) ∧ (x_65 = true) ∧ (x_66 = true) ∧ (x_5 = true) ∧ (x_48 = true) ∧ (x_67 = true) ∧ (x_80 = true)))) (vc_h_74 : ((x_83 = true) ↔ ((x_119 + (if (x_53 = true) then ((if (x_55 = true) then (0 : Int) else (if (x_56 = true) then (32 : Int) else ((x_117 + (2 : Int)) / (4 : Int)))) / (32 : Int)) else (0 : Int))) < (x_114 + (1 : Int))))) (vc_h_75 : ((x_84 = true) ↔ ((x_44 = true) ∧ (x_57 = true) ∧ (x_58 = true) ∧ (x_5 = true) ∧ (x_48 = true) ∧ (x_59 = true) ∧ (x_83 = true)))) (vc_h_76 : ((x_87 = true) ↔ (((((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) / (2 : Int)) + (if (x_38 = true) then (1 : Int) else (0 : Int))) + (if (x_40 = true) then ((if ((0 : Int) ≤ x_115) then x_115 else (0 : Int)) / (32 : Int)) else (0 : Int))) < (x_114 + (1 : Int))))) (vc_h_77 : ((x_88 = true) ↔ ((x_34 = true) ∧ (x_36 = true) ∧ (x_5 = true) ∧ (x_35 = true) ∧ (x_37 = true) ∧ (x_87 = true)))) (vc_h_78 : ((x_93 = true) ↔ ((((if (x_43 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) / (2 : Int)) + (if (x_73 = true) then ((if (x_45 = true) then (0 : Int) else (if (x_46 = true) then (32 : Int) else ((x_117 + (3 : Int)) / (4 : Int)))) / (32 : Int)) else (0 : Int))) < (x_114 + (if (x_31 = true) then (1 : Int) else (0 : Int)))))) (vc_h_79 : ((x_94 = true) ↔ ((x_44 = true) ∧ (x_47 = true) ∧ (x_49 = true) ∧ (x_5 = true) ∧ (x_48 = true) ∧ (x_50 = true) ∧ (x_93 = true)))) (vc_h_80 : ((x_97 = true) ↔ ((x_41 = true) ∨ (x_42 = true) ∨ (x_54 = true) ∨ (x_60 = true) ∨ (x_62 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true) ∨ (x_92 = true) ∨ (x_94 = true) ∨ (x_95 = true) ∨ (x_96 = true)))) (vc_h_81 : ((x_98 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_26 = true) ∧ (x_27 = true) ∧ (x_5 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_32 = true) ∧ (x_97 = true)))) (vc_h_82 : ((x_99 = true) ↔ ((x_79 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true) ∨ (x_92 = true) ∨ (x_94 = true) ∨ (x_95 = true) ∨ (x_96 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_54 = true) ∨ (x_60 = true) ∨ (x_62 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true)))) (vc_h_83 : ((x_100 = true) ↔ ((x_12 = true) ∧ (x_13 = true) ∧ (x_26 = true) ∧ (x_27 = true) ∧ (x_5 = true) ∧ (x_28 = true) ∧ (x_30 = true) ∧ (x_32 = true) ∧ (x_99 = true)))) (vc_h_84 : ((x_101 = true) ↔ ((x_25 = true) ∨ (x_98 = true) ∨ (x_100 = true)))) (vc_h_85 : (x_4 = true)) (vc_h_86 : (x_5 = true)) (vc_h_87 : (x_6 = true)) (vc_h_88 : (x_8 = true)) (vc_h_89 : (x_15 = true)) (vc_h_90 : (x_19 = true)) (vc_h_91 : (x_20 = true)) (vc_h_92 : (¬ (x_101 = true))) :
    False := by
  have h4 : 0 ≤ x_0 := vc_h_18.mp vc_h_85
  have h6 : x_0 < x_106 + 1 := vc_h_19.mp vc_h_87
  obtain ⟨_, _, h7b⟩ := vc_h_21.mp vc_h_88
  have h7 : x_0 - 2 * (x_0 / 2) = 0 := vc_h_20.mp h7b
  have hn98 : ¬ (x_98 = true) := fun h => vc_h_92 (vc_h_84.mpr (Or.inr (Or.inl h)))
  have hn100 : ¬ (x_100 = true) := fun h => vc_h_92 (vc_h_84.mpr (Or.inr (Or.inr h)))
  have hx110 : x_110 + 1 = x_0 / 2 := by
    by_cases h0 : x_0 = 0
    · have h21 : x_21 = true := vc_h_30.mpr (by omega)
      have hn22 : ¬ (x_22 = true) := fun h => by have := vc_h_31.mp h; omega
      have h107 := vc_h_5; have h110 := vc_h_8
      simp only [h21, eq_false hn22, ite_true, ite_false] at h107 h110
      clear * - h0 h107 h110; omega
    · have h22 : x_22 = true := vc_h_31.mpr (by clear * - h4 h0; omega)
      by_cases hm4 : x_0 - 4 * (x_0 / 4) = 0
      · have h21 : x_21 = true := vc_h_30.mpr hm4
        have h107 := vc_h_5; have h110 := vc_h_8
        simp only [h21, h22, ite_true] at h107 h110
        clear * - h4 h0 h7 hm4 h107 h110; omega
      · have hn21 : ¬ (x_21 = true) := fun h => hm4 (vc_h_30.mp h)
        have h23 : x_23 = true := vc_h_32.mpr (by clear * - h7 hm4; omega)
        have h108 := vc_h_6; have h109 := vc_h_7; have h110 := vc_h_8
        simp only [eq_false hn21, h22, h23, ite_true, ite_false] at h108 h109 h110
        clear * - h4 h0 h7 hm4 h108 h109 h110; omega
  have hx111 : x_111 = 2 * (x_0 / 2) + 1 := by clear * - h4 hx110 vc_h_9; omega
  have hx112 : x_112 = 0 := by clear * - h4 hx110 hx111 vc_h_10; omega
  have hx113 : x_113 = 0 := by clear * - h4 hx110 vc_h_11; omega
  have hx114 : x_114 = x_0 / 2 := by clear * - h4 hx110 vc_h_12; omega
  have h26 : x_26 = true := vc_h_35.mpr (by clear * - h4 h6 h7 hx110; omega)
  have h27 : x_27 = true := vc_h_36.mpr (by rw [hx112]; decide)
  have h28 : x_28 = true := vc_h_37.mpr hx113
  have hn29 : ¬ (x_29 = true) := fun h => by have := vc_h_38.mp h; rw [hx112] at this; omega
  have h30 : x_30 = true := vc_h_39.mpr hn29
  have hn31 : ¬ (x_31 = true) := fun h => by have := vc_h_40.mp h; omega
  have h32 : x_32 = true := vc_h_41.mpr (by simp only [eq_false hn31, h28, ite_true, ite_false, hx112, hx114, hx110]; omega)
  have hq33 : (if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) = x_0 := by
    by_cases h33 : x_33 = true
    · have h33' := vc_h_42.mp h33; simp only [h33, ite_true]; clear * - h4 h33'; omega
    · simp only [eq_false h33, ite_false]; omega
  have hx115 : x_115 = 0 := by have h := vc_h_13; rw [hq33] at h; clear * - h; omega
  have hx116 : x_116 = 0 := by have h := vc_h_14; rw [hq33] at h; clear * - h h7; omega
  have h34 : x_34 = true := vc_h_43.mpr (by rw [hq33]; exact h6)
  have h35 : x_35 = true := vc_h_44.mpr (by rw [hq33]; exact h4)
  have h36 : x_36 = true := vc_h_45.mpr (by simp only [h35, ite_true, hx115]; decide)
  have h37 : x_37 = true := vc_h_46.mpr (by simp only [hx115]; decide)
  have hn38 : ¬ (x_38 = true) := fun h => by have := vc_h_47.mp h; omega
  have h39 : x_39 = true := vc_h_48.mpr hx116
  have h40 : x_40 = true := vc_h_49.mpr ⟨h35, h39⟩
  have h87 : x_87 = true := vc_h_76.mpr (by
    rw [hq33]; simp only [eq_false hn38, h40, ite_true, ite_false, hx115, hx114]; omega)
  have h88 : x_88 = true := vc_h_77.mpr ⟨h34, h36, vc_h_86, h35, h37, h87⟩
  rcases vc_h_24.mp vc_h_89 with h11 | h14
  · obtain ⟨h9, h10⟩ := vc_h_22.mp h11
    have h97 : x_97 = true := vc_h_80.mpr (by or_pick 20 h88)
    exact hn98 (vc_h_81.mpr ⟨h9, h10, h26, h27, vc_h_86, h28, h30, h32, h97⟩)
  · obtain ⟨h12, h13⟩ := vc_h_23.mp h14
    have h99 : x_99 = true := vc_h_82.mpr (by or_pick 6 h88)
    exact hn100 (vc_h_83.mpr ⟨h12, h13, h26, h27, vc_h_86, h28, h30, h32, h99⟩)

private theorem core_vc_109 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (f_0 : Int → Int) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Int) (x_92 : Int) (x_93 : Int) (x_94 : Int) (x_95 : Int) (x_96 : Int) (x_97 : Int) (x_98 : Int) (x_99 : Int) (x_100 : Int) (x_101 : Int) (x_102 : Int) (x_103 : Int) (x_104 : Int) (vc_h_0 : (x_91 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_92 = ((if (x_91 < (0 : Int)) then (x_91 + (4294967296 : Int)) else x_91) / (256 : Int)))) (vc_h_2 : (x_93 = (if ((x_92 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_92 * (32 : Int)) - (4294967296 : Int)) else (x_92 * (32 : Int))))) (vc_h_3 : (x_94 = (if ((x_93 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_93 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_93 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_95 = ((((x_94 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_96 = ((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - ((2 : Int) * ((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) / (2 : Int)))))) (vc_h_6 : (x_97 = (((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) - ((2 : Int) * (((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_7 : (x_98 = (if (x_24 = true) then (((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_97) else (0 : Int)))) (vc_h_8 : (x_99 = (if (x_22 = true) then (((if (x_23 = true) then ((x_0 - (2 : Int)) / (2 : Int)) else (0 : Int)) - (1 : Int)) + x_96) else x_98))) (vc_h_9 : (x_100 = (((2 : Int) * (if ((0 : Int) ≤ (x_99 + (1 : Int))) then (x_99 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_101 = (if ((0 : Int) ≤ ((x_99 + ((-1 : Int) * (x_100 / (2 : Int)))) + (1 : Int))) then ((x_99 + ((-1 : Int) * (x_100 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : (x_102 = (((32 : Int) * x_0) + ((-32 : Int) * (if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))))))) (vc_h_12 : (x_103 = (((129 : Int) * x_0) - ((129 : Int) * (if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))))))) (vc_h_13 : (x_104 = ((if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) - ((2 : Int) * ((if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) / (2 : Int)))))) (vc_h_14 : ((x_5 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_15 : ((x_7 = true) ↔ (x_0 < (x_95 + (1 : Int))))) (vc_h_16 : ((x_8 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_17 : ((x_9 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true)))) (vc_h_18 : ((x_11 = true) ↔ (x_4 ≤ (159 : Int)))) (vc_h_19 : ((x_12 = true) ↔ ((x_10 = true) ∧ (x_11 = true)))) (vc_h_20 : ((x_13 = true) ↔ ((160 : Int) ≤ x_4))) (vc_h_21 : ((x_15 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_22 : ((x_16 = true) ↔ ((x_12 = true) ∨ (x_15 = true)))) (vc_h_23 : ((x_18 = true) ↔ ((1 : Int) ≤ (x_95 + (1 : Int))))) (vc_h_24 : ((x_19 = true) ↔ ((0 : Int) < (((x_95 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_95 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_25 : ((x_20 = true) ↔ (x_3 = ((f_0 (x_95 + (1 : Int))) + ((0 : Int) - ((if (x_17 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then (((31 : Int) * (((x_95 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_19 = true) then (15 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_26 : ((x_21 = true) ↔ ((f_0 (x_95 + (1 : Int))) = ((if (x_17 = true) then (15 : Int) else (0 : Int)) + (if (x_18 = true) then ((16 : Int) * ((x_95 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_27 : ((x_22 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (1 : Int)))) (vc_h_28 : ((x_23 = true) ↔ ((2 : Int) ≤ x_0))) (vc_h_29 : ((x_24 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (3 : Int)))) (vc_h_30 : ((x_25 = true) ↔ ((x_99 + (1 : Int)) < (if (x_6 = true) then x_3 else (0 : Int))))) (vc_h_31 : ((x_26 = true) ↔ (¬ (x_25 = true)))) (vc_h_32 : ((x_27 = true) ↔ (x_100 < (x_95 + (1 : Int))))) (vc_h_33 : ((x_28 = true) ↔ ((((8 : Int) * x_101) + (7 : Int)) < (8 : Int)))) (vc_h_34 : ((x_29 = true) ↔ ((x_100 - ((2 : Int) * (x_100 / (2 : Int)))) = (1 : Int)))) (vc_h_35 : ((x_30 = true) ↔ (¬ (((-16 : Int) + ((((8 : Int) * x_101) + (7 : Int)) * (2 : Int))) = (-2 : Int))))) (vc_h_36 : ((x_31 = true) ↔ (¬ (x_30 = true)))) (vc_h_37 : ((x_32 = true) ↔ (((x_100 / (2 : Int)) + (if (x_29 = true) then ((((8 : Int) * x_101) + (7 : Int)) / (8 : Int)) else (0 : Int))) = (x_99 + (1 : Int))))) (vc_h_38 : ((x_33 = true) ↔ (((128 : Int) * x_0) ≤ (0 : Int)))) (vc_h_39 : ((x_34 = true) ↔ ((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) < (x_95 + (1 : Int))))) (vc_h_40 : ((x_35 = true) ↔ ((0 : Int) ≤ (if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int)))))) (vc_h_41 : ((x_36 = true) ↔ ((if ((0 : Int) ≤ x_102) then x_102 else (0 : Int)) < (if (x_35 = true) then (32 : Int) else (0 : Int))))) (vc_h_42 : ((x_37 = true) ↔ ((if ((0 : Int) ≤ x_102) then x_102 else (0 : Int)) < (32 : Int)))) (vc_h_43 : ((x_40 = true) ↔ (((129 : Int) * x_0) ≤ (0 : Int)))) (vc_h_44 : ((x_41 = true) ↔ ((if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) < (x_95 + (1 : Int))))) (vc_h_45 : ((x_42 = true) ↔ (x_103 ≤ (0 : Int)))) (vc_h_46 : ((x_43 = true) ↔ ((124 : Int) < x_103))) (vc_h_47 : ((x_44 = true) ↔ ((0 : Int) ≤ (if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int)))))) (vc_h_48 : ((x_45 = true) ↔ ((0 : Int) < x_104))) (vc_h_49 : ((x_46 = true) ↔ (x_104 = (0 : Int)))) (vc_h_50 : ((x_47 = true) ↔ ((x_44 = true) ∧ (x_46 = true)))) (vc_h_51 : ((x_51 = true) ↔ ((x_103 - (3 : Int)) ≤ (0 : Int)))) (vc_h_52 : ((x_53 = true) ↔ ((0 : Int) ≤ (if (x_51 = true) then (0 : Int) else (if (x_52 = true) then (32 : Int) else (x_103 / (4 : Int))))))) (vc_h_53 : ((x_54 = true) ↔ ((if (x_51 = true) then (0 : Int) else (if (x_52 = true) then (32 : Int) else (x_103 / (4 : Int)))) < (if (x_44 = true) then (32 : Int) else (0 : Int))))) (vc_h_54 : ((x_55 = true) ↔ ((if (x_51 = true) then (0 : Int) else (if (x_52 = true) then (32 : Int) else (x_103 / (4 : Int)))) < (32 : Int)))) (vc_h_55 : ((x_58 = true) ↔ (((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) - ((2 : Int) * ((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) / (2 : Int)))) = (1 : Int)))) (vc_h_56 : ((x_59 = true) ↔ ((x_35 = true) ∧ (x_58 = true)))) (vc_h_57 : ((x_62 = true) ↔ (x_104 = (1 : Int)))) (vc_h_58 : ((x_63 = true) ↔ ((x_44 = true) ∧ (x_62 = true)))) (vc_h_59 : ((x_76 = true) ↔ ((0 : Int) < (x_100 - ((2 : Int) * (x_100 / (2 : Int))))))) (vc_h_60 : ((x_78 = true) ↔ ((((if (x_40 = true) then (0 : Int) else (((129 : Int) * x_0) / (129 : Int))) / (2 : Int)) + (if (x_63 = true) then ((if (x_51 = true) then (0 : Int) else (if (x_52 = true) then (32 : Int) else (x_103 / (4 : Int)))) / (32 : Int)) else (0 : Int))) < ((x_100 / (2 : Int)) + (if (x_76 = true) then (1 : Int) else (0 : Int)))))) (vc_h_61 : ((x_79 = true) ↔ ((x_41 = true) ∧ (x_53 = true) ∧ (x_54 = true) ∧ (x_6 = true) ∧ (x_44 = true) ∧ (x_55 = true) ∧ (x_78 = true)))) (vc_h_62 : ((x_84 = true) ↔ ((((if (x_33 = true) then (0 : Int) else (((128 : Int) * x_0) / (128 : Int))) / (2 : Int)) + (if (x_59 = true) then ((if ((0 : Int) ≤ x_102) then x_102 else (0 : Int)) / (32 : Int)) else (0 : Int))) < ((x_100 / (2 : Int)) + (if (x_76 = true) then (1 : Int) else (0 : Int)))))) (vc_h_63 : ((x_85 = true) ↔ ((x_34 = true) ∧ (x_36 = true) ∧ (x_6 = true) ∧ (x_35 = true) ∧ (x_37 = true) ∧ (x_84 = true)))) (vc_h_64 : ((x_86 = true) ↔ ((x_38 = true) ∨ (x_39 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_77 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_85 = true)))) (vc_h_65 : ((x_87 = true) ↔ ((x_10 = true) ∧ (x_11 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_6 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_86 = true)))) (vc_h_66 : ((x_88 = true) ↔ ((x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_77 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_85 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true)))) (vc_h_67 : ((x_89 = true) ↔ ((x_13 = true) ∧ (x_14 = true) ∧ (x_27 = true) ∧ (x_28 = true) ∧ (x_6 = true) ∧ (x_29 = true) ∧ (x_31 = true) ∧ (x_32 = true) ∧ (x_88 = true)))) (vc_h_68 : ((x_90 = true) ↔ ((x_26 = true) ∨ (x_87 = true) ∨ (x_89 = true)))) (vc_h_69 : (x_5 = true)) (vc_h_70 : (x_6 = true)) (vc_h_71 : (x_7 = true)) (vc_h_72 : (x_9 = true)) (vc_h_73 : (x_16 = true)) (vc_h_74 : (x_20 = true)) (vc_h_75 : (x_21 = true)) (vc_h_76 : (¬ (x_90 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_110 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (x_56 : Int) (x_57 : Int) (x_58 : Int) (x_59 : Int) (x_60 : Int) (x_61 : Int) (x_62 : Int) (vc_h_0 : (x_49 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_50 = ((if (x_49 < (0 : Int)) then (x_49 + (4294967296 : Int)) else x_49) / (256 : Int)))) (vc_h_2 : (x_51 = (if ((x_50 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_50 * (32 : Int)) - (4294967296 : Int)) else (x_50 * (32 : Int))))) (vc_h_3 : (x_52 = (if ((x_51 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_51 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_51 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_53 = ((((x_52 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_54 = ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) - ((2 : Int) * ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) / (2 : Int)))))) (vc_h_6 : (x_55 = (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - ((2 : Int) * (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) / (2 : Int)))))) (vc_h_7 : (x_56 = (if (x_19 = true) then ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) + x_55) else (0 : Int)))) (vc_h_8 : (x_57 = (if (x_17 = true) then ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) + x_54) else x_56))) (vc_h_9 : (x_58 = (((2 : Int) * (if ((0 : Int) ≤ (x_57 + (1 : Int))) then (x_57 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_59 = (if ((0 : Int) ≤ ((x_57 + ((-1 : Int) * (x_58 / (2 : Int)))) + (1 : Int))) then ((x_57 + ((-1 : Int) * (x_58 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : (x_60 = (((2 : Int) * (if ((0 : Int) ≤ (x_57 + (1 : Int))) then (x_57 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_57 + (1 : Int))) then (x_57 + (1 : Int)) else (0 : Int))) / (2 : Int)))))) (vc_h_12 : (x_61 = (((2 : Int) * (if ((0 : Int) ≤ (x_57 + (1 : Int))) then (x_57 + (1 : Int)) else (0 : Int))) / (2 : Int)))) (vc_h_13 : (x_62 = ((if (x_37 = true) then (0 : Int) else (((32 : Int) * x_0) / (32 : Int))) - ((2 : Int) * ((if (x_37 = true) then (0 : Int) else (((32 : Int) * x_0) / (32 : Int))) / (2 : Int)))))) (vc_h_14 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_15 : ((x_6 = true) ↔ (x_0 < (x_53 + (1 : Int))))) (vc_h_16 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_17 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_18 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_19 : ((x_12 = true) ↔ ((0 : Int) < (x_53 + (1 : Int))))) (vc_h_20 : ((x_13 = true) ↔ ((1 : Int) ≤ (x_53 + (1 : Int))))) (vc_h_21 : ((x_14 = true) ↔ ((0 : Int) < (((x_53 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_53 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_22 : ((x_15 = true) ↔ (x_3 = ((f_0 (x_53 + (1 : Int))) + ((0 : Int) - ((if (x_12 = true) then (14 : Int) else (0 : Int)) + (if (x_13 = true) then (((31 : Int) * (((x_53 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_14 = true) then (16 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_23 : ((x_16 = true) ↔ ((f_0 (x_53 + (1 : Int))) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * ((x_53 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_24 : ((x_17 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (0 : Int)))) (vc_h_25 : ((x_18 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_26 : ((x_19 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (2 : Int)))) (vc_h_27 : ((x_20 = true) ↔ ((x_57 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_28 : ((x_21 = true) ↔ (¬ (x_20 = true)))) (vc_h_29 : ((x_22 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_57 + (1 : Int))) then (x_57 + (1 : Int)) else (0 : Int))) < (x_53 + (1 : Int))))) (vc_h_30 : ((x_23 = true) ↔ ((((32 : Int) * x_59) + (31 : Int)) < (32 : Int)))) (vc_h_31 : ((x_24 = true) ↔ (x_60 = (0 : Int)))) (vc_h_32 : ((x_25 = true) ↔ (¬ (((((32 : Int) * x_59) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_33 : ((x_26 = true) ↔ (¬ (x_25 = true)))) (vc_h_34 : ((x_27 = true) ↔ ((0 : Int) < x_60))) (vc_h_35 : ((x_28 = true) ↔ (((x_61 + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_24 = true) then ((((32 : Int) * x_59) + (31 : Int)) / (32 : Int)) else (0 : Int))) = (x_57 + (1 : Int))))) (vc_h_36 : ((x_29 = true) ↔ (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) < x_61))) (vc_h_37 : ((x_37 = true) ↔ (((32 : Int) * x_0) ≤ (0 : Int)))) (vc_h_38 : ((x_38 = true) ↔ ((0 : Int) ≤ (if (x_37 = true) then (0 : Int) else (((32 : Int) * x_0) / (32 : Int)))))) (vc_h_39 : ((x_39 = true) ↔ ((0 : Int) < x_62))) (vc_h_40 : ((x_40 = true) ↔ (x_62 = (0 : Int)))) (vc_h_41 : ((x_41 = true) ↔ ((x_38 = true) ∧ (x_40 = true)))) (vc_h_42 : ((x_46 = true) ↔ ((x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true)))) (vc_h_43 : ((x_47 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_22 = true) ∧ (x_23 = true) ∧ (x_5 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_46 = true)))) (vc_h_44 : ((x_48 = true) ↔ ((x_21 = true) ∨ (x_47 = true)))) (vc_h_45 : (x_4 = true)) (vc_h_46 : (x_5 = true)) (vc_h_47 : (x_6 = true)) (vc_h_48 : (x_8 = true)) (vc_h_49 : (x_11 = true)) (vc_h_50 : (x_15 = true)) (vc_h_51 : (x_16 = true)) (vc_h_52 : (¬ (x_48 = true))) :
    False := by
  have h4 : 0 ≤ x_0 := vc_h_14.mp vc_h_45
  have h6 : x_0 < x_53 + 1 := vc_h_15.mp vc_h_47
  obtain ⟨_, _, h7b⟩ := vc_h_17.mp vc_h_48
  have h7 : x_0 - 2 * (x_0 / 2) = 0 := vc_h_16.mp h7b
  obtain ⟨h9, h10⟩ := vc_h_18.mp vc_h_49
  have hn21 : ¬ (x_21 = true) := fun h => vc_h_52 (vc_h_44.mpr (Or.inl h))
  have hn47 : ¬ (x_47 = true) := fun h => vc_h_52 (vc_h_44.mpr (Or.inr h))
  have h12 : x_12 = true := vc_h_19.mpr (by clear * - h4 h6; omega)
  have h13 : x_13 = true := vc_h_20.mpr (by clear * - h4 h6; omega)
  have hx3 : x_3 = (x_53 + 2) / 2 := by
    have h15 := vc_h_22.mp vc_h_50
    have h16 := vc_h_23.mp vc_h_51
    simp only [h12, h13, ite_true] at h15 h16
    by_cases h14 : x_14 = true
    · have h14' := vc_h_21.mp h14; simp only [h14, ite_true] at h15; clear * - h4 h6 h14' h15 h16; omega
    · have h14' : ¬ (0 < (x_53 + 1 - 1) - 2 * ((x_53 + 1 - 1) / 2)) := fun h => h14 (vc_h_21.mpr h)
      simp only [eq_false h14, ite_false] at h15; clear * - h4 h6 h14' h15 h16; omega
  have hn18 : ¬ (x_18 = true) := fun h => by have := vc_h_25.mp h; clear * - h7 this; omega
  have hx57 : x_57 = x_0 / 2 := by
    by_cases hm4 : x_0 - 4 * (x_0 / 4) = 0
    · have h17 : x_17 = true := vc_h_24.mpr hm4
      have h54 := vc_h_5; have h57 := vc_h_8
      simp only [h17, eq_false hn18, ite_true, ite_false] at h54 h57
      clear * - h4 h7 hm4 h54 h57; omega
    · have hn17 : ¬ (x_17 = true) := fun h => hm4 (vc_h_24.mp h)
      have h19 : x_19 = true := vc_h_26.mpr (by clear * - h7 hm4; omega)
      have h55 := vc_h_6; have h56 := vc_h_7; have h57 := vc_h_8
      simp only [eq_false hn17, eq_false hn18, h19, ite_true, ite_false] at h55 h56 h57
      clear * - h4 h7 hm4 h55 h56 h57; omega
  have h20 : x_57 + 1 < x_3 := by
    have h := vc_h_27.mp (Classical.byContradiction fun hn => hn21 (vc_h_28.mpr hn))
    simp only [vc_h_46, ite_true] at h; exact h
  have hx58 : x_58 = 2 * (x_0 / 2 + 1) + 1 := by clear * - h4 hx57 vc_h_9; omega
  have hx59 : x_59 = 0 := by clear * - h4 hx57 hx58 vc_h_10; omega
  have hx60 : x_60 = 0 := by clear * - h4 hx57 vc_h_11; omega
  have hx61 : x_61 = x_0 / 2 + 1 := by clear * - h4 hx57 vc_h_12; omega
  have h22 : x_22 = true := vc_h_29.mpr (by clear * - h4 hx57 hx3 h20; omega)
  have h23 : x_23 = true := vc_h_30.mpr (by rw [hx59]; decide)
  have h24 : x_24 = true := vc_h_31.mpr hx60
  have hn25 : ¬ (x_25 = true) := fun h => by have := vc_h_32.mp h; rw [hx59] at this; omega
  have h26 : x_26 = true := vc_h_33.mpr hn25
  have hn27 : ¬ (x_27 = true) := fun h => by have := vc_h_34.mp h; omega
  have h28 : x_28 = true := vc_h_35.mpr (by simp only [eq_false hn27, h24, ite_true, ite_false, hx59, hx61, hx57]; omega)
  have h29 : x_29 = true := vc_h_36.mpr (by simp only [eq_false hn18, ite_false, hx61]; omega)
  have h46 : x_46 = true := vc_h_42.mpr (Or.inl h29)
  exact hn47 (vc_h_43.mpr ⟨h9, h10, h22, h23, vc_h_46, h24, h26, h28, h46⟩)

private theorem core_vc_111 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ ((x_2 * (2 : Int)) = (62 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (32 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ ((0 : Int) < (x_1 - ((2 : Int) * (x_1 / (2 : Int))))))) (vc_h_8 : ((x_17 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_9 : ((x_18 = true) ↔ ((((x_0 / (2 : Int)) + (if (x_17 = true) then (1 : Int) else (0 : Int))) + (if (x_6 = true) then (x_2 / (32 : Int)) else (0 : Int))) = ((((x_1 / (2 : Int)) + (if (x_16 = true) then (1 : Int) else (0 : Int))) + (if (x_12 = true) then (x_3 / (32 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_10 : ((x_22 = true) ↔ ((x_8 = true) ∧ (x_9 = true)))) (vc_h_11 : ((x_61 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_12 : ((x_78 = true) ↔ (((((129 : Int) * x_0) + (1 : Int)) + (((((((((x_2 + x_2) + x_2) + x_2) + (x_2 / (32 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_22 = true) then (1 : Int) else (0 : Int)))) < ((((129 : Int) * x_1) + (1 : Int)) + (((((((((x_3 + x_3) + x_3) + x_3) + (x_3 / (32 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_61 = true) then (1 : Int) else (0 : Int))))))) (vc_h_13 : ((x_79 = true) ↔ ((x_19 = true) ∨ (x_21 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_23 = true) ∨ (x_20 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true)))) (vc_h_14 : (x_10 = true)) (vc_h_15 : (x_15 = true)) (vc_h_16 : (x_18 = true)) (vc_h_17 : (¬ (x_79 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_112 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) (x_91 : Bool) (x_92 : Bool) :
    let d_0 : Int := (x_2 - ((2 : Int) * (x_2 / (2 : Int))))
    let d_1 : Int := (x_4 * (2 : Int))
    let d_2 : Int := (x_3 - ((2 : Int) * (x_3 / (2 : Int))))
    let d_3 : Int := (x_5 * (2 : Int))
    let d_4 : Int := (x_3 / (2 : Int))
    let d_5 : Int := (if (x_19 = true) then (1 : Int) else (0 : Int))
    let d_6 : Int := (d_4 + d_5)
    let d_7 : Int := (x_5 / (32 : Int))
    let d_8 : Int := (if (x_14 = true) then d_7 else (0 : Int))
    let d_9 : Int := (d_6 + d_8)
    let d_10 : Int := (x_2 / (2 : Int))
    let d_11 : Int := (if (x_24 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (x_4 / (32 : Int))
    let d_14 : Int := (if (x_8 = true) then d_13 else (0 : Int))
    let d_15 : Int := (d_12 + d_14)
    let d_16 : Int := (d_9 - (1 : Int))
    ((x_8 = true) ↔ (d_0 = (0 : Int))) →
    ((x_9 = true) ↔ (¬ (d_1 = (62 : Int)))) →
    ((x_10 = true) ↔ (¬ (x_9 = true))) →
    ((x_12 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_10 = true) ∧ (x_11 = true))) →
    ((x_14 = true) ↔ (d_2 = (0 : Int))) →
    ((x_15 = true) ↔ (¬ (d_3 = (62 : Int)))) →
    ((x_16 = true) ↔ (¬ (x_15 = true))) →
    ((x_17 = true) ↔ (x_5 < (32 : Int))) →
    ((x_18 = true) ↔ ((x_6 = true) ∧ (x_13 = true) ∧ (x_14 = true) ∧ (x_16 = true) ∧ (x_17 = true))) →
    ((x_19 = true) ↔ ((0 : Int) < d_2)) →
    ((x_20 = true) ↔ ((32 : Int) ≤ x_0)) →
    ((x_21 = true) ↔ (x_0 ≤ (32 : Int))) →
    ((x_22 = true) ↔ ((32 : Int) ≤ x_1)) →
    ((x_23 = true) ↔ (x_1 ≤ (32 : Int))) →
    ((x_24 = true) ↔ ((0 : Int) < d_0)) →
    ((x_25 = true) ↔ (d_15 = d_16)) →
    ((x_26 = true) ↔ (x_0 = x_1)) →
    ((x_27 = true) ↔ (x_2 < x_3)) →
    ((x_28 = true) ↔ (x_2 = x_3)) →
    ((x_30 = true) ↔ (x_4 = x_5)) →
    ((x_31 = true) ↔ ((x_29 = true) ∨ (x_30 = true))) →
    ((x_32 = true) ↔ ((x_28 = true) ∧ (x_31 = true))) →
    ((x_33 = true) ↔ ((x_27 = true) ∨ (x_32 = true))) →
    ((x_34 = true) ↔ ((x_26 = true) ∧ (x_33 = true))) →
    ((x_92 = true) ↔ ((x_34 = true) ∨ (x_36 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_37 = true) ∨ (x_35 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_87 = true) ∨ (x_88 = true) ∨ (x_89 = true) ∨ (x_90 = true) ∨ (x_91 = true))) →
    (x_12 = true) →
    (x_18 = true) →
    (x_20 = true) →
    (x_21 = true) →
    (x_22 = true) →
    (x_23 = true) →
    (x_25 = true) →
    (¬ (x_92 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_113 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Int) (x_45 : Int) (x_46 : Int) (x_47 : Int) (x_48 : Int) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (x_56 : Int) (vc_h_0 : (x_44 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_45 = ((if (x_44 < (0 : Int)) then (x_44 + (4294967296 : Int)) else x_44) / (256 : Int)))) (vc_h_2 : (x_46 = (if ((x_45 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_45 * (32 : Int)) - (4294967296 : Int)) else (x_45 * (32 : Int))))) (vc_h_3 : (x_47 = (if ((x_46 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_46 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_46 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_48 = ((((x_47 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_49 = ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) - ((2 : Int) * ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) / (2 : Int)))))) (vc_h_6 : (x_50 = (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - ((2 : Int) * (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) / (2 : Int)))))) (vc_h_7 : (x_51 = (if (x_19 = true) then ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) + x_50) else (0 : Int)))) (vc_h_8 : (x_52 = (if (x_17 = true) then ((((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) - (1 : Int)) + x_49) else x_51))) (vc_h_9 : (x_53 = (((2 : Int) * (if ((0 : Int) ≤ (x_52 + (1 : Int))) then (x_52 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_54 = (if ((0 : Int) ≤ ((x_52 + ((-1 : Int) * (x_53 / (2 : Int)))) + (1 : Int))) then ((x_52 + ((-1 : Int) * (x_53 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : (x_55 = (((2 : Int) * (if ((0 : Int) ≤ (x_52 + (1 : Int))) then (x_52 + (1 : Int)) else (0 : Int))) - ((2 : Int) * (((2 : Int) * (if ((0 : Int) ≤ (x_52 + (1 : Int))) then (x_52 + (1 : Int)) else (0 : Int))) / (2 : Int)))))) (vc_h_12 : (x_56 = (((2 : Int) * (if ((0 : Int) ≤ (x_52 + (1 : Int))) then (x_52 + (1 : Int)) else (0 : Int))) / (2 : Int)))) (vc_h_13 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_14 : ((x_6 = true) ↔ (x_0 < (x_48 + (1 : Int))))) (vc_h_15 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (0 : Int)))) (vc_h_16 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_17 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_18 : ((x_12 = true) ↔ ((0 : Int) < (x_48 + (1 : Int))))) (vc_h_19 : ((x_13 = true) ↔ ((1 : Int) ≤ (x_48 + (1 : Int))))) (vc_h_20 : ((x_14 = true) ↔ ((0 : Int) < (((x_48 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_48 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_21 : ((x_15 = true) ↔ (x_3 = ((f_0 (x_48 + (1 : Int))) + ((0 : Int) - ((if (x_12 = true) then (14 : Int) else (0 : Int)) + (if (x_13 = true) then (((31 : Int) * (((x_48 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_14 = true) then (16 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_22 : ((x_16 = true) ↔ ((f_0 (x_48 + (1 : Int))) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * ((x_48 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_23 : ((x_17 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (0 : Int)))) (vc_h_24 : ((x_18 = true) ↔ ((0 : Int) < (x_0 - ((2 : Int) * (x_0 / (2 : Int))))))) (vc_h_25 : ((x_19 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (2 : Int)))) (vc_h_26 : ((x_20 = true) ↔ ((x_52 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_27 : ((x_21 = true) ↔ (¬ (x_20 = true)))) (vc_h_28 : ((x_22 = true) ↔ (((2 : Int) * (if ((0 : Int) ≤ (x_52 + (1 : Int))) then (x_52 + (1 : Int)) else (0 : Int))) < (x_48 + (1 : Int))))) (vc_h_29 : ((x_23 = true) ↔ ((((32 : Int) * x_54) + (31 : Int)) < (32 : Int)))) (vc_h_30 : ((x_24 = true) ↔ (x_55 = (0 : Int)))) (vc_h_31 : ((x_25 = true) ↔ (¬ (((((32 : Int) * x_54) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_32 : ((x_26 = true) ↔ (¬ (x_25 = true)))) (vc_h_33 : ((x_27 = true) ↔ ((0 : Int) < x_55))) (vc_h_34 : ((x_28 = true) ↔ (((x_56 + (if (x_27 = true) then (1 : Int) else (0 : Int))) + (if (x_24 = true) then ((((32 : Int) * x_54) + (31 : Int)) / (32 : Int)) else (0 : Int))) = (x_52 + (1 : Int))))) (vc_h_35 : ((x_29 = true) ↔ (((x_0 / (2 : Int)) + (if (x_18 = true) then (1 : Int) else (0 : Int))) < x_56))) (vc_h_36 : ((x_41 = true) ↔ ((x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true)))) (vc_h_37 : ((x_42 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_22 = true) ∧ (x_23 = true) ∧ (x_5 = true) ∧ (x_24 = true) ∧ (x_26 = true) ∧ (x_28 = true) ∧ (x_41 = true)))) (vc_h_38 : ((x_43 = true) ↔ ((x_21 = true) ∨ (x_42 = true)))) (vc_h_39 : (x_4 = true)) (vc_h_40 : (x_5 = true)) (vc_h_41 : (x_6 = true)) (vc_h_42 : (x_8 = true)) (vc_h_43 : (x_11 = true)) (vc_h_44 : (x_15 = true)) (vc_h_45 : (x_16 = true)) (vc_h_46 : (¬ (x_43 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_114 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Int) (x_44 : Int) (x_45 : Int) (x_46 : Int) (x_47 : Int) (x_48 : Int) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (vc_h_0 : (x_43 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_44 = ((if (x_43 < (0 : Int)) then (x_43 + (4294967296 : Int)) else x_43) / (256 : Int)))) (vc_h_2 : (x_45 = (if ((x_44 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_44 * (32 : Int)) - (4294967296 : Int)) else (x_44 * (32 : Int))))) (vc_h_3 : (x_46 = (if ((x_45 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_45 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_45 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_47 = ((((x_46 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_48 = (((x_0 / (2 : Int)) - (1 : Int)) - ((2 : Int) * (((x_0 / (2 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_6 : (x_49 = (((x_0 / (2 : Int)) - (1 : Int)) + ((x_0 / (2 : Int)) - ((2 : Int) * ((x_0 / (2 : Int)) / (2 : Int))))))) (vc_h_7 : (x_50 = (if (x_17 = true) then (((x_0 / (2 : Int)) - (1 : Int)) + x_48) else (if (x_18 = true) then x_49 else (0 : Int))))) (vc_h_8 : (x_51 = (((2 : Int) * (if ((0 : Int) ≤ (x_50 + (1 : Int))) then (x_50 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_9 : (x_52 = (if ((0 : Int) ≤ ((x_50 + ((-1 : Int) * (x_51 / (2 : Int)))) + (1 : Int))) then ((x_50 + ((-1 : Int) * (x_51 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_10 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_11 : ((x_6 = true) ↔ (x_0 < (x_47 + (1 : Int))))) (vc_h_12 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_13 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_14 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_15 : ((x_13 = true) ↔ ((1 : Int) ≤ (x_47 + (1 : Int))))) (vc_h_16 : ((x_14 = true) ↔ ((0 : Int) < (((x_47 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_47 + (1 : Int)) - (1 : Int)) / (2 : Int))))))) (vc_h_17 : ((x_15 = true) ↔ (x_3 = ((f_0 (x_47 + (1 : Int))) + ((0 : Int) - ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then (((31 : Int) * (((x_47 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_14 = true) then (15 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_18 : ((x_16 = true) ↔ ((f_0 (x_47 + (1 : Int))) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * ((x_47 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_19 : ((x_17 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (1 : Int)))) (vc_h_20 : ((x_18 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (3 : Int)))) (vc_h_21 : ((x_19 = true) ↔ ((x_50 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_22 : ((x_20 = true) ↔ (¬ (x_19 = true)))) (vc_h_23 : ((x_21 = true) ↔ (x_51 < (x_47 + (1 : Int))))) (vc_h_24 : ((x_22 = true) ↔ ((((32 : Int) * x_52) + (31 : Int)) < (32 : Int)))) (vc_h_25 : ((x_23 = true) ↔ ((x_51 - ((2 : Int) * (x_51 / (2 : Int)))) = (1 : Int)))) (vc_h_26 : ((x_24 = true) ↔ (¬ (((((32 : Int) * x_52) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_27 : ((x_25 = true) ↔ (¬ (x_24 = true)))) (vc_h_28 : ((x_26 = true) ↔ (((x_51 / (2 : Int)) + (if (x_23 = true) then ((((32 : Int) * x_52) + (31 : Int)) / (32 : Int)) else (0 : Int))) = (x_50 + (1 : Int))))) (vc_h_29 : ((x_28 = true) ↔ ((1 : Int) ≤ x_51))) (vc_h_30 : ((x_29 = true) ↔ ((x_0 / (2 : Int)) < (if (x_28 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_50 + (1 : Int))) then (x_50 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int))))) (vc_h_31 : ((x_40 = true) ↔ ((x_27 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true)))) (vc_h_32 : ((x_41 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_21 = true) ∧ (x_22 = true) ∧ (x_5 = true) ∧ (x_23 = true) ∧ (x_25 = true) ∧ (x_26 = true) ∧ (x_40 = true)))) (vc_h_33 : ((x_42 = true) ↔ ((x_20 = true) ∨ (x_41 = true)))) (vc_h_34 : (x_4 = true)) (vc_h_35 : (x_5 = true)) (vc_h_36 : (x_6 = true)) (vc_h_37 : (x_8 = true)) (vc_h_38 : (x_11 = true)) (vc_h_39 : (x_15 = true)) (vc_h_40 : (x_16 = true)) (vc_h_41 : (¬ (x_42 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_115 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (vc_h_0 : ((x_6 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_1 : ((x_7 = true) ↔ (¬ ((x_2 * (2 : Int)) = (62 : Int))))) (vc_h_2 : ((x_8 = true) ↔ (¬ (x_7 = true)))) (vc_h_3 : ((x_10 = true) ↔ ((x_4 = true) ∧ (x_5 = true) ∧ (x_6 = true) ∧ (x_8 = true) ∧ (x_9 = true)))) (vc_h_4 : ((x_12 = true) ↔ ((x_1 - ((2 : Int) * (x_1 / (2 : Int)))) = (1 : Int)))) (vc_h_5 : ((x_14 = true) ↔ (x_3 < (32 : Int)))) (vc_h_6 : ((x_15 = true) ↔ ((x_4 = true) ∧ (x_11 = true) ∧ (x_12 = true) ∧ (x_13 = true) ∧ (x_14 = true)))) (vc_h_7 : ((x_16 = true) ↔ (((x_0 / (2 : Int)) + (if (x_6 = true) then (x_2 / (32 : Int)) else (0 : Int))) = (((x_1 / (2 : Int)) + (if (x_12 = true) then (x_3 / (32 : Int)) else (0 : Int))) - (1 : Int))))) (vc_h_8 : ((x_20 = true) ↔ ((x_8 = true) ∧ (x_9 = true)))) (vc_h_9 : ((x_59 = true) ↔ ((x_13 = true) ∧ (x_14 = true)))) (vc_h_10 : ((x_76 = true) ↔ (((((129 : Int) * x_0) + (1 : Int)) + (((((((((x_2 + x_2) + x_2) + x_2) + (x_2 / (32 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_9 = true) then (1 : Int) else (0 : Int))) + (if (x_20 = true) then (1 : Int) else (0 : Int)))) < ((((129 : Int) * x_1) + (1 : Int)) + (((((((((x_3 + x_3) + x_3) + x_3) + (x_3 / (32 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_14 = true) then (1 : Int) else (0 : Int))) + (if (x_59 = true) then (1 : Int) else (0 : Int))))))) (vc_h_11 : ((x_77 = true) ↔ ((x_17 = true) ∨ (x_19 = true) ∨ (x_22 = true) ∨ (x_23 = true) ∨ (x_24 = true) ∨ (x_25 = true) ∨ (x_26 = true) ∨ (x_27 = true) ∨ (x_28 = true) ∨ (x_29 = true) ∨ (x_30 = true) ∨ (x_31 = true) ∨ (x_32 = true) ∨ (x_33 = true) ∨ (x_34 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_21 = true) ∨ (x_18 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true)))) (vc_h_12 : (x_10 = true)) (vc_h_13 : (x_15 = true)) (vc_h_14 : (x_16 = true)) (vc_h_15 : (¬ (x_77 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_116 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (f_0 : Int → Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Int) (x_49 : Int) (x_50 : Int) (x_51 : Int) (x_52 : Int) (x_53 : Int) (x_54 : Int) (x_55 : Int) (x_56 : Int) (x_57 : Int) (x_58 : Int) (vc_h_0 : (x_48 = ((if (x_2 ≥ (2147483648 : Int)) then (x_2 - (4294967296 : Int)) else x_2) + (255 : Int)))) (vc_h_1 : (x_49 = ((if (x_48 < (0 : Int)) then (x_48 + (4294967296 : Int)) else x_48) / (256 : Int)))) (vc_h_2 : (x_50 = (if ((x_49 * (32 : Int)) ≥ (2147483648 : Int)) then ((x_49 * (32 : Int)) - (4294967296 : Int)) else (x_49 * (32 : Int))))) (vc_h_3 : (x_51 = (if ((x_50 + ((- x_1) - (1 : Int))) < (0 : Int)) then ((x_50 + ((- x_1) - (1 : Int))) + (4294967296 : Int)) else (x_50 + ((- x_1) - (1 : Int)))))) (vc_h_4 : (x_52 = ((((x_51 / (4 : Int)) * (464320789 : Int)) / (4294967296 : Int)) / (4 : Int)))) (vc_h_5 : (x_53 = (((x_52 + (1 : Int)) - (1 : Int)) - ((2 : Int) * (((x_52 + (1 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_6 : (x_54 = (((x_0 / (2 : Int)) - (1 : Int)) - ((2 : Int) * (((x_0 / (2 : Int)) - (1 : Int)) / (2 : Int)))))) (vc_h_7 : (x_55 = (((x_0 / (2 : Int)) - (1 : Int)) + ((x_0 / (2 : Int)) - ((2 : Int) * ((x_0 / (2 : Int)) / (2 : Int))))))) (vc_h_8 : (x_56 = (if (x_21 = true) then (((x_0 / (2 : Int)) - (1 : Int)) + x_54) else (if (x_22 = true) then x_55 else (0 : Int))))) (vc_h_9 : (x_57 = (((2 : Int) * (if ((0 : Int) ≤ (x_56 + (1 : Int))) then (x_56 + (1 : Int)) else (0 : Int))) + (1 : Int)))) (vc_h_10 : (x_58 = (if ((0 : Int) ≤ ((x_56 + ((-1 : Int) * (x_57 / (2 : Int)))) + (1 : Int))) then ((x_56 + ((-1 : Int) * (x_57 / (2 : Int)))) + (1 : Int)) else (0 : Int)))) (vc_h_11 : ((x_4 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_12 : ((x_6 = true) ↔ (x_0 < (x_52 + (1 : Int))))) (vc_h_13 : ((x_7 = true) ↔ ((x_0 - ((2 : Int) * (x_0 / (2 : Int)))) = (1 : Int)))) (vc_h_14 : ((x_8 = true) ↔ ((x_5 = true) ∧ (x_6 = true) ∧ (x_7 = true)))) (vc_h_15 : ((x_11 = true) ↔ ((x_9 = true) ∧ (x_10 = true)))) (vc_h_16 : ((x_12 = true) ↔ ((0 : Int) < (x_52 + (1 : Int))))) (vc_h_17 : ((x_13 = true) ↔ ((1 : Int) ≤ (x_52 + (1 : Int))))) (vc_h_18 : ((x_14 = true) ↔ ((0 : Int) < x_53))) (vc_h_19 : ((x_15 = true) ↔ (x_3 = ((f_0 (x_52 + (1 : Int))) + ((0 : Int) - ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then (((31 : Int) * (((x_52 + (1 : Int)) - (1 : Int)) / (2 : Int))) + (if (x_14 = true) then (15 : Int) else (0 : Int))) else (0 : Int)))))))) (vc_h_20 : ((x_16 = true) ↔ ((f_0 (x_52 + (1 : Int))) = ((if (x_12 = true) then (15 : Int) else (0 : Int)) + (if (x_13 = true) then ((16 : Int) * ((x_52 + (1 : Int)) - (1 : Int))) else (0 : Int)))))) (vc_h_21 : ((x_17 = true) ↔ (x_53 = (0 : Int)))) (vc_h_22 : ((x_18 = true) ↔ ((x_13 = true) ∧ (x_17 = true)))) (vc_h_23 : ((x_19 = true) ↔ (x_53 = (1 : Int)))) (vc_h_24 : ((x_20 = true) ↔ ((x_13 = true) ∧ (x_19 = true)))) (vc_h_25 : ((x_21 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (1 : Int)))) (vc_h_26 : ((x_22 = true) ↔ ((x_0 - ((4 : Int) * (x_0 / (4 : Int)))) = (3 : Int)))) (vc_h_27 : ((x_23 = true) ↔ ((x_56 + (1 : Int)) < (if (x_5 = true) then x_3 else (0 : Int))))) (vc_h_28 : ((x_24 = true) ↔ (¬ (x_23 = true)))) (vc_h_29 : ((x_25 = true) ↔ (x_57 < (x_52 + (1 : Int))))) (vc_h_30 : ((x_26 = true) ↔ ((((32 : Int) * x_58) + (31 : Int)) < (32 : Int)))) (vc_h_31 : ((x_27 = true) ↔ ((x_57 - ((2 : Int) * (x_57 / (2 : Int)))) = (1 : Int)))) (vc_h_32 : ((x_28 = true) ↔ (¬ (((((32 : Int) * x_58) + (31 : Int)) * (2 : Int)) = (62 : Int))))) (vc_h_33 : ((x_29 = true) ↔ (¬ (x_28 = true)))) (vc_h_34 : ((x_30 = true) ↔ (((x_57 / (2 : Int)) + (if (x_27 = true) then ((((32 : Int) * x_58) + (31 : Int)) / (32 : Int)) else (0 : Int))) = (x_56 + (1 : Int))))) (vc_h_35 : ((x_32 = true) ↔ ((1 : Int) ≤ x_57))) (vc_h_36 : ((x_33 = true) ↔ ((x_0 / (2 : Int)) < (if (x_32 = true) then (((2 : Int) * (if ((0 : Int) ≤ (x_56 + (1 : Int))) then (x_56 + (1 : Int)) else (0 : Int))) / (2 : Int)) else (0 : Int))))) (vc_h_37 : ((x_34 = true) ↔ (((32 : Int) * x_0) ≤ (0 : Int)))) (vc_h_38 : ((x_45 = true) ↔ ((x_31 = true) ∨ (x_33 = true) ∨ (x_35 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true)))) (vc_h_39 : ((x_46 = true) ↔ ((x_9 = true) ∧ (x_10 = true) ∧ (x_25 = true) ∧ (x_26 = true) ∧ (x_5 = true) ∧ (x_27 = true) ∧ (x_29 = true) ∧ (x_30 = true) ∧ (x_45 = true)))) (vc_h_40 : ((x_47 = true) ↔ ((x_24 = true) ∨ (x_46 = true)))) (vc_h_41 : (x_4 = true)) (vc_h_42 : (x_5 = true)) (vc_h_43 : (x_6 = true)) (vc_h_44 : (x_8 = true)) (vc_h_45 : (x_11 = true)) (vc_h_46 : (x_15 = true)) (vc_h_47 : (x_16 = true)) (vc_h_48 : (¬ (x_47 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_117 :
    False →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_118 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (x_38 : Bool) (x_39 : Bool) (x_40 : Bool) (x_41 : Bool) (x_42 : Bool) (x_43 : Bool) (x_44 : Bool) (x_45 : Bool) (x_46 : Bool) (x_47 : Bool) (x_48 : Bool) (x_49 : Bool) (x_50 : Bool) (x_51 : Bool) (x_52 : Bool) (x_53 : Bool) (x_54 : Bool) (x_55 : Bool) (x_56 : Bool) (x_57 : Bool) (x_58 : Bool) (x_59 : Bool) (x_60 : Bool) (x_61 : Bool) (x_62 : Bool) (x_63 : Bool) (x_64 : Bool) (x_65 : Bool) (x_66 : Bool) (x_67 : Bool) (x_68 : Bool) (x_69 : Bool) (x_70 : Bool) (x_71 : Bool) (x_72 : Bool) (x_73 : Bool) (x_74 : Bool) (x_75 : Bool) (x_76 : Bool) (x_77 : Bool) (x_78 : Bool) (x_79 : Bool) (x_80 : Bool) (x_81 : Bool) (x_82 : Bool) (x_83 : Bool) (x_84 : Bool) (x_85 : Bool) (x_86 : Bool) (x_87 : Bool) (x_88 : Bool) (x_89 : Bool) (x_90 : Bool) :
    let d_0 : Int := (x_2 - ((2 : Int) * (x_2 / (2 : Int))))
    let d_1 : Int := (x_4 * (2 : Int))
    let d_2 : Int := (x_3 - ((2 : Int) * (x_3 / (2 : Int))))
    let d_3 : Int := (x_5 * (2 : Int))
    let d_4 : Int := (x_3 / (2 : Int))
    let d_5 : Int := (x_5 / (32 : Int))
    let d_6 : Int := (if (x_14 = true) then d_5 else (0 : Int))
    let d_7 : Int := (d_4 + d_6)
    let d_8 : Int := (x_2 / (2 : Int))
    let d_9 : Int := (x_4 / (32 : Int))
    let d_10 : Int := (if (x_8 = true) then d_9 else (0 : Int))
    let d_11 : Int := (d_8 + d_10)
    let d_12 : Int := (d_7 - (1 : Int))
    ((x_8 = true) ↔ (d_0 = (1 : Int))) →
    ((x_9 = true) ↔ (¬ (d_1 = (62 : Int)))) →
    ((x_10 = true) ↔ (¬ (x_9 = true))) →
    ((x_12 = true) ↔ ((x_6 = true) ∧ (x_7 = true) ∧ (x_8 = true) ∧ (x_10 = true) ∧ (x_11 = true))) →
    ((x_14 = true) ↔ (d_2 = (1 : Int))) →
    ((x_15 = true) ↔ (¬ (d_3 = (62 : Int)))) →
    ((x_16 = true) ↔ (¬ (x_15 = true))) →
    ((x_17 = true) ↔ (x_5 < (32 : Int))) →
    ((x_18 = true) ↔ ((x_6 = true) ∧ (x_13 = true) ∧ (x_14 = true) ∧ (x_16 = true) ∧ (x_17 = true))) →
    ((x_19 = true) ↔ ((32 : Int) ≤ x_0)) →
    ((x_20 = true) ↔ (x_0 ≤ (32 : Int))) →
    ((x_21 = true) ↔ ((32 : Int) ≤ x_1)) →
    ((x_22 = true) ↔ (x_1 ≤ (32 : Int))) →
    ((x_23 = true) ↔ (d_11 = d_12)) →
    ((x_24 = true) ↔ (x_0 = x_1)) →
    ((x_25 = true) ↔ (x_2 < x_3)) →
    ((x_26 = true) ↔ (x_2 = x_3)) →
    ((x_28 = true) ↔ (x_4 = x_5)) →
    ((x_29 = true) ↔ ((x_27 = true) ∨ (x_28 = true))) →
    ((x_30 = true) ↔ ((x_26 = true) ∧ (x_29 = true))) →
    ((x_31 = true) ↔ ((x_25 = true) ∨ (x_30 = true))) →
    ((x_32 = true) ↔ ((x_24 = true) ∧ (x_31 = true))) →
    ((x_90 = true) ↔ ((x_32 = true) ∨ (x_34 = true) ∨ (x_36 = true) ∨ (x_37 = true) ∨ (x_38 = true) ∨ (x_39 = true) ∨ (x_40 = true) ∨ (x_41 = true) ∨ (x_42 = true) ∨ (x_43 = true) ∨ (x_44 = true) ∨ (x_45 = true) ∨ (x_46 = true) ∨ (x_47 = true) ∨ (x_48 = true) ∨ (x_49 = true) ∨ (x_50 = true) ∨ (x_51 = true) ∨ (x_52 = true) ∨ (x_53 = true) ∨ (x_54 = true) ∨ (x_35 = true) ∨ (x_33 = true) ∨ (x_55 = true) ∨ (x_56 = true) ∨ (x_57 = true) ∨ (x_58 = true) ∨ (x_59 = true) ∨ (x_60 = true) ∨ (x_61 = true) ∨ (x_62 = true) ∨ (x_63 = true) ∨ (x_64 = true) ∨ (x_65 = true) ∨ (x_66 = true) ∨ (x_67 = true) ∨ (x_68 = true) ∨ (x_69 = true) ∨ (x_70 = true) ∨ (x_71 = true) ∨ (x_72 = true) ∨ (x_73 = true) ∨ (x_74 = true) ∨ (x_75 = true) ∨ (x_76 = true) ∨ (x_77 = true) ∨ (x_78 = true) ∨ (x_79 = true) ∨ (x_80 = true) ∨ (x_81 = true) ∨ (x_82 = true) ∨ (x_83 = true) ∨ (x_84 = true) ∨ (x_85 = true) ∨ (x_86 = true) ∨ (x_87 = true) ∨ (x_88 = true) ∨ (x_89 = true))) →
    (x_12 = true) →
    (x_18 = true) →
    (x_19 = true) →
    (x_20 = true) →
    (x_21 = true) →
    (x_22 = true) →
    (x_23 = true) →
    (¬ (x_90 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_119 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_2 + x_2)
    let d_7 : Int := (d_6 + x_2)
    let d_8 : Int := (d_7 + x_2)
    let d_9 : Int := (d_5 + d_8)
    let d_10 : Int := (d_4 - (1 : Int))
    ((x_4 = true) ↔ (d_9 = d_10)) →
    (x_4 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_120 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_2 + x_2)
    let d_9 : Int := (d_8 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_7 + d_10)
    let d_12 : Int := (d_6 - (1 : Int))
    ((x_5 = true) ↔ (d_11 = d_12)) →
    ((x_7 = true) ↔ (d_11 < d_6)) →
    ((x_13 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true))) →
    (x_5 = true) →
    (¬ (x_13 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_121 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_2 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (d_11 + x_2)
    let d_13 : Int := (d_9 + d_12)
    let d_14 : Int := (d_8 - (1 : Int))
    ((x_5 = true) ↔ (d_13 = d_14)) →
    ((x_7 = true) ↔ (d_13 < d_8)) →
    ((x_13 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true))) →
    (x_5 = true) →
    (¬ (x_13 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_122 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_1 + x_1)
    let d_7 : Int := (d_6 + x_1)
    let d_8 : Int := (d_7 + x_1)
    let d_9 : Int := (d_5 + d_8)
    let d_10 : Int := (d_4 - (1 : Int))
    ((x_4 = true) ↔ (d_9 = d_10)) →
    (x_4 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_123 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_2 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (d_8 + d_11)
    let d_13 : Int := (d_7 - (1 : Int))
    ((x_5 = true) ↔ (d_12 = d_13)) →
    (x_5 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_124 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_1 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (d_8 + d_11)
    let d_13 : Int := (d_7 - (1 : Int))
    ((x_5 = true) ↔ (d_12 = d_13)) →
    (x_5 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_125 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_1 + x_1)
    let d_9 : Int := (d_8 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (d_7 + d_10)
    let d_12 : Int := (d_6 - (1 : Int))
    ((x_5 = true) ↔ (d_11 = d_12)) →
    ((x_6 = true) ↔ (d_11 < d_6)) →
    ((x_11 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_5 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_126 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_1 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (d_11 + x_1)
    let d_13 : Int := (d_9 + d_12)
    let d_14 : Int := (d_8 - (1 : Int))
    ((x_5 = true) ↔ (d_13 = d_14)) →
    ((x_6 = true) ↔ (d_13 < d_8)) →
    ((x_11 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_5 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_127 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_2 + x_2)
    let d_7 : Int := (d_6 + x_2)
    let d_8 : Int := (d_7 + x_2)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_5 + d_10)
    let d_12 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_11 = d_12)) →
    ((x_7 = true) ↔ (d_11 < d_4)) →
    ((x_13 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true))) →
    (x_5 = true) →
    (¬ (x_13 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_128 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_2 + x_2)
    let d_9 : Int := (d_8 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_7 + d_12)
    let d_14 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_13 = d_14)) →
    ((x_8 = true) ↔ (d_13 < d_6)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_129 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_2 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (d_11 + x_2)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_9 + d_14)
    let d_16 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    ((x_8 = true) ↔ (d_15 < d_8)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_130 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_2 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_8 + d_13)
    let d_15 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_14 = d_15)) →
    ((x_8 = true) ↔ (d_14 < d_7)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_131 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_1 + x_1)
    let d_7 : Int := (d_6 + x_1)
    let d_8 : Int := (d_7 + x_1)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_5 + d_10)
    let d_12 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_11 = d_12)) →
    ((x_6 = true) ↔ (d_11 < d_4)) →
    ((x_11 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_5 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_132 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_1 + x_1)
    let d_9 : Int := (d_8 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_7 + d_12)
    let d_14 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_13 = d_14)) →
    ((x_7 = true) ↔ (d_13 < d_6)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_133 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_1 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_8 + d_13)
    let d_15 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_14 = d_15)) →
    ((x_7 = true) ↔ (d_14 < d_7)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_134 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_1 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (d_11 + x_1)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_9 + d_14)
    let d_16 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    ((x_7 = true) ↔ (d_15 < d_8)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_135 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_2 + x_2)
    let d_7 : Int := (d_6 + x_2)
    let d_8 : Int := (d_7 + x_2)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_10 + d_9)
    let d_12 : Int := (d_5 + d_11)
    let d_13 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_12 = d_13)) →
    (x_5 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_136 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_2 + x_2)
    let d_9 : Int := (d_8 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_12 + d_11)
    let d_14 : Int := (d_7 + d_13)
    let d_15 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_14 = d_15)) →
    ((x_8 = true) ↔ (d_14 < d_6)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_137 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_2 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_13 + d_12)
    let d_15 : Int := (d_8 + d_14)
    let d_16 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    (x_6 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_138 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_2 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (d_11 + x_2)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_14 + d_13)
    let d_16 : Int := (d_9 + d_15)
    let d_17 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_16 = d_17)) →
    ((x_8 = true) ↔ (d_16 < d_8)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_139 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_1 + x_1)
    let d_9 : Int := (d_8 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_12 + d_11)
    let d_14 : Int := (d_7 + d_13)
    let d_15 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_14 = d_15)) →
    ((x_7 = true) ↔ (d_14 < d_6)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_140 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_1 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_13 + d_12)
    let d_15 : Int := (d_8 + d_14)
    let d_16 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    (x_6 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_141 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_1 + x_1)
    let d_7 : Int := (d_6 + x_1)
    let d_8 : Int := (d_7 + x_1)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_10 + d_9)
    let d_12 : Int := (d_5 + d_11)
    let d_13 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_12 = d_13)) →
    (x_5 = true) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_142 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_1 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (d_11 + x_1)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_14 + d_13)
    let d_16 : Int := (d_9 + d_15)
    let d_17 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_16 = d_17)) →
    ((x_7 = true) ↔ (d_16 < d_8)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_143 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_2 + x_2)
    let d_9 : Int := (d_8 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_12 + d_11)
    let d_14 : Int := (d_13 + d_11)
    let d_15 : Int := (d_7 + d_14)
    let d_16 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    ((x_8 = true) ↔ (d_15 < d_6)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_144 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_2 + x_2)
    let d_7 : Int := (d_6 + x_2)
    let d_8 : Int := (d_7 + x_2)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_10 + d_9)
    let d_12 : Int := (d_11 + d_9)
    let d_13 : Int := (d_5 + d_12)
    let d_14 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_13 = d_14)) →
    ((x_7 = true) ↔ (d_13 < d_4)) →
    ((x_13 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true))) →
    (x_5 = true) →
    (¬ (x_13 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_145 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_2 + x_2)
    let d_10 : Int := (d_9 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_13 + d_12)
    let d_15 : Int := (d_14 + d_12)
    let d_16 : Int := (d_8 + d_15)
    let d_17 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_16 = d_17)) →
    ((x_8 = true) ↔ (d_16 < d_7)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_146 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) :
    let d_0 : Int := ((32 : Int) * x_1)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_2 + x_2)
    let d_11 : Int := (d_10 + x_2)
    let d_12 : Int := (d_11 + x_2)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_14 + d_13)
    let d_16 : Int := (d_15 + d_13)
    let d_17 : Int := (d_9 + d_16)
    let d_18 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_17 = d_18)) →
    ((x_8 = true) ↔ (d_17 < d_8)) →
    ((x_14 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true) ∨ (x_12 = true) ∨ (x_13 = true))) →
    (x_6 = true) →
    (¬ (x_14 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_147 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := ((32 : Int) * x_0)
    let d_6 : Int := (x_1 + x_1)
    let d_7 : Int := (d_6 + x_1)
    let d_8 : Int := (d_7 + x_1)
    let d_9 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_10 : Int := (d_8 + d_9)
    let d_11 : Int := (d_10 + d_9)
    let d_12 : Int := (d_11 + d_9)
    let d_13 : Int := (d_5 + d_12)
    let d_14 : Int := (d_4 - (1 : Int))
    ((x_5 = true) ↔ (d_13 = d_14)) →
    ((x_6 = true) ↔ (d_13 < d_4)) →
    ((x_11 = true) ↔ ((x_6 = true) ∨ (x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true))) →
    (x_5 = true) →
    (¬ (x_11 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_148 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := ((32 : Int) * x_0)
    let d_8 : Int := (x_1 + x_1)
    let d_9 : Int := (d_8 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_12 : Int := (d_10 + d_11)
    let d_13 : Int := (d_12 + d_11)
    let d_14 : Int := (d_13 + d_11)
    let d_15 : Int := (d_7 + d_14)
    let d_16 : Int := (d_6 - (1 : Int))
    ((x_6 = true) ↔ (d_15 = d_16)) →
    ((x_7 = true) ↔ (d_15 < d_6)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_149 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := ((32 : Int) * x_0)
    let d_9 : Int := (x_1 + x_1)
    let d_10 : Int := (d_9 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_13 : Int := (d_11 + d_12)
    let d_14 : Int := (d_13 + d_12)
    let d_15 : Int := (d_14 + d_12)
    let d_16 : Int := (d_8 + d_15)
    let d_17 : Int := (d_7 - (1 : Int))
    ((x_6 = true) ↔ (d_16 = d_17)) →
    ((x_7 = true) ↔ (d_16 < d_7)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_150 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) :
    let d_0 : Int := ((32 : Int) * x_2)
    let d_1 : Int := (x_3 + x_3)
    let d_2 : Int := (d_1 + x_3)
    let d_3 : Int := (d_2 + x_3)
    let d_4 : Int := (if (x_5 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := ((32 : Int) * x_0)
    let d_10 : Int := (x_1 + x_1)
    let d_11 : Int := (d_10 + x_1)
    let d_12 : Int := (d_11 + x_1)
    let d_13 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_14 : Int := (d_12 + d_13)
    let d_15 : Int := (d_14 + d_13)
    let d_16 : Int := (d_15 + d_13)
    let d_17 : Int := (d_9 + d_16)
    let d_18 : Int := (d_8 - (1 : Int))
    ((x_6 = true) ↔ (d_17 = d_18)) →
    ((x_7 = true) ↔ (d_17 < d_8)) →
    ((x_12 = true) ↔ ((x_7 = true) ∨ (x_8 = true) ∨ (x_9 = true) ∨ (x_10 = true) ∨ (x_11 = true))) →
    (x_6 = true) →
    (¬ (x_12 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_151 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((32 : Int) * x_0)
    let d_1 : Int := (x_1 + x_1)
    let d_2 : Int := (d_1 + x_1)
    let d_3 : Int := (d_2 + x_1)
    let d_4 : Int := (d_0 + d_3)
    let d_5 : Int := (d_4 + (1 : Int))
    let d_6 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_7 : Int := (d_3 + d_6)
    let d_8 : Int := (d_0 + d_7)
    ((x_5 = true) ↔ ((x_2 = true) ∧ (x_3 = true) ∧ (x_4 = true))) →
    ((x_7 = true) ↔ (d_8 = d_5)) →
    ((x_8 = true) ↔ ((x_6 = true) ∨ (x_7 = true))) →
    (x_5 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_152 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((32 : Int) * x_0)
    let d_1 : Int := (x_1 + x_1)
    let d_2 : Int := (d_1 + x_1)
    let d_3 : Int := (d_2 + x_1)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_0 + d_6)
    let d_8 : Int := (d_7 + (1 : Int))
    let d_9 : Int := (d_6 + d_4)
    let d_10 : Int := (d_0 + d_9)
    ((x_5 = true) ↔ ((x_2 = true) ∧ (x_3 = true) ∧ (x_4 = true))) →
    ((x_7 = true) ↔ (d_10 = d_8)) →
    ((x_8 = true) ↔ ((x_6 = true) ∨ (x_7 = true))) →
    (x_5 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_153 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((32 : Int) * x_0)
    let d_1 : Int := (x_1 + x_1)
    let d_2 : Int := (d_1 + x_1)
    let d_3 : Int := (d_2 + x_1)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_0 + d_5)
    let d_7 : Int := (d_6 + (1 : Int))
    let d_8 : Int := (d_5 + d_4)
    let d_9 : Int := (d_0 + d_8)
    ((x_5 = true) ↔ ((x_2 = true) ∧ (x_3 = true) ∧ (x_4 = true))) →
    ((x_7 = true) ↔ (d_9 = d_7)) →
    ((x_8 = true) ↔ ((x_6 = true) ∨ (x_7 = true))) →
    (x_5 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_154 (x_0 : Int) (x_1 : Int) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := ((32 : Int) * x_0)
    let d_1 : Int := (x_1 + x_1)
    let d_2 : Int := (d_1 + x_1)
    let d_3 : Int := (d_2 + x_1)
    let d_4 : Int := (if (x_4 = true) then (1 : Int) else (0 : Int))
    let d_5 : Int := (d_3 + d_4)
    let d_6 : Int := (d_5 + d_4)
    let d_7 : Int := (d_6 + d_4)
    let d_8 : Int := (d_0 + d_7)
    let d_9 : Int := (d_8 + (1 : Int))
    let d_10 : Int := (d_7 + d_4)
    let d_11 : Int := (d_0 + d_10)
    ((x_5 = true) ↔ ((x_2 = true) ∧ (x_3 = true) ∧ (x_4 = true))) →
    ((x_7 = true) ↔ (d_11 = d_9)) →
    ((x_8 = true) ↔ ((x_6 = true) ∨ (x_7 = true))) →
    (x_5 = true) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_155 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := ((2 : Int) * x_0)
    let d_1 : Int := (d_0 - (1 : Int))
    let d_2 : Int := (d_1 - (-1 : Int))
    let d_3 : Int := ((-1 : Int) + d_2)
    let d_4 : Int := (d_0 + (1 : Int))
    let d_5 : Int := ((-2 : Int) + d_4)
    ((x_2 = true) ↔ (x_0 < (8 : Int))) →
    ((x_3 = true) ↔ ((x_1 = true) ∧ (x_2 = true))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ (d_3 < (16 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∨ (x_5 = true))) →
    ((x_7 = true) ↔ (d_5 < (16 : Int))) →
    ((x_8 = true) ↔ ((x_4 = true) ∨ (x_7 = true))) →
    ((x_9 = true) ↔ ((x_6 = true) ∧ (x_8 = true))) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_156 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) :
    let d_0 : Int := ((2 : Int) * x_0)
    let d_1 : Int := (d_0 - (-1 : Int))
    let d_2 : Int := ((-1 : Int) + d_1)
    let d_3 : Int := (d_0 + (2 : Int))
    let d_4 : Int := ((-2 : Int) + d_3)
    ((x_2 = true) ↔ (x_0 < (8 : Int))) →
    ((x_3 = true) ↔ ((x_1 = true) ∧ (x_2 = true))) →
    ((x_4 = true) ↔ (¬ (x_3 = true))) →
    ((x_5 = true) ↔ (d_2 < (16 : Int))) →
    ((x_6 = true) ↔ ((x_4 = true) ∨ (x_5 = true))) →
    ((x_7 = true) ↔ (d_4 < (16 : Int))) →
    ((x_8 = true) ↔ ((x_4 = true) ∨ (x_7 = true))) →
    ((x_9 = true) ↔ ((x_6 = true) ∧ (x_8 = true))) →
    (¬ (x_9 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_157 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (d_0 - (-1 : Int))
    let d_2 : Int := ((-1 : Int) + d_1)
    ((x_2 = true) ↔ (x_0 < (32 : Int))) →
    ((x_4 = true) ↔ ((x_1 = true) ∧ (x_2 = true) ∧ (x_3 = true))) →
    ((x_5 = true) ↔ (¬ (x_4 = true))) →
    ((x_6 = true) ↔ (d_2 < (16 : Int))) →
    ((x_7 = true) ↔ ((x_5 = true) ∨ (x_6 = true))) →
    (¬ (x_7 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_158 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) :
    let d_0 : Int := (x_0 / (2 : Int))
    let d_1 : Int := (x_0 - ((2 : Int) * (x_0 / (2 : Int))))
    let d_2 : Int := (if (x_6 = true) then (1 : Int) else (0 : Int))
    let d_3 : Int := (d_0 + d_2)
    let d_4 : Int := (d_3 - (1 : Int))
    let d_5 : Int := (d_4 - (-1 : Int))
    let d_6 : Int := ((-1 : Int) + d_5)
    ((x_2 = true) ↔ (x_0 < (32 : Int))) →
    ((x_4 = true) ↔ ((x_1 = true) ∧ (x_2 = true) ∧ (x_3 = true))) →
    ((x_5 = true) ↔ (¬ (x_4 = true))) →
    ((x_6 = true) ↔ ((0 : Int) < d_1)) →
    ((x_7 = true) ↔ (d_6 < (16 : Int))) →
    ((x_8 = true) ↔ ((x_5 = true) ∨ (x_7 = true))) →
    (¬ (x_8 = true)) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_159 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (vc_h_0 : ((x_1 = true) ↔ ((x_0 / (32 : Int)) = (0 : Int)))) (vc_h_1 : ((x_2 = true) ↔ (¬ ((x_0 * (2 : Int)) = (62 : Int))))) (vc_h_2 : ((x_3 = true) ↔ (¬ (x_2 = true)))) (vc_h_3 : ((x_4 = true) ↔ (x_0 < (32 : Int)))) (vc_h_4 : ((x_5 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_6 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (1 : Int)))) (vc_h_6 : ((x_7 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (2 : Int)))) (vc_h_7 : ((x_8 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (3 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (4 : Int)))) (vc_h_9 : ((x_10 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (5 : Int)))) (vc_h_10 : ((x_11 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (6 : Int)))) (vc_h_11 : ((x_12 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (7 : Int)))) (vc_h_12 : ((x_13 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (8 : Int)))) (vc_h_13 : ((x_14 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (9 : Int)))) (vc_h_14 : ((x_15 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (10 : Int)))) (vc_h_15 : ((x_16 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (11 : Int)))) (vc_h_16 : ((x_17 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (12 : Int)))) (vc_h_17 : ((x_18 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (13 : Int)))) (vc_h_18 : ((x_19 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (14 : Int)))) (vc_h_19 : ((x_20 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (15 : Int)))) (vc_h_20 : ((x_21 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (16 : Int)))) (vc_h_21 : ((x_22 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (17 : Int)))) (vc_h_22 : ((x_23 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (18 : Int)))) (vc_h_23 : ((x_24 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (19 : Int)))) (vc_h_24 : ((x_25 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (20 : Int)))) (vc_h_25 : ((x_26 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (21 : Int)))) (vc_h_26 : ((x_27 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (22 : Int)))) (vc_h_27 : ((x_28 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (23 : Int)))) (vc_h_28 : ((x_29 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (24 : Int)))) (vc_h_29 : ((x_30 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (25 : Int)))) (vc_h_30 : ((x_31 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (26 : Int)))) (vc_h_31 : ((x_32 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (27 : Int)))) (vc_h_32 : ((x_33 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (28 : Int)))) (vc_h_33 : ((x_34 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (29 : Int)))) (vc_h_34 : ((x_35 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (30 : Int)))) (vc_h_35 : ((x_36 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (31 : Int)))) (vc_h_36 : ((x_37 = true) ↔ ((((2705 : Int) * (x_0 / (32 : Int))) + ((-1 : Int) * (((((((((((((((((((((((((((((((((-34 : Int) * (if (x_5 = true) then (1 : Int) else (0 : Int))) + ((-68 : Int) * (if (x_6 = true) then (1 : Int) else (0 : Int)))) + ((-102 : Int) * (if (x_7 = true) then (1 : Int) else (0 : Int)))) + ((-136 : Int) * (if (x_8 = true) then (1 : Int) else (0 : Int)))) + ((-170 : Int) * (if (x_9 = true) then (1 : Int) else (0 : Int)))) + ((-204 : Int) * (if (x_10 = true) then (1 : Int) else (0 : Int)))) + ((-238 : Int) * (if (x_11 = true) then (1 : Int) else (0 : Int)))) + ((-272 : Int) * (if (x_12 = true) then (1 : Int) else (0 : Int)))) + ((-306 : Int) * (if (x_13 = true) then (1 : Int) else (0 : Int)))) + ((-340 : Int) * (if (x_14 = true) then (1 : Int) else (0 : Int)))) + ((-374 : Int) * (if (x_15 = true) then (1 : Int) else (0 : Int)))) + ((-408 : Int) * (if (x_16 = true) then (1 : Int) else (0 : Int)))) + ((-442 : Int) * (if (x_17 = true) then (1 : Int) else (0 : Int)))) + ((-476 : Int) * (if (x_18 = true) then (1 : Int) else (0 : Int)))) + ((-510 : Int) * (if (x_19 = true) then (1 : Int) else (0 : Int)))) + ((-544 : Int) * (if (x_20 = true) then (1 : Int) else (0 : Int)))) + ((-578 : Int) * (if (x_21 = true) then (1 : Int) else (0 : Int)))) + ((-612 : Int) * (if (x_22 = true) then (1 : Int) else (0 : Int)))) + ((-646 : Int) * (if (x_23 = true) then (1 : Int) else (0 : Int)))) + ((-680 : Int) * (if (x_24 = true) then (1 : Int) else (0 : Int)))) + ((-714 : Int) * (if (x_25 = true) then (1 : Int) else (0 : Int)))) + ((-748 : Int) * (if (x_26 = true) then (1 : Int) else (0 : Int)))) + ((-782 : Int) * (if (x_27 = true) then (1 : Int) else (0 : Int)))) + ((-816 : Int) * (if (x_28 = true) then (1 : Int) else (0 : Int)))) + ((-850 : Int) * (if (x_29 = true) then (1 : Int) else (0 : Int)))) + ((-884 : Int) * (if (x_30 = true) then (1 : Int) else (0 : Int)))) + ((-918 : Int) * (if (x_31 = true) then (1 : Int) else (0 : Int)))) + ((-952 : Int) * (if (x_32 = true) then (1 : Int) else (0 : Int)))) + ((-986 : Int) * (if (x_33 = true) then (1 : Int) else (0 : Int)))) + ((-1020 : Int) * (if (x_34 = true) then (1 : Int) else (0 : Int)))) + ((-1054 : Int) * (if (x_35 = true) then (1 : Int) else (0 : Int)))) + ((-1088 : Int) * (if (x_36 = true) then (1 : Int) else (0 : Int)))))) ≤ (1090 : Int)))) (vc_h_37 : (x_1 = true)) (vc_h_38 : (x_3 = true)) (vc_h_39 : (x_4 = true)) (vc_h_40 : (¬ (x_37 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_160 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (x_35 : Bool) (x_36 : Bool) (x_37 : Bool) (vc_h_0 : ((x_1 = true) ↔ ((x_0 / (32 : Int)) = (0 : Int)))) (vc_h_1 : ((x_2 = true) ↔ (¬ ((x_0 * (2 : Int)) = (62 : Int))))) (vc_h_2 : ((x_3 = true) ↔ (¬ (x_2 = true)))) (vc_h_3 : ((x_4 = true) ↔ (x_0 < (32 : Int)))) (vc_h_4 : ((x_5 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (0 : Int)))) (vc_h_5 : ((x_6 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (1 : Int)))) (vc_h_6 : ((x_7 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (2 : Int)))) (vc_h_7 : ((x_8 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (3 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (4 : Int)))) (vc_h_9 : ((x_10 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (5 : Int)))) (vc_h_10 : ((x_11 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (6 : Int)))) (vc_h_11 : ((x_12 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (7 : Int)))) (vc_h_12 : ((x_13 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (8 : Int)))) (vc_h_13 : ((x_14 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (9 : Int)))) (vc_h_14 : ((x_15 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (10 : Int)))) (vc_h_15 : ((x_16 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (11 : Int)))) (vc_h_16 : ((x_17 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (12 : Int)))) (vc_h_17 : ((x_18 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (13 : Int)))) (vc_h_18 : ((x_19 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (14 : Int)))) (vc_h_19 : ((x_20 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (15 : Int)))) (vc_h_20 : ((x_21 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (16 : Int)))) (vc_h_21 : ((x_22 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (17 : Int)))) (vc_h_22 : ((x_23 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (18 : Int)))) (vc_h_23 : ((x_24 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (19 : Int)))) (vc_h_24 : ((x_25 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (20 : Int)))) (vc_h_25 : ((x_26 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (21 : Int)))) (vc_h_26 : ((x_27 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (22 : Int)))) (vc_h_27 : ((x_28 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (23 : Int)))) (vc_h_28 : ((x_29 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (24 : Int)))) (vc_h_29 : ((x_30 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (25 : Int)))) (vc_h_30 : ((x_31 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (26 : Int)))) (vc_h_31 : ((x_32 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (27 : Int)))) (vc_h_32 : ((x_33 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (28 : Int)))) (vc_h_33 : ((x_34 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (29 : Int)))) (vc_h_34 : ((x_35 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (30 : Int)))) (vc_h_35 : ((x_36 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (31 : Int)))) (vc_h_36 : ((x_37 = true) ↔ ((((2705 : Int) * (x_0 / (32 : Int))) + ((-1 : Int) * (((((((((((((((((((((((((((((((((-36 : Int) * (if (x_5 = true) then (1 : Int) else (0 : Int))) + ((-70 : Int) * (if (x_6 = true) then (1 : Int) else (0 : Int)))) + ((-104 : Int) * (if (x_7 = true) then (1 : Int) else (0 : Int)))) + ((-138 : Int) * (if (x_8 = true) then (1 : Int) else (0 : Int)))) + ((-172 : Int) * (if (x_9 = true) then (1 : Int) else (0 : Int)))) + ((-206 : Int) * (if (x_10 = true) then (1 : Int) else (0 : Int)))) + ((-240 : Int) * (if (x_11 = true) then (1 : Int) else (0 : Int)))) + ((-274 : Int) * (if (x_12 = true) then (1 : Int) else (0 : Int)))) + ((-308 : Int) * (if (x_13 = true) then (1 : Int) else (0 : Int)))) + ((-342 : Int) * (if (x_14 = true) then (1 : Int) else (0 : Int)))) + ((-376 : Int) * (if (x_15 = true) then (1 : Int) else (0 : Int)))) + ((-410 : Int) * (if (x_16 = true) then (1 : Int) else (0 : Int)))) + ((-444 : Int) * (if (x_17 = true) then (1 : Int) else (0 : Int)))) + ((-478 : Int) * (if (x_18 = true) then (1 : Int) else (0 : Int)))) + ((-512 : Int) * (if (x_19 = true) then (1 : Int) else (0 : Int)))) + ((-546 : Int) * (if (x_20 = true) then (1 : Int) else (0 : Int)))) + ((-580 : Int) * (if (x_21 = true) then (1 : Int) else (0 : Int)))) + ((-614 : Int) * (if (x_22 = true) then (1 : Int) else (0 : Int)))) + ((-648 : Int) * (if (x_23 = true) then (1 : Int) else (0 : Int)))) + ((-682 : Int) * (if (x_24 = true) then (1 : Int) else (0 : Int)))) + ((-716 : Int) * (if (x_25 = true) then (1 : Int) else (0 : Int)))) + ((-750 : Int) * (if (x_26 = true) then (1 : Int) else (0 : Int)))) + ((-784 : Int) * (if (x_27 = true) then (1 : Int) else (0 : Int)))) + ((-818 : Int) * (if (x_28 = true) then (1 : Int) else (0 : Int)))) + ((-852 : Int) * (if (x_29 = true) then (1 : Int) else (0 : Int)))) + ((-886 : Int) * (if (x_30 = true) then (1 : Int) else (0 : Int)))) + ((-920 : Int) * (if (x_31 = true) then (1 : Int) else (0 : Int)))) + ((-954 : Int) * (if (x_32 = true) then (1 : Int) else (0 : Int)))) + ((-988 : Int) * (if (x_33 = true) then (1 : Int) else (0 : Int)))) + ((-1022 : Int) * (if (x_34 = true) then (1 : Int) else (0 : Int)))) + ((-1056 : Int) * (if (x_35 = true) then (1 : Int) else (0 : Int)))) + ((-1090 : Int) * (if (x_36 = true) then (1 : Int) else (0 : Int)))))) ≤ (1090 : Int)))) (vc_h_37 : (x_1 = true)) (vc_h_38 : (x_3 = true)) (vc_h_39 : (x_4 = true)) (vc_h_40 : (¬ (x_37 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_161 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (vc_h_0 : ((x_1 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_1 : ((x_2 = true) ↔ (x_0 = (0 : Int)))) (vc_h_2 : ((x_3 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (1 : Int)))) (vc_h_3 : ((x_4 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (2 : Int)))) (vc_h_4 : ((x_5 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (3 : Int)))) (vc_h_5 : ((x_6 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (4 : Int)))) (vc_h_6 : ((x_7 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (5 : Int)))) (vc_h_7 : ((x_8 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (6 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (7 : Int)))) (vc_h_9 : ((x_10 = true) ↔ ((1090 : Int) ≤ ((1090 : Int) + (((2705 : Int) * (x_0 / (8 : Int))) + ((-1 : Int) * ((((((((-17 : Int) * (if (x_3 = true) then (1 : Int) else (0 : Int))) + ((-34 : Int) * (if (x_4 = true) then (1 : Int) else (0 : Int)))) + ((-51 : Int) * (if (x_5 = true) then (1 : Int) else (0 : Int)))) + ((-68 : Int) * (if (x_6 = true) then (1 : Int) else (0 : Int)))) + ((-85 : Int) * (if (x_7 = true) then (1 : Int) else (0 : Int)))) + ((-102 : Int) * (if (x_8 = true) then (1 : Int) else (0 : Int)))) + ((-119 : Int) * (if (x_9 = true) then (1 : Int) else (0 : Int)))))))))) (vc_h_10 : (x_1 = true)) (vc_h_11 : (x_2 = true)) (vc_h_12 : (¬ (x_10 = true))) :
    False := by
  dlf_dag_omega

private theorem core_vc_162 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (x_11 : Bool) (x_12 : Bool) (x_13 : Bool) (x_14 : Bool) (x_15 : Bool) (x_16 : Bool) (x_17 : Bool) (x_18 : Bool) (x_19 : Bool) (x_20 : Bool) (x_21 : Bool) (x_22 : Bool) (x_23 : Bool) (x_24 : Bool) (x_25 : Bool) (x_26 : Bool) (x_27 : Bool) (x_28 : Bool) (x_29 : Bool) (x_30 : Bool) (x_31 : Bool) (x_32 : Bool) (x_33 : Bool) (x_34 : Bool) (vc_h_0 : ((x_1 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_1 : ((x_2 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (0 : Int)))) (vc_h_2 : ((x_3 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (1 : Int)))) (vc_h_3 : ((x_4 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (2 : Int)))) (vc_h_4 : ((x_5 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (3 : Int)))) (vc_h_5 : ((x_6 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (4 : Int)))) (vc_h_6 : ((x_7 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (5 : Int)))) (vc_h_7 : ((x_8 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (6 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (7 : Int)))) (vc_h_9 : ((x_10 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (8 : Int)))) (vc_h_10 : ((x_11 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (9 : Int)))) (vc_h_11 : ((x_12 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (10 : Int)))) (vc_h_12 : ((x_13 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (11 : Int)))) (vc_h_13 : ((x_14 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (12 : Int)))) (vc_h_14 : ((x_15 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (13 : Int)))) (vc_h_15 : ((x_16 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (14 : Int)))) (vc_h_16 : ((x_17 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (15 : Int)))) (vc_h_17 : ((x_18 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (16 : Int)))) (vc_h_18 : ((x_19 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (17 : Int)))) (vc_h_19 : ((x_20 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (18 : Int)))) (vc_h_20 : ((x_21 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (19 : Int)))) (vc_h_21 : ((x_22 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (20 : Int)))) (vc_h_22 : ((x_23 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (21 : Int)))) (vc_h_23 : ((x_24 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (22 : Int)))) (vc_h_24 : ((x_25 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (23 : Int)))) (vc_h_25 : ((x_26 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (24 : Int)))) (vc_h_26 : ((x_27 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (25 : Int)))) (vc_h_27 : ((x_28 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (26 : Int)))) (vc_h_28 : ((x_29 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (27 : Int)))) (vc_h_29 : ((x_30 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (28 : Int)))) (vc_h_30 : ((x_31 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (29 : Int)))) (vc_h_31 : ((x_32 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (30 : Int)))) (vc_h_32 : ((x_33 = true) ↔ ((x_0 + ((-32 : Int) * (x_0 / (32 : Int)))) = (31 : Int)))) (vc_h_33 : ((x_34 = true) ↔ ((-1099511627776 : Int) ≤ (((2705 : Int) * (x_0 / (32 : Int))) + ((-1 : Int) * (((((((((((((((((((((((((((((((((-4 : Int) * (if (x_2 = true) then (1 : Int) else (0 : Int))) + ((-38 : Int) * (if (x_3 = true) then (1 : Int) else (0 : Int)))) + ((-72 : Int) * (if (x_4 = true) then (1 : Int) else (0 : Int)))) + ((-106 : Int) * (if (x_5 = true) then (1 : Int) else (0 : Int)))) + ((-140 : Int) * (if (x_6 = true) then (1 : Int) else (0 : Int)))) + ((-174 : Int) * (if (x_7 = true) then (1 : Int) else (0 : Int)))) + ((-208 : Int) * (if (x_8 = true) then (1 : Int) else (0 : Int)))) + ((-242 : Int) * (if (x_9 = true) then (1 : Int) else (0 : Int)))) + ((-276 : Int) * (if (x_10 = true) then (1 : Int) else (0 : Int)))) + ((-310 : Int) * (if (x_11 = true) then (1 : Int) else (0 : Int)))) + ((-344 : Int) * (if (x_12 = true) then (1 : Int) else (0 : Int)))) + ((-378 : Int) * (if (x_13 = true) then (1 : Int) else (0 : Int)))) + ((-412 : Int) * (if (x_14 = true) then (1 : Int) else (0 : Int)))) + ((-446 : Int) * (if (x_15 = true) then (1 : Int) else (0 : Int)))) + ((-480 : Int) * (if (x_16 = true) then (1 : Int) else (0 : Int)))) + ((-514 : Int) * (if (x_17 = true) then (1 : Int) else (0 : Int)))) + ((-548 : Int) * (if (x_18 = true) then (1 : Int) else (0 : Int)))) + ((-582 : Int) * (if (x_19 = true) then (1 : Int) else (0 : Int)))) + ((-616 : Int) * (if (x_20 = true) then (1 : Int) else (0 : Int)))) + ((-650 : Int) * (if (x_21 = true) then (1 : Int) else (0 : Int)))) + ((-684 : Int) * (if (x_22 = true) then (1 : Int) else (0 : Int)))) + ((-718 : Int) * (if (x_23 = true) then (1 : Int) else (0 : Int)))) + ((-752 : Int) * (if (x_24 = true) then (1 : Int) else (0 : Int)))) + ((-786 : Int) * (if (x_25 = true) then (1 : Int) else (0 : Int)))) + ((-820 : Int) * (if (x_26 = true) then (1 : Int) else (0 : Int)))) + ((-854 : Int) * (if (x_27 = true) then (1 : Int) else (0 : Int)))) + ((-888 : Int) * (if (x_28 = true) then (1 : Int) else (0 : Int)))) + ((-922 : Int) * (if (x_29 = true) then (1 : Int) else (0 : Int)))) + ((-956 : Int) * (if (x_30 = true) then (1 : Int) else (0 : Int)))) + ((-990 : Int) * (if (x_31 = true) then (1 : Int) else (0 : Int)))) + ((-1024 : Int) * (if (x_32 = true) then (1 : Int) else (0 : Int)))) + ((-1058 : Int) * (if (x_33 = true) then (1 : Int) else (0 : Int))))))))) (vc_h_34 : (x_1 = true)) (vc_h_35 : (¬ (x_34 = true))) :
    False := by
  have hx0 : 0 ≤ x_0 := vc_h_0.mp vc_h_34
  have hq0 : 0 ≤ x_0 / 32 := by omega
  have hb_2 : (0 : Int) ≤ (if x_2 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_3 : (0 : Int) ≤ (if x_3 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_4 : (0 : Int) ≤ (if x_4 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_5 : (0 : Int) ≤ (if x_5 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_6 : (0 : Int) ≤ (if x_6 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_7 : (0 : Int) ≤ (if x_7 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_8 : (0 : Int) ≤ (if x_8 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_9 : (0 : Int) ≤ (if x_9 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_10 : (0 : Int) ≤ (if x_10 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_11 : (0 : Int) ≤ (if x_11 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_12 : (0 : Int) ≤ (if x_12 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_13 : (0 : Int) ≤ (if x_13 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_14 : (0 : Int) ≤ (if x_14 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_15 : (0 : Int) ≤ (if x_15 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_16 : (0 : Int) ≤ (if x_16 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_17 : (0 : Int) ≤ (if x_17 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_18 : (0 : Int) ≤ (if x_18 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_19 : (0 : Int) ≤ (if x_19 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_20 : (0 : Int) ≤ (if x_20 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_21 : (0 : Int) ≤ (if x_21 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_22 : (0 : Int) ≤ (if x_22 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_23 : (0 : Int) ≤ (if x_23 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_24 : (0 : Int) ≤ (if x_24 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_25 : (0 : Int) ≤ (if x_25 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_26 : (0 : Int) ≤ (if x_26 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_27 : (0 : Int) ≤ (if x_27 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_28 : (0 : Int) ≤ (if x_28 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_29 : (0 : Int) ≤ (if x_29 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_30 : (0 : Int) ≤ (if x_30 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_31 : (0 : Int) ≤ (if x_31 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_32 : (0 : Int) ≤ (if x_32 = true then (1 : Int) else 0) := by split_ifs <;> omega
  have hb_33 : (0 : Int) ≤ (if x_33 = true then (1 : Int) else 0) := by split_ifs <;> omega
  exact vc_h_35 (vc_h_33.mpr (by linarith))

private theorem core_vc_163 (x_0 : Int) (x_1 : Bool) (x_2 : Bool) (x_3 : Bool) (x_4 : Bool) (x_5 : Bool) (x_6 : Bool) (x_7 : Bool) (x_8 : Bool) (x_9 : Bool) (x_10 : Bool) (vc_h_0 : ((x_1 = true) ↔ ((0 : Int) ≤ x_0))) (vc_h_1 : ((x_2 = true) ↔ (x_0 = (0 : Int)))) (vc_h_2 : ((x_3 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (1 : Int)))) (vc_h_3 : ((x_4 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (2 : Int)))) (vc_h_4 : ((x_5 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (3 : Int)))) (vc_h_5 : ((x_6 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (4 : Int)))) (vc_h_6 : ((x_7 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (5 : Int)))) (vc_h_7 : ((x_8 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (6 : Int)))) (vc_h_8 : ((x_9 = true) ↔ ((x_0 + ((-8 : Int) * (x_0 / (8 : Int)))) = (7 : Int)))) (vc_h_9 : ((x_10 = true) ↔ ((1090 : Int) ≤ ((1090 : Int) + (((2705 : Int) * (x_0 / (8 : Int))) + ((-1 : Int) * ((((((((-15 : Int) * (if (x_3 = true) then (1 : Int) else (0 : Int))) + ((-32 : Int) * (if (x_4 = true) then (1 : Int) else (0 : Int)))) + ((-49 : Int) * (if (x_5 = true) then (1 : Int) else (0 : Int)))) + ((-66 : Int) * (if (x_6 = true) then (1 : Int) else (0 : Int)))) + ((-83 : Int) * (if (x_7 = true) then (1 : Int) else (0 : Int)))) + ((-100 : Int) * (if (x_8 = true) then (1 : Int) else (0 : Int)))) + ((-117 : Int) * (if (x_9 = true) then (1 : Int) else (0 : Int)))))))))) (vc_h_10 : (x_1 = true)) (vc_h_11 : (x_2 = true)) (vc_h_12 : (¬ (x_10 = true))) :
    False := by
  dlf_dag_omega

def cert : KernelDlfCert :=
  { kernelName := "sm100_bf16_gemm_impl"
    instanceTag := "sm100_6ffe46a79e"
    arch := "sm100"
    loweredModule := "Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm.sm100.sm100_bf16_gemm"
    ptxPath := "compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm/sm100/sm100_bf16_gemm.ptx"
    ntid := 256
    totalObligations := 1035
    unconditionalCount := 1035
    knownIssues := []
    vcs := [
    { idx := 0, name := "v4: align mbarrier 204800: group 0's batches and group 2's phases at iterations 1 to 3 another follows (cvc5, answered before, with the coun", verdict := .proved },
    { idx := 1, name := "v3: align mbarrier 204800: group 0's batches and group 2's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answered", verdict := .proved },
    { idx := 2, name := "v2: align mbarrier 204800: group 0's and group 2's loops run alike (cvc5, answered before, with the count functions' facts) [dlf_sm100_bf16_", verdict := .proved },
    { idx := 3, name := "v5: align mbarrier 204800: group 0's and group 3's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_sm", verdict := .proved },
    { idx := 4, name := "v0: align mbarrier 204832: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_sm", verdict := .proved },
    { idx := 5, name := "v6: align mbarrier 204800: group 0's batches and group 3's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answered", verdict := .proved },
    { idx := 6, name := "v7: align mbarrier 204800: group 0's batches and group 3's phases at iterations 1 to 3 another follows (cvc5, answered in this process, with", verdict := .proved },
    { idx := 7, name := "v9: align mbarrier 204840: group 0's phases and group 2's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answered ", verdict := .proved },
    { idx := 8, name := "v10: align mbarrier 204808: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 9, name := "v11: align mbarrier 204808: group 0's batches and group 2's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 10, name := "v8: align mbarrier 204840: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_sm", verdict := .proved },
    { idx := 11, name := "v12: align mbarrier 204808: group 0's batches and group 2's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 12, name := "v13: align mbarrier 204808: group 0's and group 3's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 13, name := "v14: align mbarrier 204808: group 0's batches and group 3's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 14, name := "v15: align mbarrier 204808: group 0's batches and group 3's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 15, name := "v16: align mbarrier 204848: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 16, name := "v17: align mbarrier 204848: group 0's phases and group 2's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answered", verdict := .proved },
    { idx := 17, name := "v19: align mbarrier 204816: group 0's batches and group 2's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 18, name := "v18: align mbarrier 204816: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 19, name := "v22: align mbarrier 204816: group 0's batches and group 3's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 20, name := "v21: align mbarrier 204816: group 0's and group 3's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 21, name := "v20: align mbarrier 204816: group 0's batches and group 2's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 22, name := "v23: align mbarrier 204816: group 0's batches and group 3's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 23, name := "v24: align mbarrier 204856: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 24, name := "v25: align mbarrier 204856: group 0's phases and group 2's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answered", verdict := .proved },
    { idx := 25, name := "v26: align mbarrier 204824: group 0's and group 2's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 26, name := "v28: align mbarrier 204824: group 0's batches and group 2's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 27, name := "v27: align mbarrier 204824: group 0's batches and group 2's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 28, name := "v29: align mbarrier 204824: group 0's and group 3's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 29, name := "v31: align mbarrier 204824: group 0's batches and group 3's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 30, name := "v30: align mbarrier 204824: group 0's batches and group 3's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 31, name := "v33: align mbarrier 204880: group 2's phases and group 6's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 32, name := "v32: align mbarrier 204880: group 2's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 33, name := "v34: align mbarrier 204880: group 2's phases and group 6's batches at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 34, name := "v35: align mbarrier 204880: group 2's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 35, name := "v36: align mbarrier 204880: group 2's phases and group 7's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 36, name := "v37: align mbarrier 204880: group 2's phases and group 7's batches at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 37, name := "v38: align mbarrier 204880: group 3's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 38, name := "v39: align mbarrier 204880: group 3's phases and group 6's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 39, name := "v1: align mbarrier 204832: group 0's phases and group 2's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answered ", verdict := .proved },
    { idx := 40, name := "v41: align mbarrier 204880: group 3's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 41, name := "v42: align mbarrier 204880: group 3's phases and group 7's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 42, name := "v43: align mbarrier 204880: group 3's phases and group 7's batches at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 43, name := "v40: align mbarrier 204880: group 3's phases and group 6's batches at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 44, name := "v44: align mbarrier 204880: group 6's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 45, name := "v45: align mbarrier 204880: group 6's batches and group 7's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 46, name := "v46: align mbarrier 204888: group 2's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 47, name := "v47: align mbarrier 204888: group 2's phases and group 6's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 48, name := "v49: align mbarrier 204888: group 2's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 49, name := "v50: align mbarrier 204888: group 2's phases and group 7's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 50, name := "v53: align mbarrier 204888: group 3's phases and group 6's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 51, name := "v52: align mbarrier 204888: group 3's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 52, name := "v55: align mbarrier 204888: group 3's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 53, name := "v56: align mbarrier 204888: group 3's phases and group 7's batches at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 54, name := "v58: align mbarrier 204888: group 6's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 55, name := "v59: align mbarrier 204888: group 6's batches and group 7's batches at iterations 1 to 4 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 56, name := "v60: align mbarrier 204864: group 2's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 57, name := "v61: align mbarrier 204864: group 2's batches and group 6's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 58, name := "v63: align mbarrier 204864: group 2's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 59, name := "v62: align mbarrier 204864: group 2's batches and group 6's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 60, name := "v64: align mbarrier 204864: group 2's batches and group 7's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 61, name := "v66: align mbarrier 204872: group 2's and group 6's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 62, name := "v65: align mbarrier 204864: group 2's batches and group 7's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 63, name := "v67: align mbarrier 204872: group 2's batches and group 6's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 64, name := "v68: align mbarrier 204872: group 2's batches and group 6's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 65, name := "v70: align mbarrier 204872: group 2's batches and group 7's phases at iterations 4 to 11 another follows (their joint period) (cvc5, answere", verdict := .proved },
    { idx := 66, name := "v71: align mbarrier 204872: group 2's batches and group 7's phases at iterations 1 to 3 another follows (cvc5, answered in this process, wit", verdict := .proved },
    { idx := 67, name := "v69: align mbarrier 204872: group 2's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_s", verdict := .proved },
    { idx := 68, name := "v73: align barrier 8: group 6's rounds and group 7's rounds at iterations 1 to 4 another follows (their joint period) (cvc5, answered in thi", verdict := .proved },
    { idx := 69, name := "v72: align barrier 8: group 6's and group 7's loops run alike (cvc5, answered in this process, with the count functions' facts) [dlf_sm100_b", verdict := .proved },
    { idx := 70, name := "v1: mbarrier 204800: range (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 71, name := "v0: mbarrier 204800: bytes (49152 expected, (box[64] + box[192]) loaded a phase; by group [(0, (49152, (box[64] + box[192])))]) (cvc5, answe", verdict := .proved },
    { idx := 72, name := "v4: mbarrier 204816: bytes (49152 expected, (box[64] + box[192]) loaded a phase; by group [(0, (49152, (box[64] + box[192])))]) (cvc5, answe", verdict := .proved },
    { idx := 73, name := "v5: mbarrier 204816: range (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 74, name := "v3: mbarrier 204808: range (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 75, name := "v2: mbarrier 204808: bytes (49152 expected, (box[64] + box[192]) loaded a phase; by group [(0, (49152, (box[64] + box[192])))]) (cvc5, answe", verdict := .proved },
    { idx := 76, name := "v7: mbarrier 204824: range (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 77, name := "v6: mbarrier 204824: bytes (49152 expected, (box[64] + box[192]) loaded a phase; by group [(0, (49152, (box[64] + box[192])))]) (cvc5, answe", verdict := .proved },
    { idx := 78, name := "v9: mbarrier 204888: groups 6 and 7 contribute to as many phases (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 79, name := "v8: mbarrier 204880: groups 6 and 7 contribute to as many phases (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 80, name := "v12: barrier 8: the round after every group's is left incomplete (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 81, name := "v10: barrier 8: group 6 takes part in at most one round more than every group (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 82, name := "v11: barrier 8: group 7 takes part in at most one round more than every group (cvc5, answered beside, with the count functions' facts)", verdict := .proved },
    { idx := 83, name := "v13: barrier 8: group 6's bar.sync at body index 1 of its loop gets its round (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 84, name := "v14: barrier 8: group 6's bar.sync at body index 1 of its loop gets its round (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 85, name := "v16: barrier 8: group 6's bar.sync at body index 1 of its loop gets its round (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 86, name := "v21: tensor memory: the CTA's allocations fit in its 512 columns (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 87, name := "v15: barrier 8: group 6's bar.sync at body index 1 of its loop gets its round (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 88, name := "v18: barrier 8: group 7's bar.sync at body index 1 of its loop gets its round (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 89, name := "v17: barrier 8: group 7's bar.sync at body index 1 of its loop gets its round (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 90, name := "v22: mbarrier 204832: group 0's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, ans", verdict := .proved },
    { idx := 91, name := "v24: mbarrier 204832: group 0's phase at iteration k + 1 of the loop at site 99, after its body at place 0 (cvc5, answered before, with the ", verdict := .proved },
    { idx := 92, name := "v23: mbarrier 204832: group 0's wait at body index 16 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, an", verdict := .proved },
    { idx := 93, name := "v19: barrier 8: group 7's bar.sync at body index 1 of its loop gets its round (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 94, name := "v25: mbarrier 204800: group 0's batch at body index 1 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 95, name := "v20: barrier 8: group 7's bar.sync at body index 1 of its loop gets its round (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 96, name := "v26: mbarrier 204800: group 0's batch at body index 2 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 97, name := "v31: mbarrier 204800: group 0's batches: before iteration k + 1 of the loop at site 99, those before k and k's (cvc5, answered before, with ", verdict := .proved },
    { idx := 98, name := "v30: mbarrier 204800: group 0's batch at body index 19 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 99, name := "v29: mbarrier 204800: group 0's batch at body index 18 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 100, name := "v28: mbarrier 204800: group 0's batch at body index 17 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 101, name := "v32: mbarrier 204840: group 0's wait at body index 4 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, ans", verdict := .proved },
    { idx := 102, name := "v27: mbarrier 204800: group 0's batch at body index 3 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 103, name := "v33: mbarrier 204840: group 0's wait at body index 20 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, an", verdict := .proved },
    { idx := 104, name := "v34: mbarrier 204840: group 0's phase at iteration k + 1 of the loop at site 99, after its body at place 0 (cvc5, answered in this process, ", verdict := .proved },
    { idx := 105, name := "v35: mbarrier 204808: group 0's batch at body index 5 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 106, name := "v36: mbarrier 204808: group 0's batch at body index 6 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 107, name := "v38: mbarrier 204808: group 0's batch at body index 21 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 108, name := "v37: mbarrier 204808: group 0's batch at body index 7 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 109, name := "v41: mbarrier 204808: group 0's batches: before iteration k + 1 of the loop at site 99, those before k and k's (cvc5, answered in this proce", verdict := .proved },
    { idx := 110, name := "v39: mbarrier 204808: group 0's batch at body index 22 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 111, name := "v40: mbarrier 204808: group 0's batch at body index 23 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 112, name := "v42: mbarrier 204848: group 0's wait at body index 8 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, ans", verdict := .proved },
    { idx := 113, name := "v44: mbarrier 204848: group 0's phase at iteration k + 1 of the loop at site 99, after its body at place 0 (cvc5, answered in this process, ", verdict := .proved },
    { idx := 114, name := "v43: mbarrier 204848: group 0's wait at body index 24 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, an", verdict := .proved },
    { idx := 115, name := "v45: mbarrier 204816: group 0's batch at body index 9 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99 ", verdict := .proved },
    { idx := 116, name := "v46: mbarrier 204816: group 0's batch at body index 10 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 117, name := "v47: mbarrier 204816: group 0's batch at body index 11 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 118, name := "v50: mbarrier 204816: group 0's batch at body index 27 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 119, name := "v48: mbarrier 204816: group 0's batch at body index 25 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 120, name := "v51: mbarrier 204816: group 0's batches: before iteration k + 1 of the loop at site 99, those before k and k's (cvc5, answered in this proce", verdict := .proved },
    { idx := 121, name := "v49: mbarrier 204816: group 0's batch at body index 26 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 122, name := "v53: mbarrier 204856: group 0's wait at body index 28 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, an", verdict := .proved },
    { idx := 123, name := "v54: mbarrier 204856: group 0's phase at iteration k + 1 of the loop at site 99, after its body at place 0 (cvc5, answered in this process, ", verdict := .proved },
    { idx := 124, name := "v52: mbarrier 204856: group 0's wait at body index 12 expects a phase of its parity, in the body at place 0 of the loop at site 99 (cvc5, an", verdict := .proved },
    { idx := 125, name := "v55: mbarrier 204824: group 0's batch at body index 13 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 126, name := "v56: mbarrier 204824: group 0's batch at body index 14 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 127, name := "v58: mbarrier 204824: group 0's batch at body index 29 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 128, name := "v57: mbarrier 204824: group 0's batch at body index 15 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 129, name := "v60: mbarrier 204824: group 0's batch at body index 31 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 130, name := "v62: mbarrier 204832: group 2's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 131, name := "v61: mbarrier 204824: group 0's batches: before iteration k + 1 of the loop at site 99, those before k and k's (cvc5, answered in this proce", verdict := .proved },
    { idx := 132, name := "v63: mbarrier 204832: group 2's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 133, name := "v59: mbarrier 204824: group 0's batch at body index 30 of its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 99", verdict := .proved },
    { idx := 134, name := "v66: mbarrier 204832: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered in this proc", verdict := .proved },
    { idx := 135, name := "v64: mbarrier 204832: group 2's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 136, name := "v68: mbarrier 204800: group 2's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 137, name := "v67: mbarrier 204800: group 2's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 138, name := "v69: mbarrier 204800: group 2's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 139, name := "v70: mbarrier 204800: group 2's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 140, name := "v71: mbarrier 204800: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered before, with the", verdict := .proved },
    { idx := 141, name := "v65: mbarrier 204832: group 2's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 142, name := "v73: mbarrier 204800: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered before, with the", verdict := .proved },
    { idx := 143, name := "v72: mbarrier 204800: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered before, with the", verdict := .proved },
    { idx := 144, name := "v74: mbarrier 204800: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered before, with the", verdict := .proved },
    { idx := 145, name := "v75: mbarrier 204840: group 2's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 146, name := "v77: mbarrier 204840: group 2's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 147, name := "v76: mbarrier 204840: group 2's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 148, name := "v79: mbarrier 204840: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered in this proc", verdict := .proved },
    { idx := 149, name := "v80: mbarrier 204808: group 2's wait at body index 9 expects a phase of its parity, in the body at place 0 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 150, name := "v84: mbarrier 204808: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process,", verdict := .proved },
    { idx := 151, name := "v81: mbarrier 204808: group 2's wait at body index 9 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 152, name := "v82: mbarrier 204808: group 2's wait at body index 9 expects a phase of its parity, in the body at place 2 of the loop at site 346 (z3, answ", verdict := .proved },
    { idx := 153, name := "v78: mbarrier 204840: group 2's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 154, name := "v85: mbarrier 204808: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process,", verdict := .proved },
    { idx := 155, name := "v86: mbarrier 204808: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process,", verdict := .proved },
    { idx := 156, name := "v83: mbarrier 204808: group 2's wait at body index 9 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 157, name := "v87: mbarrier 204808: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process,", verdict := .proved },
    { idx := 158, name := "v89: mbarrier 204848: group 2's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 159, name := "v88: mbarrier 204848: group 2's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 160, name := "v92: mbarrier 204848: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered in this proc", verdict := .proved },
    { idx := 161, name := "v90: mbarrier 204848: group 2's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 162, name := "v94: mbarrier 204816: group 2's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 163, name := "v91: mbarrier 204848: group 2's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 164, name := "v95: mbarrier 204816: group 2's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 165, name := "v97: mbarrier 204816: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process,", verdict := .proved },
    { idx := 166, name := "v93: mbarrier 204816: group 2's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 167, name := "v96: mbarrier 204816: group 2's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, an", verdict := .proved },
    { idx := 168, name := "v99: mbarrier 204816: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process,", verdict := .proved },
    { idx := 169, name := "v100: mbarrier 204816: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 170, name := "v98: mbarrier 204816: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process,", verdict := .proved },
    { idx := 171, name := "v101: mbarrier 204856: group 2's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 172, name := "v102: mbarrier 204856: group 2's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 346 (z3, answere", verdict := .proved },
    { idx := 173, name := "v104: mbarrier 204856: group 2's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 174, name := "v103: mbarrier 204856: group 2's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 175, name := "v105: mbarrier 204856: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered in this pro", verdict := .proved },
    { idx := 176, name := "v106: mbarrier 204824: group 2's wait at body index 9 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 177, name := "v110: mbarrier 204824: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 178, name := "v111: mbarrier 204824: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 179, name := "v109: mbarrier 204824: group 2's wait at body index 9 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 180, name := "v107: mbarrier 204824: group 2's wait at body index 9 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 181, name := "v108: mbarrier 204824: group 2's wait at body index 9 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 182, name := "v112: mbarrier 204824: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 183, name := "v116: mbarrier 204880: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered before, with th", verdict := .proved },
    { idx := 184, name := "v118: mbarrier 204880: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered before, with th", verdict := .proved },
    { idx := 185, name := "v114: mbarrier 204880: group 2's wait at place 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 186, name := "v113: mbarrier 204824: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 187, name := "v115: mbarrier 204880: group 2's wait at place 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 188, name := "v117: mbarrier 204880: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 189, name := "v119: mbarrier 204880: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered before, with th", verdict := .proved },
    { idx := 190, name := "v120: mbarrier 204888: group 2's wait at place 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 191, name := "v121: mbarrier 204888: group 2's wait at place 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 192, name := "v122: mbarrier 204888: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered before, with th", verdict := .proved },
    { idx := 193, name := "v123: mbarrier 204888: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 194, name := "v124: mbarrier 204888: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered before, with th", verdict := .proved },
    { idx := 195, name := "v125: mbarrier 204888: group 2's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered before, with th", verdict := .proved },
    { idx := 196, name := "v129: mbarrier 204872: group 2's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 197, name := "v126: mbarrier 204864: group 2's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 198, name := "v130: mbarrier 204872: group 2's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 199, name := "v127: mbarrier 204864: group 2's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 346 (cvc5, answe", verdict := .proved },
    { idx := 200, name := "v128: mbarrier 204864: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered before, wit", verdict := .proved },
    { idx := 201, name := "v131: mbarrier 204872: group 2's batches: before iteration k + 1 of the loop at site 346, those before k and k's (cvc5, answered before, wit", verdict := .proved },
    { idx := 202, name := "v132: mbarrier 204800: group 3's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 203, name := "v133: mbarrier 204800: group 3's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 204, name := "v135: mbarrier 204800: group 3's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 205, name := "v134: mbarrier 204800: group 3's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 206, name := "v137: mbarrier 204800: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 207, name := "v138: mbarrier 204800: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 208, name := "v136: mbarrier 204800: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 209, name := "v139: mbarrier 204800: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 210, name := "v141: mbarrier 204808: group 3's wait at body index 7 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 211, name := "v144: mbarrier 204808: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 212, name := "v145: mbarrier 204808: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 213, name := "v146: mbarrier 204808: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 214, name := "v142: mbarrier 204808: group 3's wait at body index 7 expects a phase of its parity, in the body at place 2 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 215, name := "v143: mbarrier 204808: group 3's wait at body index 7 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 216, name := "v147: mbarrier 204808: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 217, name := "v151: mbarrier 204816: group 3's wait at body index 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 218, name := "v148: mbarrier 204816: group 3's wait at body index 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 219, name := "v149: mbarrier 204816: group 3's wait at body index 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 220, name := "v140: mbarrier 204808: group 3's wait at body index 7 expects a phase of its parity, in the body at place 0 of the loop at site 346 (z3, ans", verdict := .proved },
    { idx := 221, name := "v152: mbarrier 204816: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 222, name := "v153: mbarrier 204816: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 223, name := "v150: mbarrier 204816: group 3's wait at body index 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 224, name := "v154: mbarrier 204816: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 225, name := "v156: mbarrier 204824: group 3's wait at body index 7 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 226, name := "v157: mbarrier 204824: group 3's wait at body index 7 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 227, name := "v160: mbarrier 204824: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 228, name := "v158: mbarrier 204824: group 3's wait at body index 7 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 229, name := "v155: mbarrier 204816: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 230, name := "v159: mbarrier 204824: group 3's wait at body index 7 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, a", verdict := .proved },
    { idx := 231, name := "v161: mbarrier 204824: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 232, name := "v162: mbarrier 204824: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 233, name := "v163: mbarrier 204824: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 234, name := "v164: mbarrier 204880: group 3's wait at place 0 expects a phase of its parity, in the body at place 0 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 235, name := "v167: mbarrier 204880: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 236, name := "v168: mbarrier 204880: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 237, name := "v165: mbarrier 204880: group 3's wait at place 0 expects a phase of its parity, in the body at place 2 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 238, name := "v169: mbarrier 204880: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 239, name := "v166: mbarrier 204880: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 240, name := "v170: mbarrier 204888: group 3's wait at place 0 expects a phase of its parity, in the body at place 1 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 241, name := "v171: mbarrier 204888: group 3's wait at place 0 expects a phase of its parity, in the body at place 3 of the loop at site 346 (cvc5, answer", verdict := .proved },
    { idx := 242, name := "v173: mbarrier 204888: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 243, name := "v175: mbarrier 204888: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 244, name := "v174: mbarrier 204888: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 245, name := "v172: mbarrier 204888: group 3's phase at iteration k + 1 of the loop at site 346, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 246, name := "v176: mbarrier 204880: group 6's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 247, name := "v177: mbarrier 204880: group 6's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 248, name := "v178: mbarrier 204880: group 6's batches: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered in this pro", verdict := .proved },
    { idx := 249, name := "v179: mbarrier 204888: group 6's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 250, name := "v180: mbarrier 204888: group 6's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 251, name := "v182: mbarrier 204864: group 6's wait at place 0 expects a phase of its parity, in the body at place 0 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 252, name := "v183: mbarrier 204864: group 6's wait at place 0 expects a phase of its parity, in the body at place 2 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 253, name := "v181: mbarrier 204888: group 6's batches: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered in this pro", verdict := .proved },
    { idx := 254, name := "v185: mbarrier 204864: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 1 (k = 0 + 4 q + 1) (cvc5, answer", verdict := .proved },
    { idx := 255, name := "v184: mbarrier 204864: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 0 (cvc5, answered before, with th", verdict := .proved },
    { idx := 256, name := "v186: mbarrier 204864: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 2 (cvc5, answered before, with th", verdict := .proved },
    { idx := 257, name := "v187: mbarrier 204864: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 3 (k = 0 + 4 q + 3) (cvc5, answer", verdict := .proved },
    { idx := 258, name := "v188: mbarrier 204872: group 6's wait at place 0 expects a phase of its parity, in the body at place 1 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 259, name := "v190: mbarrier 204872: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 0 (k = 0 + 4 q + 0) (cvc5, answer", verdict := .proved },
    { idx := 260, name := "v189: mbarrier 204872: group 6's wait at place 0 expects a phase of its parity, in the body at place 3 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 261, name := "v191: mbarrier 204872: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 262, name := "v192: mbarrier 204872: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 2 (k = 0 + 4 q + 2) (cvc5, answer", verdict := .proved },
    { idx := 263, name := "v193: mbarrier 204872: group 6's phase at iteration k + 1 of the loop at site 548, after its body at place 3 (cvc5, answered before, with th", verdict := .proved },
    { idx := 264, name := "v194: barrier 8: group 6's round at body index 0: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 265, name := "v195: barrier 8: group 6's round at body index 1: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 266, name := "v196: barrier 8: group 6's round at body index 4: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 267, name := "v197: barrier 8: group 6's round at body index 6: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 268, name := "v198: barrier 8: group 6's round at body index 0: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 269, name := "v201: barrier 8: group 6's round at body index 6: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 270, name := "v199: barrier 8: group 6's round at body index 1: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 271, name := "v200: barrier 8: group 6's round at body index 4: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 272, name := "v205: barrier 8: group 6's round at body index 6: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 273, name := "v203: barrier 8: group 6's round at body index 1: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 274, name := "v204: barrier 8: group 6's round at body index 4: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 275, name := "v202: barrier 8: group 6's round at body index 0: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 276, name := "v206: barrier 8: group 6's round at body index 0: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 277, name := "v207: barrier 8: group 6's round at body index 1: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 278, name := "v208: barrier 8: group 6's round at body index 4: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 279, name := "v210: barrier 8: group 6's rounds: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered before, with the c", verdict := .proved },
    { idx := 280, name := "v209: barrier 8: group 6's round at body index 6: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 281, name := "v211: mbarrier 204880: group 7's batches in its loop, from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 282, name := "v212: mbarrier 204880: group 7's batches in its loop, from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 283, name := "v213: mbarrier 204880: group 7's batches: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered in this pro", verdict := .proved },
    { idx := 284, name := "v214: mbarrier 204888: group 7's batches in its loop, from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 285, name := "v220: mbarrier 204864: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 1 (k = 0 + 4 q + 1) (cvc5, answer", verdict := .proved },
    { idx := 286, name := "v218: mbarrier 204864: group 7's wait at place 0 expects a phase of its parity, in the body at place 2 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 287, name := "v216: mbarrier 204888: group 7's batches: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered in this pro", verdict := .proved },
    { idx := 288, name := "v215: mbarrier 204888: group 7's batches in its loop, from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answe", verdict := .proved },
    { idx := 289, name := "v217: mbarrier 204864: group 7's wait at place 0 expects a phase of its parity, in the body at place 0 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 290, name := "v219: mbarrier 204864: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 0 (cvc5, answered in this process", verdict := .proved },
    { idx := 291, name := "v221: mbarrier 204864: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 2 (cvc5, answered in this process", verdict := .proved },
    { idx := 292, name := "v222: mbarrier 204864: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 3 (k = 0 + 4 q + 3) (cvc5, answer", verdict := .proved },
    { idx := 293, name := "v225: mbarrier 204872: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 0 (k = 0 + 4 q + 0) (cvc5, answer", verdict := .proved },
    { idx := 294, name := "v223: mbarrier 204872: group 7's wait at place 0 expects a phase of its parity, in the body at place 1 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 295, name := "v224: mbarrier 204872: group 7's wait at place 0 expects a phase of its parity, in the body at place 3 of the loop at site 548 (cvc5, answer", verdict := .proved },
    { idx := 296, name := "v226: mbarrier 204872: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 1 (cvc5, answered in this process", verdict := .proved },
    { idx := 297, name := "v227: mbarrier 204872: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 2 (k = 0 + 4 q + 2) (cvc5, answer", verdict := .proved },
    { idx := 298, name := "v228: mbarrier 204872: group 7's phase at iteration k + 1 of the loop at site 548, after its body at place 3 (cvc5, answered in this process", verdict := .proved },
    { idx := 299, name := "v229: barrier 8: group 7's round at body index 0: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 300, name := "v234: barrier 8: group 7's round at body index 1: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 301, name := "v233: barrier 8: group 7's round at body index 0: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 302, name := "v230: barrier 8: group 7's round at body index 1: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 303, name := "v232: barrier 8: group 7's round at body index 5: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 304, name := "v231: barrier 8: group 7's round at body index 3: from iteration k to k + 1, in the body at place 0 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 305, name := "v236: barrier 8: group 7's round at body index 5: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 306, name := "v235: barrier 8: group 7's round at body index 3: from iteration k to k + 1, in the body at place 1 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 307, name := "v237: barrier 8: group 7's round at body index 0: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 308, name := "v238: barrier 8: group 7's round at body index 1: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 309, name := "v240: barrier 8: group 7's round at body index 5: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 310, name := "v239: barrier 8: group 7's round at body index 3: from iteration k to k + 1, in the body at place 2 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 311, name := "v241: barrier 8: group 7's round at body index 0: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 312, name := "v242: barrier 8: group 7's round at body index 1: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 313, name := "v243: barrier 8: group 7's round at body index 3: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 314, name := "v245: barrier 8: group 7's rounds: before iteration k + 1 of the loop at site 548, those before k and k's (cvc5, answered in this process, w", verdict := .proved },
    { idx := 315, name := "v244: barrier 8: group 7's round at body index 5: from iteration k to k + 1, in the body at place 3 of the loop at site 548 (cvc5, answered ", verdict := .proved },
    { idx := 316, name := "v250: G2 mbarrier 204832: g0@{ i := 3, j := some 0, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 317, name := "v251: G2 mbarrier 204832: g0@{ i := 3, j := some 0, sub := [16] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 318, name := "v252: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 319, name := "v247: G1 mbarrier 204832: g2@{ i := 15, j := some 1, sub := [6] } (phase J) before g2@{ i := 15, j := some 1, sub := [7] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 320, name := "v246: G1 mbarrier 204832: g2@{ i := 15, j := some 1, sub := [6] } (phase J) before g2@{ i := 15, j := some 1, sub := [6] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 321, name := "v254: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 322, name := "v253: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 323, name := "v249: G1 mbarrier 204832: g2@{ i := 15, j := some 1, sub := [7] } (phase J) before g2@{ i := 15, j := some 1, sub := [7] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 324, name := "v255: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 325, name := "v248: G1 mbarrier 204832: g2@{ i := 15, j := some 1, sub := [7] } (phase J) before g2@{ i := 15, j := some 1, sub := [6] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 326, name := "v257: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 327, name := "v256: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [1] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 328, name := "v259: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 329, name := "v260: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 330, name := "v258: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 331, name := "v262: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 332, name := "v261: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 333, name := "v263: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [2] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 334, name := "v264: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 335, name := "v265: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 336, name := "v266: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 337, name := "v267: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 338, name := "v268: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 339, name := "v269: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [3] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 340, name := "v270: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 341, name := "v271: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 342, name := "v272: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 343, name := "v273: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 344, name := "v274: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 345, name := "v275: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [17] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 346, name := "v276: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 347, name := "v277: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 348, name := "v278: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 349, name := "v279: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 350, name := "v280: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 351, name := "v281: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [18] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 352, name := "v284: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [3] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 353, name := "v282: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [1] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 354, name := "v283: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [2] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 355, name := "v285: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [17] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 356, name := "v286: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [18] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 357, name := "v288: G2 mbarrier 204800: g2@{ i := 15, j := some 1, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 358, name := "v287: G1 mbarrier 204800: g0@{ i := 3, j := some 0, sub := [19] } (phase J) before g0@{ i := 3, j := some 0, sub := [19] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 359, name := "v294: G2 mbarrier 204840: g0@{ i := 3, j := some 0, sub := [4] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 360, name := "v289: G2 mbarrier 204800: g3@{ i := 3, j := some 1, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 361, name := "v292: G1 mbarrier 204840: g2@{ i := 15, j := some 1, sub := [16] } (phase J) before g2@{ i := 15, j := some 1, sub := [15] } (phase J+1) (z3", verdict := .proved },
    { idx := 362, name := "v295: G2 mbarrier 204840: g0@{ i := 3, j := some 0, sub := [20] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 363, name := "v291: G1 mbarrier 204840: g2@{ i := 15, j := some 1, sub := [15] } (phase J) before g2@{ i := 15, j := some 1, sub := [16] } (phase J+1) (z3", verdict := .proved },
    { idx := 364, name := "v293: G1 mbarrier 204840: g2@{ i := 15, j := some 1, sub := [16] } (phase J) before g2@{ i := 15, j := some 1, sub := [16] } (phase J+1) (z3", verdict := .proved },
    { idx := 365, name := "v290: G1 mbarrier 204840: g2@{ i := 15, j := some 1, sub := [15] } (phase J) before g2@{ i := 15, j := some 1, sub := [15] } (phase J+1) (z3", verdict := .proved },
    { idx := 366, name := "v296: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 367, name := "v297: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 368, name := "v298: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 369, name := "v300: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 370, name := "v299: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 371, name := "v301: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [5] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 372, name := "v302: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 373, name := "v303: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 374, name := "v306: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 375, name := "v305: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 376, name := "v304: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 377, name := "v308: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 378, name := "v307: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [6] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 379, name := "v310: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 380, name := "v309: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 381, name := "v311: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 382, name := "v314: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 383, name := "v312: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 384, name := "v313: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [7] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 385, name := "v315: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 386, name := "v316: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 387, name := "v317: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 388, name := "v318: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 389, name := "v319: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [21] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 390, name := "v321: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 391, name := "v320: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 392, name := "v322: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 393, name := "v323: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 394, name := "v324: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 395, name := "v326: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [5] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 396, name := "v325: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [22] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 397, name := "v328: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [7] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 398, name := "v327: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [6] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 399, name := "v329: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [21] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 400, name := "v330: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [22] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 401, name := "v331: G1 mbarrier 204808: g0@{ i := 3, j := some 0, sub := [23] } (phase J) before g0@{ i := 3, j := some 0, sub := [23] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 402, name := "v332: G2 mbarrier 204808: g2@{ i := 15, j := some 1, sub := [9] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 403, name := "v338: G2 mbarrier 204848: g0@{ i := 3, j := some 0, sub := [8] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 404, name := "v333: G2 mbarrier 204808: g3@{ i := 3, j := some 1, sub := [7] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 405, name := "v335: G1 mbarrier 204848: g2@{ i := 15, j := some 1, sub := [6] } (phase J) before g2@{ i := 15, j := some 1, sub := [7] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 406, name := "v336: G1 mbarrier 204848: g2@{ i := 15, j := some 1, sub := [7] } (phase J) before g2@{ i := 15, j := some 1, sub := [6] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 407, name := "v334: G1 mbarrier 204848: g2@{ i := 15, j := some 1, sub := [6] } (phase J) before g2@{ i := 15, j := some 1, sub := [6] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 408, name := "v339: G2 mbarrier 204848: g0@{ i := 3, j := some 0, sub := [24] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 409, name := "v337: G1 mbarrier 204848: g2@{ i := 15, j := some 1, sub := [7] } (phase J) before g2@{ i := 15, j := some 1, sub := [7] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 410, name := "v340: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 411, name := "v341: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 412, name := "v342: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 413, name := "v343: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 414, name := "v344: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 415, name := "v345: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [9] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 416, name := "v346: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 417, name := "v347: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 418, name := "v348: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 419, name := "v349: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 420, name := "v352: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (cvc5,", verdict := .proved },
    { idx := 421, name := "v351: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 422, name := "v350: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [10] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 423, name := "v353: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 424, name := "v354: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 425, name := "v356: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 426, name := "v355: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 427, name := "v357: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [11] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 428, name := "v358: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 429, name := "v359: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 430, name := "v360: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 431, name := "v361: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 432, name := "v363: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 433, name := "v362: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [25] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 434, name := "v365: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 435, name := "v364: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 436, name := "v366: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 437, name := "v367: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 438, name := "v368: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 439, name := "v369: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [26] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 440, name := "v370: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [9] } (phase J+1) (z3, a", verdict := .proved },
    { idx := 441, name := "v372: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [11] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 442, name := "v371: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [10] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 443, name := "v373: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [25] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 444, name := "v374: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [26] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 445, name := "v376: G2 mbarrier 204816: g2@{ i := 15, j := some 1, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 446, name := "v375: G1 mbarrier 204816: g0@{ i := 3, j := some 0, sub := [27] } (phase J) before g0@{ i := 3, j := some 0, sub := [27] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 447, name := "v382: G2 mbarrier 204856: g0@{ i := 3, j := some 0, sub := [12] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 448, name := "v377: G2 mbarrier 204816: g3@{ i := 3, j := some 1, sub := [0] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 449, name := "v378: G1 mbarrier 204856: g2@{ i := 15, j := some 1, sub := [15] } (phase J) before g2@{ i := 15, j := some 1, sub := [15] } (phase J+1) (z3", verdict := .proved },
    { idx := 450, name := "v383: G2 mbarrier 204856: g0@{ i := 3, j := some 0, sub := [28] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 451, name := "v379: G1 mbarrier 204856: g2@{ i := 15, j := some 1, sub := [15] } (phase J) before g2@{ i := 15, j := some 1, sub := [16] } (phase J+1) (z3", verdict := .proved },
    { idx := 452, name := "v380: G1 mbarrier 204856: g2@{ i := 15, j := some 1, sub := [16] } (phase J) before g2@{ i := 15, j := some 1, sub := [15] } (phase J+1) (z3", verdict := .proved },
    { idx := 453, name := "v384: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 454, name := "v381: G1 mbarrier 204856: g2@{ i := 15, j := some 1, sub := [16] } (phase J) before g2@{ i := 15, j := some 1, sub := [16] } (phase J+1) (z3", verdict := .proved },
    { idx := 455, name := "v385: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 456, name := "v386: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 457, name := "v387: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 458, name := "v389: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 459, name := "v390: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 460, name := "v388: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [13] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 461, name := "v392: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 462, name := "v391: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 463, name := "v393: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 464, name := "v394: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 465, name := "v395: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [14] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 466, name := "v396: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 467, name := "v398: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 468, name := "v397: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 469, name := "v399: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 470, name := "v401: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 471, name := "v400: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [15] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 472, name := "v402: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 473, name := "v403: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 474, name := "v404: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 475, name := "v405: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 476, name := "v406: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 477, name := "v407: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [29] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 478, name := "v409: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 479, name := "v408: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 480, name := "v410: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 481, name := "v412: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 482, name := "v411: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 483, name := "v414: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [13] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 484, name := "v413: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [30] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 485, name := "v415: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [14] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 486, name := "v416: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [15] } (phase J+1) (z3, ", verdict := .proved },
    { idx := 487, name := "v417: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [29] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 488, name := "v419: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [31] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 489, name := "v422: G1 mbarrier 204880: g6@{ i := 2, j := some 1, sub := [5] } (phase J) before g6@{ i := 2, j := some 1, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 490, name := "v420: G2 mbarrier 204824: g2@{ i := 15, j := some 1, sub := [9] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with ", verdict := .proved },
    { idx := 491, name := "v418: G1 mbarrier 204824: g0@{ i := 3, j := some 0, sub := [31] } (phase J) before g0@{ i := 3, j := some 0, sub := [30] } (phase J+1) (cvc5", verdict := .proved },
    { idx := 492, name := "v423: G1 mbarrier 204880: g6@{ i := 2, j := some 1, sub := [5] } (phase J) before g7@{ i := 2, j := some 1, sub := [4] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 493, name := "v425: G1 mbarrier 204880: g7@{ i := 2, j := some 1, sub := [4] } (phase J) before g7@{ i := 2, j := some 1, sub := [4] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 494, name := "v424: G1 mbarrier 204880: g7@{ i := 2, j := some 1, sub := [4] } (phase J) before g6@{ i := 2, j := some 1, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 495, name := "v428: G1 mbarrier 204888: g6@{ i := 2, j := some 1, sub := [5] } (phase J) before g6@{ i := 2, j := some 1, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 496, name := "v426: G2 mbarrier 204880: g2@{ i := 15, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (z3, answered before, with the", verdict := .proved },
    { idx := 497, name := "v429: G1 mbarrier 204888: g6@{ i := 2, j := some 1, sub := [5] } (phase J) before g7@{ i := 2, j := some 1, sub := [4] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 498, name := "v430: G1 mbarrier 204888: g7@{ i := 2, j := some 1, sub := [4] } (phase J) before g6@{ i := 2, j := some 1, sub := [5] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 499, name := "v431: G1 mbarrier 204888: g7@{ i := 2, j := some 1, sub := [4] } (phase J) before g7@{ i := 2, j := some 1, sub := [4] } (phase J+1) (cvc5, ", verdict := .proved },
    { idx := 500, name := "v432: G2 mbarrier 204888: g2@{ i := 15, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 501, name := "v421: G2 mbarrier 204824: g3@{ i := 3, j := some 1, sub := [7] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with t", verdict := .proved },
    { idx := 502, name := "v427: G2 mbarrier 204880: g3@{ i := 3, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 503, name := "v433: G2 mbarrier 204888: g3@{ i := 3, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 504, name := "v438: G2 mbarrier 204864: g6@{ i := 2, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 505, name := "v434: G1 mbarrier 204864: g2@{ i := 15, j := some 1, sub := [18] } (phase J) before g2@{ i := 15, j := some 1, sub := [18] } (phase J+1) (z3", verdict := .proved },
    { idx := 506, name := "v435: G1 mbarrier 204864: g2@{ i := 15, j := some 1, sub := [18] } (phase J) before g2@{ i := 15, j := some 1, sub := [19] } (phase J+1) (z3", verdict := .proved },
    { idx := 507, name := "v439: G2 mbarrier 204864: g7@{ i := 2, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 508, name := "v437: G1 mbarrier 204864: g2@{ i := 15, j := some 1, sub := [19] } (phase J) before g2@{ i := 15, j := some 1, sub := [19] } (phase J+1) (z3", verdict := .proved },
    { idx := 509, name := "v436: G1 mbarrier 204864: g2@{ i := 15, j := some 1, sub := [19] } (phase J) before g2@{ i := 15, j := some 1, sub := [18] } (phase J+1) (z3", verdict := .proved },
    { idx := 510, name := "v444: G2 mbarrier 204872: g6@{ i := 2, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 511, name := "v440: G1 mbarrier 204872: g2@{ i := 15, j := some 1, sub := [18] } (phase J) before g2@{ i := 15, j := some 1, sub := [18] } (phase J+1) (z3", verdict := .proved },
    { idx := 512, name := "v445: G2 mbarrier 204872: g7@{ i := 2, j := some 0, sub := [] } (phase J) before a contribution of phase J+1 (cvc5, answered before, with th", verdict := .proved },
    { idx := 513, name := "v446: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 514, name := "v447: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 515, name := "v448: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 516, name := "v449: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 517, name := "v450: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 518, name := "v451: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 519, name := "v452: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 520, name := "v453: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 521, name := "v454: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 522, name := "v455: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 523, name := "v456: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 524, name := "v457: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 525, name := "v458: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 526, name := "v459: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 527, name := "v460: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 528, name := "v461: G1 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 529, name := "v462: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 530, name := "v463: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 531, name := "v464: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 532, name := "v465: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 533, name := "v441: G1 mbarrier 204872: g2@{ i := 15, j := some 1, sub := [18] } (phase J) before g2@{ i := 15, j := some 1, sub := [19] } (phase J+1) (z3", verdict := .proved },
    { idx := 534, name := "v443: G1 mbarrier 204872: g2@{ i := 15, j := some 1, sub := [19] } (phase J) before g2@{ i := 15, j := some 1, sub := [19] } (phase J+1) (z3", verdict := .proved },
    { idx := 535, name := "v442: G1 mbarrier 204872: g2@{ i := 15, j := some 1, sub := [19] } (phase J) before g2@{ i := 15, j := some 1, sub := [18] } (phase J+1) (z3", verdict := .proved },
    { idx := 536, name := "v466: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 537, name := "v468: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 538, name := "v467: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 539, name := "v469: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 540, name := "v471: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 541, name := "v472: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 542, name := "v475: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 543, name := "v476: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 544, name := "v473: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 545, name := "v477: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 546, name := "v470: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 547, name := "v478: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 548, name := "v479: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 549, name := "v480: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 550, name := "v474: G1 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 551, name := "v482: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 552, name := "v483: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 553, name := "v481: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 554, name := "v484: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 555, name := "v488: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 556, name := "v489: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 557, name := "v487: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 558, name := "v486: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 559, name := "v485: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 560, name := "v491: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 561, name := "v492: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 562, name := "v494: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 563, name := "v493: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 564, name := "v490: G1 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 565, name := "v495: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 566, name := "v498: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 567, name := "v497: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 568, name := "v499: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 569, name := "v501: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 570, name := "v502: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 571, name := "v496: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 572, name := "v503: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 573, name := "v504: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 574, name := "v505: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 575, name := "v506: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 576, name := "v500: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 577, name := "v507: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 578, name := "v511: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 579, name := "v509: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 580, name := "v512: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 581, name := "v510: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 582, name := "v513: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 583, name := "v514: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered b", verdict := .proved },
    { idx := 584, name := "v508: G1 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 585, name := "v516: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 586, name := "v515: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered b", verdict := .proved },
    { idx := 587, name := "v517: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 588, name := "v518: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 589, name := "v519: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 590, name := "v521: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 591, name := "v520: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 592, name := "v522: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 593, name := "v523: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 594, name := "v525: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 595, name := "v526: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 596, name := "v524: G1 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 597, name := "v527: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 598, name := "v528: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 599, name := "v529: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 600, name := "v530: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered i", verdict := .proved },
    { idx := 601, name := "v531: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered b", verdict := .proved },
    { idx := 602, name := "v532: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 603, name := "v534: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 604, name := "v533: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 605, name := "v536: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 606, name := "v535: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 607, name := "v538: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 608, name := "v537: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 609, name := "v540: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 610, name := "v539: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 611, name := "v541: G1 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 612, name := "v542: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 613, name := "v544: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 614, name := "v543: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 615, name := "v546: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 616, name := "v547: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 617, name := "v548: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 618, name := "v550: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 619, name := "v549: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 620, name := "v545: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 621, name := "v551: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 622, name := "v553: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 623, name := "v552: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 624, name := "v555: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 625, name := "v556: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 626, name := "v560: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 627, name := "v554: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 628, name := "v557: G1 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 629, name := "v561: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 630, name := "v562: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 631, name := "v563: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 632, name := "v564: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 633, name := "v565: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 634, name := "v559: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 635, name := "v558: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 636, name := "v566: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 637, name := "v568: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 638, name := "v569: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 639, name := "v570: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 640, name := "v571: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 641, name := "v567: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 642, name := "v573: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 643, name := "v575: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 644, name := "v576: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 645, name := "v574: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 646, name := "v572: G1 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 647, name := "v577: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 648, name := "v578: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 649, name := "v579: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 650, name := "v580: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 651, name := "v582: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 652, name := "v581: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 653, name := "v584: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 654, name := "v585: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 655, name := "v586: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 656, name := "v587: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 657, name := "v583: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 658, name := "v590: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 659, name := "v591: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 660, name := "v592: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 661, name := "v594: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 662, name := "v593: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 663, name := "v589: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 664, name := "v588: G1 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 665, name := "v595: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 666, name := "v596: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 667, name := "v597: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 668, name := "v598: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 669, name := "v600: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 670, name := "v602: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 671, name := "v601: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 672, name := "v603: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 673, name := "v604: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 674, name := "v599: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 675, name := "v606: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 676, name := "v605: G1 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 677, name := "v608: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 678, name := "v607: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 679, name := "v609: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 680, name := "v610: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 681, name := "v611: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 682, name := "v612: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 683, name := "v614: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 684, name := "v615: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 685, name := "v616: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 686, name := "v618: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 687, name := "v617: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 688, name := "v613: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 689, name := "v619: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 690, name := "v621: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 691, name := "v622: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 692, name := "v625: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 693, name := "v620: G1 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 694, name := "v626: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 695, name := "v623: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 696, name := "v628: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 697, name := "v624: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 698, name := "v630: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 699, name := "v631: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 700, name := "v632: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 701, name := "v633: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 702, name := "v635: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 703, name := "v627: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 704, name := "v636: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 705, name := "v637: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 706, name := "v638: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 707, name := "v629: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 708, name := "v640: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 709, name := "v634: G1 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 710, name := "v641: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 711, name := "v642: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 712, name := "v643: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 713, name := "v639: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 714, name := "v644: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 715, name := "v646: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 716, name := "v647: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 717, name := "v648: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 718, name := "v649: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 719, name := "v645: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 720, name := "v651: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 721, name := "v650: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 722, name := "v653: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 723, name := "v652: G1 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 724, name := "v654: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 725, name := "v656: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 726, name := "v657: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 727, name := "v655: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 728, name := "v658: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 729, name := "v659: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 730, name := "v660: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 731, name := "v661: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 732, name := "v662: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 733, name := "v664: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 734, name := "v663: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 735, name := "v665: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 736, name := "v666: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 737, name := "v668: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 738, name := "v669: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 739, name := "v670: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 740, name := "v672: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 741, name := "v671: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 742, name := "v667: G1 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 743, name := "v674: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 744, name := "v675: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 745, name := "v673: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 746, name := "v676: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 747, name := "v680: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 748, name := "v681: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 749, name := "v677: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 750, name := "v678: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 751, name := "v684: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 752, name := "v683: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 753, name := "v685: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 754, name := "v686: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 755, name := "v687: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g0@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 756, name := "v688: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 757, name := "v679: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 758, name := "v682: G1 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 759, name := "v690: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 14, j := none, sub := [] } (round J+1) (cvc5, answered in", verdict := .proved },
    { idx := 760, name := "v691: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g2@{ i := 16, j := none, sub := [] } (round J+1) (cvc5, answered be", verdict := .proved },
    { idx := 761, name := "v689: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g1@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 762, name := "v693: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 4, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 763, name := "v695: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 764, name := "v692: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g3@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 765, name := "v696: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 766, name := "v698: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 767, name := "v697: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g5@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 768, name := "v694: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g4@{ i := 2, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 769, name := "v699: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g6@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 770, name := "v700: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 1, j := none, sub := [] } (round J+1) (cvc5, answered in ", verdict := .proved },
    { idx := 771, name := "v701: G1 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before g7@{ i := 3, j := none, sub := [] } (round J+1) (cvc5, answered bef", verdict := .proved },
    { idx := 772, name := "v702: G2 barrier 0: g0@{ i := 1, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 773, name := "v703: G2 barrier 0: g0@{ i := 4, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 774, name := "v704: G2 barrier 0: g1@{ i := 1, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 775, name := "v706: G2 barrier 0: g2@{ i := 14, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count function", verdict := .proved },
    { idx := 776, name := "v705: G2 barrier 0: g1@{ i := 3, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 777, name := "v707: G2 barrier 0: g2@{ i := 16, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered beside, with the count function", verdict := .proved },
    { idx := 778, name := "v708: G2 barrier 0: g3@{ i := 2, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 779, name := "v709: G2 barrier 0: g3@{ i := 4, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 780, name := "v712: G2 barrier 0: g5@{ i := 1, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 781, name := "v710: G2 barrier 0: g4@{ i := 2, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 782, name := "v713: G2 barrier 0: g5@{ i := 2, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 783, name := "v711: G2 barrier 0: g4@{ i := 3, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 784, name := "v715: G2 barrier 0: g6@{ i := 3, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 785, name := "v714: G2 barrier 0: g6@{ i := 1, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 786, name := "v716: G2 barrier 0: g7@{ i := 1, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered before, with the count functions", verdict := .proved },
    { idx := 787, name := "v717: G2 barrier 0: g7@{ i := 3, j := none, sub := [] } (round J) before a use of round J+1 (cvc5, answered in this process, with the count ", verdict := .proved },
    { idx := 788, name := "v718: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 789, name := "v719: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 790, name := "v721: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 791, name := "v722: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 792, name := "v720: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 793, name := "v724: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 794, name := "v723: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 795, name := "v725: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 796, name := "v726: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 797, name := "v727: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 798, name := "v729: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 799, name := "v728: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 800, name := "v730: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 801, name := "v731: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 802, name := "v732: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 803, name := "v733: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 804, name := "v734: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 805, name := "v735: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 806, name := "v736: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 807, name := "v737: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 808, name := "v739: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 809, name := "v740: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 810, name := "v738: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 811, name := "v741: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 812, name := "v743: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 813, name := "v742: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 814, name := "v744: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 815, name := "v745: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 816, name := "v746: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 817, name := "v747: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 818, name := "v751: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 819, name := "v750: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 820, name := "v748: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 821, name := "v752: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 822, name := "v749: G1 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 823, name := "v753: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 824, name := "v754: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 825, name := "v755: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 826, name := "v756: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 827, name := "v757: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 828, name := "v759: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 829, name := "v760: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 830, name := "v758: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 831, name := "v761: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 832, name := "v762: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 833, name := "v763: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 834, name := "v764: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 835, name := "v767: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 836, name := "v765: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 837, name := "v766: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 838, name := "v769: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 839, name := "v768: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 840, name := "v770: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 841, name := "v772: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 842, name := "v771: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 843, name := "v773: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 844, name := "v775: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g6@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 845, name := "v776: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g6@{ i := 2, j := some 1, sub := [4] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 846, name := "v774: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g6@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 847, name := "v777: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g6@{ i := 2, j := some 1, sub := [6] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 848, name := "v778: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g7@{ i := 2, j := some 1, sub := [0] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 849, name := "v779: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g7@{ i := 2, j := some 1, sub := [1] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 850, name := "v780: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g7@{ i := 2, j := some 1, sub := [3] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 851, name := "v781: G1 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before g7@{ i := 2, j := some 1, sub := [5] } (round J+1) (cvc5, answer", verdict := .proved },
    { idx := 852, name := "v782: G2 barrier 8: g6@{ i := 2, j := some 1, sub := [0] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 853, name := "v784: G2 barrier 8: g6@{ i := 2, j := some 1, sub := [4] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 854, name := "v783: G2 barrier 8: g6@{ i := 2, j := some 1, sub := [1] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 855, name := "v785: G2 barrier 8: g6@{ i := 2, j := some 1, sub := [6] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 856, name := "v790: the sum nS0's weight at iteration 0 is not below 0 (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 857, name := "v786: G2 barrier 8: g7@{ i := 2, j := some 1, sub := [0] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 858, name := "v787: G2 barrier 8: g7@{ i := 2, j := some 1, sub := [1] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 859, name := "v789: G2 barrier 8: g7@{ i := 2, j := some 1, sub := [5] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 860, name := "v788: G2 barrier 8: g7@{ i := 2, j := some 1, sub := [3] } (round J) before a use of round J+1 (not known: the use at g6@{ i := 2, j := some", verdict := .proved },
    { idx := 861, name := "v791: the sum nS0's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 862, name := "v793: the sum nS1's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 863, name := "v792: the sum nS0's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 864, name := "v794: the sum nS1's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 865, name := "v795: the sum nS1's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 866, name := "v796: the sum nS1's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 867, name := "v797: the sum nS2's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 868, name := "v799: the sum nS2's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 869, name := "v798: the sum nS2's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 870, name := "v800: the sum nS2's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 871, name := "v801: the sum nS2's weight at iteration 4 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 872, name := "v802: the sum nS2's weight at iteration 5 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 873, name := "v803: the sum nS2's weight at iteration 6 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 874, name := "v804: the sum nS2's weight at iteration 7 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 875, name := "v805: the sum nS2's weight at iteration 8 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 876, name := "v806: the sum nS2's weight at iteration 9 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 877, name := "v807: the sum nS2's weight at iteration 10 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 878, name := "v808: the sum nS2's weight at iteration 11 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 879, name := "v810: the sum nS3's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 880, name := "v809: the sum nS3's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 881, name := "v812: the sum nS3's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 882, name := "v811: the sum nS3's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 883, name := "v813: the sum nS4's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 884, name := "v815: the sum nS4's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 885, name := "v814: the sum nS4's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 886, name := "v816: the sum nS4's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 887, name := "v817: the sum nS4's weight at iteration 4 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 888, name := "v820: the sum nS4's weight at iteration 7 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 889, name := "v819: the sum nS4's weight at iteration 6 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 890, name := "v818: the sum nS4's weight at iteration 5 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 891, name := "v821: the sum nS4's weight at iteration 8 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 892, name := "v823: the sum nS4's weight at iteration 10 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 893, name := "v822: the sum nS4's weight at iteration 9 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 894, name := "v824: the sum nS4's weight at iteration 11 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 895, name := "v825: the sum nS5's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 896, name := "v827: the sum nS5's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 897, name := "v826: the sum nS5's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 898, name := "v828: the sum nS5's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 899, name := "v829: the sum nS6's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 900, name := "v830: the sum nS6's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 901, name := "v831: the sum nS6's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 902, name := "v832: the sum nS6's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 903, name := "v833: the sum nS7's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 904, name := "v834: the sum nS7's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 905, name := "v835: the sum nS7's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 906, name := "v836: the sum nS7's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 907, name := "v837: the sum nS8's weight at iteration 0 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 908, name := "v838: the sum nS8's weight at iteration 1 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 909, name := "v839: the sum nS8's weight at iteration 2 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 910, name := "v840: the sum nS8's weight at iteration 3 is not below 0 (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 911, name := "v841: phase by alignment, mbarrier 204832: group 0's wait at 0.0 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered before, wi", verdict := .proved },
    { idx := 912, name := "v842: phase by alignment, mbarrier 204832: group 0's wait at 0.16 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered before, w", verdict := .proved },
    { idx := 913, name := "v843: phase by alignment, mbarrier 204800: group 2's wait at 1.0 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered before, w", verdict := .proved },
    { idx := 914, name := "v844: phase by alignment, mbarrier 204800: group 3's wait at 1.0 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered in this p", verdict := .proved },
    { idx := 915, name := "v846: phase by alignment, mbarrier 204840: group 0's wait at 0.20 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 916, name := "v845: phase by alignment, mbarrier 204840: group 0's wait at 0.4 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this pr", verdict := .proved },
    { idx := 917, name := "v848: phase by alignment, mbarrier 204808: group 3's wait at 1.7 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered before, w", verdict := .proved },
    { idx := 918, name := "v847: phase by alignment, mbarrier 204808: group 2's wait at 1.9 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered in this p", verdict := .proved },
    { idx := 919, name := "v849: phase by alignment, mbarrier 204848: group 0's wait at 0.8 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this pr", verdict := .proved },
    { idx := 920, name := "v850: phase by alignment, mbarrier 204848: group 0's wait at 0.24 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 921, name := "v851: phase by alignment, mbarrier 204816: group 2's wait at 1.0 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered before, w", verdict := .proved },
    { idx := 922, name := "v852: phase by alignment, mbarrier 204816: group 3's wait at 1.0 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered in this p", verdict := .proved },
    { idx := 923, name := "v853: phase by alignment, mbarrier 204856: group 0's wait at 0.12 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 924, name := "v854: phase by alignment, mbarrier 204856: group 0's wait at 0.28 in iterations 0 to 4 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 925, name := "v857: phase by alignment, mbarrier 204880: group 2's wait at 0.0 in iterations 0 to 11 gets its batch from group 6 (cvc5, answered in this p", verdict := .proved },
    { idx := 926, name := "v855: phase by alignment, mbarrier 204824: group 2's wait at 1.9 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered before, w", verdict := .proved },
    { idx := 927, name := "v856: phase by alignment, mbarrier 204824: group 3's wait at 1.7 in iterations 0 to 11 gets its batch from group 0 (cvc5, answered in this p", verdict := .proved },
    { idx := 928, name := "v858: phase by alignment, mbarrier 204880: group 2's wait at 0.0 in iterations 0 to 11 gets its batch from group 7 (cvc5, answered in this p", verdict := .proved },
    { idx := 929, name := "v859: phase by alignment, mbarrier 204880: group 3's wait at 0.0 in iterations 0 to 11 gets its batch from group 6 (cvc5, answered in this p", verdict := .proved },
    { idx := 930, name := "v861: phase by alignment, mbarrier 204888: group 2's wait at 0.0 in iterations 0 to 11 gets its batch from group 6 (aligned from iteration 4", verdict := .proved },
    { idx := 931, name := "v860: phase by alignment, mbarrier 204880: group 3's wait at 0.0 in iterations 0 to 11 gets its batch from group 7 (cvc5, answered in this p", verdict := .proved },
    { idx := 932, name := "v862: phase by alignment, mbarrier 204888: group 2's wait at 0.0 in iterations 0 to 11 gets its batch from group 7 (aligned from iteration 4", verdict := .proved },
    { idx := 933, name := "v863: phase by alignment, mbarrier 204888: group 3's wait at 0.0 in iterations 0 to 11 gets its batch from group 6 (aligned from iteration 4", verdict := .proved },
    { idx := 934, name := "v864: phase by alignment, mbarrier 204888: group 3's wait at 0.0 in iterations 0 to 11 gets its batch from group 7 (aligned from iteration 4", verdict := .proved },
    { idx := 935, name := "v865: phase by alignment, mbarrier 204864: group 6's wait at 0.0 in iterations 0 to 11 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 936, name := "v866: phase by alignment, mbarrier 204864: group 7's wait at 0.0 in iterations 0 to 11 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 937, name := "v867: phase by alignment, mbarrier 204872: group 6's wait at 0.0 in iterations 0 to 11 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 938, name := "v868: phase by alignment, mbarrier 204872: group 7's wait at 0.0 in iterations 0 to 11 gets its batch from group 2 (cvc5, answered in this p", verdict := .proved },
    { idx := 939, name := "v871: tile 0: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 940, name := "v869: tile 0: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 941, name := "v870: tile 0: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 942, name := "v872: tile 0: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 943, name := "v875: tile 0: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 944, name := "v873: tile 0: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 945, name := "v874: tile 0: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 946, name := "v876: tile 0: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 947, name := "v877: tile 1: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 948, name := "v878: tile 1: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 949, name := "v879: tile 1: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 950, name := "v880: tile 1: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 951, name := "v881: tile 1: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 952, name := "v882: tile 1: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 953, name := "v884: tile 1: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 954, name := "v883: tile 1: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 955, name := "v885: tile 2: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 956, name := "v886: tile 2: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 957, name := "v890: tile 2: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 958, name := "v888: tile 2: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 959, name := "v889: tile 2: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 960, name := "v891: tile 2: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 961, name := "v887: tile 2: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 962, name := "v892: tile 2: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 963, name := "v894: tile 3: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 964, name := "v896: tile 3: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 965, name := "v895: tile 3: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 966, name := "v893: tile 3: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 967, name := "v897: tile 3: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 968, name := "v898: tile 3: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 969, name := "v899: tile 3: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 970, name := "v900: tile 3: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 971, name := "v901: tile 4: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 972, name := "v902: tile 4: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 973, name := "v903: tile 4: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 974, name := "v904: tile 4: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 975, name := "v906: tile 4: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 976, name := "v905: tile 4: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 977, name := "v907: tile 4: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 978, name := "v908: tile 4: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 979, name := "v909: tile 5: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 980, name := "v911: tile 5: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 981, name := "v912: tile 5: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 982, name := "v910: tile 5: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 983, name := "v913: tile 5: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 984, name := "v914: tile 5: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 985, name := "v915: tile 5: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 986, name := "v916: tile 5: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 987, name := "v917: tile 6: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 988, name := "v918: tile 6: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 989, name := "v920: tile 6: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 990, name := "v919: tile 6: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 991, name := "v922: tile 6: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 992, name := "v921: tile 6: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 993, name := "v923: tile 6: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 994, name := "v924: tile 6: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 995, name := "v925: tile 7: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 996, name := "v926: tile 7: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 997, name := "v927: tile 7: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 998, name := "v928: tile 7: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 999, name := "v929: tile 7: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1000, name := "v931: tile 7: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1001, name := "v930: tile 7: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 1002, name := "v932: tile 7: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1003, name := "v933: tile 8: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1004, name := "v934: tile 8: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1005, name := "v935: tile 8: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 1006, name := "v938: tile 8: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1007, name := "v936: tile 8: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 1008, name := "v937: tile 8: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 1009, name := "v939: tile 8: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1010, name := "v940: tile 8: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1011, name := "v941: tile 9: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1012, name := "v942: tile 9: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1013, name := "v945: tile 9: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1014, name := "v943: tile 9: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fact", verdict := .proved },
    { idx := 1015, name := "v944: tile 9: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' f", verdict := .proved },
    { idx := 1016, name := "v946: tile 9: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts)", verdict := .proved },
    { idx := 1017, name := "v947: tile 9: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1018, name := "v948: tile 9: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1019, name := "v950: tile 10: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1020, name := "v949: tile 10: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1021, name := "v951: tile 10: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 1022, name := "v952: tile 10: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' ", verdict := .proved },
    { idx := 1023, name := "v955: tile 10: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1024, name := "v956: tile 10: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1025, name := "v954: tile 10: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1026, name := "v953: tile 10: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts", verdict := .proved },
    { idx := 1027, name := "v957: tile 11: order: g2:arrive@491 → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1028, name := "v958: tile 11: order: g2:load@491.done → g6:wait@569, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1029, name := "v960: tile 11: order: g2:load@491.done → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' ", verdict := .proved },
    { idx := 1030, name := "v961: tile 11: order: g2:wait@355 → g2:wait@367, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1031, name := "v962: tile 11: order: g3:wait@355 → g3:wait@367, the source's time no later (cvc5, answered in this process, with the count functions' facts", verdict := .proved },
    { idx := 1032, name := "v963: tile 11: order: g6:wait@569 → g6:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved },
    { idx := 1033, name := "v959: tile 11: order: g2:arrive@491 → g7:wait@569, the source's time no later (cvc5, answered in this process, with the count functions' fac", verdict := .proved },
    { idx := 1034, name := "v964: tile 11: order: g7:wait@569 → g7:bar.sync@589, the source's time no later (cvc5, answered before, with the count functions' facts)", verdict := .proved }
  ] }

/-- Retains `P`'s proof term inside the kernel declaration so `#print axioms` audits all helper lemmas. -/
private theorem keepProof {P : Prop} (_ : P) {Q : Prop} (q : Q) : Q := q

private theorem obligations_chunk_0 : True := keepProof (@core_vc_0) (keepProof (@core_vc_1) (keepProof (@core_vc_2) (keepProof (@core_vc_3) (keepProof (@core_vc_4) (keepProof (@core_vc_5) (keepProof (@core_vc_6) (keepProof (@core_vc_7) (keepProof (@core_vc_8) (keepProof (@core_vc_9) (keepProof (@core_vc_10) (keepProof (@core_vc_11) (keepProof (@core_vc_12) (keepProof (@core_vc_13) (keepProof (@core_vc_14) (keepProof (@core_vc_15) (keepProof (@core_vc_16) (keepProof (@core_vc_17) (keepProof (@core_vc_18) (keepProof (@core_vc_19) (keepProof (@core_vc_20) (keepProof (@core_vc_21) (keepProof (@core_vc_22) (keepProof (@core_vc_23) (keepProof (@core_vc_24) (keepProof (@core_vc_25) (keepProof (@core_vc_26) (keepProof (@core_vc_27) (keepProof (@core_vc_28) (keepProof (@core_vc_29) (keepProof (@core_vc_30) (keepProof (@core_vc_31) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_1 : True := keepProof (@core_vc_32) (keepProof (@core_vc_33) (keepProof (@core_vc_34) (keepProof (@core_vc_35) (keepProof (@core_vc_36) (keepProof (@core_vc_37) (keepProof (@core_vc_38) (keepProof (@core_vc_39) (keepProof (@core_vc_40) (keepProof (@core_vc_41) (keepProof (@core_vc_42) (keepProof (@core_vc_43) (keepProof (@core_vc_44) (keepProof (@core_vc_45) (keepProof (@core_vc_46) (keepProof (@core_vc_47) (keepProof (@core_vc_48) (keepProof (@core_vc_49) (keepProof (@core_vc_50) (keepProof (@core_vc_51) (keepProof (@core_vc_52) (keepProof (@core_vc_53) (keepProof (@core_vc_54) (keepProof (@core_vc_55) (keepProof (@core_vc_56) (keepProof (@core_vc_57) (keepProof (@core_vc_58) (keepProof (@core_vc_59) (keepProof (@core_vc_60) (keepProof (@core_vc_61) (keepProof (@core_vc_62) (keepProof (@core_vc_63) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_2 : True := keepProof (@core_vc_64) (keepProof (@core_vc_65) (keepProof (@core_vc_66) (keepProof (@core_vc_67) (keepProof (@core_vc_68) (keepProof (@core_vc_69) (keepProof (@core_vc_70) (keepProof (@core_vc_71) (keepProof (@core_vc_72) (keepProof (@core_vc_73) (keepProof (@core_vc_74) (keepProof (@core_vc_75) (keepProof (@core_vc_76) (keepProof (@core_vc_77) (keepProof (@core_vc_78) (keepProof (@core_vc_79) (keepProof (@core_vc_80) (keepProof (@core_vc_81) (keepProof (@core_vc_82) (keepProof (@core_vc_83) (keepProof (@core_vc_84) (keepProof (@core_vc_85) (keepProof (@core_vc_86) (keepProof (@core_vc_87) (keepProof (@core_vc_88) (keepProof (@core_vc_89) (keepProof (@core_vc_90) (keepProof (@core_vc_91) (keepProof (@core_vc_92) (keepProof (@core_vc_93) (keepProof (@core_vc_94) (keepProof (@core_vc_95) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_3 : True := keepProof (@core_vc_96) (keepProof (@core_vc_97) (keepProof (@core_vc_98) (keepProof (@core_vc_99) (keepProof (@core_vc_100) (keepProof (@core_vc_101) (keepProof (@core_vc_102) (keepProof (@core_vc_103) (keepProof (@core_vc_104) (keepProof (@core_vc_105) (keepProof (@core_vc_106) (keepProof (@core_vc_107) (keepProof (@core_vc_108) (keepProof (@core_vc_109) (keepProof (@core_vc_110) (keepProof (@core_vc_111) (keepProof (@core_vc_112) (keepProof (@core_vc_113) (keepProof (@core_vc_114) (keepProof (@core_vc_115) (keepProof (@core_vc_116) (keepProof (@core_vc_117) (keepProof (@core_vc_118) (keepProof (@core_vc_119) (keepProof (@core_vc_120) (keepProof (@core_vc_121) (keepProof (@core_vc_122) (keepProof (@core_vc_123) (keepProof (@core_vc_124) (keepProof (@core_vc_125) (keepProof (@core_vc_126) (keepProof (@core_vc_127) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_4 : True := keepProof (@core_vc_128) (keepProof (@core_vc_129) (keepProof (@core_vc_130) (keepProof (@core_vc_131) (keepProof (@core_vc_132) (keepProof (@core_vc_133) (keepProof (@core_vc_134) (keepProof (@core_vc_135) (keepProof (@core_vc_136) (keepProof (@core_vc_137) (keepProof (@core_vc_138) (keepProof (@core_vc_139) (keepProof (@core_vc_140) (keepProof (@core_vc_141) (keepProof (@core_vc_142) (keepProof (@core_vc_143) (keepProof (@core_vc_144) (keepProof (@core_vc_145) (keepProof (@core_vc_146) (keepProof (@core_vc_147) (keepProof (@core_vc_148) (keepProof (@core_vc_149) (keepProof (@core_vc_150) (keepProof (@core_vc_151) (keepProof (@core_vc_152) (keepProof (@core_vc_153) (keepProof (@core_vc_154) (keepProof (@core_vc_155) (keepProof (@core_vc_156) (keepProof (@core_vc_157) (keepProof (@core_vc_158) (keepProof (@core_vc_159) (True.intro))))))))))))))))))))))))))))))))
private theorem obligations_chunk_5 : True := keepProof (@core_vc_160) (keepProof (@core_vc_161) (keepProof (@core_vc_162) (keepProof (@core_vc_163) (True.intro))))
theorem all_obligations_verified : True := keepProof obligations_chunk_0 (keepProof obligations_chunk_1 (keepProof obligations_chunk_2 (keepProof obligations_chunk_3 (keepProof obligations_chunk_4 (keepProof obligations_chunk_5 (True.intro))))))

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

end DeepGEMM.sm100_bf16_gemm_impl.«sm100_6ffe46a79e».DLF
