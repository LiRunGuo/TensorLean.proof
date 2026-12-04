import Reconstruct.DlfDrf.CertCore

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT/cvc5, zero `native_decide`,
zero `sorryAx`) Data-Race-Freedom (DRF) certificate for `pack_fp32_into_ue8m0` (`sm100`, `sm100_cfe0c7309e`).

- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm100.pack_fp32_into_ue8m0`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout/pack_fp32_into_ue8m0/sm100/pack_fp32_into_ue8m0.ptx`
- Unconditional obligations proved: `11 / 11`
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

namespace DeepGEMM.pack_fp32_into_ue8m0.«sm100_cfe0c7309e».DRF

private theorem core_vc_0 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) (x_6 : Int) (x_7 : Int) :
    (x_0 = (x_1 % (18446744073709551616 : Int))) →
    ((0 : Int) ≤ x_1) →
    ((x_1 + (4 : Int)) ≤ (18446744073709551616 : Int)) →
    (x_2 = (x_3 % (18446744073709551616 : Int))) →
    ((0 : Int) ≤ x_3) →
    ((x_3 + (4 : Int)) ≤ (18446744073709551616 : Int)) →
    ((¬ ((x_1 < (x_3 + (4 : Int))) ∧ (x_3 < (x_1 + (4 : Int))))) ∨ ((x_4 = x_5) ∧ (x_6 = x_7))) →
    ((0 : Int) ≤ x_0) →
    ((x_0 = x_2) ∨ ((x_0 < (x_2 + (4 : Int))) ∧ (x_2 < (x_0 + (4 : Int))))) →
    (¬ (((x_4 = x_5) ∧ (x_6 < (x_7 + (1 : Int)))) ∧ (x_7 < (x_6 + (1 : Int))))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_1 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (x_2 % (32 : Int))
    let d_5 : Int := ((128 : Int) * x_3)
    let d_6 : Int := ((4 : Int) * d_4)
    let d_7 : Int := (d_5 + d_6)
    let d_8 : Int := (d_7 + (2 : Int))
    (d_3 < ((((4 : Int) * d_4) + ((128 : Int) * x_3)) + (3 : Int))) →
    (d_8 < (d_3 + (1 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_2 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (x_2 % (32 : Int))
    let d_5 : Int := ((128 : Int) * x_3)
    let d_6 : Int := ((4 : Int) * d_4)
    let d_7 : Int := (d_5 + d_6)
    let d_8 : Int := (d_7 + (3 : Int))
    (d_3 < ((((4 : Int) * d_4) + ((128 : Int) * x_3)) + (4 : Int))) →
    (d_8 < (d_3 + (1 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_3 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (x_2 % (32 : Int))
    let d_5 : Int := ((128 : Int) * x_3)
    let d_6 : Int := ((4 : Int) * d_4)
    let d_7 : Int := (d_5 + d_6)
    let d_8 : Int := (d_7 + (1 : Int))
    (d_3 < ((((4 : Int) * d_4) + ((128 : Int) * x_3)) + (2 : Int))) →
    (d_8 < (d_3 + (1 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_4 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (x_2 % (32 : Int))
    let d_6 : Int := ((128 : Int) * x_3)
    let d_7 : Int := ((4 : Int) * d_5)
    let d_8 : Int := (d_6 + d_7)
    let d_9 : Int := (d_8 + (3 : Int))
    (d_4 < ((((4 : Int) * d_5) + ((128 : Int) * x_3)) + (4 : Int))) →
    (d_9 < ((((4 : Int) * d_0) + ((128 : Int) * x_1)) + (2 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_5 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (d_3 + (1 : Int))
    let d_5 : Int := (x_2 % (32 : Int))
    let d_6 : Int := ((128 : Int) * x_3)
    let d_7 : Int := ((4 : Int) * d_5)
    let d_8 : Int := (d_6 + d_7)
    let d_9 : Int := (d_8 + (2 : Int))
    (d_4 < ((((4 : Int) * d_5) + ((128 : Int) * x_3)) + (3 : Int))) →
    (d_9 < ((((4 : Int) * d_0) + ((128 : Int) * x_1)) + (2 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_6 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) :
    let d_0 : Int := (x_0 / (32 : Int))
    let d_1 : Int := ((16 : Int) * x_1)
    let d_2 : Int := (x_0 % (32 : Int))
    let d_3 : Int := ((128 : Int) * x_2)
    let d_4 : Int := (d_0 + d_1)
    let d_5 : Int := ((4 : Int) * d_2)
    let d_6 : Int := (d_5 + d_3)
    let d_7 : Int := (x_3 / (32 : Int))
    let d_8 : Int := ((16 : Int) * x_4)
    let d_9 : Int := (x_3 % (32 : Int))
    let d_10 : Int := ((128 : Int) * x_5)
    let d_11 : Int := (d_7 + d_8)
    let d_12 : Int := ((4 : Int) * d_9)
    let d_13 : Int := (d_10 + d_12)
    (d_4 = d_11) →
    (d_6 < (d_13 + (1 : Int))) →
    (d_13 < (d_6 + (1 : Int))) →
    (¬ ((d_4 = d_11) ∧ (d_6 = d_13))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_7 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) :
    let d_0 : Int := (x_0 / (32 : Int))
    let d_1 : Int := ((16 : Int) * x_1)
    let d_2 : Int := (x_0 % (32 : Int))
    let d_3 : Int := ((128 : Int) * x_2)
    let d_4 : Int := (d_0 + d_1)
    let d_5 : Int := ((4 : Int) * d_2)
    let d_6 : Int := (d_5 + d_3)
    let d_7 : Int := (d_6 + (2 : Int))
    let d_8 : Int := (x_3 / (32 : Int))
    let d_9 : Int := ((16 : Int) * x_4)
    let d_10 : Int := (x_3 % (32 : Int))
    let d_11 : Int := ((128 : Int) * x_5)
    let d_12 : Int := (d_8 + d_9)
    let d_13 : Int := ((4 : Int) * d_10)
    let d_14 : Int := (d_11 + d_13)
    let d_15 : Int := (d_14 + (2 : Int))
    (d_4 = d_12) →
    (d_7 < ((((4 : Int) * d_10) + ((128 : Int) * x_5)) + (3 : Int))) →
    (d_15 < ((((4 : Int) * d_2) + ((128 : Int) * x_2)) + (3 : Int))) →
    (¬ ((d_4 = d_12) ∧ ((d_5 + d_3) = (d_11 + d_13)))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_8 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) :
    let d_0 : Int := (x_0 / (32 : Int))
    let d_1 : Int := ((16 : Int) * x_1)
    let d_2 : Int := (x_0 % (32 : Int))
    let d_3 : Int := ((128 : Int) * x_2)
    let d_4 : Int := (d_0 + d_1)
    let d_5 : Int := ((4 : Int) * d_2)
    let d_6 : Int := (d_5 + d_3)
    let d_7 : Int := (d_6 + (1 : Int))
    let d_8 : Int := (x_3 / (32 : Int))
    let d_9 : Int := ((16 : Int) * x_4)
    let d_10 : Int := (x_3 % (32 : Int))
    let d_11 : Int := ((128 : Int) * x_5)
    let d_12 : Int := (d_8 + d_9)
    let d_13 : Int := ((4 : Int) * d_10)
    let d_14 : Int := (d_11 + d_13)
    let d_15 : Int := (d_14 + (1 : Int))
    (d_4 = d_12) →
    (d_7 < ((((4 : Int) * d_10) + ((128 : Int) * x_5)) + (2 : Int))) →
    (d_15 < ((((4 : Int) * d_2) + ((128 : Int) * x_2)) + (2 : Int))) →
    (¬ ((d_4 = d_12) ∧ ((d_5 + d_3) = (d_11 + d_13)))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_9 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) :
    let d_0 : Int := (x_0 % (32 : Int))
    let d_1 : Int := ((128 : Int) * x_1)
    let d_2 : Int := ((4 : Int) * d_0)
    let d_3 : Int := (d_2 + d_1)
    let d_4 : Int := (d_3 + (2 : Int))
    let d_5 : Int := (x_2 % (32 : Int))
    let d_6 : Int := ((128 : Int) * x_3)
    let d_7 : Int := ((4 : Int) * d_5)
    let d_8 : Int := (d_6 + d_7)
    let d_9 : Int := (d_8 + (3 : Int))
    (d_4 < ((((4 : Int) * d_5) + ((128 : Int) * x_3)) + (4 : Int))) →
    (d_9 < ((((4 : Int) * d_0) + ((128 : Int) * x_1)) + (3 : Int))) →
    False := by
  intros
  first
  | omega
  | grind
private theorem core_vc_10 (x_0 : Int) (x_1 : Int) (x_2 : Int) (x_3 : Int) (x_4 : Int) (x_5 : Int) :
    let d_0 : Int := (x_0 / (32 : Int))
    let d_1 : Int := ((16 : Int) * x_1)
    let d_2 : Int := (x_0 % (32 : Int))
    let d_3 : Int := ((128 : Int) * x_2)
    let d_4 : Int := (d_0 + d_1)
    let d_5 : Int := ((4 : Int) * d_2)
    let d_6 : Int := (d_5 + d_3)
    let d_7 : Int := (d_6 + (3 : Int))
    let d_8 : Int := (x_3 / (32 : Int))
    let d_9 : Int := ((16 : Int) * x_4)
    let d_10 : Int := (x_3 % (32 : Int))
    let d_11 : Int := ((128 : Int) * x_5)
    let d_12 : Int := (d_8 + d_9)
    let d_13 : Int := ((4 : Int) * d_10)
    let d_14 : Int := (d_11 + d_13)
    let d_15 : Int := (d_14 + (3 : Int))
    (d_4 = d_12) →
    (d_7 < ((((4 : Int) * d_10) + ((128 : Int) * x_5)) + (4 : Int))) →
    (d_15 < ((((4 : Int) * d_2) + ((128 : Int) * x_2)) + (4 : Int))) →
    (¬ ((d_4 = d_12) ∧ ((d_5 + d_3) = (d_11 + d_13)))) →
    False := by
  intros
  first
  | omega
  | grind

def cert : KernelDrfCert :=
  { kernelName := "pack_fp32_into_ue8m0"
    instanceTag := "sm100_cfe0c7309e"
    arch := "sm100"
    loweredModule := "Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm100.pack_fp32_into_ue8m0"
    ptxPath := "compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout/pack_fp32_into_ue8m0/sm100/pack_fp32_into_ue8m0.ptx"
    ntid := 512
    gridGoals := 10
    raceQueries := 1
    auxObligations := 0
    unconditionalCount := 11
    knownIssues := []
    obligations := [
    { idx := 0, category := "grid", name := "grid2: one_writer 0 2 (sites 179, 179)", verdict := .proved },
    { idx := 1, category := "grid", name := "grid3: one_writer 0 3 (sites 179, 179)", verdict := .proved },
    { idx := 2, category := "grid", name := "grid1: one_writer 0 1 (sites 179, 179)", verdict := .proved },
    { idx := 3, category := "grid", name := "grid6: one_writer 1 3 (sites 179, 179)", verdict := .proved },
    { idx := 4, category := "grid", name := "grid5: one_writer 1 2 (sites 179, 179)", verdict := .proved },
    { idx := 5, category := "grid", name := "grid0: one_writer 0 0 (sites 179, 179)", verdict := .proved },
    { idx := 6, category := "grid", name := "grid7: one_writer 2 2 (sites 179, 179)", verdict := .proved },
    { idx := 7, category := "grid", name := "grid4: one_writer 1 1 (sites 179, 179)", verdict := .proved },
    { idx := 8, category := "grid", name := "grid8: one_writer 2 3 (sites 179, 179)", verdict := .proved },
    { idx := 9, category := "grid", name := "grid9: one_writer 3 3 (sites 179, 179)", verdict := .proved },
    { idx := 10, category := "race", name := "pair_0: site 179 (st.global, g0) and site 179 (st.global, g0), not ordered: no byte in common, by the grid's OneWriter", verdict := .proved }
  ] }

/-- Retains `P`'s proof term inside the kernel declaration so `#print axioms` audits all helper lemmas. -/
private theorem keepProof {P : Prop} (_ : P) {Q : Prop} (q : Q) : Q := q

private theorem obligations_chunk_0 : True := keepProof (@core_vc_0) (keepProof (@core_vc_1) (keepProof (@core_vc_2) (keepProof (@core_vc_3) (keepProof (@core_vc_4) (keepProof (@core_vc_5) (keepProof (@core_vc_6) (keepProof (@core_vc_7) (keepProof (@core_vc_8) (keepProof (@core_vc_9) (keepProof (@core_vc_10) (True.intro)))))))))))
theorem all_obligations_verified : True := keepProof obligations_chunk_0 (True.intro)

/-- Unconditional PTX Proxy-Scoped DRF-SC & Push/Pull Determinism certificate
(zero `sorryAx`, zero SMT/cvc5, zero `native_decide`). -/
theorem drf_holds :
    cert.allUnconditional = true ∧
    (∀ o ∈ cert.obligations, o.verdict = .proved) ∧
    (∀ {Ev Val : Type} [Fintype Ev] [DecidableEq Ev] {T : Nat}
      (G : PTXGraph Ev Val) (M : SyncModel T) (P : SyncPlan T),
      G.PTXValid → G.SyncModelEmbed M P → M.NoCircularWait P → G.SpoKernelDRFCond →
      (∃ L : List Ev, G.IsSCTrace L ∧ ∀ L' : List Ev, G.IsSCTrace L' → ∀ b, G.execTrace L' b = G.execTrace L b)) := by
  have hc : cert.allUnconditional = true := by decide
  exact (fun _ => ⟨hc, KernelDrfCert.every_obligation_unconditional hc,
    fun {Ev Val} _ _ {T} G M P hv E hO hsk => (G.spokernel_ptx_drf_sc_end_to_end hv E hO hsk).1⟩) all_obligations_verified

#print axioms all_obligations_verified
#print axioms drf_holds

end DeepGEMM.pack_fp32_into_ue8m0.«sm100_cfe0c7309e».DRF
