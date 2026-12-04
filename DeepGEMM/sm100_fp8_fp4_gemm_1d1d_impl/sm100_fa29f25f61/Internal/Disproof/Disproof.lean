import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_fa29f25f61.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/#492`, FP8 1D1D M-Grouped Masked)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real PTX-emitted
`DeepGEMM/sm100_fp8_fp4_gemm_1d1d_impl/sm100_fa29f25f61/Disproof/Summary.lean`
(`GemmType::MGroupedMasked`, `BLOCK_M = 256`, `BLOCK_N = 128`, `BLOCK_K = 128`,
`SHAPE_N = 4096`, `SHAPE_K = 4096`, `kNumGroups = 4`, `kNumSMs = 148`, `kSwapAB = true`).

## Root Cause (DeepGEMM Issue #492)
`tensor_map_cd` (`tmap 576`) flattens all `G` groups into a 2D tensor map of extent `(N, M * G)`.
The epilogue issues whole-tile TMA stores (`site 885, 887, 960, 962`) covering `BLOCK_M = 256` rows
starting at `group_idx * shape_m + m_block_idx * 256`. Because the TMA descriptor clips only at
`M * G` (not at per-group boundary `(group_idx + 1) * M`), whenever `M % 256 ≠ 0` and
`masked_m[g]` reaches `M`'s last partial block, rows `[M, 256)` of group `g`'s TMA store spill
directly into group `g + 1`'s leading rows `D[g + 1, 0 : 256 - (M % 256), :]`.

## Theorems (on the unmodified `memSpec (𝕜 := ℝ)` & real PTX `summary`)
1. `not_preserves_unwritten_issue492`: Concrete valid launch (`G = 4, M = 208, N = 4096, K = 4096,
   masked_m = [208, 0, 0, 0]`) satisfying `LaunchFits`, `TmaMapsFit`, `MemIntFits`, `memSpec.pre`,
   and `LoweredSpec.pre`. Although `written .mGroupedMasked problem [1, 0, 0] = false` (group 1 has
   `masked_m[1] = 0`, so `f_machine = stored(...)` requires `D[1, 0, 0]` to be untouched), CTA
   `⟨0, 0, 0⟩` (`iter0 = 0, iter1 = 1, box = 0`) executes `summary.writes[0]` (`site = 885`,
   `guard = 1`) writing `D[1, 0, 0]` at byte address `268435456 + 208 * 8192 = 270139392`.
2. `not_distinct_cta_writers_issue492`: Concrete valid launch (`G = 4, M = 208, N = 4096, K = 4096,
   masked_m = [208, 208, 0, 0]`). Two **distinct** CTAs (`⟨0, 0, 0⟩ ≠ ⟨32, 0, 0⟩`) execute
   non-atomic `summary.writes[0]` (`site = 885`, `iter1 = 1, box = 0`) and `summary.writes[2]`
   (`site = 960`, `iter1 = 7, box = 0`), both with `guard = 1`, targeting the **exact same global
   byte address** `270139392` (`D[1, 0, 0]`) — witnessing the nondeterministic inter-CTA TMA store
   write-write data race of DeepGEMM #492.
3. `SafeFromIssue492`: Exact host alignment condition `sz.M % 256 = 0` (upstream PR #492's fix).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_fa29f25f61.Disproof

/-! ## 1. Safe Domain Avoiding DeepGEMM Issue #492 -/

/-- Exact alignment precondition preventing cross-group TMA store spill in `GemmType::MGroupedMasked`
(`BLOCK_M = 256`, matching upstream PR #492). -/
def SafeFromIssue492 (sz : Sizes) : Prop :=
  sz.M % 256 = 0

/-! ## 2. Concrete Counterexample Launch (`G = 4, M = 208, N = 4096, K = 4096`) -/

local notation "baseG"   => (4096 : Nat)
local notation "baseA"   => (1048576 : Nat)
local notation "baseB"   => (16777216 : Nat)
local notation "baseSFA" => (134217728 : Nat)
local notation "baseSFB" => (167772160 : Nat)
local notation "baseD"   => (268435456 : Nat)

private theorem orElse_none {α : Type} (f : Unit → Option α) :
    (none : Option α).orElse f = f () := rfl

private theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) :
    (some a).orElse f = some a := rfl

private def tmapA492 : TensorMap :=
  { base := baseA, elem := .w8, dims := [4096, 832], strides := [4096], box := [128, 256], swizzle := .b128 }

private def tmapB492 : TensorMap :=
  { base := baseB, elem := .w8, dims := [4096, 16384], strides := [4096], box := [128, 128], swizzle := .b128 }

private def tmapSFA492 : TensorMap :=
  { base := baseSFA, elem := .w32, dims := [208, 32], strides := [832], box := [256, 1], swizzle := .none }

private def tmapSFB492 : TensorMap :=
  { base := baseSFB, elem := .w32, dims := [4096, 32], strides := [16384], box := [128, 1], swizzle := .none }

private def tmapD492 : TensorMap :=
  { base := baseD, elem := .w16, dims := [4096, 832], strides := [8192], box := [64, 16], swizzle := .b128 }

private def tmaps492 : Addr → Option TensorMap
  | 64  => some tmapA492
  | 192 => some tmapB492
  | 320 => some tmapSFA492
  | 448 => some tmapSFB492
  | 576 => some tmapD492
  | _   => none

private noncomputable def paramList492 : List (Addr × Cell ℝ) := [
  (0,  ⟨.w64, .int baseG⟩),
  (8,  ⟨.w32, .int 208⟩),
  (12, ⟨.w32, .int 4096⟩),
  (16, ⟨.w32, .int 4096⟩)
]

private noncomputable def paramMem492 : Mem ℝ := writeParams paramList492

private theorem rd_paramMem492 (a : Addr) : paramMem492.rd a = paramList492.lookup a :=
  rd_writeParams_lookup paramList492 a

private noncomputable def L492 : Launch ℝ := {
  param := paramMem492
  nctaid := ⟨148, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
  tmaps := tmaps492
}

private def sz492 : Sizes := {
  t := .mGroupedMasked
  M := 208
  N := 4096
  K := 4096
  G := 4
  Ks := fun _ => 0
  GA := 128
  GB := 128
  KA := 128
  accumulate := false
}

private def s492 : (memSpec (𝕜 := ℝ)).State sz492 := fun _ _ _ => (0 : ℝ)

private def i492Of (m1 : ℕ) : (memSpec (𝕜 := ℝ)).In sz492 := {
  codes := {
    problem := {
      a := fun _ _ _ => (0 : ℝ)
      b := fun _ _ _ => (0 : ℝ)
      masked_m := fun g =>
        match g.val with
        | 0 => 208
        | 1 => m1
        | _ => 0
      block_m := 256
    }
    epilogue := .identity
  }
  sfa := fun _ _ _ => 0
  sfb := fun _ _ _ => 0
}

private noncomputable def cfp8Zero : Cell ℝ :=
  ⟨.w8, .num .e4m3fn ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cbf16Zero : Cell ℝ :=
  ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cu32Zero : Cell ℝ :=
  ⟨.w32, .int 0⟩

private noncomputable def gCells492 (m1 : ℕ) : List (Addr × Cell ℝ) := [
  (baseG,      ⟨.w32, .int 208⟩),
  (baseG + 4,  ⟨.w32, .int m1⟩),
  (baseG + 8,  ⟨.w32, .int 0⟩),
  (baseG + 12, ⟨.w32, .int 0⟩)
]

private noncomputable def M492Of (m1 : ℕ) : Mem ℝ :=
  writeCells
    (writeRange
      (writeRange
        (writeRange
          (writeRange
            (writeRange Mem.empty baseA 1 cfp8Zero (832 * 4096))
            baseB 1 cfp8Zero (16384 * 4096))
          baseSFA 4 cu32Zero (32 * 208))
        baseSFB 4 cu32Zero (32 * 4096))
      baseD 2 cbf16Zero (832 * 4096))
    (gCells492 m1)

private theorem rd_M492Of_G0 (m1 : ℕ) : (M492Of m1).rd baseG = some ⟨.w32, .int 208⟩ := by
  unfold M492Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M492Of_G1 (m1 : ℕ) : (M492Of m1).rd (baseG + 4) = some ⟨.w32, .int m1⟩ := by
  unfold M492Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M492Of_G2 (m1 : ℕ) : (M492Of m1).rd (baseG + 8) = some ⟨.w32, .int 0⟩ := by
  unfold M492Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M492Of_G3 (m1 : ℕ) : (M492Of m1).rd (baseG + 12) = some ⟨.w32, .int 0⟩ := by
  unfold M492Of; rw [rd_writeCells_lookup]; rfl

private theorem lookup_gCells_none (m1 : ℕ) {a : Nat} (ha : baseG + 16 ≤ a) :
    (gCells492 m1).lookup a = none := by
  have h1 : (a == baseG) = false := beq_false_of_ne (by omega)
  have h2 : (a == baseG + 4) = false := beq_false_of_ne (by omega)
  have h3 : (a == baseG + 8) = false := beq_false_of_ne (by omega)
  have h4 : (a == baseG + 12) = false := beq_false_of_ne (by omega)
  simp [gCells492, List.lookup, h1, h2, h3, h4]

private theorem rd_M492Of_A (m1 : ℕ) {k : ℕ} (hk : k < 832 * 4096) :
    (M492Of m1).rd (baseA + k) = some cfp8Zero := by
  unfold M492Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 cbf16Zero (by decide) (832 * 4096) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cu32Zero (by decide) (32 * 4096) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFA 4 cu32Zero (by decide) (32 * 208) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseB 1 cfp8Zero (by decide) (16384 * 4096) (baseA + k) (Or.inl (by omega))]
  have hhit := rd_writeRange_hit Mem.empty baseA 1 cfp8Zero (by decide) (832 * 4096) k hk
  rwa [Nat.mul_one] at hhit

private theorem rd_M492Of_B (m1 : ℕ) {k : ℕ} (hk : k < 16384 * 4096) :
    (M492Of m1).rd (baseB + k) = some cfp8Zero := by
  unfold M492Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 cbf16Zero (by decide) (832 * 4096) (baseB + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cu32Zero (by decide) (32 * 4096) (baseB + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFA 4 cu32Zero (by decide) (32 * 208) (baseB + k) (Or.inl (by omega))]
  have hhit := rd_writeRange_hit (writeRange Mem.empty baseA 1 cfp8Zero (832 * 4096)) baseB 1 cfp8Zero (by decide) (16384 * 4096) k hk
  rwa [Nat.mul_one] at hhit

private theorem rd_M492Of_SFA (m1 : ℕ) {k : ℕ} (hk : k < 32 * 208) :
    (M492Of m1).rd (baseSFA + k * 4) = some cu32Zero := by
  unfold M492Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 cbf16Zero (by decide) (832 * 4096) (baseSFA + k * 4) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cu32Zero (by decide) (32 * 4096) (baseSFA + k * 4) (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseSFA 4 cu32Zero (by decide) (32 * 208) k hk

private theorem rd_M492Of_SFB (m1 : ℕ) {k : ℕ} (hk : k < 32 * 4096) :
    (M492Of m1).rd (baseSFB + k * 4) = some cu32Zero := by
  unfold M492Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 cbf16Zero (by decide) (832 * 4096) (baseSFB + k * 4) (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseSFB 4 cu32Zero (by decide) (32 * 4096) k hk

private theorem rd_M492Of_D (m1 : ℕ) {k : ℕ} (hk : k < 832 * 4096) :
    (M492Of m1).rd (baseD + k * 2) = some cbf16Zero := by
  unfold M492Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  exact rd_writeRange_hit _ baseD 2 cbf16Zero (by decide) (832 * 4096) k hk

private theorem memIntFits_M492Of {m1 : ℕ} (hm1 : m1 ≤ 208) : MemIntFits (M492Of m1) := by
  apply memIntFits_of_rd_bounded
  intro b c hrd
  unfold M492Of at hrd
  rw [rd_writeCells_lookup] at hrd
  cases hlu : (gCells492 m1).lookup b with
  | some c' =>
    rw [hlu, orElse_some] at hrd; injection hrd with hc; subst hc
    unfold gCells492 at hlu; simp only [List.lookup] at hlu
    split at hlu
    · injection hlu with h; subst h; exact Or.inr ⟨208, rfl, by decide, by decide⟩
    · split at hlu
      · injection hlu with h; subst h; exact Or.inr ⟨(m1 : ℤ), rfl, by omega, by dsimp only [Width.bits]; omega⟩
      · split at hlu
        · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
        · split at hlu
          · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
          · cases hlu
  | none =>
    rw [hlu, orElse_none] at hrd
    rcases rd_writeRange_cases _ baseD 2 cbf16Zero (832 * 4096) b with h | h
    · rw [h] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.bf16, _, rfl⟩
    · rw [h] at hrd
      rcases rd_writeRange_cases _ baseSFB 4 cu32Zero (32 * 4096) b with h2 | h2
      · rw [h2] at hrd; injection hrd with hc; subst hc; exact Or.inr ⟨0, rfl, by decide, by decide⟩
      · rw [h2] at hrd
        rcases rd_writeRange_cases _ baseSFA 4 cu32Zero (32 * 208) b with h3 | h3
        · rw [h3] at hrd; injection hrd with hc; subst hc; exact Or.inr ⟨0, rfl, by decide, by decide⟩
        · rw [h3] at hrd
          rcases rd_writeRange_cases _ baseB 1 cfp8Zero (16384 * 4096) b with h4 | h4
          · rw [h4] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
          · rw [h4] at hrd
            rcases rd_writeRange_cases _ baseA 1 cfp8Zero (832 * 4096) b with h5 | h5
            · rw [h5] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
            · rw [h5, Mem.rd_empty] at hrd; cases hrd

private theorem launchFits_L492 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L492 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(0, Width.w64), (8, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem492 _).trans rfl) (by decide) (by decide))

private theorem tmaMapsFit_L492 : TmaMapsFit L492 := by
  intro off m hm
  unfold L492 tmaps492 at hm
  dsimp only at hm
  by_cases h64 : off = 64
  · subst h64; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
  · by_cases h192 : off = 192
    · subst h192; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
    · by_cases h320 : off = 320
      · subst h320; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
      · by_cases h448 : off = 448
        · subst h448; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
        · by_cases h576 : off = 576
          · subst h576; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
          · simp [h64, h192, h320, h448, h576] at hm

private theorem specialized_L492 : (memSpec (𝕜 := ℝ)).Specialized L492 :=
  fun _ hd => nomatch hd

private theorem hb_a492 : binding "tensor_map_a" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_5"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_b492 : binding "tensor_map_b" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_6"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_sfa492 : binding "tensor_map_sfa" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_7"
    0 .base (.pointer (.int .w32 false))) := rfl

private theorem hb_sfb492 : binding "tensor_map_sfb" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_8"
    0 .base (.pointer (.int .w32 false))) := rfl

private theorem hb_cd492 : binding "tensor_map_cd" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_9"
    0 .base (.pointer (.float .bf16))) := rfl

private theorem hb_as1 : binding "tensor_map_a.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_5"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_bs1 : binding "tensor_map_b.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_6"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_sfas1 : binding "tensor_map_sfa.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_7"
    0 (.stride 0 4) (.int .w64 true)) := rfl

private theorem hb_sfbs1 : binding "tensor_map_sfb.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_8"
    0 (.stride 0 4) (.int .w64 true)) := rfl

private theorem hb_ds1 : binding "tensor_map_cd.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj256ELj128ELj128ELj4ELj128ELj128ELj128ELj4ELj2ELj128ELj128ELj1ELb0ELj148ELb1ELb0ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSD_SD_SD_SD__param_9"
    0 (.stride 0 2) (.int .w64 true)) := rfl

private theorem descsLaid_L492 : DescsLaid params binding tensorDescs L492 := by
  have ne_str : ∀ (s₁ s₂ : String), (s₁ == s₂) = false → s₁ ≠ s₂ :=
    fun _ _ h heq => by subst heq; simp at h
  intro nd hnd ptxName off target hbind p hp hpn
  have htds : tensorDescs = [
    ("tensor_map_a", { box := [128, 256], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_sfa", { box := [256, 1], swizzle := 0, dims := [], strides := [] }),
    ("tensor_map_b", { box := [128, 128], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_sfb", { box := [128, 1], swizzle := 0, dims := [], strides := [] }),
    ("tensor_map_cd", { box := [64, 16], swizzle := 128, dims := [], strides := [] })] := rfl
  rw [htds] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl
  · rw [hb_a492] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 64 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapA492, rfl, rfl, rfl, rfl⟩
  · rw [hb_sfa492] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 320 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapSFA492, rfl, rfl, rfl, rfl⟩
  · rw [hb_b492] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 192 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapB492, rfl, rfl, rfl, rfl⟩
  · rw [hb_sfb492] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 448 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapSFB492, rfl, rfl, rfl, rfl⟩
  · rw [hb_cd492] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 576 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapD492, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem pre_492_aux {m1 : ℕ} (hm1 : m1 ≤ 208) {M : Mem ℝ}
    (hG0 : MemRead.load M baseG .w32 = some (.int 208))
    (hG1 : MemRead.load M (baseG + 4) .w32 = some (.int (m1 : ℤ)))
    (hG2 : MemRead.load M (baseG + 8) .w32 = some (.int 0))
    (hG3 : MemRead.load M (baseG + 12) .w32 = some (.int 0))
    (hA : ∀ k < 832 * 4096, MemRead.load M (baseA + k) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)))
    (hB : ∀ k < 16384 * 4096, MemRead.load M (baseB + k) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)))
    (hSFA : ∀ k < 32 * 208, MemRead.load M (baseSFA + k * 4) .w32 = some (.int 0))
    (hSFB : ∀ k < 32 * 4096, MemRead.load M (baseSFB + k * 4) .w32 = some (.int 0))
    (hD : ∀ k < 832 * 4096, MemRead.load M (baseD + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ))) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz492) params binding L492).pre s492 (i492Of m1) M := by
  have i0  := (intAt?_of_rd_int ((rd_paramMem492 0).trans rfl)).2
  have i8  := (intAt?_of_rd_int ((rd_paramMem492 8).trans rfl)).2
  have i12 := (intAt?_of_rd_int ((rd_paramMem492 12).trans rfl)).2
  have i16 := (intAt?_of_rd_int ((rd_paramMem492 16).trans rfl)).2
  have hsA : ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_a.stride[1]" := rfl
  have hsB : ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_b.stride[1]" := rfl
  have hsSFA : ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_sfa.stride[1]" := rfl
  have hsSFB : ((Layout.Expr.var "tensor_map_sfb.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_sfb.stride[1]" := rfl
  have hsD : ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_cd.stride[1]" := rfl
  have deref_fp8 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load M a .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params L492 M e = some (.pointer (a : ℤ) (.float .e4m3fn)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L492 M e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.e4m3fn, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_u32 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load M a .w32 = some (.int 0) →
      Spec.Lowering.eval binding params L492 M e = some (.pointer (a : ℤ) (.int .w32 false)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L492 M e)) (some (SrcValue.int 0)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth,
      SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_bf16 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load M a .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params L492 M e = some (.pointer (a : ℤ) (.float .bf16)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L492 M e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec, sz492,
    Spec.TensorLayout.withBox, Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, (fun h => nomatch h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [i492Of]
    · intro g; fin_cases g <;> simp [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, i492Of]
      exact hm1
    · intro g m k; simp [i492Of, Fp8Fp4In.dequant, sigmaRange]
    · intro g n k; simp [i492Of, Fp8Fp4In.dequant, sigmaRange]
    · intro g m k; dsimp only [i492Of, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]; norm_num
    · intro g n k; dsimp only [i492Of, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]; norm_num
    · intro g m w j; simp [i492Of]
    · intro g n w j; simp [i492Of]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. input.codes.problem.a[g, m, k] on tensor_map_a (offset 64)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, k, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i492Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 208 + m.val) * 4096 + k.val < 832 * 4096 := by
        have hg := g.isLt; have hm := m.isLt; have hk := k.isLt; nlinarith
      exact deref_fp8 (hA _ hklt) (by
        lowered_simp [hsA, hb_as1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, tmaps492, tmapA492]
        norm_num)
    -- 2. input.sfa[g, m, w] on tensor_map_sfa (offset 320)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, w, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i492Of]
      simp only [Spec.Lowering.absent_nat, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_nat, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 8 + w.val) * 208 + m.val < 32 * 208 := by
        have hg := g.isLt; have hm := m.isLt; have hw := w.isLt; nlinarith
      exact deref_u32 (hSFA _ hklt) (by
        lowered_simp [hsSFA, hb_sfas1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, tmaps492, tmapSFA492]
        norm_num; push_cast; ring)
    -- 3. input.codes.problem.b[g, n, k] on tensor_map_b (offset 192)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, n, k, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i492Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 4096 + n.val) * 4096 + k.val < 16384 * 4096 := by
        have hg := g.isLt; have hn := n.isLt; have hk := k.isLt; nlinarith
      exact deref_fp8 (hB _ hklt) (by
        lowered_simp [hsB, hb_bs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, tmaps492, tmapB492]
        norm_num)
    -- 4. input.sfb[g, n, w] on tensor_map_sfb (offset 448)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, n, w, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i492Of]
      simp only [Spec.Lowering.absent_nat, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_nat, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 8 + w.val) * 4096 + n.val < 32 * 4096 := by
        have hg := g.isLt; have hn := n.isLt; have hw := w.isLt; nlinarith
      exact deref_u32 (hSFB _ hklt) (by
        lowered_simp [hsSFB, hb_sfbs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, tmaps492, tmapSFB492]
        norm_num; push_cast; ring)
    -- 5. input.codes.problem.masked_m[g] on grouped_layout (param 0)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, ⟨⟩⟩
      fin_cases g
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i0, i492Of, hG0]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i0, i492Of, hG1]
        left
        have hlt : (m1 : ℤ) < 2 ^ (Width.w32.bits - 1) := by dsimp only [Width.bits]; omega
        simp only [SrcType.decode, toSigned, hlt, ↓reduceIte]; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i0, i492Of, hG2]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i0, i492Of, hG3]
        left; rfl
    -- 6. block_m = 256
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, i492Of]
    -- 7. state[g, m, n] on tensor_map_cd (offset 576)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, n, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, s492]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 208 + m.val) * 4096 + n.val < 832 * 4096 := by
        have hg := g.isLt; have hm := m.isLt; have hn := n.isLt; nlinarith
      exact deref_bf16 (hD _ hklt) (by
        lowered_simp [hsD, hb_ds1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, tmaps492, tmapD492]
        norm_num)
    -- 8. t.code = kGemmType (2)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code]
    -- 9. accumulate = kWithAccumulation (0)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 10. M = shape_m (208)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i8]
    -- 11. N = SHAPE_N (4096)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 12. K = SHAPE_K (4096)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 13. G = kNumGroups (4)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 14. GA = kGranKA (128)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 15. GB = kGranKB (128)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 16. KA = kKAlignment (128)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 17. epilogue = Identity
    · intro _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, i492Of,
        CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators.Epilogue.className]
      simp [Spec.Lowering.absent, Spec.Lowering.srcValue, SrcValue.Same]
      exact ⟨rfl, rfl⟩
    -- 18. grid = (148, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492]
    -- 19. block = (256, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492]
    -- 20. holds: 0 < shape_m ∧ ...
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L492, i8, i12, i16]

private theorem pre_492 {m1 : ℕ} (hm1 : m1 ≤ 208) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz492) params binding L492).pre s492 (i492Of m1) (M492Of m1) :=
  pre_492_aux hm1
    (load_of_rd_some (rd_M492Of_G0 m1))
    (load_of_rd_some (rd_M492Of_G1 m1))
    (load_of_rd_some (rd_M492Of_G2 m1))
    (load_of_rd_some (rd_M492Of_G3 m1))
    (fun _ hk => load_of_rd_some (rd_M492Of_A m1 hk))
    (fun _ hk => load_of_rd_some (rd_M492Of_B m1 hk))
    (fun _ hk => load_of_rd_some (rd_M492Of_SFA m1 hk))
    (fun _ hk => load_of_rd_some (rd_M492Of_SFB m1 hk))
    (fun _ hk => load_of_rd_some (rd_M492Of_D m1 hk))

/-! ## 3. Exact Masked-Scheduler Runtime Oracle `rv492` & Concrete Evaluation -/

/-- Exact masked-scheduler oracle (`site 109` outer tile loop, `site 111` inner group-advance loop)
for `M = 208, N = 4096, BLOCK_M = 256, BLOCK_N = 128, masked_m = [208, m1, 0, 0]` on `iter0 = 0`:
- Group 0 has `ceil(208 / 256) = 1` M-block (`32` tiles, indices `0..31`), so CTA `0` stops after
  `1` trip of `site 111` at `group = 0`, `cumsum = 0`.
- When `m1 = 208`, Group 1 has `1` M-block (`32` tiles, indices `32..63`), so CTA `32` takes `2`
  trips of `site 111` and lands at `group = 1`, `cumsum = 1`. -/
private def rv492 : RunVal ℝ := {
  trips := fun s cta _ =>
    if s == 111 then
      if cta == 0 then some 1
      else if cta == 32 then some 2
      else none
    else none
  carried := fun s c i th k =>
    if s == 109 && c == 3 && i == 774 && th == 0 && k == 0 then some (.int 0)
    else if s == 111 && c == 3 && i == 773 && th == 0 && k == 0 then some (.int 0)
    else if s == 111 && c == 3 && i == 773 && th == 0 && k == 1 then some (.int 1)
    else none
}

private theorem evalIntRV_cvtData_u16_u32_zero {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} (ha : evalIntRV rv env M₀ a = some 0) :
    evalIntRV rv env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w16) (.int false .w32) .w16 .w32) a) = some 0 := by
  have hval : evalRunVal rv env M₀ a = some (.int 0) := by
    unfold evalIntRV at ha; cases h : evalRunVal rv env M₀ a with
    | none => simp [h] at ha
    | some v => cases v <;> simp [h] at ha; subst ha; rfl
  simp only [evalIntRV, evalRunVal, hval, Option.bind_some]
  rfl

private theorem evalIntRV_cvtData_u16_u32_one {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} (ha : evalIntRV rv env M₀ a = some 1) :
    evalIntRV rv env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w16) (.int false .w32) .w16 .w32) a) = some 1 := by
  have hval : evalRunVal rv env M₀ a = some (.int 1) := by
    unfold evalIntRV at ha; cases h : evalRunVal rv env M₀ a with
    | none => simp [h] at ha
    | some v => cases v <;> simp [h] at ha; subst ha; rfl
  simp only [evalIntRV, evalRunVal, hval, Option.bind_some]
  rfl

private theorem evalIntRV_cvtData_u32_u16_zero {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} (ha : evalIntRV rv env M₀ a = some 0) :
    evalIntRV rv env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w32) (.int false .w16) .w32 .w16) a) = some 0 := by
  have hval : evalRunVal rv env M₀ a = some (.int 0) := by
    unfold evalIntRV at ha; cases h : evalRunVal rv env M₀ a with
    | none => simp [h] at ha
    | some v => cases v <;> simp [h] at ha; subst ha; rfl
  simp only [evalIntRV, evalRunVal, hval, Option.bind_some]
  rfl

private theorem ev_ibin {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : IBin} {t : ITy} {a b : SymTerm} {x y r : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y)
    (hr : op.eval t (t.read x) (t.read y) = some r := by rfl) :
    evalIntRV rv env M₀ (.app2 (.ibin op t) a b) = some (r % 2 ^ t.width.bits) :=
  evalIntRV_ibin ha hb hr

private theorem ev_mulWide {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y)
    (hw : t.width ≠ .w64 := by decide) :
    evalIntRV rv env M₀ (.app2 (.mulWide t) a b) =
      some (t.read x * t.read y % 2 ^ t.width.dbl.bits) :=
  evalIntRV_mulWide hw ha hb

private theorem ev_selp {rv : RunVal ℝ} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {vc va vb : ℤ}
    (hc : evalIntRV rv env M₀ c = some vc)
    (ha : evalIntRV rv env M₀ a = some va) (hb : evalIntRV rv env M₀ b = some vb) :
    evalIntRV rv env M₀ (.app3 .selp c a b) = some (if vc = 1 then va else vb) :=
  evalIntRV_selp hc (fun _ => ha) (fun _ => hb)

/-- Concrete evaluation of `summary.writes[0]` (`site = 885`, `tma.store.2d`) at
`(ctaX = 0, iter0 = 0, iter1 = 1, box = 0)` (group 0's overflowing partial block):
guard holds (`1`), lifted output index is `[1, 0, 0]` (`D[1, 0, 0]`), and global byte address is
`baseD + 208 * 8192 = 270139392`. -/
private theorem eval_write0_cta0 (m1 : ℕ) :
    let w := summary.writes[0]'(by decide)
    let env := nestedIterBoxEnvRV L492 ⟨0, 0, 0⟩ 128 w.loop [0] 1 w.boxElems 0
    HoldsInRV rv492 env (M492Of m1) w.guard ∧
    w.elem.indicesAtRV rv492 env (M492Of m1) = some [1, 0, 0] ∧
    evalIntRV rv492 env (M492Of m1) w.addr = some 270139392 := by
  have hG0 := load_of_rd_some (rd_M492Of_G0 m1)
  have hP0 := load_of_rd_some ((rd_paramMem492 0).trans rfl)
  have hP8 := load_of_rd_some ((rd_paramMem492 8).trans rfl)
  dsimp only
  set w := summary.writes[0]'(by decide)
  set env := nestedIterBoxEnvRV L492 ⟨0, 0, 0⟩ 128 w.loop [0] 1 w.boxElems 0
  have hw_loop : w.loop = some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] } := rfl
  have hw_box : w.boxElems = some 1024 := rfl
  have h_cx : evalIntRV rv492 env (M492Of m1) (.var (.sreg .ctaidX)) = some 0 := rfl
  have h_cy : evalIntRV rv492 env (M492Of m1) (.var (.sreg .ctaidY)) = some 0 := rfl
  have h_cz : evalIntRV rv492 env (M492Of m1) (.var (.sreg .ctaidZ)) = some 0 := rfl
  have h_i0 : evalIntRV rv492 env (M492Of m1) (.var (.iter 0)) = some 0 := rfl
  have h_i1 : evalIntRV rv492 env (M492Of m1) (.var (.iter 1)) = some 1 := rfl
  have h_bx : evalIntRV rv492 env (M492Of m1) (.var .boxElem) = some 0 := rfl
  have h_p0 : evalIntRV rv492 env (M492Of m1) (.var (.param 0 .w64)) = some (baseG : ℤ) := by
    have h1 : env (.param 0 .w64) = some (.int (baseG : ℤ)) := by
      simp [env, nestedIterBoxEnvRV, hw_loop, hw_box, boxEnvAt,
        LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, L492, Mem.load, hP0]
    simp [evalIntRV, evalRunVal, withRunVal, h1]
  have h_p8 : evalIntRV rv492 env (M492Of m1) (.var (.param 8 .w32)) = some 208 := by
    have h1 : env (.param 8 .w32) = some (.int 208) := by
      simp [env, nestedIterBoxEnvRV, hw_loop, hw_box, boxEnvAt,
        LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, L492, Mem.load, hP8]
    simp [evalIntRV, evalRunVal, withRunVal, h1]
  have h_tb : evalIntRV rv492 env (M492Of m1) (.var (.tmapBase 576)) = some (baseD : ℤ) := rfl
  have h_td0 : evalIntRV rv492 env (M492Of m1) (.var (.tmapDim 576 0)) = some 4096 := rfl
  have h_td1 : evalIntRV rv492 env (M492Of m1) (.var (.tmapDim 576 1)) = some 832 := rfl
  have h_ts1 : evalIntRV rv492 env (M492Of m1) (.var (.tmapStride 576 1)) = some 8192 := rfl
  have ht0 : evalIntRV rv492 env (M492Of m1) t0 = some 0 := by
    unfold t0; rw [ev_ibin (ev_ibin (evalIntRV_const ..) (ev_ibin h_i0 (evalIntRV_const ..))) (evalIntRV_const ..)]; rfl
  have ht1 : evalIntRV rv492 env (M492Of m1) t1 = some 0 := by
    unfold t1; rw [evalIntRV_madLo ht0 (evalIntRV_const ..) h_cx]; rfl
  have ht2 : evalIntRV rv492 env (M492Of m1) t2 = some 0 :=
    evalIntRV_carried (evalIntRV_const ..) h_i0 (by simp [withRunVal, rv492])
  have ht3 : evalIntRV rv492 env (M492Of m1) t3 = some 0 := by
    unfold t3; rw [evalIntRV_zbin_mul (evalIntRV_const ..) h_i0]; rfl
  have ht4 : evalIntRV rv492 env (M492Of m1) t4 = some 1 := by
    unfold t4; apply evalIntRV_tripsOf
    · exact ev_ibin (ev_ibin h_cz (evalIntRV_const ..)) (ev_ibin (ev_ibin h_cy (evalIntRV_const ..)) h_cx)
    · exact evalIntRV_zbin_add (evalIntRV_const ..) ht3
    · rfl
  have ht5 : evalIntRV rv492 env (M492Of m1) t5 = some 0 := by
    unfold t5; rw [ev_ibin ht4 (evalIntRV_const ..)]; rfl
  have ht6 : evalIntRV rv492 env (M492Of m1) t6 = some 0 := by
    unfold t6; rw [ev_ibin ht2 (ev_ibin ht5 (evalIntRV_const ..))]; rfl
  have ht7 : evalIntRV rv492 env (M492Of m1) t7 = some 1 := by
    unfold t7
    have ha : evalIntRV rv492 env (M492Of m1) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) (.app2 (.mulWide ⟨.u, .w32⟩) t6 (.const 4))) = some (baseG : ℤ) := by
      rw [ev_ibin h_p0 (ev_mulWide ht6 (evalIntRV_const ..))]; rfl
    have hc : evalIntRV rv492 env (M492Of m1) (.app1 (.initCell .w32) _) = some 208 :=
      evalIntRV_initCell ha (by decide) hG0
    rw [evalIntRV_shr (ev_ibin hc (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht8 : evalIntRV rv492 env (M492Of m1) t8 = some 0 := by
    unfold t8; apply evalIntRV_carried (evalIntRV_const ..)
    · exact evalIntRV_zbin_add ht5 ht3
    · simp [withRunVal, rv492]
  have ht9 : evalIntRV rv492 env (M492Of m1) t9 = some 1 := by
    unfold t9; rw [ev_ibin ht7 ht8]; rfl
  have ht10 : evalIntRV rv492 env (M492Of m1) t10 = some 1 := by
    unfold t10; rw [evalIntRV_setp ht1 (evalIntRV_shl ht9 (evalIntRV_const ..))]; rfl
  have ht11 : evalIntRV rv492 env (M492Of m1) t11 = some 0 := by
    unfold t11; rw [ev_selp ht10 (evalIntRV_const ..) (evalIntRV_const ..)]; rfl
  have ht12 : evalIntRV rv492 env (M492Of m1) t12 = some 1 := by
    unfold t12; rw [evalIntRV_setp ht11 (evalIntRV_const ..)]; rfl
  have ht13 : evalIntRV rv492 env (M492Of m1) t13 = some 0 := by
    unfold t13; rw [ev_ibin ht1 (evalIntRV_shl (ev_selp ht10 ht8 ht9) (evalIntRV_const ..))]; rfl
  have ht14 : evalIntRV rv492 env (M492Of m1) t14 = some 0 := evalIntRV_cvtData_u16_u32_zero ht13
  have ht15 : evalIntRV rv492 env (M492Of m1) t15 = some 0 := by
    unfold t15; rw [ev_ibin (evalIntRV_shr ht13 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht16 : evalIntRV rv492 env (M492Of m1) t16 = some 1 :=
    evalIntRV_cvtData_u16_u32_one (by rw [ev_ibin (ev_ibin ht7 ht15) (evalIntRV_const ..)]; rfl)
  have ht17 : evalIntRV rv492 env (M492Of m1) t17 = some 0 := by
    unfold t17; rw [ev_ibin (ev_ibin ht14 (evalIntRV_const ..)) ht16]; rfl
  have ht18 : evalIntRV rv492 env (M492Of m1) t18 = some 0 := by
    unfold t18; rw [ev_mulWide ht17 (evalIntRV_const ..)]; rfl
  have ht19 : evalIntRV rv492 env (M492Of m1) t19 = some 0 := by
    unfold t19; rw [ev_ibin h_bx (evalIntRV_const ..)]; rfl
  have ht20 : evalIntRV rv492 env (M492Of m1) t20 = some 0 := by
    unfold t20; rw [ev_ibin ht18 ht19]; rfl
  have ht21 : evalIntRV rv492 env (M492Of m1) t21 = some 1 := by
    unfold t21; rw [evalIntRV_pbin_and (evalIntRV_setp ht20 (evalIntRV_const ..)) (evalIntRV_setp ht20 h_td0)]; rfl
  have ht22 : evalIntRV rv492 env (M492Of m1) t22 = some 0 := by
    unfold t22; rw [ev_selp ht10 ht6 (ev_ibin ht6 (evalIntRV_const ..))]; rfl
  have ht23 : evalIntRV rv492 env (M492Of m1) t23 = some 0 := by
    unfold t23; rw [ev_ibin (evalIntRV_cvtData_u32_u16_zero (by rw [ev_ibin ht14 (ev_ibin ht17 ht16)]; rfl)) (evalIntRV_const ..)]; rfl
  have ht24 : evalIntRV rv492 env (M492Of m1) t24 = some 0 := by
    unfold t24; rw [evalIntRV_shl (ev_ibin ht15 ht23) (evalIntRV_const ..)]; rfl
  have ht25 : evalIntRV rv492 env (M492Of m1) t25 = some 0 := by
    unfold t25; rw [evalIntRV_madLo ht22 h_p8 ht24]; rfl
  have ht26 : evalIntRV rv492 env (M492Of m1) t26 = some 1 := by
    unfold t26; rw [evalIntRV_setp (ev_ibin ht0 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht27 : evalIntRV rv492 env (M492Of m1) t27 = some 13 := by
    unfold t27; rw [ev_ibin (evalIntRV_const ..) (ev_ibin h_i1 (evalIntRV_const ..))]; rfl
  have ht28 : evalIntRV rv492 env (M492Of m1) t28 = some 2 := by
    unfold t28; rw [ev_ibin h_i1 (evalIntRV_const ..)]; rfl
  have ht29 : evalIntRV rv492 env (M492Of m1) t29 = some 0 := by
    unfold t29; rw [ev_ibin (ev_ibin h_bx (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht30 : evalIntRV rv492 env (M492Of m1) t30 = some 208 := by
    unfold t30; rw [ev_ibin (ev_ibin ht25 (evalIntRV_shl (ev_selp ht26 ht27 ht28) (evalIntRV_const ..))) ht29]; rfl
  have ht31 : evalIntRV rv492 env (M492Of m1) t31 = some 1 := by
    unfold t31; rw [evalIntRV_pbin_and (evalIntRV_setp ht30 (evalIntRV_const ..)) (evalIntRV_setp ht30 h_td1)]; rfl
  have ht32 : evalIntRV rv492 env (M492Of m1) t32 = some 0 := by
    unfold t32; rw [evalIntRV_cvt ht20]; rfl
  have ht33 : evalIntRV rv492 env (M492Of m1) t33 = some (baseD : ℤ) := by
    unfold t33; rw [ev_ibin h_tb (ev_ibin ht32 (evalIntRV_const ..))]; rfl
  have ht34 : evalIntRV rv492 env (M492Of m1) t34 = some 208 := by
    unfold t34; rw [evalIntRV_cvt ht30]; rfl
  have ht35 : evalIntRV rv492 env (M492Of m1) t35 = some 8192 := by
    unfold t35; rw [ev_ibin (ev_ibin h_ts1 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht36 : evalIntRV rv492 env (M492Of m1) t36 = some 1703936 := by
    unfold t36; rw [ev_ibin ht34 ht35]; rfl
  have ht37 : evalIntRV rv492 env (M492Of m1) t37 = some 1 := by
    unfold t37; rw [ev_ibin ht34 h_p8]; rfl
  have ht38 : evalIntRV rv492 env (M492Of m1) t38 = some 0 := by
    unfold t38; rw [ev_ibin ht34 h_p8]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [holdsInRV_iff_evalIntRV]
    exact evalIntRV_pbin_and ht12 (evalIntRV_pbin_and ht21 ht31)
  · change List.mapM (evalIntRV rv492 env (M492Of m1)) [t37, t38, t32] = some [1, 0, 0]
    simp [ht37, ht38, ht32]
  · change evalIntRV rv492 env (M492Of m1) (.app2 (.ibin .add ⟨.u, .w64⟩) t33 t36) = some 270139392
    rw [ev_ibin ht33 ht36]; rfl

/-- Concrete evaluation of `summary.writes[2]` (`site = 960`, `tma.store.2d`) at
`(ctaX = 32, iter0 = 0, iter1 = 7, box = 0)` (group 1's own first row):
guard holds (`1`), lifted output index is `[1, 0, 0]` (`D[1, 0, 0]`), and global byte address is
`baseD + 208 * 8192 = 270139392` — colliding with CTA `0`'s `summary.writes[0]`. -/
private theorem eval_write2_cta32 :
    let w := summary.writes[2]'(by decide)
    let env := nestedIterBoxEnvRV L492 ⟨32, 0, 0⟩ 128 w.loop [0] 7 w.boxElems 0
    HoldsInRV rv492 env (M492Of 208) w.guard ∧
    w.elem.indicesAtRV rv492 env (M492Of 208) = some [1, 0, 0] ∧
    evalIntRV rv492 env (M492Of 208) w.addr = some 270139392 := by
  have hG1 := load_of_rd_some (rd_M492Of_G1 208)
  have hP0 := load_of_rd_some ((rd_paramMem492 0).trans rfl)
  have hP8 := load_of_rd_some ((rd_paramMem492 8).trans rfl)
  dsimp only
  set w := summary.writes[2]'(by decide)
  set env := nestedIterBoxEnvRV L492 ⟨32, 0, 0⟩ 128 w.loop [0] 7 w.boxElems 0
  have hw_loop : w.loop = some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] } := rfl
  have hw_box : w.boxElems = some 1024 := rfl
  have h_cx : evalIntRV rv492 env (M492Of 208) (.var (.sreg .ctaidX)) = some 32 := rfl
  have h_cy : evalIntRV rv492 env (M492Of 208) (.var (.sreg .ctaidY)) = some 0 := rfl
  have h_cz : evalIntRV rv492 env (M492Of 208) (.var (.sreg .ctaidZ)) = some 0 := rfl
  have h_i0 : evalIntRV rv492 env (M492Of 208) (.var (.iter 0)) = some 0 := rfl
  have h_i1 : evalIntRV rv492 env (M492Of 208) (.var (.iter 1)) = some 7 := rfl
  have h_bx : evalIntRV rv492 env (M492Of 208) (.var .boxElem) = some 0 := rfl
  have h_p0 : evalIntRV rv492 env (M492Of 208) (.var (.param 0 .w64)) = some (baseG : ℤ) := by
    have h1 : env (.param 0 .w64) = some (.int (baseG : ℤ)) := by
      simp [env, nestedIterBoxEnvRV, hw_loop, hw_box, boxEnvAt,
        LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, L492, Mem.load, hP0]
    simp [evalIntRV, evalRunVal, withRunVal, h1]
  have h_p8 : evalIntRV rv492 env (M492Of 208) (.var (.param 8 .w32)) = some 208 := by
    have h1 : env (.param 8 .w32) = some (.int 208) := by
      simp [env, nestedIterBoxEnvRV, hw_loop, hw_box, boxEnvAt,
        LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, L492, Mem.load, hP8]
    simp [evalIntRV, evalRunVal, withRunVal, h1]
  have h_tb : evalIntRV rv492 env (M492Of 208) (.var (.tmapBase 576)) = some (baseD : ℤ) := rfl
  have h_td0 : evalIntRV rv492 env (M492Of 208) (.var (.tmapDim 576 0)) = some 4096 := rfl
  have h_td1 : evalIntRV rv492 env (M492Of 208) (.var (.tmapDim 576 1)) = some 832 := rfl
  have h_ts1 : evalIntRV rv492 env (M492Of 208) (.var (.tmapStride 576 1)) = some 8192 := rfl
  have ht0 : evalIntRV rv492 env (M492Of 208) t0 = some 0 := by
    unfold t0; rw [ev_ibin (ev_ibin (evalIntRV_const ..) (ev_ibin h_i0 (evalIntRV_const ..))) (evalIntRV_const ..)]; rfl
  have ht1 : evalIntRV rv492 env (M492Of 208) t1 = some 32 := by
    unfold t1; rw [evalIntRV_madLo ht0 (evalIntRV_const ..) h_cx]; rfl
  have ht2 : evalIntRV rv492 env (M492Of 208) t2 = some 0 :=
    evalIntRV_carried (evalIntRV_const ..) h_i0 (by simp [withRunVal, rv492])
  have ht3 : evalIntRV rv492 env (M492Of 208) t3 = some 0 := by
    unfold t3; rw [evalIntRV_zbin_mul (evalIntRV_const ..) h_i0]; rfl
  have ht4 : evalIntRV rv492 env (M492Of 208) t4 = some 2 := by
    unfold t4; apply evalIntRV_tripsOf
    · exact ev_ibin (ev_ibin h_cz (evalIntRV_const ..)) (ev_ibin (ev_ibin h_cy (evalIntRV_const ..)) h_cx)
    · exact evalIntRV_zbin_add (evalIntRV_const ..) ht3
    · rfl
  have ht5 : evalIntRV rv492 env (M492Of 208) t5 = some 1 := by
    unfold t5; rw [ev_ibin ht4 (evalIntRV_const ..)]; rfl
  have ht6 : evalIntRV rv492 env (M492Of 208) t6 = some 1 := by
    unfold t6; rw [ev_ibin ht2 (ev_ibin ht5 (evalIntRV_const ..))]; rfl
  have ht7 : evalIntRV rv492 env (M492Of 208) t7 = some 1 := by
    unfold t7
    have ha : evalIntRV rv492 env (M492Of 208) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) (.app2 (.mulWide ⟨.u, .w32⟩) t6 (.const 4))) = some ((baseG + 4 : ℕ) : ℤ) := by
      rw [ev_ibin h_p0 (ev_mulWide ht6 (evalIntRV_const ..))]; rfl
    have hc : evalIntRV rv492 env (M492Of 208) (.app1 (.initCell .w32) _) = some 208 :=
      evalIntRV_initCell ha (by decide) hG1
    rw [evalIntRV_shr (ev_ibin hc (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht8 : evalIntRV rv492 env (M492Of 208) t8 = some 1 := by
    unfold t8; apply evalIntRV_carried (evalIntRV_const ..)
    · exact evalIntRV_zbin_add ht5 ht3
    · simp [withRunVal, rv492]
  have ht9 : evalIntRV rv492 env (M492Of 208) t9 = some 2 := by
    unfold t9; rw [ev_ibin ht7 ht8]; rfl
  have ht10 : evalIntRV rv492 env (M492Of 208) t10 = some 1 := by
    unfold t10; rw [evalIntRV_setp ht1 (evalIntRV_shl ht9 (evalIntRV_const ..))]; rfl
  have ht11 : evalIntRV rv492 env (M492Of 208) t11 = some 0 := by
    unfold t11; rw [ev_selp ht10 (evalIntRV_const ..) (evalIntRV_const ..)]; rfl
  have ht12 : evalIntRV rv492 env (M492Of 208) t12 = some 1 := by
    unfold t12; rw [evalIntRV_setp ht11 (evalIntRV_const ..)]; rfl
  have ht13 : evalIntRV rv492 env (M492Of 208) t13 = some 0 := by
    unfold t13; rw [ev_ibin ht1 (evalIntRV_shl (ev_selp ht10 ht8 ht9) (evalIntRV_const ..))]; rfl
  have ht14 : evalIntRV rv492 env (M492Of 208) t14 = some 0 := evalIntRV_cvtData_u16_u32_zero ht13
  have ht15 : evalIntRV rv492 env (M492Of 208) t15 = some 0 := by
    unfold t15; rw [ev_ibin (evalIntRV_shr ht13 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht16 : evalIntRV rv492 env (M492Of 208) t16 = some 1 :=
    evalIntRV_cvtData_u16_u32_one (by rw [ev_ibin (ev_ibin ht7 ht15) (evalIntRV_const ..)]; rfl)
  have ht17 : evalIntRV rv492 env (M492Of 208) t17 = some 0 := by
    unfold t17; rw [ev_ibin (ev_ibin ht14 (evalIntRV_const ..)) ht16]; rfl
  have ht18 : evalIntRV rv492 env (M492Of 208) t18 = some 0 := by
    unfold t18; rw [ev_mulWide ht17 (evalIntRV_const ..)]; rfl
  have ht19 : evalIntRV rv492 env (M492Of 208) t19 = some 0 := by
    unfold t19; rw [ev_ibin h_bx (evalIntRV_const ..)]; rfl
  have ht20 : evalIntRV rv492 env (M492Of 208) t20 = some 0 := by
    unfold t20; rw [ev_ibin ht18 ht19]; rfl
  have ht21 : evalIntRV rv492 env (M492Of 208) t21 = some 1 := by
    unfold t21; rw [evalIntRV_pbin_and (evalIntRV_setp ht20 (evalIntRV_const ..)) (evalIntRV_setp ht20 h_td0)]; rfl
  have ht22 : evalIntRV rv492 env (M492Of 208) t22 = some 1 := by
    unfold t22; rw [ev_selp ht10 ht6 (ev_ibin ht6 (evalIntRV_const ..))]; rfl
  have ht23 : evalIntRV rv492 env (M492Of 208) t23 = some 0 := by
    unfold t23; rw [ev_ibin (evalIntRV_cvtData_u32_u16_zero (by rw [ev_ibin ht14 (ev_ibin ht17 ht16)]; rfl)) (evalIntRV_const ..)]; rfl
  have ht24 : evalIntRV rv492 env (M492Of 208) t24 = some 0 := by
    unfold t24; rw [evalIntRV_shl (ev_ibin ht15 ht23) (evalIntRV_const ..)]; rfl
  have ht25 : evalIntRV rv492 env (M492Of 208) t25 = some 208 := by
    unfold t25; rw [evalIntRV_madLo ht22 h_p8 ht24]; rfl
  have ht26 : evalIntRV rv492 env (M492Of 208) t26 = some 1 := by
    unfold t26; rw [evalIntRV_setp (ev_ibin ht0 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht27 : evalIntRV rv492 env (M492Of 208) t27 = some 1 := by
    unfold t27; rw [ev_ibin (evalIntRV_const ..) (ev_ibin h_i1 (evalIntRV_const ..))]; rfl
  have ht28 : evalIntRV rv492 env (M492Of 208) t28 = some 14 := by
    unfold t28; rw [ev_ibin h_i1 (evalIntRV_const ..)]; rfl
  have ht29 : evalIntRV rv492 env (M492Of 208) t29 = some 0 := by
    unfold t29; rw [ev_ibin (ev_ibin h_bx (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht44 : evalIntRV rv492 env (M492Of 208) t44 = some 208 := by
    unfold t44
    rw [ev_ibin (ev_ibin ht25 (evalIntRV_shl (ev_selp ht26
          (ev_ibin ht27 (evalIntRV_const ..)) (ev_ibin ht28 (evalIntRV_const ..)))
        (evalIntRV_const ..))) ht29]; rfl
  have ht45 : evalIntRV rv492 env (M492Of 208) t45 = some 1 := by
    unfold t45; rw [evalIntRV_pbin_and (evalIntRV_setp ht44 (evalIntRV_const ..)) (evalIntRV_setp ht44 h_td1)]; rfl
  have ht32 : evalIntRV rv492 env (M492Of 208) t32 = some 0 := by
    unfold t32; rw [evalIntRV_cvt ht20]; rfl
  have ht33 : evalIntRV rv492 env (M492Of 208) t33 = some (baseD : ℤ) := by
    unfold t33; rw [ev_ibin h_tb (ev_ibin ht32 (evalIntRV_const ..))]; rfl
  have ht46 : evalIntRV rv492 env (M492Of 208) t46 = some 208 := by
    unfold t46; rw [evalIntRV_cvt ht44]; rfl
  have ht35 : evalIntRV rv492 env (M492Of 208) t35 = some 8192 := by
    unfold t35; rw [ev_ibin (ev_ibin h_ts1 (evalIntRV_const ..)) (evalIntRV_const ..)]; rfl
  have ht47 : evalIntRV rv492 env (M492Of 208) t47 = some 1703936 := by
    unfold t47; rw [ev_ibin ht46 ht35]; rfl
  have ht48 : evalIntRV rv492 env (M492Of 208) t48 = some 1 := by
    unfold t48; rw [ev_ibin ht46 h_p8]; rfl
  have ht49 : evalIntRV rv492 env (M492Of 208) t49 = some 0 := by
    unfold t49; rw [ev_ibin ht46 h_p8]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [holdsInRV_iff_evalIntRV]
    exact evalIntRV_pbin_and ht12 (evalIntRV_pbin_and ht21 ht45)
  · change List.mapM (evalIntRV rv492 env (M492Of 208)) [t48, t49, t32] = some [1, 0, 0]
    simp [ht48, ht49, ht32]
  · change evalIntRV rv492 env (M492Of 208) (.app2 (.ibin .add ⟨.u, .w64⟩) t33 t47) = some 270139392
    rw [ev_ibin ht33 ht47]; rfl

/-! ## 4. Main Formal Disproof Theorems (`DeepGEMM/#492`) -/

/-- **Disproof 1 (`DeepGEMM/#492` — Unwritten Masked Group Clobbered)**:
On the valid launch `G = 4, M = 208, N = 4096, K = 4096, masked_m = [208, 0, 0, 0]`,
group 1 has `masked_m[1] = 0` so `written .mGroupedMasked problem [1, 0, 0] = false` (the spec
requires `D[1, 0, 0]` to be preserved untouched), yet CTA `⟨0, 0, 0⟩` (`iter0 = 0, iter1 = 1,
box = 0`) executes `summary.writes[0]` (`site = 885`, `guard = 1`) and writes `D[1, 0, 0]` at
byte address `270139392`. -/
theorem not_preserves_unwritten_issue492 :
    ¬ (∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz)
         (i : (memSpec (𝕜 := ℝ)).In sz) (rv : RunVal ℝ),
         summary.LaunchFits (memSpec (𝕜 := ℝ)).block L →
         TmaMapsFit L → MemIntFits M₀ →
         (memSpec (𝕜 := ℝ)).Specialized L → DescsLaid params binding tensorDescs L →
         (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
         ∀ w ∈ summary.writes, ∀ cid t outers iter box,
           InGrid L summary.ntid cid t →
           LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
           InBox w.boxElems box →
           HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
           ∀ (g : Fin (sz.t.dGroups sz.G)) (m : Fin sz.M) (n : Fin sz.N),
             w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ =
               some [(g.val : ℤ), (m.val : ℤ), (n.val : ℤ)] →
             written sz.t i.codes.problem g m n = true) := by
  intro hpres
  have hw_mem : summary.writes[0]'(by decide) ∈ summary.writes := List.getElem_mem _
  have hev := eval_write0_cta0 0
  have hiter : LoopSummary.InIterationRV rv492 (summary.writes[0]'(by decide)).loop
      (LoopSummary.bindOuters (threadEnv L492 ⟨0, 0, 0⟩ 128) [0] 0) (M492Of 0) 1 :=
    ⟨8, evalIntRV_const .., by decide⟩
  have hbox : InBox (summary.writes[0]'(by decide)).boxElems 0 := by show 0 < 1024; decide
  have hwr := hpres L492 (M492Of 0) sz492 s492 (i492Of 0) rv492
    launchFits_L492 tmaMapsFit_L492 (memIntFits_M492Of (by decide))
    specialized_L492 descsLaid_L492 (pre_492 (by decide)) _ hw_mem ⟨0, 0, 0⟩ 128 [0] 1 0
    ⟨by decide, by decide, by decide, by decide⟩ hiter hbox hev.1
    ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ hev.2.1
  simp [written, sz492, i492Of, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at] at hwr

/-- **Disproof 2 (`DeepGEMM/#492` — Inter-CTA Global Write-Write Data Race)**:
On the valid launch `G = 4, M = 208, N = 4096, K = 4096, masked_m = [208, 208, 0, 0]`,
two distinct CTAs (`⟨0, 0, 0⟩ ≠ ⟨32, 0, 0⟩`) execute non-atomic `summary.writes[0]` (`site = 885`,
`iter1 = 1, box = 0`) and `summary.writes[2]` (`site = 960`, `iter1 = 7, box = 0`), both writing
the exact same global byte address `270139392` (`D[1, 0, 0]`). -/
theorem not_distinct_cta_writers_issue492 :
    ¬ (∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz)
         (i : (memSpec (𝕜 := ℝ)).In sz) (rv : RunVal ℝ),
         summary.LaunchFits (memSpec (𝕜 := ℝ)).block L →
         TmaMapsFit L → MemIntFits M₀ →
         (memSpec (𝕜 := ℝ)).Specialized L → DescsLaid params binding tensorDescs L →
         (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
         ∀ w₁ ∈ summary.writes, ∀ w₂ ∈ summary.writes,
           w₁.atomic = false → w₂.atomic = false →
           ∀ cid₁ cid₂ t₁ t₂ outers₁ outers₂ iter₁ iter₂ box₁ box₂ a₁ a₂,
             InGrid L summary.ntid cid₁ t₁ → InGrid L summary.ntid cid₂ t₂ →
             LoopSummary.InIterationRV rv w₁.loop (LoopSummary.bindOuters (threadEnv L cid₁ t₁) outers₁ 0) M₀ iter₁ →
             LoopSummary.InIterationRV rv w₂.loop (LoopSummary.bindOuters (threadEnv L cid₂ t₂) outers₂ 0) M₀ iter₂ →
             InBox w₁.boxElems box₁ → InBox w₂.boxElems box₂ →
             HoldsInRV rv (nestedIterBoxEnvRV L cid₁ t₁ w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.guard →
             HoldsInRV rv (nestedIterBoxEnvRV L cid₂ t₂ w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.guard →
             evalIntRV rv (nestedIterBoxEnvRV L cid₁ t₁ w₁.loop outers₁ iter₁ w₁.boxElems box₁) M₀ w₁.addr = some a₁ →
             evalIntRV rv (nestedIterBoxEnvRV L cid₂ t₂ w₂.loop outers₂ iter₂ w₂.boxElems box₂) M₀ w₂.addr = some a₂ →
             a₁ = a₂ → cid₁ = cid₂) := by
  intro huniq
  have hw0_mem : summary.writes[0]'(by decide) ∈ summary.writes := List.getElem_mem _
  have hw2_mem : summary.writes[2]'(by decide) ∈ summary.writes := List.getElem_mem _
  have hev0 := eval_write0_cta0 208
  have hev32 := eval_write2_cta32
  have hiter0 : LoopSummary.InIterationRV rv492 (summary.writes[0]'(by decide)).loop
      (LoopSummary.bindOuters (threadEnv L492 ⟨0, 0, 0⟩ 128) [0] 0) (M492Of 208) 1 :=
    ⟨8, evalIntRV_const .., by decide⟩
  have hiter32 : LoopSummary.InIterationRV rv492 (summary.writes[2]'(by decide)).loop
      (LoopSummary.bindOuters (threadEnv L492 ⟨32, 0, 0⟩ 128) [0] 0) (M492Of 208) 7 :=
    ⟨8, evalIntRV_const .., by decide⟩
  have hbox0 : InBox (summary.writes[0]'(by decide)).boxElems 0 := by show 0 < 1024; decide
  have hbox32 : InBox (summary.writes[2]'(by decide)).boxElems 0 := by show 0 < 1024; decide
  have hceq := huniq L492 (M492Of 208) sz492 s492 (i492Of 208) rv492
    launchFits_L492 tmaMapsFit_L492 (memIntFits_M492Of (by decide))
    specialized_L492 descsLaid_L492 (pre_492 (by decide)) _ hw0_mem _ hw2_mem rfl rfl
    ⟨0, 0, 0⟩ ⟨32, 0, 0⟩ 128 128 [0] [0] 1 7 0 0 270139392 270139392
    ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    hiter0 hiter32 hbox0 hbox32 hev0.1 hev32.1 hev0.2.2 hev32.2.2 rfl
  exact absurd hceq (by decide)

#print axioms not_preserves_unwritten_issue492
#print axioms not_distinct_cta_writers_issue492

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_fa29f25f61.Disproof
