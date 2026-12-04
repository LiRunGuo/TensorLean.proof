import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/mqa_kv_scales_overread`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real PTX-emitted
`DeepGEMM/sm90_fp8_mqa_logits/eaf9e9d8fe/Disproof/Summary.lean`
(`BLOCK_Q = 2`, `BLOCK_KV = 256`, `kNumHeads = 64`, `kHeadDim = 128`, `kNumSMs = 132`,
`ntid = 640`, `sm90`, zero cut lines / zero cut facts).

## Root Cause (`benchmarks/BugReports/DeepGEMM/unfiled/mqa_kv_scales_overread/issue.md`)
1. `sm90_fp8_mqa_logits.hpp:31` gives `tensor_map_kv` (`tmap 192`) the exact extent `(D, Skv)`,
   whereas `sm90_fp8_mqa_logits.hpp:33–35` gives `tensor_map_kv_scales` (`tmap 320`) the 16-byte
   aligned extent `(get_tma_aligned_size(Skv, 4), 1) = ((Skv + 3) / 4 * 4, 1)` (recorded in
   `sm90_fp8_mqa_logits.lean:105`), even though `kv_sf` has shape `[Skv]` (`4 * Skv` bytes).
2. Whenever `Skv % 4 ≠ 0` (e.g. `Skv = 1`), the TMA load of `tensor_map_kv_scales`
   (`summary.reads[33]`, `site = 329`, `boxElems = some 256`, `bytes = 4`) checks
   `0 ≤ idx < tmapDim 320 0 = 4`, so box elements `box = 1, 2, 3` (`idx = 1, 2, 3 ≥ Skv = 1`)
   execute with `guard = 1` and read **12 bytes strictly past `kv_sf`** at global addresses
   `baseKVScales + 4`, `baseKVScales + 8`, `baseKVScales + 12` — while `tensor_map_kv`
   (`summary.reads[32]`, `site = 325`, `tmap 192`) clips at `Skv = 1` (`guard = 0` for rows `1..3`)
   and zero-fills `kv[1..3, :]`.
3. When a query row has `ke > Skv` (unchecked by `csrc/apis/attention.hpp:92–95`) and the
   out-of-bounds floats following `kv_sf` hold `+inf` or `NaN`, multiplying the zero-filled score `0`
   by the overread scale produces IEEE NaN (`FP.mul .fp32 0 ⊤ = none`), poisoning `logits[i, Skv .. align4(Skv) - 1]`.

## Theorems (on the unmodified `memSpec (𝕜 := ℝ)` & real PTX `summary`)
1. `not_kv_scales_reads_in_bounds_overread`: Concrete valid launch (`Sq = 2, H = 64, D = 128,
   Skv = 1, L = 256, ks = [0, 0], ke = [1, 1]`) satisfying `LaunchFits`, `TmaMapsFit`, `MemIntFits`,
   `Specialized`, `DescsLaid`, and `LoweredSpec.pre`. On the real PTX `summary.reads[33]`
   (`site = 329`, `tmap 320` = `tensor_map_kv_scales`), CTA `⟨0, 0, 0⟩`, thread `512 < 640`,
   iteration `0 < trips = 1` executes with `guard = 1` at `box ∈ {1, 2, 3}` reading global
   addresses `baseKVScales + 4`, `baseKVScales + 8`, `baseKVScales + 12` strictly outside
   `kv_sf`'s allocation `[baseKVScales, baseKVScales + 4 * Skv)`, while `summary.reads[32]`
   (`site = 325`, `tmap 192` = `tensor_map_kv`) is clipped (`guard = 0`) at the same tokens `1..3`.
2. `overread_inf_scale_poisons_zero_score_nan`: Under PTX IEEE-754 operational semantics
   (`PtxSem.Semantics.FP.mul`), multiplying a zero-filled KV score `0` by an overread `+inf` or
   `-inf` scale produces `none` (IEEE NaN), formally witnessing the `ke > Skv` output corruption.
3. `SafeFromKvScalesOverread`: Exact alignment condition `sz.Skv % 4 = 0` (where
   `((Skv + 3) / 4) * 4 = Skv`, eliminating all OOB reads past `kv_sf`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
open _ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_
open DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Disproof (summary)

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Disproof

/-! ## 1. Safe Domain Avoiding the `kv_sf` TMA Overread -/

/-- Exact alignment condition under which `tensor_map_kv_scales`'s padded extent
`((Skv + 3) / 4) * 4` equals `Skv`, preventing out-of-bounds TMA reads past `kv_sf`. -/
def SafeFromKvScalesOverread (sz : Sizes) : Prop :=
  sz.Skv % 4 = 0

theorem safeFromKvScalesOverread_iff_extent_eq (sz : Sizes) :
    SafeFromKvScalesOverread sz ↔ (sz.Skv + 3) / 4 * 4 = sz.Skv := by
  unfold SafeFromKvScalesOverread; omega

/-! ## 2. Concrete Counterexample Launch (`Sq = 2, H = 64, D = 128, Skv = 1, L = 256`) -/

local notation "baseKS"       => (4096 : Nat)
local notation "baseKE"       => (8192 : Nat)
local notation "baseLogits"   => (16384 : Nat)
local notation "baseQ"        => (65536 : Nat)
local notation "baseKV"       => (131072 : Nat)
local notation "baseKVScales" => (196608 : Nat)
local notation "baseW"        => (262144 : Nat)

private theorem orElse_none {α : Type} (f : Unit → Option α) :
    (none : Option α).orElse f = f () := rfl

private theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) :
    (some a).orElse f = some a := rfl

private def tmapQ : TensorMap :=
  { base := baseQ, elem := .w8, dims := [128, 128], strides := [128], box := [128, 128], swizzle := .b128 }

private def tmapKV : TensorMap :=
  { base := baseKV, elem := .w8, dims := [128, 1], strides := [128], box := [128, 256], swizzle := .b128 }

/-- Matches `sm90_fp8_mqa_logits.hpp:33–35` & `sm90_fp8_mqa_logits.lean:105`:
`extent = ((Skv + 3) / 4 * 4, 1) = (4, 1)` for `Skv = 1`. -/
private def tmapKVScales : TensorMap :=
  { base := baseKVScales, elem := .w32, dims := [4, 1], strides := [16], box := [256, 1], swizzle := .none }

private def tmapW : TensorMap :=
  { base := baseW, elem := .w32, dims := [64, 2], strides := [256], box := [64, 2], swizzle := .none }

private def tmapsMqa : Addr → Option TensorMap
  | 64  => some tmapQ
  | 192 => some tmapKV
  | 320 => some tmapKVScales
  | 448 => some tmapW
  | _   => none

private noncomputable def paramListMqa : List (Addr × Cell ℝ) := [
  (0,  ⟨.w32, .int 2⟩),           -- seq_len = Sq = 2
  (4,  ⟨.w32, .int 1⟩),           -- seq_len_kv = Skv = 1
  (8,  ⟨.w32, .int 256⟩),         -- stride_logits = 256
  (16, ⟨.w64, .int baseKS⟩),      -- cu_seq_len_k_start
  (24, ⟨.w64, .int baseKE⟩),      -- cu_seq_len_k_end
  (32, ⟨.w64, .int baseLogits⟩)   -- logits
]

private noncomputable def paramMemMqa : Mem ℝ := writeParams paramListMqa

private theorem rd_paramMemMqa (a : Addr) : paramMemMqa.rd a = paramListMqa.lookup a :=
  rd_writeParams_lookup paramListMqa a

private noncomputable def LMqa : Launch ℝ := {
  param := paramMemMqa
  nctaid := ⟨132, 1, 1⟩
  ntid := some ⟨640, 1, 1⟩
  tmaps := tmapsMqa
}

private def szMqa : Sizes := {
  Sq := 2
  H := 64
  D := 128
  Skv := 1
  L := 256
}

private def sMqa : (memSpec (𝕜 := ℝ)).State szMqa := fun _ _ => (0 : ℝ)

private def iMqa : (memSpec (𝕜 := ℝ)).In szMqa := {
  q := fun _ _ _ => (0 : ℝ)
  kv := fun _ _ => (0 : ℝ)
  weights := fun _ _ => (0 : ℝ)
  cu_seq_len_k_start := fun _ => 0
  cu_seq_len_k_end := fun _ => 1
}

private noncomputable def cfp8Zero : Cell ℝ :=
  ⟨.w8, .num .e4m3fn ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cfp32Zero : Cell ℝ :=
  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cfp32One : Cell ℝ :=
  ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩

private noncomputable def metaCellsMqa : List (Addr × Cell ℝ) := [
  (baseKS,       ⟨.w32, .int 0⟩),
  (baseKS + 4,   ⟨.w32, .int 0⟩),
  (baseKE,       ⟨.w32, .int 1⟩),
  (baseKE + 4,   ⟨.w32, .int 1⟩),
  (baseKVScales, cfp32One)
]

/-- Initial global memory containing ONLY the valid spec tensors — in particular `kv_sf`
occupies ONLY `[baseKVScales, baseKVScales + 4)` (`Skv = 1` float); `baseKVScales + 4`,
`baseKVScales + 8`, and `baseKVScales + 12` are unmapped (`none`). -/
private noncomputable def MMqa : Mem ℝ :=
  writeCells
    (writeRange
      (writeRange
        (writeRange
          (writeRange Mem.empty baseLogits 4 cfp32Zero 512)
          baseQ 1 cfp8Zero 16384)
        baseKV 1 cfp8Zero 128)
      baseW 4 cfp32Zero 128)
    metaCellsMqa

private theorem rd_MMqa_KS0 : MMqa.rd baseKS = some ⟨.w32, .int 0⟩ := by
  unfold MMqa; rw [rd_writeCells_lookup]; rfl

private theorem rd_MMqa_KS1 : MMqa.rd (baseKS + 4) = some ⟨.w32, .int 0⟩ := by
  unfold MMqa; rw [rd_writeCells_lookup]; rfl

private theorem rd_MMqa_KE0 : MMqa.rd baseKE = some ⟨.w32, .int 1⟩ := by
  unfold MMqa; rw [rd_writeCells_lookup]; rfl

private theorem rd_MMqa_KE1 : MMqa.rd (baseKE + 4) = some ⟨.w32, .int 1⟩ := by
  unfold MMqa; rw [rd_writeCells_lookup]; rfl

private theorem rd_MMqa_KVScale0 : MMqa.rd baseKVScales = some cfp32One := by
  unfold MMqa; rw [rd_writeCells_lookup]; rfl

private theorem rd_MMqa_KVScale_oob {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k < 4) :
    MMqa.rd (baseKVScales + k * 4) = none := by
  unfold MMqa
  rw [rd_writeCells_lookup]
  have hlu : metaCellsMqa.lookup (baseKVScales + k * 4) = none := by
    have h1 : (baseKVScales + k * 4 == baseKS) = false := beq_false_of_ne (by omega)
    have h2 : (baseKVScales + k * 4 == baseKS + 4) = false := beq_false_of_ne (by omega)
    have h3 : (baseKVScales + k * 4 == baseKE) = false := beq_false_of_ne (by omega)
    have h4 : (baseKVScales + k * 4 == baseKE + 4) = false := beq_false_of_ne (by omega)
    have h5 : (baseKVScales + k * 4 == baseKVScales) = false := beq_false_of_ne (by omega)
    simp [metaCellsMqa, List.lookup, h1, h2, h3, h4, h5]
  rw [hlu, orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 128 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 128 _ (Or.inr (by omega))]
  rw [rd_writeRange_outside _ baseQ 1 cfp8Zero (by decide) 16384 _ (Or.inr (by omega))]
  rw [rd_writeRange_outside _ baseLogits 4 cfp32Zero (by decide) 512 _ (Or.inr (by omega))]
  exact Mem.rd_empty _

private theorem rd_MMqa_Logits {k : ℕ} (hk : k < 512) :
    MMqa.rd (baseLogits + k * 4) = some cfp32Zero := by
  unfold MMqa
  rw [rd_writeCells_lookup]
  have hlu : metaCellsMqa.lookup (baseLogits + k * 4) = none := by
    have h1 : (baseLogits + k * 4 == baseKS) = false := beq_false_of_ne (by omega)
    have h2 : (baseLogits + k * 4 == baseKS + 4) = false := beq_false_of_ne (by omega)
    have h3 : (baseLogits + k * 4 == baseKE) = false := beq_false_of_ne (by omega)
    have h4 : (baseLogits + k * 4 == baseKE + 4) = false := beq_false_of_ne (by omega)
    have h5 : (baseLogits + k * 4 == baseKVScales) = false := beq_false_of_ne (by omega)
    simp [metaCellsMqa, List.lookup, h1, h2, h3, h4, h5]
  rw [hlu, orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 128 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 128 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseQ 1 cfp8Zero (by decide) 16384 _ (Or.inl (by omega))]
  exact rd_writeRange_hit Mem.empty baseLogits 4 cfp32Zero (by decide) 512 k hk

private theorem rd_MMqa_Q {k : ℕ} (hk : k < 16384) :
    MMqa.rd (baseQ + k * 1) = some cfp8Zero := by
  unfold MMqa
  rw [rd_writeCells_lookup]
  have hlu : metaCellsMqa.lookup (baseQ + k * 1) = none := by
    have h1 : (baseQ + k * 1 == baseKS) = false := beq_false_of_ne (by omega)
    have h2 : (baseQ + k * 1 == baseKS + 4) = false := beq_false_of_ne (by omega)
    have h3 : (baseQ + k * 1 == baseKE) = false := beq_false_of_ne (by omega)
    have h4 : (baseQ + k * 1 == baseKE + 4) = false := beq_false_of_ne (by omega)
    have h5 : (baseQ + k * 1 == baseKVScales) = false := beq_false_of_ne (by omega)
    simp only [metaCellsMqa, List.lookup, h1, h2, h3, h4, h5]
  rw [hlu, orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 128 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 128 _ (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseQ 1 cfp8Zero (by decide) 16384 k hk

private theorem rd_MMqa_KV {k : ℕ} (hk : k < 128) :
    MMqa.rd (baseKV + k * 1) = some cfp8Zero := by
  unfold MMqa
  rw [rd_writeCells_lookup]
  have hlu : metaCellsMqa.lookup (baseKV + k * 1) = none := by
    have h1 : (baseKV + k * 1 == baseKS) = false := beq_false_of_ne (by omega)
    have h2 : (baseKV + k * 1 == baseKS + 4) = false := beq_false_of_ne (by omega)
    have h3 : (baseKV + k * 1 == baseKE) = false := beq_false_of_ne (by omega)
    have h4 : (baseKV + k * 1 == baseKE + 4) = false := beq_false_of_ne (by omega)
    have h5 : (baseKV + k * 1 == baseKVScales) = false := beq_false_of_ne (by omega)
    simp only [metaCellsMqa, List.lookup, h1, h2, h3, h4, h5]
  rw [hlu, orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 128 _ (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseKV 1 cfp8Zero (by decide) 128 k hk

private theorem rd_MMqa_W {k : ℕ} (hk : k < 128) :
    MMqa.rd (baseW + k * 4) = some cfp32Zero := by
  unfold MMqa
  rw [rd_writeCells_lookup]
  have hlu : metaCellsMqa.lookup (baseW + k * 4) = none := by
    have h1 : (baseW + k * 4 == baseKS) = false := beq_false_of_ne (by omega)
    have h2 : (baseW + k * 4 == baseKS + 4) = false := beq_false_of_ne (by omega)
    have h3 : (baseW + k * 4 == baseKE) = false := beq_false_of_ne (by omega)
    have h4 : (baseW + k * 4 == baseKE + 4) = false := beq_false_of_ne (by omega)
    have h5 : (baseW + k * 4 == baseKVScales) = false := beq_false_of_ne (by omega)
    simp [metaCellsMqa, List.lookup, h1, h2, h3, h4, h5]
  rw [hlu, orElse_none]
  exact rd_writeRange_hit _ baseW 4 cfp32Zero (by decide) 128 k hk

private theorem memIntFits_MMqa : MemIntFits MMqa := by
  apply memIntFits_of_rd_bounded
  intro b c hrd
  unfold MMqa at hrd
  rw [rd_writeCells_lookup] at hrd
  cases hlu : metaCellsMqa.lookup b with
  | some c' =>
    rw [hlu, orElse_some] at hrd; injection hrd with hc; subst hc
    unfold metaCellsMqa at hlu
    simp only [List.lookup] at hlu
    split at hlu
    · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
    · split at hlu
      · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
      · split at hlu
        · injection hlu with h; subst h; exact Or.inr ⟨1, rfl, by decide, by decide⟩
        · split at hlu
          · injection hlu with h; subst h; exact Or.inr ⟨1, rfl, by decide, by decide⟩
          · split at hlu
            · injection hlu with h; subst h; exact Or.inl ⟨.fp32, _, rfl⟩
            · cases hlu
  | none =>
    rw [hlu, orElse_none] at hrd
    rcases rd_writeRange_cases _ baseW 4 cfp32Zero 128 b with h | h
    · rw [h] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
    · rw [h] at hrd
      rcases rd_writeRange_cases _ baseKV 1 cfp8Zero 128 b with h2 | h2
      · rw [h2] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
      · rw [h2] at hrd
        rcases rd_writeRange_cases _ baseQ 1 cfp8Zero 16384 b with h3 | h3
        · rw [h3] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
        · rw [h3] at hrd
          rcases rd_writeRange_cases _ baseLogits 4 cfp32Zero 512 b with h4 | h4
          · rw [h4] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
          · rw [h4, Mem.rd_empty] at hrd; cases hrd

private theorem launchFits_LMqa : summary.LaunchFits (memSpec (𝕜 := ℝ)).block LMqa := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params =
      [(0, Width.w32), (16, Width.w64), (24, Width.w64), (4, Width.w32), (32, Width.w64), (8, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMemMqa _).trans rfl) (by decide) (by decide))

private theorem tmaMapsFit_LMqa : TmaMapsFit LMqa := by
  intro off m hm
  unfold LMqa tmapsMqa at hm
  dsimp only at hm
  by_cases h64 : off = 64
  · subst h64; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
  · by_cases h192 : off = 192
    · subst h192; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
    · by_cases h320 : off = 320
      · subst h320; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
      · by_cases h448 : off = 448
        · subst h448; injection hm with hm; subst hm; exact ⟨by decide, by decide, by decide⟩
        · simp [h64, h192, h320, h448] at hm

private theorem specialized_LMqa : (memSpec (𝕜 := ℝ)).Specialized LMqa :=
  fun _ hd => nomatch hd

private theorem hb_q : binding "tensor_map_q" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_kv : binding "tensor_map_kv" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_7"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_kvs : binding "tensor_map_kv_scales" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_8"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem hb_w : binding "tensor_map_weights" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem hb_qs1 : binding "tensor_map_q.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_kvs1 : binding "tensor_map_kv.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_7"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_ws1 : binding "tensor_map_weights.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9"
    0 (.stride 0 4) (.int .w64 true)) := rfl

private theorem descsLaid_LMqa : DescsLaid params binding tensorDescs LMqa := by
  have ne_str : ∀ (s₁ s₂ : String), (s₁ == s₂) = false → s₁ ≠ s₂ :=
    fun _ _ h heq => by subst heq; simp at h
  intro nd hnd ptxName off target hbind p hp hpn
  have htds : tensorDescs = [
    ("tensor_map_q", { box := [128, 128], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_kv", { box := [128, 256], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_kv_scales", { box := [256, 1], swizzle := 0, dims := [], strides := [] }),
    ("tensor_map_weights", { box := [64, 2], swizzle := 0, dims := [], strides := [] })] := rfl
  rw [htds] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl
  · rw [hb_q] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 64 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapQ, rfl, rfl, rfl, rfl⟩
  · rw [hb_kv] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 192 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapKV, rfl, rfl, rfl, rfl⟩
  · rw [hb_kvs] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 320 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapKVScales, rfl, rfl, rfl, rfl⟩
  · rw [hb_w] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 448 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapW, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem pre_Mqa :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec szMqa) params binding LMqa).pre sMqa iMqa MMqa := by
  have i0  := (intAt?_of_rd_int ((rd_paramMemMqa 0).trans rfl)).2
  have i4  := (intAt?_of_rd_int ((rd_paramMemMqa 4).trans rfl)).2
  have i8  := (intAt?_of_rd_int ((rd_paramMemMqa 8).trans rfl)).2
  have i16 := (intAt?_of_rd_int ((rd_paramMemMqa 16).trans rfl)).2
  have i24 := (intAt?_of_rd_int ((rd_paramMemMqa 24).trans rfl)).2
  have i32 := (intAt?_of_rd_int ((rd_paramMemMqa 32).trans rfl)).2
  have hKS0 := load_of_rd_some rd_MMqa_KS0
  have hKS1 := load_of_rd_some rd_MMqa_KS1
  have hKE0 := load_of_rd_some rd_MMqa_KE0
  have hKE1 := load_of_rd_some rd_MMqa_KE1
  have hKVS0 := load_of_rd_some rd_MMqa_KVScale0
  have hQ : ∀ k < 16384, MemRead.load MMqa (baseQ + k * 1) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MMqa_Q hk)
  have hKV : ∀ k < 128, MemRead.load MMqa (baseKV + k * 1) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MMqa_KV hk)
  have hW : ∀ k < 128, MemRead.load MMqa (baseW + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MMqa_W hk)
  have hLog : ∀ k < 512, MemRead.load MMqa (baseLogits + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MMqa_Logits hk)
  have hsQ : ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_q.stride[1]" := rfl
  have hsKV : ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_kv.stride[1]" := rfl
  have hsW : ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_weights.stride[1]" := rfl
  have deref_fp8 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load MMqa a .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params LMqa MMqa e = some (.pointer (a : ℤ) (.float .e4m3fn)) →
      SrcValue.Same (Spec.Lowering.deref MMqa (Spec.Lowering.eval binding params LMqa MMqa e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.e4m3fn, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_fp32 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load MMqa a .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params LMqa MMqa e = some (.pointer (a : ℤ) (.float .fp32)) →
      SrcValue.Same (Spec.Lowering.deref MMqa (Spec.Lowering.eval binding params LMqa MMqa e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_mqa_logits_spec, szMqa,
    Spec.TensorLayout.withBox, Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, Or.inr rfl, Or.inr rfl⟩, ?_, ?_, ?_⟩
    · intro idx; simp [MqaLogitsIn.Valid, iMqa, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
    · intro s h d; simp [iMqa, sigmaRange]
    · intro j d; simp [iMqa, sigmaRange]
    · intro s h; simp [iMqa, sigmaRange]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. input.q[i, h, d]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨q, h, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iMqa]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (q.val * 64 + h.val) * 128 + d.val < 16384 := by
        have hq := q.isLt; have hh := h.isLt; have hd := d.isLt; nlinarith
      exact deref_fp8 (hQ _ hklt) (by
        lowered_simp [hsQ, hb_qs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, tmapsMqa, tmapQ]
        norm_num)
    -- 2. input.kv[j, d] = tensor_map_kv[...] * tensor_map_kv_scales[j]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨j, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iMqa]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hj0 : j.val = 0 := by omega
      have hdlt : d.val < 128 := d.isLt
      have hld_kv : MemRead.load MMqa (baseKV + d.val) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) := by
        simpa using hKV d.val hdlt
      have haddr : ((131072 : ℤ) + (0 + (d.val : ℤ))).toNat = 131072 + d.val := by omega
      lowered_simp [hj0, hsKV, hb_kvs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome,
        srcVarFromOpt, params, LMqa, tmapsMqa, tmapKV, tmapKVScales, hKVS0]
      left
      refine ⟨by omega, ?_⟩
      simp only [haddr, hld_kv, SrcType.decode, ExtReal.toReal?, Option.bind_some, ↓reduceIte, zero_mul]
      rfl
    -- 3. tmap tensor_map_kv
    · have hsrcNone : Spec.Lowering.srcValue (𝕜 := ℝ) (none : Option Bool) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habsNone : Spec.Lowering.absent (𝕜 := ℝ) (none : Option Bool) = true := by
        simp [Spec.Lowering.absent, hsrcNone]; rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, tmapsMqa, tmapKV, i4,
        hsrcNone, habsNone]
    -- 4. tmap tensor_map_kv_scales (extent = ((1 + 3) / 4 * 4, 1) = (4, 1))
    · have hsrcNone : Spec.Lowering.srcValue (𝕜 := ℝ) (none : Option Bool) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habsNone : Spec.Lowering.absent (𝕜 := ℝ) (none : Option Bool) = true := by
        simp [Spec.Lowering.absent, hsrcNone]; rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, tmapsMqa, tmapKVScales, i4,
        hsrcNone, habsNone]
    -- 5. input.weights[i, h]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨q, h, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iMqa]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : q.val * 64 + h.val < 128 := by
        have hq := q.isLt; have hh := h.isLt; nlinarith
      exact deref_fp32 (hW _ hklt) (by
        lowered_simp [hsW, hb_ws1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, tmapsMqa, tmapW]
        norm_num)
    -- 6. input.cu_seq_len_k_start[i]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨q, ⟨⟩⟩
      fin_cases q
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i16, iMqa, hKS0]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i16, iMqa, hKS1]
        left; rfl
    -- 7. input.cu_seq_len_k_end[i]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨q, ⟨⟩⟩
      fin_cases q
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i24, iMqa, hKE0]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i24, iMqa, hKE1]
        left; rfl
    -- 8. state[i, c] at logits
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨q, c, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, sMqa]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : q.val * 256 + c.val < 512 := by
        have hq := q.isLt; have hc := c.isLt; nlinarith
      exact deref_fp32 (hLog _ hklt) (by
        lowered_simp [Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i8, i32]
        norm_num)
    -- 9. Sq = seq_len
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i0]
    -- 10. Skv = seq_len_kv
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i4]
    -- 11. H = kNumHeads
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 12. D = kHeadDim
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 13. ∀ j : Fin Skv, 0 ≤ tensor_map_kv_scales[j]
    · rintro ⟨⟨j, hj⟩, ⟨⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, tmapsMqa, tmapKVScales, hKVS0]
      simp [SrcType.decode, ExtReal.toReal?]
    -- 14. L ≤ stride_logits
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i8]
    -- 15. kv block count < 2^32
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa, i0, i4]
      decide
    -- 16. grid = (132, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa]
    -- 17. block = (640, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LMqa]

/-! ## 3. Concrete Evaluation of Real PTX TMA Loads (`site 329` vs `site 325`) -/

private noncomputable def envMqa (box : Nat) : Var → Option (Val ℝ) :=
  fun v => if v = .boxElem then some (.int box)
    else cutIterEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512 (some { depth := 0, trips := t48, tripsHold := t49, site := 118, entry := t1 }) 0 v

private theorem envMqa_box (box : Nat) : envMqa box .boxElem = some (.int box) := by
  simp [envMqa]

private theorem envMqa_ctaidX (box : Nat) : envMqa box (.sreg .ctaidX) = some (.int 0) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa]

private theorem envMqa_iter0 (box : Nat) : envMqa box (.iter 0) = some (.int 0) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt]

private theorem envMqa_param0 (box : Nat) : envMqa box (.param 0 .w32) = some (.int 2) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa,
    load_of_rd_some ((rd_paramMemMqa 0).trans rfl)]

private theorem envMqa_param4 (box : Nat) : envMqa box (.param 4 .w32) = some (.int 1) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa,
    load_of_rd_some ((rd_paramMemMqa 4).trans rfl)]

private theorem envMqa_param16 (box : Nat) : envMqa box (.param 16 .w64) = some (.int baseKS) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa,
    load_of_rd_some ((rd_paramMemMqa 16).trans rfl)]

private theorem envMqa_param24 (box : Nat) : envMqa box (.param 24 .w64) = some (.int baseKE) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa,
    load_of_rd_some ((rd_paramMemMqa 24).trans rfl)]

private theorem envMqa_tmapKV_dim0 (box : Nat) : envMqa box (.tmapDim 192 0) = some (.int 128) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKV]

private theorem envMqa_tmapKV_dim1 (box : Nat) : envMqa box (.tmapDim 192 1) = some (.int 1) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKV]

private theorem envMqa_tmapKVS_base (box : Nat) : envMqa box (.tmapBase 320) = some (.int baseKVScales) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKVScales]

private theorem envMqa_tmapKVS_dim0 (box : Nat) : envMqa box (.tmapDim 320 0) = some (.int 4) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKVScales]

private theorem envMqa_tmapKVS_dim1 (box : Nat) : envMqa box (.tmapDim 320 1) = some (.int 1) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKVScales]

private theorem envMqa_tmapKVS_stride1 (box : Nat) : envMqa box (.tmapStride 320 1) = some (.int 16) := by
  simp [envMqa, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa, tmapsMqa, tmapKVScales]

private theorem eval_t0 (box : Nat) : t0.evalVal (envMqa box) MMqa = some (.int 1) := by
  simp only [t0, SymTerm.evalVal, envMqa_param0]; rfl

private theorem eval_t1 (box : Nat) : t1.evalVal (envMqa box) MMqa = some (.int 1) := by
  simp only [t1, SymTerm.evalVal, envMqa_ctaidX, eval_t0]; rfl

private theorem eval_t48_thread :
    evalInt (cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512) MMqa t48 = some 1 := by
  have hp0 : cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512 (.param 0 .w32) = some (.int 2) := by
    simp [cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa,
      load_of_rd_some ((rd_paramMemMqa 0).trans rfl)]
  have hcx : cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512 (.sreg .ctaidX) = some (.int 0) := by
    simp [cutThreadEnv, withCutVal, threadEnv, launchEnv, LMqa]
  have ht0 : t0.evalVal (cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512) MMqa = some (.int 1) := by
    simp only [t0, SymTerm.evalVal, hp0]; rfl
  have ht46 : t46.evalVal (cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512) MMqa = some (.int 132) := by
    simp only [t46, SymTerm.evalVal, hcx]; rfl
  have ht47 : t47.evalVal (cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512) MMqa = some (.int 0) := by
    simp only [t47, SymTerm.evalVal, ht0, ht46]; rfl
  simp only [evalInt, t48, SymTerm.evalVal, ht47]; rfl

private theorem eval_t15_t20 (box : Nat) :
    t15.evalVal (envMqa box) MMqa = some (.int 0) ∧ t20.evalVal (envMqa box) MMqa = some (.int 1) := by
  have hKS0 := load_of_rd_some rd_MMqa_KS0
  have hKS1 := load_of_rd_some rd_MMqa_KS1
  have hKE0 := load_of_rd_some rd_MMqa_KE0
  have hKE1 := load_of_rd_some rd_MMqa_KE1
  have ht2 : t2.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t2, SymTerm.evalVal, envMqa_ctaidX, envMqa_iter0]; rfl
  have ht3 : t3.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t3, SymTerm.evalVal, ht2]; rfl
  have ht4 : t4.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t4, SymTerm.evalVal, envMqa_param0]; rfl
  have ht5 : t5.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t5, SymTerm.evalVal, ht3, ht4]; rfl
  have ht6 : t6.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t6, SymTerm.evalVal, ht5]; rfl
  have ht7 : t7.evalVal (envMqa box) MMqa = some (.int baseKS) := by
    simp only [t7, SymTerm.evalVal, envMqa_param16, ht6]; rfl
  have ht8 : t8.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t8, SymTerm.evalVal, ht7, Fn1.evalVal, Option.bind_some, Int.toNat_natCast]
    exact hKS0
  have ht9 : t9.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t9, SymTerm.evalVal, ht3]; rfl
  have ht10 : t10.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t10, SymTerm.evalVal, ht9, ht4]; rfl
  have ht11 : t11.evalVal (envMqa box) MMqa = some (.int 4) := by
    simp only [t11, SymTerm.evalVal, ht10]; rfl
  have ht12 : t12.evalVal (envMqa box) MMqa = some (.int (baseKS + 4)) := by
    simp only [t12, SymTerm.evalVal, envMqa_param16, ht11]; rfl
  have ht13 : t13.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t13, SymTerm.evalVal, ht12, Fn1.evalVal, Option.bind_some]
    exact hKS1
  have ht14 : t14.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t14, SymTerm.evalVal, envMqa_param4, ht8, ht13]; rfl
  have ht15 : t15.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t15, SymTerm.evalVal, ht14]; rfl
  have ht16 : t16.evalVal (envMqa box) MMqa = some (.int baseKE) := by
    simp only [t16, SymTerm.evalVal, envMqa_param24, ht6]; rfl
  have ht17 : t17.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t17, SymTerm.evalVal, ht16, Fn1.evalVal, Option.bind_some, Int.toNat_natCast]
    exact hKE0
  have ht18 : t18.evalVal (envMqa box) MMqa = some (.int (baseKE + 4)) := by
    simp only [t18, SymTerm.evalVal, envMqa_param24, ht11]; rfl
  have ht19 : t19.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t19, SymTerm.evalVal, ht18, Fn1.evalVal, Option.bind_some]
    exact hKE1
  have ht20 : t20.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t20, SymTerm.evalVal, envMqa_param4, ht15, ht17, ht19]; rfl
  exact ⟨ht15, ht20⟩

private theorem eval_site329_at_box {box : Nat} (hb1 : 1 ≤ box) (hb4 : box < 4) :
    let r := summary.reads[33]'(by decide)
    r.site = 329 ∧
    r.bytes = 4 ∧
    r.boxElems = some 256 ∧
    LoopSummary.InIteration r.loop (cutThreadEnv zeroCutVal LMqa ⟨0, 0, 0⟩ 512) MMqa 0 ∧
    HoldsIn (envMqa box) MMqa r.guard ∧
    evalInt (envMqa box) MMqa r.addr = some (baseKVScales + box * 4 : ℤ) := by
  have ⟨ht15, ht20⟩ := eval_t15_t20 box
  have ht1 := eval_t1 box
  have ht21 : t21.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t21, SymTerm.evalVal, ht20]; rfl
  have ht1250 : t1250.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t1250, SymTerm.evalVal, ht1, ht21]; rfl
  have ht1261 : t1261.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t1261, SymTerm.evalVal, ht20]; rfl
  have ht1284 : t1284.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t1284, SymTerm.evalVal, ht1250, ht1261]; rfl
  have ht1251 : t1251.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t1251, SymTerm.evalVal, ht20]; rfl
  have ht1262 : t1262.evalVal (envMqa box) MMqa = some (.int 18446744073709551612) := by
    simp only [t1262, SymTerm.evalVal, ht20, ht1261]; rfl
  have ht1263 : t1263.evalVal (envMqa box) MMqa = some (.int 18446744073709551615) := by
    simp only [t1263, SymTerm.evalVal, ht1262]; rfl
  have ht1264 : t1264.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t1264, SymTerm.evalVal, ht1263]; rfl
  have ht1285 : t1285.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t1285, SymTerm.evalVal, ht1251, ht1264]; rfl
  have ht1286 : t1286.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t1286, SymTerm.evalVal, ht1285, ht15]; rfl
  have hbox_cases : box = 1 ∨ box = 2 ∨ box = 3 := by omega
  have ht1270 : t1270.evalVal (envMqa box) MMqa = some (.int box) := by
    rcases hbox_cases with rfl | rfl | rfl <;>
      (simp only [t1270, SymTerm.evalVal, envMqa_box]; rfl)
  have ht1289 : t1289.evalVal (envMqa box) MMqa = some (.int box) := by
    rcases hbox_cases with rfl | rfl | rfl <;>
      (simp only [t1289, SymTerm.evalVal, ht1286, ht1270]; rfl)
  have ht1272 : t1272.evalVal (envMqa box) MMqa = some (.int 0) := by
    rcases hbox_cases with rfl | rfl | rfl <;>
      (simp only [t1272, SymTerm.evalVal, envMqa_box]; rfl)
  have ht1273 : t1273.evalVal (envMqa box) MMqa = some (.int 1) := by
    simp only [t1273, SymTerm.evalVal, ht1272, envMqa_tmapKVS_dim1]; rfl
  have ht1274 : t1274.evalVal (envMqa box) MMqa = some (.int 0) := by
    simp only [t1274, SymTerm.evalVal, ht1272, envMqa_tmapKVS_stride1]; rfl
  refine ⟨rfl, rfl, rfl, ⟨1, eval_t48_thread, by decide⟩, ?_, ?_⟩
  · show HoldsIn (envMqa box) MMqa
      (SymTerm.app2 (Fn2.pbin (PBin.and)) (t1284) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t1289) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t1289) (SymTerm.var (Var.tmapDim 320 0)))) (t1273)))
    unfold HoldsIn
    rcases hbox_cases with rfl | rfl | rfl <;>
      (simp only [SymTerm.evalVal, ht1284, ht1289, ht1273, envMqa_tmapKVS_dim0]; decide)
  · show evalInt (envMqa box) MMqa
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1289)) (SymTerm.const 4))) (t1274)) =
      some (baseKVScales + box * 4 : ℤ)
    unfold evalInt
    rcases hbox_cases with rfl | rfl | rfl <;>
      (simp only [SymTerm.evalVal, ht1289, ht1274, envMqa_tmapKVS_base]; rfl)

private theorem eval_site325_clipped_at_tok {tok : Nat} (ht1 : 1 ≤ tok) (ht4 : tok < 4) :
    let rkv := summary.reads[32]'(by decide)
    rkv.site = 325 ∧
    rkv.bytes = 1 ∧
    rkv.boxElems = some 32768 ∧
    ¬ HoldsIn (envMqa (tok * 128)) MMqa rkv.guard := by
  have ⟨ht15, ht20⟩ := eval_t15_t20 (tok * 128)
  have ht1v := eval_t1 (tok * 128)
  have ht21 : t21.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    simp only [t21, SymTerm.evalVal, ht20]; rfl
  have ht1250 : t1250.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    simp only [t1250, SymTerm.evalVal, ht1v, ht21]; rfl
  have ht1261 : t1261.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    simp only [t1261, SymTerm.evalVal, ht20]; rfl
  have ht1284 : t1284.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    simp only [t1284, SymTerm.evalVal, ht1250, ht1261]; rfl
  have ht1251 : t1251.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    simp only [t1251, SymTerm.evalVal, ht20]; rfl
  have ht1262 : t1262.evalVal (envMqa (tok * 128)) MMqa = some (.int 18446744073709551612) := by
    simp only [t1262, SymTerm.evalVal, ht20, ht1261]; rfl
  have ht1263 : t1263.evalVal (envMqa (tok * 128)) MMqa = some (.int 18446744073709551615) := by
    simp only [t1263, SymTerm.evalVal, ht1262]; rfl
  have ht1264 : t1264.evalVal (envMqa (tok * 128)) MMqa = some (.int 0) := by
    simp only [t1264, SymTerm.evalVal, ht1263]; rfl
  have ht1285 : t1285.evalVal (envMqa (tok * 128)) MMqa = some (.int 0) := by
    simp only [t1285, SymTerm.evalVal, ht1251, ht1264]; rfl
  have ht1286 : t1286.evalVal (envMqa (tok * 128)) MMqa = some (.int 0) := by
    simp only [t1286, SymTerm.evalVal, ht1285, ht15]; rfl
  have htok_cases : tok = 1 ∨ tok = 2 ∨ tok = 3 := by omega
  have ht1254 : t1254.evalVal (envMqa (tok * 128)) MMqa = some (.int 1) := by
    rcases htok_cases with rfl | rfl | rfl <;>
      (simp only [t1254, t1222, t1221, SymTerm.evalVal, envMqa_box, envMqa_tmapKV_dim0]; rfl)
  have ht1287 : t1287.evalVal (envMqa (tok * 128)) MMqa = some (.int tok) := by
    rcases htok_cases with rfl | rfl | rfl <;>
      (simp only [t1287, t1257, t1224, SymTerm.evalVal, envMqa_box, ht1286]; rfl)
  refine ⟨rfl, rfl, rfl, ?_⟩
  show ¬ HoldsIn (envMqa (tok * 128)) MMqa
    (SymTerm.app2 (Fn2.pbin (PBin.and)) (t1284) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t1254) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t1287) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t1287) (SymTerm.var (Var.tmapDim 192 1))))))
  unfold HoldsIn
  rcases htok_cases with rfl | rfl | rfl <;>
    (simp only [SymTerm.evalVal, ht1284, ht1254, ht1287, envMqa_tmapKV_dim1]; decide)

/-! ## 4. Main Formal Disproof Theorems (`DeepGEMM/mqa_kv_scales_overread`) -/

/-- **Out-of-Bounds `kv_sf` TMA Overread Disproof (`DeepGEMM/mqa_kv_scales_overread`)**:
On the unmodified `memSpec (𝕜 := ℝ)` and the real PTX-emitted `summary` of
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`), at the valid launch `Sq = 2, H = 64, D = 128, Skv = 1,
L = 256, ks = [0, 0], ke = [1, 1]` (satisfying `LaunchFits`, `TmaMapsFit`, `MemIntFits`,
`Specialized`, `DescsLaid`, and `LoweredSpec.pre`, with `¬ SafeFromKvScalesOverread szMqa`):
1. For EVERY token `k ∈ {1, 2, 3}` past `Skv = 1`, the real PTX TMA load of `tensor_map_kv_scales`
   (`summary.reads[33]`, `site = 329`, `bytes = 4`, `boxElems = some 256`) executes at valid CTA
   `⟨0, 0, 0⟩`, thread `512 < 640`, iteration `0 < trips = 1` with `guard = 1`, reading global
   byte address `baseKVScales + k * 4` — **12 bytes strictly past `kv_sf`**
   (`[baseKVScales, baseKVScales + 4 * Skv)`), where `MMqa.rd (baseKVScales + k * 4) = none`;
2. At the exact same tokens `k ∈ {1, 2, 3}`, the paired TMA load of `tensor_map_kv`
   (`summary.reads[32]`, `site = 325`, `tmap 192`) is clipped (`guard = 0`, TMA zero-fill). -/
theorem not_kv_scales_reads_in_bounds_overread :
    ∃ (sz : Sizes) (L : Launch ℝ) (M₀ : Mem ℝ)
      (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz),
      ¬ SafeFromKvScalesOverread sz ∧
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L ∧
      TmaMapsFit L ∧
      MemIntFits M₀ ∧
      (memSpec (𝕜 := ℝ)).Specialized L ∧
      DescsLaid params binding tensorDescs L ∧
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ ∧
      InGrid L summary.ntid ⟨0, 0, 0⟩ 512 ∧
      (∀ k : Nat, 1 ≤ k → k < 4 →
        (∃ r ∈ summary.reads,
          r.site = 329 ∧ r.bytes = 4 ∧ r.boxElems = some 256 ∧
          LoopSummary.InIteration r.loop (cutThreadEnv zeroCutVal L ⟨0, 0, 0⟩ 512) M₀ 0 ∧
          HoldsIn (fun v => if v = .boxElem then some (.int k)
            else cutIterEnv zeroCutVal L ⟨0, 0, 0⟩ 512 r.loop 0 v) M₀ r.guard ∧
          evalInt (fun v => if v = .boxElem then some (.int k)
            else cutIterEnv zeroCutVal L ⟨0, 0, 0⟩ 512 r.loop 0 v) M₀ r.addr =
            some (baseKVScales + k * 4 : ℤ) ∧
          baseKVScales + sz.Skv * 4 ≤ baseKVScales + k * 4 ∧
          M₀.rd (baseKVScales + k * 4) = none) ∧
        (∃ rkv ∈ summary.reads,
          rkv.site = 325 ∧ rkv.bytes = 1 ∧ rkv.boxElems = some 32768 ∧
          ¬ HoldsIn (fun v => if v = .boxElem then some (.int (k * 128))
            else cutIterEnv zeroCutVal L ⟨0, 0, 0⟩ 512 rkv.loop 0 v) M₀ rkv.guard)) := by
  refine ⟨szMqa, LMqa, MMqa, sMqa, iMqa, show ¬ (1 % 4 = 0) by decide, launchFits_LMqa, tmaMapsFit_LMqa,
    memIntFits_MMqa, specialized_LMqa, descsLaid_LMqa, pre_Mqa,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  intro k hk1 hk4
  refine ⟨?_, ?_⟩
  · obtain ⟨hsite, hbytes, hbox, hiter, hguard, haddr⟩ := eval_site329_at_box hk1 hk4
    exact ⟨summary.reads[33]'(by decide), List.getElem_mem _, hsite, hbytes, hbox, hiter,
      hguard, haddr, by dsimp [szMqa]; omega, rd_MMqa_KVScale_oob hk1 hk4⟩
  · obtain ⟨hsite, hbytes, hbox, hnguard⟩ := eval_site325_clipped_at_tok hk1 hk4
    exact ⟨summary.reads[32]'(by decide), List.getElem_mem _, hsite, hbytes, hbox, hnguard⟩

/-- **NaN Poisoning When `ke > Skv` (`sm90_fp8_mqa_logits.cuh:294`)**:
For any overread token `k ∈ [Skv, align4(Skv))`, `tensor_map_kv` (`site 325`) zero-fills the FP8
codes so the head-reduced score is `0`, while `tensor_map_kv_scales` (`site 329`) reads unowned
memory after `kv_sf`. Under PTX operational semantics (`PtxSem.Semantics.FP.mul`), multiplying
score `0` by an overread `+inf` or `-inf` scale yields IEEE NaN (`none`), poisoning `logits`
whenever `ke > Skv` (which `csrc/apis/attention.hpp:92–95` does not reject). -/
theorem overread_inf_scale_poisons_zero_score_nan :
    FP.mul (𝕜 := ℝ) ((0 : ℝ) : ExtReal ℝ) (⊤ : ExtReal ℝ) = none ∧
    FP.mul (𝕜 := ℝ) ((0 : ℝ) : ExtReal ℝ) (⊥ : ExtReal ℝ) = none := by
  simp [FP.mul]

#print axioms safeFromKvScalesOverread_iff_extent_eq
#print axioms not_kv_scales_reads_in_bounds_overread
#print axioms overread_inf_scale_poisons_zero_score_nan

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Disproof
