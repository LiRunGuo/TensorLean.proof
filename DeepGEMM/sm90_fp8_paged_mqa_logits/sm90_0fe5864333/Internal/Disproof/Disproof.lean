import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.Structural.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/sm90_paged_mqa_zero_context_oob`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real PTX-emitted
`DeepGEMM/sm90_fp8_paged_mqa_logits/0fe5864333/Structural/Summary.lean`
(`kNextN = 1, kNumHeads = 64, kHeadDim = 128, BLOCK_KV = 64, kIsVarlen = false,
kIsContextLens2D = false, SPLIT_KV = 256, kNumTMAThreads = 128, kNumMathThreads = 512,
logits = fp32`, zero cut lines / zero cut facts).

## Root Cause (`benchmarks/BugReports/DeepGEMM/unfiled/sm90_paged_mqa_zero_context_oob/issue.md`)
1. When every request in the batch has `context_len == 0`, `sm90_paged_mqa_logits_metadata`
   writes `schedule_meta[sm_idx] = (B, 0)` for empty SMs (permitted by `ScheduleValid` in
   `specs/.../sm90_fp8_paged_mqa_logits.lean:83-91`).
2. `SM90PagedMQALogitsScheduler`'s constructor (`scheduler/sm90_paged_mqa_logits.cuh:208-209`)
   unconditionally calls `refresh_num_kv_and_advance(current_q_atom_idx)` without checking
   `exist_q_atom_idx(current_q_atom_idx)` (unlike SM100's `if (has_work())` and `fetch_next_task`).
3. At real PTX `summary.reads[4]` (`site = 106`, `loop = none`, `bytes = 4`), every math thread
   (`tid < 512`) of CTA `⟨1, 0, 0⟩` executes with `guard = 1` and reads
   `context_lens[schedule_meta[1, 0]] = context_lens[B]` at byte address
   `baseContextLens + B * 4` — **4 bytes strictly past the end of `context_lens`**
   (`[baseContextLens, baseContextLens + B * 4)`), where `M₀.rd (baseContextLens + B * 4) = none`.

## Theorems (on the unmodified `memSpec (𝕜 := ℝ)` & real PTX `summary`)
1. `not_context_lens_reads_in_bounds_zero_context_oob`: Concrete valid launch (`B = 1, Nn = 1,
   H = 64, D = 128, NP = 1, BS = 64, MB = 1, L = 256, S = 2, SPLIT = 256`, `context_lens = [0]`,
   `schedule_meta = [(0, 0), (1, 0), (1, 0)]`) satisfying `LaunchFits`, `TmaMapsFit`,
   `MemIntFits`, `Specialized`, `DescsLaid`, and `LoweredSpec.pre`, with all `context_lens == 0`.
   For EVERY math thread `tid < 512` of CTA `⟨1, 0, 0⟩`, `summary.reads[4]` (`site = 106`,
   `loop = none`, `bytes = 4`) executes with `guard = 1` at global address `baseContextLens + 4`
   (`= baseContextLens + B * 4`), strictly outside `context_lens` (`M₀.rd (baseContextLens + 4) = none`).
2. `SafeFromZeroContextOob`: Exact non-empty context condition `∃ b t, 0 < i.context_lens b t`
   (matching `Structural.SafePagedMqaLaunch`), showing `¬ SafeFromZeroContextOob iPaged`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
open _ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_
open DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Structural (summary t0 t1 t10 t11 t12 t13 t47)

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Disproof

/-! ## 1. Safe Domain Avoiding the All-Zero `context_lens` OOB Read -/

/-- Host precondition excluding the all-zero `context_lens` OOB bug (matching
`Structural.SafePagedMqaLaunch`). -/
def SafeFromZeroContextOob {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {sz : Sizes}
    (i : (memSpec (𝕜 := 𝕜)).In sz) : Prop :=
  ∃ b : Fin sz.B, ∃ t : Fin sz.Nn, 0 < i.context_lens b t

/-! ## 2. Concrete Counterexample Launch (`B = 1, Nn = 1, H = 64, D = 128, L = 256, S = 2`) -/

local notation "baseContextLens" => (4096 : Nat)
local notation "baseBlockTable"  => (8192 : Nat)
local notation "baseSchedMeta"   => (12288 : Nat)
local notation "baseLogits"      => (16384 : Nat)
local notation "baseQ"           => (65536 : Nat)
local notation "baseKV"          => (131072 : Nat)
local notation "baseKVScales"    => (196608 : Nat)
local notation "baseW"           => (262144 : Nat)

private theorem orElse_none {α : Type} (f : Unit → Option α) :
    (none : Option α).orElse f = f () := rfl

private theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) :
    (some a).orElse f = some a := rfl

private def tmapQ : TensorMap :=
  { base := baseQ, elem := .w8, dims := [128, 64], strides := [128], box := [128, 64], swizzle := .b128 }

private def tmapKV : TensorMap :=
  { base := baseKV, elem := .w8, dims := [128, 64, 1], strides := [128, 8192], box := [128, 64, 1], swizzle := .b128 }

private def tmapKVScales : TensorMap :=
  { base := baseKVScales, elem := .w32, dims := [64, 1], strides := [256], box := [64, 1], swizzle := .none }

private def tmapW : TensorMap :=
  { base := baseW, elem := .w32, dims := [64, 1], strides := [256], box := [64, 1], swizzle := .none }

private def tmapsPaged : Addr → Option TensorMap
  | 64  => some tmapQ
  | 192 => some tmapKV
  | 320 => some tmapKVScales
  | 448 => some tmapW
  | _   => none

private noncomputable def paramListPaged : List (Addr × Cell ℝ) := [
  (0,  ⟨.w32, .int 1⟩),                 -- batch_size = B = 1
  (4,  ⟨.w32, .int 256⟩),               -- logits_stride = L = 256
  (8,  ⟨.w32, .int 1⟩),                 -- block_table_stride = MB = 1
  (16, ⟨.w64, .int baseContextLens⟩),   -- context_lens
  (24, ⟨.w64, .int baseLogits⟩),        -- logits
  (32, ⟨.w64, .int baseBlockTable⟩),    -- block_table
  (40, ⟨.w64, .int 0⟩),                 -- indices (unused)
  (48, ⟨.w64, .int baseSchedMeta⟩)      -- schedule_meta
]

private noncomputable def paramMemPaged : Mem ℝ := writeParams paramListPaged

private theorem rd_paramMemPaged (a : Addr) : paramMemPaged.rd a = paramListPaged.lookup a :=
  rd_writeParams_lookup paramListPaged a

private noncomputable def LPaged : Launch ℝ := {
  param := paramMemPaged
  nctaid := ⟨2, 1, 1⟩
  ntid := some ⟨640, 1, 1⟩
  tmaps := tmapsPaged
}

private def szPaged : Sizes := {
  B := 1
  Nn := 1
  H := 64
  D := 128
  NP := 1
  BS := 64
  MB := 1
  L := 256
  S := 2
  SPLIT := 256
}

private def sPaged : (memSpec (𝕜 := ℝ)).State szPaged := fun _ _ _ => (0 : ℝ)

private def iPaged : (memSpec (𝕜 := ℝ)).In szPaged := {
  q := fun _ _ _ _ => (0 : ℝ)
  kv_cache := fun _ _ _ => (0 : ℝ)
  weights := fun _ _ _ => (0 : ℝ)
  context_lens := fun _ _ => 0
  block_table := fun _ _ => 0
  schedule_meta := fun s c =>
    match s.val, c.val with
    | 0, _ => 0
    | _, 0 => 1
    | _, _ => 0
}

private noncomputable def cfp8Zero : Cell ℝ :=
  ⟨.w8, .num .e4m3fn ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cfp32Zero : Cell ℝ :=
  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cfp32One : Cell ℝ :=
  ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩

/-- Scalar metadata cells: `context_lens` occupies ONLY `[baseContextLens, baseContextLens + 4)`
(`B = 1` uint32); `baseContextLens + 4` is unmapped. `schedule_meta` holds
`[(0, 0), (1, 0), (1, 0)]` (`S + 1 = 3` pairs). -/
private noncomputable def metaCellsPaged : List (Addr × Cell ℝ) := [
  (baseContextLens,     ⟨.w32, .int 0⟩),
  (baseBlockTable,      ⟨.w32, .int 0⟩),
  (baseSchedMeta,       ⟨.w32, .int 0⟩),
  (baseSchedMeta + 4,   ⟨.w32, .int 0⟩),
  (baseSchedMeta + 8,   ⟨.w32, .int 1⟩),
  (baseSchedMeta + 12,  ⟨.w32, .int 0⟩),
  (baseSchedMeta + 16,  ⟨.w32, .int 1⟩),
  (baseSchedMeta + 20,  ⟨.w32, .int 0⟩)
]

/-- Initial global memory containing ONLY the valid spec tensors — in particular `context_lens`
occupies ONLY `[baseContextLens, baseContextLens + 4)`; `baseContextLens + 4` is unmapped (`none`). -/
private noncomputable def MPaged : Mem ℝ :=
  writeCells
    (writeRange
      (writeRange
        (writeRange
          (writeRange
            (writeRange Mem.empty baseLogits 4 cfp32Zero 256)
            baseQ 1 cfp8Zero 8192)
          baseKV 1 cfp8Zero 8192)
        baseKVScales 4 cfp32One 64)
      baseW 4 cfp32Zero 64)
    metaCellsPaged

private theorem rd_MPaged_CL0 : MPaged.rd baseContextLens = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_BT0 : MPaged.rd baseBlockTable = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM00 : MPaged.rd baseSchedMeta = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM01 : MPaged.rd (baseSchedMeta + 4) = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM10 : MPaged.rd (baseSchedMeta + 8) = some ⟨.w32, .int 1⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM11 : MPaged.rd (baseSchedMeta + 12) = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM20 : MPaged.rd (baseSchedMeta + 16) = some ⟨.w32, .int 1⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem rd_MPaged_SM21 : MPaged.rd (baseSchedMeta + 20) = some ⟨.w32, .int 0⟩ := by
  unfold MPaged; rw [rd_writeCells_lookup]; rfl

private theorem metaCellsPaged_lookup_none {a : ℕ}
    (h1 : a ≠ baseContextLens) (h2 : a ≠ baseBlockTable)
    (h3 : a ≠ baseSchedMeta) (h4 : a ≠ baseSchedMeta + 4)
    (h5 : a ≠ baseSchedMeta + 8) (h6 : a ≠ baseSchedMeta + 12)
    (h7 : a ≠ baseSchedMeta + 16) (h8 : a ≠ baseSchedMeta + 20) :
    metaCellsPaged.lookup a = none := by
  have b1 : (a == baseContextLens) = false := beq_false_of_ne h1
  have b2 : (a == baseBlockTable) = false := beq_false_of_ne h2
  have b3 : (a == baseSchedMeta) = false := beq_false_of_ne h3
  have b4 : (a == baseSchedMeta + 4) = false := beq_false_of_ne h4
  have b5 : (a == baseSchedMeta + 8) = false := beq_false_of_ne h5
  have b6 : (a == baseSchedMeta + 12) = false := beq_false_of_ne h6
  have b7 : (a == baseSchedMeta + 16) = false := beq_false_of_ne h7
  have b8 : (a == baseSchedMeta + 20) = false := beq_false_of_ne h8
  simp only [metaCellsPaged, List.lookup, b1, b2, b3, b4, b5, b6, b7, b8]

private theorem rd_MPaged_CL_oob : MPaged.rd (baseContextLens + 4) = none := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKVScales 4 cfp32One (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 8192 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseQ 1 cfp8Zero (by decide) 8192 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseLogits 4 cfp32Zero (by decide) 256 _ (Or.inl (by omega))]
  exact Mem.rd_empty _

private theorem rd_MPaged_Logits {k : ℕ} (hk : k < 256) :
    MPaged.rd (baseLogits + k * 4) = some cfp32Zero := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKVScales 4 cfp32One (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 8192 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseQ 1 cfp8Zero (by decide) 8192 _ (Or.inl (by omega))]
  exact rd_writeRange_hit Mem.empty baseLogits 4 cfp32Zero (by decide) 256 k hk

private theorem rd_MPaged_Q {k : ℕ} (hk : k < 8192) :
    MPaged.rd (baseQ + k * 1) = some cfp8Zero := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKVScales 4 cfp32One (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKV 1 cfp8Zero (by decide) 8192 _ (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseQ 1 cfp8Zero (by decide) 8192 k hk

private theorem rd_MPaged_KV {k : ℕ} (hk : k < 8192) :
    MPaged.rd (baseKV + k * 1) = some cfp8Zero := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 64 _ (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseKVScales 4 cfp32One (by decide) 64 _ (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseKV 1 cfp8Zero (by decide) 8192 k hk

private theorem rd_MPaged_KVScales {k : ℕ} (hk : k < 64) :
    MPaged.rd (baseKVScales + k * 4) = some cfp32One := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  rw [rd_writeRange_outside _ baseW 4 cfp32Zero (by decide) 64 _ (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseKVScales 4 cfp32One (by decide) 64 k hk

private theorem rd_MPaged_W {k : ℕ} (hk : k < 64) :
    MPaged.rd (baseW + k * 4) = some cfp32Zero := by
  unfold MPaged
  rw [rd_writeCells_lookup,
      metaCellsPaged_lookup_none (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      orElse_none]
  exact rd_writeRange_hit _ baseW 4 cfp32Zero (by decide) 64 k hk

private theorem memIntFits_MPaged : MemIntFits MPaged := by
  apply memIntFits_of_rd_bounded
  intro b c hrd
  unfold MPaged at hrd
  rw [rd_writeCells_lookup] at hrd
  cases hlu : metaCellsPaged.lookup b with
  | some c' =>
    rw [hlu, orElse_some] at hrd; injection hrd with hc; subst hc
    unfold metaCellsPaged at hlu
    simp only [List.lookup] at hlu
    repeat (first
      | (split at hlu; · injection hlu with h; subst h; exact Or.inr ⟨_, rfl, by decide, by decide⟩)
      | cases hlu)
  | none =>
    rw [hlu, orElse_none] at hrd
    rcases rd_writeRange_cases _ baseW 4 cfp32Zero 64 b with h | h
    · rw [h] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
    · rw [h] at hrd
      rcases rd_writeRange_cases _ baseKVScales 4 cfp32One 64 b with h2 | h2
      · rw [h2] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
      · rw [h2] at hrd
        rcases rd_writeRange_cases _ baseKV 1 cfp8Zero 8192 b with h3 | h3
        · rw [h3] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
        · rw [h3] at hrd
          rcases rd_writeRange_cases _ baseQ 1 cfp8Zero 8192 b with h4 | h4
          · rw [h4] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
          · rw [h4] at hrd
            rcases rd_writeRange_cases _ baseLogits 4 cfp32Zero 256 b with h5 | h5
            · rw [h5] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
            · rw [h5, Mem.rd_empty] at hrd; cases hrd

private theorem launchFits_LPaged : summary.LaunchFits (memSpec (𝕜 := ℝ)).block LPaged := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params =
      [(48, Width.w64), (16, Width.w64), (32, Width.w64), (8, Width.w32), (24, Width.w64), (4, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMemPaged _).trans rfl) (by decide) (by decide))

private theorem tmaMapsFit_LPaged : TmaMapsFit LPaged := by
  intro off m hm
  unfold LPaged tmapsPaged at hm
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

private theorem specialized_LPaged : (memSpec (𝕜 := ℝ)).Specialized LPaged :=
  fun _ hd => nomatch hd

private theorem hb_q : binding "tensor_map_q" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_kv : binding "tensor_map_kv" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9"
    0 .base (.pointer (.float .e4m3fn))) := rfl

private theorem hb_kvs : binding "tensor_map_kv_scales" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_10"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem hb_w : binding "tensor_map_weights" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem hb_qs1 : binding "tensor_map_q.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_kvs1 : binding "tensor_map_kv.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_kvs2 : binding "tensor_map_kv.stride[2]" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9"
    0 (.stride 1 1) (.int .w64 true)) := rfl

private theorem hb_kvss1 : binding "tensor_map_kv_scales.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_10"
    0 (.stride 0 4) (.int .w64 true)) := rfl

private theorem hb_ws1 : binding "tensor_map_weights.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11"
    0 (.stride 0 4) (.int .w64 true)) := rfl

private theorem descsLaid_LPaged : DescsLaid params binding tensorDescs LPaged := by
  have ne_str : ∀ (s₁ s₂ : String), (s₁ == s₂) = false → s₁ ≠ s₂ :=
    fun _ _ h heq => by subst heq; simp at h
  intro nd hnd ptxName off target hbind p hp hpn
  have htds : tensorDescs = [
    ("tensor_map_q", { box := [128, 64], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_kv", { box := [128, 64, 1], swizzle := 128, dims := [], strides := [] }),
    ("tensor_map_kv_scales", { box := [64, 1], swizzle := 0, dims := [], strides := [] }),
    ("tensor_map_weights", { box := [64, 1], swizzle := 0, dims := [], strides := [] })] := rfl
  rw [htds] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl
  · rw [hb_q] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 64 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapQ, rfl, rfl, rfl, rfl⟩
  · rw [hb_kv] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 192 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapKV, rfl, rfl, rfl, rfl⟩
  · rw [hb_kvs] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 320 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapKVScales, rfl, rfl, rfl, rfl⟩
  · rw [hb_w] at hbind; injection hbind with hbind; cases hbind
    have hp_off : p.offset = 448 := by
      have hp' : p ∈ params := hp
      simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
    rw [hp_off]; exact ⟨tmapW, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
private theorem pre_Paged :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec szPaged) params binding LPaged).pre sPaged iPaged MPaged := by
  have i0  := (intAt?_of_rd_int ((rd_paramMemPaged 0).trans rfl)).2
  have i4  := (intAt?_of_rd_int ((rd_paramMemPaged 4).trans rfl)).2
  have i8  := (intAt?_of_rd_int ((rd_paramMemPaged 8).trans rfl)).2
  have i16 := (intAt?_of_rd_int ((rd_paramMemPaged 16).trans rfl)).2
  have i24 := (intAt?_of_rd_int ((rd_paramMemPaged 24).trans rfl)).2
  have i32 := (intAt?_of_rd_int ((rd_paramMemPaged 32).trans rfl)).2
  have i48 := (intAt?_of_rd_int ((rd_paramMemPaged 48).trans rfl)).2
  have hCL0  := load_of_rd_some rd_MPaged_CL0
  have hBT0  := load_of_rd_some rd_MPaged_BT0
  have hSM00 := load_of_rd_some rd_MPaged_SM00
  have hSM01 := load_of_rd_some rd_MPaged_SM01
  have hSM10 := load_of_rd_some rd_MPaged_SM10
  have hSM11 := load_of_rd_some rd_MPaged_SM11
  have hSM20 := load_of_rd_some rd_MPaged_SM20
  have hSM21 := load_of_rd_some rd_MPaged_SM21
  have hQ : ∀ k < 8192, MemRead.load MPaged (baseQ + k * 1) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MPaged_Q hk)
  have hKV : ∀ k < 8192, MemRead.load MPaged (baseKV + k * 1) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MPaged_KV hk)
  have hKVS : ∀ k < 64, MemRead.load MPaged (baseKVScales + k * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MPaged_KVScales hk)
  have hW : ∀ k < 64, MemRead.load MPaged (baseW + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MPaged_W hk)
  have hLog : ∀ k < 256, MemRead.load MPaged (baseLogits + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun _ hk => load_of_rd_some (rd_MPaged_Logits hk)
  have hsQ : ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_q.stride[1]" := rfl
  have hsKV1 : ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_kv.stride[1]" := rfl
  have hsKV2 : ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 2)).toString = "tensor_map_kv.stride[2]" := rfl
  have hsKVS1 : ((Layout.Expr.var "tensor_map_kv_scales.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_kv_scales.stride[1]" := rfl
  have hsW : ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_weights.stride[1]" := rfl
  have deref_fp8 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load MPaged a .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params LPaged MPaged e = some (.pointer (a : ℤ) (.float .e4m3fn)) →
      SrcValue.Same (Spec.Lowering.deref MPaged (Spec.Lowering.eval binding params LPaged MPaged e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.e4m3fn, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_fp32 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load MPaged a .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params LPaged MPaged e = some (.pointer (a : ℤ) (.float .fp32)) →
      SrcValue.Same (Spec.Lowering.deref MPaged (Spec.Lowering.eval binding params LPaged MPaged e)) (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_paged_mqa_logits_spec, szPaged,
    Spec.TensorLayout.withBox, Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · -- Spec Pre: Valid, dimensions, ScheduleValid, float bounds
    refine ⟨⟨?_, by decide, by decide, by decide, Or.inr rfl, Or.inr rfl, rfl, by decide, by decide⟩,
      ?_, ?_, ?_, ?_⟩
    · refine ⟨by decide, fun b t => ?_⟩
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.trigger]
      · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
      · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at] at hk
    · -- ScheduleValid: start 0 = (0,0), start 2 = (1,0), s=0 valid, s=1 hits all-zero context_lens branch!
      dsimp only [PagedMqaLogitsIn.ScheduleValid]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
      · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
      · intro s
        fin_cases s
        · right
          refine ⟨⟨0, by decide⟩, ?_, ?_⟩
          · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
          · simp [PagedMqaLogitsIn.splits, iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
        · left
          refine ⟨fun b => ?_, ?_⟩
          · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Tensor.getOr]
          · simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
      · intro s
        fin_cases s
        · left; simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
        · right; simp [iPaged, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
    · intro b t h d; simp [iPaged, sigmaRange]
    · intro p j d; simp [iPaged, sigmaRange]
    · intro b t h; simp [iPaged, sigmaRange]
  · -- Lowered layout inputs (18 items)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. input.q[b, t, h, d]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, t, h, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iPaged]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb0 : b.val = 0 := by omega
      have ht0 : t.val = 0 := by omega
      have hklt : h.val * 128 + d.val < 8192 := by
        have hh := h.isLt; have hd := d.isLt; nlinarith
      exact deref_fp8 (hQ _ hklt) (by
        lowered_simp [hb0, ht0, hsQ, hb_qs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome,
          srcVarFromOpt, params, LPaged, tmapsPaged, tmapQ]
        norm_num)
    -- 2. input.kv_cache[p, j, d] = tensor_map_kv[...] * tensor_map_kv_scales[...]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨p, j, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iPaged]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hp0 : p.val = 0 := by omega
      have hjlt : j.val < 64 := j.isLt
      have hdlt : d.val < 128 := d.isLt
      have hkvlt : j.val * 128 + d.val < 8192 := by nlinarith
      have hld_kv : MemRead.load MPaged (baseKV + (j.val * 128 + d.val)) .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) := by
        simpa using hKV (j.val * 128 + d.val) hkvlt
      have hld_kvs : MemRead.load MPaged (baseKVScales + j.val * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
        hKVS j.val hjlt
      have haddr_kv : ((131072 : ℤ) + ((0 + (j.val : ℤ) * ((128 / 1 : ℕ) : ℤ)) + (d.val : ℤ))).toNat = 131072 + (j.val * 128 + d.val) := by omega
      have haddr_kvs : ((196608 : ℤ) + (0 + (j.val : ℤ)) * 4).toNat = 196608 + j.val * 4 := by omega
      lowered_simp [hp0, hsKV1, hsKV2, hsKVS1, hb_kvs1, hb_kvs2, hb_kvss1, Option.isSome_some,
        ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, tmapsPaged, tmapKV, tmapKVScales]
      left
      refine ⟨by omega, ?_⟩
      have hnonneg_kvs : ¬ ((196608 : ℤ) + (0 + (j.val : ℤ)) * 4 < 0) := by omega
      simp only [hnonneg_kvs, haddr_kv, haddr_kvs, hld_kv, hld_kvs, SrcType.decode, ExtReal.toReal?,
        Option.bind_some, ↓reduceIte, zero_mul]
      rfl
    -- 3. tmap tensor_map_kv
    · have hsrcNone : Spec.Lowering.srcValue (𝕜 := ℝ) (none : Option Bool) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habsNone : Spec.Lowering.absent (𝕜 := ℝ) (none : Option Bool) = true := by
        simp [Spec.Lowering.absent, hsrcNone]; rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, tmapsPaged, tmapKV,
        hsrcNone, habsNone]
    -- 4. tmap tensor_map_kv_scales
    · have hsrcNone : Spec.Lowering.srcValue (𝕜 := ℝ) (none : Option Bool) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habsNone : Spec.Lowering.absent (𝕜 := ℝ) (none : Option Bool) = true := by
        simp [Spec.Lowering.absent, hsrcNone]; rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, tmapsPaged, tmapKVScales,
        hsrcNone, habsNone]
    -- 5. input.weights[b, t, h]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, t, h, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, iPaged]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb0 : b.val = 0 := by omega
      have ht0 : t.val = 0 := by omega
      exact deref_fp32 (hW h.val h.isLt) (by
        lowered_simp [hb0, ht0, hsW, hb_ws1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome,
          srcVarFromOpt, params, LPaged, tmapsPaged, tmapW]
        norm_num)
    -- 6. input.context_lens[b, t]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, t, ⟨⟩⟩
      fin_cases b; fin_cases t
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i16, iPaged, hCL0]
      left; rfl
    -- 7. input.block_table[b, k]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, k, ⟨⟩⟩
      fin_cases b; fin_cases k
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i8, i32, iPaged, hBT0]
      left; rfl
    -- 8. input.schedule_meta[s, c]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨s, c, ⟨⟩⟩
      fin_cases s <;> fin_cases c
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM00]; left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM01]; left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM10]; left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM11]; left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM20]; left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i48, iPaged, hSM21]; left; rfl
    -- 9. state[b, t, p] at logits
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, t, p, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, sPaged]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb0 : b.val = 0 := by omega
      have ht0 : t.val = 0 := by omega
      exact deref_fp32 (hLog p.val p.isLt) (by
        lowered_simp [hb0, ht0, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome,
          srcVarFromOpt, params, LPaged, i4, i24]
        norm_num)
    -- 10. B = batch_size
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i0]
    -- 11. L = logits_stride
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged, i4]
    -- 12. SPLIT = SPLIT_KV
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 13. Nn = kNextN
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 14. H = kNumHeads
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 15. D = kHeadDim
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 16. BS = BLOCK_KV
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 17. grid = (S, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged]
    -- 18. block = (640, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LPaged]

/-! ## 3. Concrete Evaluation of Real PTX Read `site 106` (`summary.reads[4]`) -/

private noncomputable def envPaged (tid : Nat) : Var → Option (Val ℝ) :=
  cutIterEnv zeroCutVal LPaged ⟨1, 0, 0⟩ tid none 0

private theorem envPaged_ctaidX (tid : Nat) : envPaged tid (.sreg .ctaidX) = some (.int 1) := by
  simp [envPaged, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LPaged]

private theorem envPaged_tid (tid : Nat) : envPaged tid .tid = some (.int tid) := by
  simp [envPaged, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LPaged]

private theorem envPaged_param16 (tid : Nat) : envPaged tid (.param 16 .w64) = some (.int baseContextLens) := by
  simp [envPaged, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LPaged,
    load_of_rd_some ((rd_paramMemPaged 16).trans rfl)]

private theorem envPaged_param48 (tid : Nat) : envPaged tid (.param 48 .w64) = some (.int baseSchedMeta) := by
  simp [envPaged, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, LPaged,
    load_of_rd_some ((rd_paramMemPaged 48).trans rfl)]

private theorem eval_t0 (tid : Nat) : t0.evalVal (envPaged tid) MPaged = some (.int (baseSchedMeta + 8 : ℤ)) := by
  simp only [t0, SymTerm.evalVal, envPaged_param48, envPaged_ctaidX]; rfl

private theorem eval_t1 (tid : Nat) : t1.evalVal (envPaged tid) MPaged = some (.int 1) := by
  have hld : MemRead.load MPaged (baseSchedMeta + 8) .w32 = some (.int 1) :=
    load_of_rd_some rd_MPaged_SM10
  simp only [t1, SymTerm.evalVal, eval_t0]
  show MemRead.load MPaged (baseSchedMeta + 8) .w32 = some (.int 1)
  exact hld

private theorem eval_site106_oob {tid : Nat} (htid : tid < 512) :
    let r := summary.reads[4]'(by decide)
    r.site = 106 ∧
    r.bytes = 4 ∧
    r.loop = none ∧
    LoopSummary.InIteration r.loop (cutThreadEnv zeroCutVal LPaged ⟨1, 0, 0⟩ tid) MPaged 0 ∧
    HoldsIn (envPaged tid) MPaged r.guard ∧
    evalInt (envPaged tid) MPaged r.addr = some (baseContextLens + 4 : ℤ) := by
  have htid_e : evalInt (envPaged tid) MPaged (.var .tid) = some (tid : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envPaged_tid]
  have ht10_int : evalInt (envPaged tid) MPaged t10 = some ((tid : ℤ) / 32) := by
    have h := evalInt_shr32_u (k := 5) (by decide) htid_e
    have hmod : ((tid : ℤ) / 32) % 4294967296 = (tid : ℤ) / 32 := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [t10, hmod] using h
  have ht11_int : evalInt (envPaged tid) MPaged t11 = some 1 := by
    have h := evalInt_setp_s (c := .ne) (w := .w32) ht10_int (show evalInt (envPaged tid) MPaged (.const 16) = some 16 by rfl)
    have hts1 : toSigned .w32 ((tid : ℤ) / 32) = (tid : ℤ) / 32 := by
      unfold toSigned
      split_ifs with hge
      · exfalso; simp [Width.bits] at hge; omega
      · rfl
    have hts2 : toSigned .w32 16 = 16 := by decide
    have hcmp : Cmp.ne.eval ((tid : ℤ) / 32) 16 = true := by
      simp [Cmp.eval]; omega
    simpa [t11, hts1, hts2, hcmp] using h
  have ht12_int : evalInt (envPaged tid) MPaged t12 = some 1 := by
    have h := evalInt_setp_u (c := .lt) (w := .w32) ht10_int (show evalInt (envPaged tid) MPaged (.const 16) = some 16 by rfl)
    have hcmp : Cmp.lt.eval ((tid : ℤ) / 32) 16 = true := by
      simp [Cmp.eval]; omega
    simpa [t12, hcmp] using h
  have ht11 : t11.evalVal (envPaged tid) MPaged = some (.int 1) := evalVal_of_evalInt ht11_int
  have ht12 : t12.evalVal (envPaged tid) MPaged = some (.int 1) := evalVal_of_evalInt ht12_int
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change LoopSummary.InIteration none _ _ 0
    trivial
  · show HoldsIn (envPaged tid) MPaged t13
    unfold HoldsIn
    simp only [t13, SymTerm.evalVal, ht11, ht12]
    rfl
  · show evalInt (envPaged tid) MPaged t47 = some (baseContextLens + 4 : ℤ)
    unfold evalInt
    simp only [t47, SymTerm.evalVal, envPaged_param16, eval_t1]; rfl

/-! ## 4. Main Formal Disproof Theorem (`DeepGEMM/sm90_paged_mqa_zero_context_oob`) -/

/-- **Out-of-Bounds `context_lens[B]` Read Disproof (`DeepGEMM/sm90_paged_mqa_zero_context_oob`)**:
On the unmodified `memSpec (𝕜 := ℝ)` and the real PTX-emitted `summary` of
`sm90_fp8_paged_mqa_logits` (`0fe5864333`), at the valid launch `B = 1, Nn = 1, H = 64, D = 128,
NP = 1, BS = 64, MB = 1, L = 256, S = 2, SPLIT = 256` with `context_lens = [0]` and
`schedule_meta = [(0, 0), (1, 0), (1, 0)]` (satisfying `LaunchFits`, `TmaMapsFit`, `MemIntFits`,
`Specialized`, `DescsLaid`, and `LoweredSpec.pre`, with `¬ SafeFromZeroContextOob iPaged`):
for EVERY math thread `tid < 512` of CTA `⟨1, 0, 0⟩`, the real PTX unconditional load in
`SM90PagedMQALogitsScheduler`'s constructor (`summary.reads[4]`, `site = 106`, `bytes = 4`,
`loop = none`) executes with `guard = 1` and reads global byte address
`baseContextLens + 4 = baseContextLens + B * 4` — **4 bytes strictly past `context_lens`**
(`[baseContextLens, baseContextLens + B * 4)`), where `MPaged.rd (baseContextLens + 4) = none`. -/
theorem not_context_lens_reads_in_bounds_zero_context_oob :
    ∃ (sz : Sizes) (L : Launch ℝ) (M₀ : Mem ℝ)
      (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz),
      ¬ SafeFromZeroContextOob i ∧
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L ∧
      TmaMapsFit L ∧
      MemIntFits M₀ ∧
      (memSpec (𝕜 := ℝ)).Specialized L ∧
      DescsLaid params binding tensorDescs L ∧
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ ∧
      ∀ tid : Nat, tid < 512 →
        InGrid L summary.ntid ⟨1, 0, 0⟩ tid ∧
        ∃ r ∈ summary.reads,
          r.site = 106 ∧ r.bytes = 4 ∧ r.loop = none ∧
          LoopSummary.InIteration r.loop (cutThreadEnv zeroCutVal L ⟨1, 0, 0⟩ tid) M₀ 0 ∧
          HoldsIn (cutIterEnv zeroCutVal L ⟨1, 0, 0⟩ tid r.loop 0) M₀ r.guard ∧
          evalInt (cutIterEnv zeroCutVal L ⟨1, 0, 0⟩ tid r.loop 0) M₀ r.addr =
            some (baseContextLens + sz.B * 4 : ℤ) ∧
          M₀.rd (baseContextLens + sz.B * 4) = none := by
  refine ⟨szPaged, LPaged, MPaged, sPaged, iPaged, ?_, launchFits_LPaged, tmaMapsFit_LPaged,
    memIntFits_MPaged, specialized_LPaged, descsLaid_LPaged, pre_Paged, ?_⟩
  · rintro ⟨b, t, hlt⟩
    simp [iPaged] at hlt
  · intro tid htid
    refine ⟨⟨by decide, by decide, by decide, by show tid < 640; omega⟩, ?_⟩
    obtain ⟨hsite, hbytes, hloop, hiter, hguard, haddr⟩ := eval_site106_oob htid
    exact ⟨summary.reads[4]'(by decide), List.getElem_mem _, hsite, hbytes, hloop, hiter,
      hguard, haddr, rd_MPaged_CL_oob⟩

#print axioms not_context_lens_reads_in_bounds_zero_context_oob

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Disproof
