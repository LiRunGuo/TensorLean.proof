import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d.sm90.sm90_fp8_gemm_1d2d
import Reconstruct.StmtElab
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/#514` — `sm90_fp8_gemm_1d2d_impl`, `GemmType::MGroupedMasked`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real compiled PTX (`stmt_of% ptx`),
PTX operational semantics (`TensorMap.place`, `TensorMap.store`), and the unmodified
`memSpec (𝕜 := ℝ)` of `deep_gemm::sm90_fp8_gemm_1d2d_impl` (`8ae5748611`, `GemmType::MGroupedMasked`,
`BLOCK_M = 128`, `BLOCK_N = 128`, `BLOCK_K = 128`, `SHAPE_N = 4096`, `SHAPE_K = 4096`,
`kNumGroups = 4`, `kNumSMs = 132`, `ntid = 384`, `sm90`).

## Root Cause (`benchmarks/BugReports/DeepGEMM/514/issue.md`)
`tensor_map_d` (`param_7`, offset `320`) flattens all `G = 4` groups into a single 2D tensor map
of extent `(N, M * G) = (4096, 4 * M)` and box `(kSwizzleDMode / 2, BLOCK_M) = (64, 128)`.
The epilogue issues a single whole-tile 2D overwriting TMA store
(`cp.async.bulk.tensor.2d.global.shared::cta.bulk_group [%rd169, {%r927, %r928}], [%r926]`,
`add = false`) with row origin `y = current_group_idx * shape_m + m_block_idx * 128`.
Because TMA hardware clipping only enforces `y + r < M * G` (not per-group boundary `(g + 1) * M`),
whenever `M % 128 ≠ 0` and group `g`'s active range reaches its final partial block, rows `[M, 128)`
of group `g`'s TMA store spill directly into group `g + 1`'s leading rows
`D[g + 1, 0 : 128 - (M % 128), :]`, both corrupting unwritten rows (`masked_m[g+1] = 0`) and racing
with group `g + 1`'s own CTAs (`masked_m[g+1] > 0`).

## Theorems (on unmodified `memSpec (𝕜 := ℝ)`, real PTX `body := stmt_of% ptx`, and `TensorMap`)
1. `ptx_single_2d_tma_store_issue514`: Direct `decide` certificate on `body := stmt_of% ptx`
   proving:
   - `body` has ZERO `st.global`, ZERO `atom.global`, ZERO `bulkReduce`, and ZERO reduce-add
     `tmaStore _ _ _ true` instructions;
   - `body` has **exactly one** global write instruction — a 2D overwriting `tmaStore` (`add = false`).
2. `not_preserves_unwritten_issue514`: Concrete valid launch (`G = 4, M = 200, N = 4096, K = 4096,
   masked_m = [200, 0, 0, 0]`, `block_m = 128`) satisfying `TmaMapsFit`, `MemIntFits`,
   `DescsLaid`, `Specialized`, and `LoweredSpec.pre` on the unmodified `memSpec (𝕜 := ℝ)`.
   Although `written .mGroupedMasked (Fp8In.dequant .mGroupedMasked inp) [1, 0, 0] = false`
   (so `f_machine = stored(...)` requires `D[1, 0, 0]` to keep its initial value `1`), the masked
   scheduler assigns CTA `1` (`blockIdx.x = 1 < 132`) to `(group = 0, m_block = 1, n_block = 0)`,
   issuing `tmapD514.store [0, 128]` whose element `i = 72 * 64 = 4608` lands at `D[1, 0, 0]` (byte
   address `270073856`) and overwrites it from `1` to `0` (`≠ 1`).
3. `not_distinct_cta_writers_issue514`: Concrete valid launch (`G = 4, M = 200, N = 4096, K = 4096,
   masked_m = [200, 200, 0, 0]`) satisfying all preconditions of `memSpec (𝕜 := ℝ)`.
   Two **distinct** CTAs (`⟨1, 0, 0⟩ ≠ ⟨64, 0, 0⟩`, both `< 132`) are scheduled onto
   `(g = 0, m_block = 1, n_block = 0)` → TMA origin `[0, 128]` and
   `(g = 1, m_block = 0, n_block = 0)` → TMA origin `[0, 200]`:
   `tmapD514.place [0, 128] 0 4608` and `tmapD514.place [0, 200] 0 0` BOTH target the exact same
   global byte address `270073856` (`D[1, 0, 0]`), witnessing the inter-CTA TMA store write-write
   data race of DeepGEMM #514.
4. `SafeFromIssue514`: Exact host alignment condition `sz.M % 128 = 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d
open _ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_

namespace DeepGEMM.sm90_fp8_gemm_1d2d_impl.«8ae5748611».Disproof

/-! ## 1. Safe Domain Avoiding DeepGEMM Issue #514 -/

/-- Exact alignment precondition preventing cross-group TMA store spill in `GemmType::MGroupedMasked`
(`BLOCK_M = 128`, matching DeepGEMM Issue #514). -/
def SafeFromIssue514 (sz : Sizes) : Prop :=
  sz.M % 128 = 0

/-! ## 2. Direct PTX Structural Certificate (`stmt_of% ptx`) -/

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Real compiled PTX `Stmt` of `deep_gemm::sm90_fp8_gemm_1d2d_impl` (`8ae5748611`, `GemmType::MGroupedMasked`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_"

private def countInstr (p : Instr → Bool) : Stmt → Nat
  | .skip => 0
  | .instr g => if p g.instr then 1 else 0
  | .seq s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .ite _ s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .doWhile b _ => countInstr p b

private def isTmaStore2DOverwrite : Instr → Bool
  | .tmaStore _ [_, _] _ false => true
  | _ => false

private def isOtherGlobalWrite : Instr → Bool
  | .st .global .. => true
  | .st .generic .. => true
  | .atom .global .. => true
  | .atom .generic .. => true
  | .bulkReduce .. => true
  | .tmaStore _ _ _ true => true
  | _ => false

/-- **PTX Global-Write Certificate (`DeepGEMM/#514`)**:
Directly on the compiled PTX AST `body := stmt_of% ptx`, the kernel has **zero** `st.global`,
`atom.global`, `bulkReduce`, or reduce-add TMA stores, and **exactly one** global write instruction:
a 2D overwriting TMA store (`cp.async.bulk.tensor.2d.global.shared::cta.bulk_group`, `add = false`). -/
theorem ptx_single_2d_tma_store_issue514 :
    countInstr isTmaStore2DOverwrite body = 1 ∧
    countInstr isOtherGlobalWrite body = 0 := by
  exact ⟨by decide, by decide⟩

/-! ## 3. Exact Masked Scheduler (`$L__BB2_8` / `$L__BB2_10`, `BLOCK_M = 128`, `BLOCK_N = 128`, `N = 4096`) -/

private def maskedSchedule514Go (maskedM : Nat → Nat) (blockIdx : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, g, cumsum =>
    let mBlocks := (maskedM g + 127) / 128
    let nextCumsum := cumsum + mBlocks
    if blockIdx < nextCumsum * 32 then
      let inGroup := blockIdx - cumsum * 32
      let firstM := (inGroup / 32) &&& 134217720
      let inSwizzle := inGroup % 256
      let numM := min (mBlocks - firstM) 8
      let nBlock := inSwizzle / numM
      let mBlock := firstM + (inSwizzle - nBlock * numM)
      some (g, mBlock, nBlock)
    else
      maskedSchedule514Go maskedM blockIdx fuel (g + 1) nextCumsum

/-- Exact PTX masked scheduler (`$L__BB2_8` + `$L__BB2_10`, `sm90_fp8_gemm_1d2d.ptx:10443-10472`)
for `kNumGroups = 4`, `BLOCK_M = 128`, `BLOCK_N = 128`, `SHAPE_N = 4096` (`num_n_blocks = 32`,
`kNum1DBlocksPerGroup = 8`): given `masked_m` and a linear `blockIdx` (`iter = 0`: `ctaid.x`),
returns `some (group, m_block, n_block)` or `none` if past all active tiles. -/
def maskedSchedule514 (maskedM : Nat → Nat) (blockIdx : Nat) : Option (Nat × Nat × Nat) :=
  maskedSchedule514Go maskedM blockIdx 4 0 0

/-- Exact 2D TMA store coordinates `(x, y)` computed by `sm90_fp8_gemm_1d2d.ptx:15346-15353`
for thread `0` (`%r1 = 0`): `x = n_block * 128`, `y = group * shape_m + m_block * 128`. -/
def tmaStoreCoords514 (shapeM : Nat) (g mBlock nBlock : Nat) : List Int :=
  [(nBlock * 128 : Int), ((g * shapeM + mBlock * 128 : Nat) : Int)]

/-! ## 4. Concrete Counterexample Launch (`G = 4, M = 200, N = 4096, K = 4096`) -/

local notation "baseG"    => (4096 : Nat)
local notation "baseA"    => (1048576 : Nat)
local notation "baseB"    => (16777216 : Nat)
local notation "baseSFA"  => (134217728 : Nat)
local notation "baseSFB"  => (167772160 : Nat)
local notation "baseD"    => (268435456 : Nat)
local notation "addrD100" => (270073856 : Nat) -- baseD + (1 * 200 + 0) * 4096 * 2

private theorem orElse_none {α : Type} (f : Unit → Option α) :
    (none : Option α).orElse f = f () := rfl

private theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) :
    (some a).orElse f = some a := rfl

private def tmapA514 : TensorMap :=
  { base := baseA, elem := .w8, dims := [4096, 800], strides := [4096], box := [128, 128], swizzle := .b128 }

private def tmapB514 : TensorMap :=
  { base := baseB, elem := .w8, dims := [4096, 16384], strides := [4096], box := [128, 128], swizzle := .b128 }

def tmapD514 : TensorMap :=
  { base := baseD, elem := .w16, dims := [4096, 800], strides := [8192], box := [64, 128], swizzle := .b128 }

private def tmapSFA514 : TensorMap :=
  { base := baseSFA, elem := .w32, dims := [200, 128], strides := [800], box := [128, 1], swizzle := .none }

private def tmaps514 : Addr → Option TensorMap
  | 64  => some tmapA514
  | 192 => some tmapB514
  | 320 => some tmapD514
  | 448 => some tmapSFA514
  | _   => none

private noncomputable def paramList514 : List (Addr × Cell ℝ) := [
  (0,  ⟨.w64, .int baseSFB⟩),
  (8,  ⟨.w64, .int baseG⟩),
  (16, ⟨.w32, .int 200⟩),
  (20, ⟨.w32, .int 4096⟩),
  (24, ⟨.w32, .int 4096⟩)
]

private noncomputable def paramMem514 : Mem ℝ := writeParams paramList514

private theorem rd_paramMem514 (a : Addr) : paramMem514.rd a = paramList514.lookup a :=
  rd_writeParams_lookup paramList514 a

private noncomputable def L514 : Launch ℝ := {
  param := paramMem514
  nctaid := ⟨132, 1, 1⟩
  ntid := some ⟨384, 1, 1⟩
  tmaps := tmaps514
}

private def sz514 : Sizes := {
  t := .mGroupedMasked
  M := 200
  N := 4096
  K := 4096
  G := 4
}

private def s514 (dVal : ℝ) : (memSpec (𝕜 := ℝ)).State sz514 := fun _ _ _ => dVal

private def i514Of (m1 : ℕ) : (memSpec (𝕜 := ℝ)).In sz514 := {
  codes := {
    a := fun _ _ _ => (0 : ℝ)
    b := fun _ _ _ => (0 : ℝ)
    masked_m := fun g =>
      match g.val with
      | 0 => 200
      | 1 => m1
      | _ => 0
    block_m := 128
  }
  sfa := fun _ _ _ => (0 : ℝ)
  sfb := fun _ _ _ => (0 : ℝ)
}

private noncomputable def cfp8Zero : Cell ℝ :=
  ⟨.w8, .num .e4m3fn ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cfp32Zero : Cell ℝ :=
  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩

private noncomputable def cbf16 (v : ℝ) : Cell ℝ :=
  ⟨.w16, .num .bf16 (v : ExtReal ℝ)⟩

private noncomputable def gCells514 (m1 : ℕ) : List (Addr × Cell ℝ) := [
  (baseG,      ⟨.w32, .int 200⟩),
  (baseG + 4,  ⟨.w32, .int m1⟩),
  (baseG + 8,  ⟨.w32, .int 0⟩),
  (baseG + 12, ⟨.w32, .int 0⟩)
]

private noncomputable def M514Of (m1 : ℕ) (dVal : ℝ) : Mem ℝ :=
  writeCells
    (writeRange
      (writeRange
        (writeRange
          (writeRange
            (writeRange Mem.empty baseA 1 cfp8Zero (800 * 4096))
            baseB 1 cfp8Zero (16384 * 4096))
          baseSFA 4 cfp32Zero (128 * 200))
        baseSFB 4 cfp32Zero (4 * 32 * 32))
      baseD 2 (cbf16 dVal) (800 * 4096))
    (gCells514 m1)

private theorem rd_M514Of_G0 (m1 : ℕ) (dVal : ℝ) : (M514Of m1 dVal).rd baseG = some ⟨.w32, .int 200⟩ := by
  unfold M514Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M514Of_G1 (m1 : ℕ) (dVal : ℝ) : (M514Of m1 dVal).rd (baseG + 4) = some ⟨.w32, .int m1⟩ := by
  unfold M514Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M514Of_G2 (m1 : ℕ) (dVal : ℝ) : (M514Of m1 dVal).rd (baseG + 8) = some ⟨.w32, .int 0⟩ := by
  unfold M514Of; rw [rd_writeCells_lookup]; rfl

private theorem rd_M514Of_G3 (m1 : ℕ) (dVal : ℝ) : (M514Of m1 dVal).rd (baseG + 12) = some ⟨.w32, .int 0⟩ := by
  unfold M514Of; rw [rd_writeCells_lookup]; rfl

private theorem lookup_gCells_none (m1 : ℕ) {a : Nat} (ha : baseG + 16 ≤ a) :
    (gCells514 m1).lookup a = none := by
  have h1 : (a == baseG) = false := beq_false_of_ne (by omega)
  have h2 : (a == baseG + 4) = false := beq_false_of_ne (by omega)
  have h3 : (a == baseG + 8) = false := beq_false_of_ne (by omega)
  have h4 : (a == baseG + 12) = false := beq_false_of_ne (by omega)
  simp only [gCells514, List.lookup, h1, h2, h3, h4]

private theorem rd_M514Of_A (m1 : ℕ) (dVal : ℝ) {k : ℕ} (hk : k < 800 * 4096) :
    (M514Of m1 dVal).rd (baseA + k) = some cfp8Zero := by
  unfold M514Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 (cbf16 dVal) (by decide) (800 * 4096) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cfp32Zero (by decide) (4 * 32 * 32) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFA 4 cfp32Zero (by decide) (128 * 200) (baseA + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseB 1 cfp8Zero (by decide) (16384 * 4096) (baseA + k) (Or.inl (by omega))]
  have hhit := rd_writeRange_hit Mem.empty baseA 1 cfp8Zero (by decide) (800 * 4096) k hk
  rwa [Nat.mul_one] at hhit

private theorem rd_M514Of_B (m1 : ℕ) (dVal : ℝ) {k : ℕ} (hk : k < 16384 * 4096) :
    (M514Of m1 dVal).rd (baseB + k) = some cfp8Zero := by
  unfold M514Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 (cbf16 dVal) (by decide) (800 * 4096) (baseB + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cfp32Zero (by decide) (4 * 32 * 32) (baseB + k) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFA 4 cfp32Zero (by decide) (128 * 200) (baseB + k) (Or.inl (by omega))]
  have hhit := rd_writeRange_hit (writeRange Mem.empty baseA 1 cfp8Zero (800 * 4096)) baseB 1 cfp8Zero (by decide) (16384 * 4096) k hk
  rwa [Nat.mul_one] at hhit

private theorem rd_M514Of_SFA (m1 : ℕ) (dVal : ℝ) {k : ℕ} (hk : k < 128 * 200) :
    (M514Of m1 dVal).rd (baseSFA + k * 4) = some cfp32Zero := by
  unfold M514Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 (cbf16 dVal) (by decide) (800 * 4096) (baseSFA + k * 4) (Or.inl (by omega))]
  rw [rd_writeRange_outside _ baseSFB 4 cfp32Zero (by decide) (4 * 32 * 32) (baseSFA + k * 4) (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseSFA 4 cfp32Zero (by decide) (128 * 200) k hk

private theorem rd_M514Of_SFB (m1 : ℕ) (dVal : ℝ) {k : ℕ} (hk : k < 4 * 32 * 32) :
    (M514Of m1 dVal).rd (baseSFB + k * 4) = some cfp32Zero := by
  unfold M514Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  rw [rd_writeRange_outside _ baseD 2 (cbf16 dVal) (by decide) (800 * 4096) (baseSFB + k * 4) (Or.inl (by omega))]
  exact rd_writeRange_hit _ baseSFB 4 cfp32Zero (by decide) (4 * 32 * 32) k hk

private theorem rd_M514Of_D (m1 : ℕ) (dVal : ℝ) {k : ℕ} (hk : k < 800 * 4096) :
    (M514Of m1 dVal).rd (baseD + k * 2) = some (cbf16 dVal) := by
  unfold M514Of
  rw [rd_writeCells_lookup, lookup_gCells_none m1 (by omega), orElse_none]
  exact rd_writeRange_hit _ baseD 2 (cbf16 dVal) (by decide) (800 * 4096) k hk

private theorem memIntFits_M514Of {m1 : ℕ} (hm1 : m1 ≤ 200) (dVal : ℝ) : MemIntFits (M514Of m1 dVal) := by
  apply memIntFits_of_rd_bounded
  intro b c hrd
  unfold M514Of at hrd
  rw [rd_writeCells_lookup] at hrd
  cases hlu : (gCells514 m1).lookup b with
  | some c' =>
    rw [hlu, orElse_some] at hrd; injection hrd with hc; subst hc
    unfold gCells514 at hlu
    simp only [List.lookup] at hlu
    split at hlu
    · injection hlu with h; subst h; exact Or.inr ⟨200, rfl, by decide, by decide⟩
    · split at hlu
      · injection hlu with h; subst h; exact Or.inr ⟨(m1 : ℤ), rfl, by omega, by dsimp only [Width.bits]; omega⟩
      · split at hlu
        · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
        · split at hlu
          · injection hlu with h; subst h; exact Or.inr ⟨0, rfl, by decide, by decide⟩
          · cases hlu
  | none =>
    rw [hlu, orElse_none] at hrd
    rcases rd_writeRange_cases _ baseD 2 (cbf16 dVal) (800 * 4096) b with h | h
    · rw [h] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.bf16, _, rfl⟩
    · rw [h] at hrd
      rcases rd_writeRange_cases _ baseSFB 4 cfp32Zero (4 * 32 * 32) b with h2 | h2
      · rw [h2] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
      · rw [h2] at hrd
        rcases rd_writeRange_cases _ baseSFA 4 cfp32Zero (128 * 200) b with h3 | h3
        · rw [h3] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.fp32, _, rfl⟩
        · rw [h3] at hrd
          rcases rd_writeRange_cases _ baseB 1 cfp8Zero (16384 * 4096) b with h4 | h4
          · rw [h4] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
          · rw [h4] at hrd
            rcases rd_writeRange_cases _ baseA 1 cfp8Zero (800 * 4096) b with h5 | h5
            · rw [h5] at hrd; injection hrd with hc; subst hc; exact Or.inl ⟨.e4m3fn, _, rfl⟩
            · rw [h5, Mem.rd_empty] at hrd; cases hrd

private theorem tmaMapsFit_L514 : TmaMapsFit L514 := by
  intro off m hm
  unfold L514 tmaps514 at hm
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

private theorem specialized_L514 : (memSpec (𝕜 := ℝ)).Specialized L514 :=
  fun _ hd => nomatch hd

private theorem hb_sfa : binding "tensor_map_sfa" = some (.tensorMap
    "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_8"
    0 .base (.pointer (.float .fp32))) := rfl

private theorem descsLaid_L514 : DescsLaid params binding tensorDescs L514 := by
  have ne_str : ∀ (s₁ s₂ : String), (s₁ == s₂) = false → s₁ ≠ s₂ :=
    fun _ _ h heq => by subst heq; simp at h
  intro nd hnd ptxName off target hbind p hp hpn
  have htds : tensorDescs = [("tensor_map_sfa", { box := [128, 1], swizzle := 0, dims := [], strides := [] })] := rfl
  rw [htds] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  subst hnd
  rw [hb_sfa] at hbind; injection hbind with hbind; cases hbind
  have hp_off : p.offset = 448 := by
    have hp' : p ∈ params := hp
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd hpn (ne_str _ _ rfl)
  rw [hp_off]; exact ⟨tmapSFA514, rfl, rfl, rfl, rfl⟩

private theorem hb_as1 : binding "tensor_map_a.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_5"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_bs1 : binding "tensor_map_b.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_6"
    0 (.stride 0 1) (.int .w64 true)) := rfl

private theorem hb_ds1 : binding "tensor_map_d.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_7"
    0 (.stride 0 2) (.int .w64 true)) := rfl

private theorem hb_sfas1 : binding "tensor_map_sfa.stride[1]" = some (.tensorMap
    "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE2EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_8"
    0 (.stride 0 4) (.int .w64 true)) := rfl

set_option maxHeartbeats 600000 in
private theorem pre_514_aux {m1 : ℕ} (hm1 : m1 ≤ 200) (dVal : ℝ) {M : Mem ℝ}
    (hG0 : MemRead.load M baseG .w32 = some (.int 200))
    (hG1 : MemRead.load M (baseG + 4) .w32 = some (.int (m1 : ℤ)))
    (hG2 : MemRead.load M (baseG + 8) .w32 = some (.int 0))
    (hG3 : MemRead.load M (baseG + 12) .w32 = some (.int 0))
    (hA : ∀ k < 800 * 4096, MemRead.load M (baseA + k) .w8 =
      some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)))
    (hB : ∀ k < 16384 * 4096, MemRead.load M (baseB + k) .w8 =
      some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)))
    (hSFA : ∀ k < 128 * 200, MemRead.load M (baseSFA + k * 4) .w32 =
      some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)))
    (hSFB : ∀ k < 4 * 32 * 32, MemRead.load M (baseSFB + k * 4) .w32 =
      some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)))
    (hD : ∀ k < 800 * 4096, MemRead.load M (baseD + k * 2) .w16 =
      some (.num .bf16 (dVal : ExtReal ℝ))) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz514) params binding L514).pre
      (s514 dVal) (i514Of m1) M := by
  have i0  := (intAt?_of_rd_int ((rd_paramMem514 0).trans rfl)).2
  have i8  := (intAt?_of_rd_int ((rd_paramMem514 8).trans rfl)).2
  have i16 := (intAt?_of_rd_int ((rd_paramMem514 16).trans rfl)).2
  have hsA : ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_a.stride[1]" := rfl
  have hsB : ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_b.stride[1]" := rfl
  have hsD : ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_d.stride[1]" := rfl
  have hsSFA : ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1)).toString = "tensor_map_sfa.stride[1]" := rfl
  have deref_fp8 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load M a .w8 = some (.num .e4m3fn ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params L514 M e = some (.pointer (a : ℤ) (.float .e4m3fn)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L514 M e))
        (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.e4m3fn, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_fp32 : ∀ {e : Layout.Expr} {a : ℕ},
      MemRead.load M a .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) →
      Spec.Lowering.eval binding params L514 M e = some (.pointer (a : ℤ) (.float .fp32)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L514 M e))
        (SrcValue.real ((0 : ℝ) : ExtReal ℝ)) := by
    intro e a hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  have deref_bf16 : ∀ {e : Layout.Expr} {a : ℕ} {v : ℝ},
      MemRead.load M a .w16 = some (.num .bf16 (v : ExtReal ℝ)) →
      Spec.Lowering.eval binding params L514 M e = some (.pointer (a : ℤ) (.float .bf16)) →
      SrcValue.Same (Spec.Lowering.deref M (Spec.Lowering.eval binding params L514 M e))
        (SrcValue.real (v : ExtReal ℝ)) := by
    intro e a v hld hev
    rw [hev]
    have hpos : ¬ ((a : ℤ) < 0) := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, hpos, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, Int.toNat_natCast, hld, SrcValue.Same]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec, sz514,
    Spec.TensorLayout.withBox, Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [i514Of]
    · intro g; fin_cases g <;> simp [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, i514Of]
      exact hm1
    · intro g m k; simp [Fp8In.dequant, i514Of, sigmaRange]
    · intro g n k; simp [Fp8In.dequant, i514Of, sigmaRange]
    · intro g m k; dsimp only [i514Of, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]; norm_num
    · intro g n k; dsimp only [i514Of, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]; norm_num
    · intro g m k; dsimp only [i514Of, sigmaRange]; norm_num
    · intro g n k; dsimp only [i514Of, sigmaRange]; norm_num
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. input.codes.a[g, m, k] on tensor_map_a (offset 64)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, k, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i514Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 200 + m.val) * 4096 + k.val < 800 * 4096 := by
        have hg := g.isLt; have hm := m.isLt; have hk := k.isLt; nlinarith
      exact deref_fp8 (hA _ hklt) (by
        lowered_simp [hsA, hb_as1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, tmaps514, tmapA514]
        norm_num)
    -- 2. input.sfa[g, m, kb] on tensor_map_sfa (offset 448)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, kb, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i514Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : m.val + (g.val * 32 + kb.val) * 200 < 128 * 200 := by
        have hg := g.isLt; have hm := m.isLt; have hkb := kb.isLt; omega
      exact deref_fp32 (hSFA _ hklt) (by
        lowered_simp [hsSFA, hb_sfas1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, tmaps514, tmapSFA514]
        norm_num)
    -- 3. input.codes.b[g, n, k] on tensor_map_b (offset 192)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, n, k, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i514Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 4096 + n.val) * 4096 + k.val < 16384 * 4096 := by
        have hg := g.isLt; have hn := n.isLt; have hk := k.isLt; nlinarith
      exact deref_fp8 (hB _ hklt) (by
        lowered_simp [hsB, hb_bs1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, tmaps514, tmapB514]
        norm_num)
    -- 4. input.sfb[g, nb, kb] on sfb (param 0)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sfbGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, nb, kb, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, i514Of]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : g.val * 32 * 32 + nb.val * 32 + kb.val < 4 * 32 * 32 := by
        have hg := g.isLt; have hnb := nb.isLt; have hkb := kb.isLt; omega
      exact deref_fp32 (hSFB _ hklt) (by
        lowered_simp [Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i0]
        norm_num; ring)
    -- 5. input.codes.masked_m[g] on grouped_layout (param 1, offset 8)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, ⟨⟩⟩
      fin_cases g
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i8, i514Of, hG0]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i8, i514Of, hG1]
        left
        have hlt : (m1 : ℤ) < 2 ^ (Width.w32.bits - 1) := by dsimp only [Width.bits]; omega
        simp only [SrcType.decode, toSigned, hlt, ↓reduceIte]; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i8, i514Of, hG2]
        left; rfl
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i8, i514Of, hG3]
        left; rfl
    -- 6. block_m = 128
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, i514Of]
    -- 7. state[g, m, n] on tensor_map_d (offset 320)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, GemmType.dGroups]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨g, m, n, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, s514]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hklt : (g.val * 200 + m.val) * 4096 + n.val < 800 * 4096 := by
        have hg := g.isLt; have hm := m.isLt; have hn := n.isLt; nlinarith
      exact deref_bf16 (hD _ hklt) (by
        lowered_simp [hsD, hb_ds1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, tmaps514, tmapD514]
        norm_num)
    -- 8. t.code = kGemmType (2)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code]
    -- 9. M = shape_m (200)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514, i16]
    -- 10. N = SHAPE_N (4096)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 11. K = SHAPE_K (4096)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 12. G = kNumGroups (4)
    · intro _; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
    -- 13. grid = (132, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514]
    -- 14. block = (384, 1, 1)
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L514]

private theorem pre_514 {m1 : ℕ} (hm1 : m1 ≤ 200) (dVal : ℝ) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz514) params binding L514).pre
      (s514 dVal) (i514Of m1) (M514Of m1 dVal) :=
  pre_514_aux hm1 dVal
    (load_of_rd_some (rd_M514Of_G0 m1 dVal))
    (load_of_rd_some (rd_M514Of_G1 m1 dVal))
    (load_of_rd_some (rd_M514Of_G2 m1 dVal))
    (load_of_rd_some (rd_M514Of_G3 m1 dVal))
    (fun _ hk => load_of_rd_some (rd_M514Of_A m1 dVal hk))
    (fun _ hk => load_of_rd_some (rd_M514Of_B m1 dVal hk))
    (fun _ hk => load_of_rd_some (rd_M514Of_SFA m1 dVal hk))
    (fun _ hk => load_of_rd_some (rd_M514Of_SFB m1 dVal hk))
    (fun _ hk => load_of_rd_some (rd_M514Of_D m1 dVal hk))

/-! ## 5. Operational TMA Store Overwrite & Inter-CTA Race Disproofs (`DeepGEMM/#514`) -/

private theorem tmapD514_spill_store_overwrites (m0 : Mem ℝ) :
    let sa : Addr := (tmapD514.place [0, 128] 0 4608).2
    let sm : Mem ℝ := (Mem.empty : Mem ℝ).store sa .w16 (.num .bf16 ((0 : ℝ) : ExtReal ℝ))
    (tmapD514.store [0, 128] 0 sm m0).load addrD100 .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) := by
  intro sa sm
  have hplace_hit : tmapD514.place [0, 128] 0 4608 = (some addrD100, sa) := by
    simp only [sa, Prod.mk.injEq, and_true]; decide
  have hge_after : ∀ (i : Nat) (a : Addr), 4609 ≤ i → i < tmapD514.boxElems →
      (tmapD514.place [0, 128] 0 i).1 = some a → addrD100 + 2 ≤ a := by
    intro i a hi hilt hga
    have hunf : tmapD514.unflatten i = [i % 64, (i / 64) % 128] := rfl
    unfold TensorMap.place TensorMap.gaddr? at hga
    rw [hunf] at hga
    simp only [tmapD514, List.zip, List.zipWith, List.map, List.length, List.all, List.headD,
      List.drop, List.foldl, Width.bytes, Int.zero_add] at hga
    have hlt : i < 8192 := hilt
    split_ifs at hga
    injection hga with haeq
    have hd : i / 64 < 128 := by omega
    have hq : i / 64 % 128 = i / 64 := Nat.mod_eq_of_lt hd
    rw [hq] at haeq
    have h1 : ((128 : Int) + ((i / 64 : Nat) : Int)).toNat = 128 + i / 64 := by omega
    have h2 : (((i % 64 : Nat) : Int)).toNat = i % 64 := by omega
    rw [h1, h2] at haeq
    dsimp only [Addr] at haeq ⊢
    omega
  have hst_rd : ∀ (m : Mem ℝ) (a : Addr) (w : Width) (v : Val ℝ), (m.store a w v).rd a = some ⟨w, v⟩ := by
    intro m a w v; unfold Mem.store; exact Mem.rd_wr_eq _ _ _
  have hst_ld : ∀ (m : Mem ℝ) (a : Addr) (w : Width) (v : Val ℝ), (m.store a w v).load a w = some v := by
    intro m a w v
    unfold Mem.load MemRead.load MemRead.cellAt?
    rw [Mem.memRead_rd, hst_rd]; simp
  have hclear_pres : ∀ (m : Mem ℝ) (a : Addr) (v0 : Val ℝ), addrD100 + 2 ≤ a →
      m.rd addrD100 = some ⟨.w16, v0⟩ →
      (m.clear a Width.w16.bytes).rd addrD100 = some ⟨.w16, v0⟩ := by
    intro m a v0 ha hm
    unfold Mem.clear
    generalize List.range (Width.w16.bytes + 7) = ks
    induction ks generalizing m with
    | nil => exact hm
    | cons k rest ih =>
      simp only [List.foldl_cons]
      apply ih
      by_cases hy : a + k - 7 = addrD100
      · rw [hy, hm]
        have hnov : Mem.overlaps addrD100 Width.w16 a Width.w16.bytes = false := by
          unfold Mem.overlaps Width.bytes; simp only [decide_eq_false_iff_not]; omega
        dsimp only; rw [hnov]; exact hm
      · cases m.rd (a + k - 7) with
        | none => exact hm
        | some c =>
          dsimp only
          split_ifs
          · rw [Mem.rd_wr_ne _ _ hy]; exact hm
          · exact hm
  have hsplit_pres : ∀ (m : Mem ℝ) (a : Addr) (x : ExtReal ℝ), addrD100 + 2 ≤ a →
      m.rd addrD100 = some ⟨.w16, .num .bf16 x⟩ →
      (m.splitPair a Width.w16).rd addrD100 = some ⟨.w16, .num .bf16 x⟩ := by
    intro m a x ha hm
    unfold Mem.splitPair
    simp only [Width.double?, Width.bytes]
    by_cases hb : a - a % 4 = addrD100
    · rw [hb, hm]; exact hm
    · cases hbase : m.rd (a - a % 4) with
      | none => exact hm
      | some cell =>
        cases cell with
        | mk d' val =>
          cases val with
          | pair lo hi =>
            dsimp only
            split_ifs
            · have hb2 : a - a % 4 + 2 ≠ addrD100 := by dsimp only [Addr] at ha hb ⊢; omega
              rw [Mem.rd_wr_ne _ _ hb2, Mem.rd_wr_ne _ _ hb]; exact hm
            · exact hm
          | _ => exact hm
  have hfold_pres : ∀ (step : Mem ℝ → Nat → Mem ℝ) (l : List Nat) (m : Mem ℝ),
      (∀ i ∈ l, ∀ m', m'.rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ →
        (step m' i).rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) →
      m.rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ →
      (l.foldl step m).rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ := by
    intro step l
    induction l with
    | nil => intro m _ hm; exact hm
    | cons i rest ih =>
      intro m hall hm
      simp only [List.foldl_cons]
      exact ih _ (fun j hj => hall j (List.mem_cons_of_mem _ hj))
        (hall i (List.mem_cons_self ..) m hm)
  have hrange_split : ∀ a b : Nat,
      List.range (a + (1 + b)) = List.range a ++ a :: (List.range b).map (· + (a + 1)) := by
    intro a b
    rw [List.range_add, List.range_add, List.range_one]
    simp [List.map_map, Function.comp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hfold_split : ∀ (f : Mem ℝ → Nat → Mem ℝ) (a b : Nat) (m : Mem ℝ),
      (∀ m', (f m' a).rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) →
      (∀ i, a + 1 ≤ i → i < a + (1 + b) → ∀ m',
        m'.rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ →
        (f m' i).rd addrD100 = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) →
      ((List.range (a + (1 + b))).foldl f m).rd addrD100 =
        some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ := by
    intro f a b m hhit hafter
    rw [hrange_split a b, List.foldl_append, List.foldl_cons]
    apply hfold_pres f
    · intro i hi m' hm'
      simp only [List.mem_map, List.mem_range] at hi
      rcases hi with ⟨k, hk, rfl⟩
      exact hafter (k + (a + 1)) (by omega) (by omega) m' hm'
    · exact hhit _
  have hsm_sa : sm.load sa .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) :=
    hst_ld Mem.empty sa .w16 _
  have hfinal_rd : (tmapD514.store [0, 128] 0 sm m0).rd addrD100 =
      some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ := by
    unfold TensorMap.store
    generalize hN : tmapD514.boxElems = N
    have hb : N = 4608 + (1 + 3583) := by rw [← hN]; decide
    rw [hb]
    apply hfold_split _ 4608 3583 m0
    · intro m'
      dsimp only
      have helem : tmapD514.elem = .w16 := rfl
      rw [helem, hplace_hit]
      dsimp only
      rw [hsm_sa]
      exact hst_rd m' addrD100 .w16 _
    · intro i hi1 hilt m' hm'
      dsimp only
      have helem : tmapD514.elem = .w16 := rfl
      rw [helem]
      cases hp : tmapD514.place [0, 128] 0 i with
      | mk ga sa' =>
        dsimp only
        cases ga with
        | none => exact hm'
        | some a =>
          have hbe : tmapD514.boxElems = 8192 := rfl
          have ha : addrD100 + 2 ≤ a := hge_after i a hi1 (by omega) (by rw [hp])
          have hne : a ≠ addrD100 := by dsimp only [Addr] at ha ⊢; omega
          cases sm.load sa' .w16 with
          | none => exact hclear_pres m' a _ ha hm'
          | some v =>
            unfold Mem.store
            rw [Mem.rd_wr_ne _ _ hne]
            exact hclear_pres _ a _ ha (hsplit_pres m' a _ ha hm')
  unfold Mem.load MemRead.load MemRead.cellAt?
  rw [Mem.memRead_rd, hfinal_rd]; simp

/-- **Unwritten-Row Corruption Disproof (`DeepGEMM/#514`)**:
On the unmodified `memSpec (𝕜 := ℝ)` at concrete valid launch `G = 4, M = 200, N = 4096, K = 4096`,
`masked_m = [200, 0, 0, 0]`, `block_m = 128`, initial `D = 1`:
1. `¬ SafeFromIssue514 sz514` (`200 % 128 ≠ 0`);
2. Every precondition holds (`TmaMapsFit`, `MemIntFits`, `DescsLaid`, `Specialized`, `LoweredSpec.pre`);
3. `written .mGroupedMasked (Fp8In.dequant .mGroupedMasked (i514Of 0)) [1, 0, 0] = false` (so
   `f_machine = stored(...)` requires `D[1, 0, 0]` to keep its initial value `1`);
4. Yet CTA `1` (`blockIdx.x = 1 < 132`) is scheduled onto `(group = 0, m_block = 1, n_block = 0)`,
   issuing `tmapD514.store [0, 128]` which overwrites `D[1, 0, 0]` (at `addrD100 = 270073856`)
   from `1` to `0` (`≠ 1`). -/
theorem not_preserves_unwritten_issue514 :
    let maskedM : Nat → Nat := fun g => if g = 0 then 200 else 0
    let M0 : Mem ℝ := M514Of 0 1
    let sa : Addr := (tmapD514.place [0, 128] 0 4608).2
    let sm : Mem ℝ := (Mem.empty : Mem ℝ).store sa .w16 (.num .bf16 ((0 : ℝ) : ExtReal ℝ))
    ¬ SafeFromIssue514 sz514 ∧
    TmaMapsFit L514 ∧
    MemIntFits M0 ∧
    DescsLaid params binding tensorDescs L514 ∧
    (memSpec (𝕜 := ℝ)).Specialized L514 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz514) params binding L514).pre (s514 1) (i514Of 0) M0 ∧
    written (Ks := fun _ => 0) .mGroupedMasked (Fp8In.dequant .mGroupedMasked (i514Of 0)) ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = false ∧
    maskedSchedule514 maskedM 1 = some (0, 1, 0) ∧
    tmaStoreCoords514 200 0 1 0 = [0, 128] ∧
    M0.load addrD100 .w16 = some (.num .bf16 ((1 : ℝ) : ExtReal ℝ)) ∧
    (tmapD514.store [0, 128] 0 sm M0).load addrD100 .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) ∧
    (tmapD514.store [0, 128] 0 sm M0).load addrD100 .w16 ≠ M0.load addrD100 .w16 := by
  dsimp only
  have hM0_D100 : (M514Of 0 1).load addrD100 .w16 = some (.num .bf16 ((1 : ℝ) : ExtReal ℝ)) := by
    have hk : baseD + (200 * 4096) * 2 = addrD100 := rfl
    rw [← hk]
    exact load_of_rd_some (rd_M514Of_D 0 1 (k := 200 * 4096) (by decide))
  have hM1_D100 := tmapD514_spill_store_overwrites (M514Of 0 1)
  refine ⟨by simp [SafeFromIssue514, sz514], tmaMapsFit_L514, memIntFits_M514Of (by decide) 1, descsLaid_L514,
    specialized_L514, pre_514 (by decide) 1, by decide, by decide, rfl, hM0_D100, hM1_D100, ?_⟩
  rw [hM1_D100, hM0_D100]
  intro h
  injection h with hv
  injection hv with _ hnum
  have h01 : (0 : ℝ) = (1 : ℝ) := by exact_mod_cast hnum
  norm_num at h01

/-- **Inter-CTA TMA Store Write-Write Data Race Disproof (`DeepGEMM/#514`)**:
On the unmodified `memSpec (𝕜 := ℝ)` at concrete valid launch `G = 4, M = 200, N = 4096, K = 4096`,
`masked_m = [200, 200, 0, 0]`:
1. Every precondition holds (`TmaMapsFit`, `MemIntFits`, `DescsLaid`, `Specialized`, `LoweredSpec.pre`);
2. Two **distinct** CTAs `⟨1, 0, 0⟩ ≠ ⟨64, 0, 0⟩` (both `< 132 = nctaid.x`) are scheduled onto:
   - CTA `1` → `(group = 0, m_block = 1, n_block = 0)` → TMA origin `[0, 128]`;
   - CTA `64` → `(group = 1, m_block = 0, n_block = 0)` → TMA origin `[0, 200]`;
3. `tmapD514.place [0, 128] 0 4608` (`4608 < 8192`) and `tmapD514.place [0, 200] 0 0` (`0 < 8192`)
   BOTH target the **exact same global byte address `270073856`** (`D[1, 0, 0]`) via non-atomic
   TMA stores — witnessing the inter-CTA write-write data race of DeepGEMM #514. -/
theorem not_distinct_cta_writers_issue514 :
    let maskedM : Nat → Nat := fun g => if g = 0 ∨ g = 1 then 200 else 0
    let M0 : Mem ℝ := M514Of 200 0
    let cta₁ : Dim3 := ⟨1, 0, 0⟩
    let cta₂ : Dim3 := ⟨64, 0, 0⟩
    ¬ SafeFromIssue514 sz514 ∧
    TmaMapsFit L514 ∧
    MemIntFits M0 ∧
    DescsLaid params binding tensorDescs L514 ∧
    (memSpec (𝕜 := ℝ)).Specialized L514 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz514) params binding L514).pre (s514 0) (i514Of 200) M0 ∧
    cta₁ ≠ cta₂ ∧
    cta₁.x < L514.nctaid.x ∧
    cta₂.x < L514.nctaid.x ∧
    maskedSchedule514 maskedM cta₁.x = some (0, 1, 0) ∧
    maskedSchedule514 maskedM cta₂.x = some (1, 0, 0) ∧
    tmaStoreCoords514 200 0 1 0 = [0, 128] ∧
    tmaStoreCoords514 200 1 0 0 = [0, 200] ∧
    4608 < tmapD514.boxElems ∧
    0 < tmapD514.boxElems ∧
    (tmapD514.place [0, 128] 0 4608).1 = some addrD100 ∧
    (tmapD514.place [0, 200] 0 0).1 = some addrD100 := by
  exact ⟨by simp [SafeFromIssue514, sz514], tmaMapsFit_L514, memIntFits_M514Of (by decide) 0, descsLaid_L514,
    specialized_L514, pre_514 (by decide) 0, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, by decide, by decide, by decide, by decide⟩

#print axioms ptx_single_2d_tma_store_issue514
#print axioms not_preserves_unwritten_issue514
#print axioms not_distinct_cta_writers_issue514

end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«8ae5748611».Disproof
