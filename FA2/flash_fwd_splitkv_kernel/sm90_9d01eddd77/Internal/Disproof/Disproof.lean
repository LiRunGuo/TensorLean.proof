import FA2.flash_fwd_splitkv_kernel.sm90_9d01eddd77.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA2/unfiled/kvcache_append_unattended_keys` & `kvcache_gqa_swap_out_and_knew`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs grounded directly in the real PTX-emitted `StructuralSummary`
(`FA-2/flash_fwd_splitkv_kernel/9d01eddd77/Disproof/Summary.lean`, `Is_local = true`,
`Append_KV = true`, `kBlockM = 64`, `kBlockN = 128`, `ntid = 128`).

1. **`disproof_kvcache_append_unattended_keys` (`FA2/unfiled/kvcache_append_unattended_keys`)**:
   In `flash_fwd_splitkv_kernel` with `Is_local = true, Append_KV = true`, the `Append_KV` loop
   (`loop.site = 550`) starts at `n_block_min_append = max(n_block_min_window, seqlen_k_cache / 128)`
   (`t35`) instead of `seqlen_k_cache / 128`. For `seqlen_q = 1, Cap = 512, cache_seqlens[0] = 0,
   seqlen_knew = 512, window_size_left = 128, window_size_right = 0`, we have `t35 = 2`, `t32 = 4`,
   so the real PTX `Append_KV` loop (`trips = t112 = 2`) executes only iterations `0, 1`
   (`n_block ∈ {3, 2}`, writing key rows `≥ 256`), leaving key rows `0..255` (`n_block ∈ {0, 1}`,
   including `k_cache[0, 0, 0, 0]` and `v_cache[0, 0, 0, 0]`) permanently unappended in the KV cache.

2. **`disproof_kvcache_gqa_swap_out_and_knew` (`FA2/unfiled/kvcache_gqa_swap_out_and_knew`)**:
   In `mha_fwd_kvcache` (`flash_api.cpp:1138`), the host allows `seqlen_knew > seqlen_k` (cache
   capacity) when `cache_seqlens` is passed. For `Cap = 8, cache_seqlens[0] = 0, seqlen_knew = 16,
   rotary_dim = 16, is_rotary_interleaved = 1`, the real PTX `k_cache` write `W[96]` (PTX site 754,
   `view = 2`, guard `t4137`) fires at CTA `⟨0, 0, 0⟩`, `tid = 64`, `iter = 0` (`guard = 1`) and
   writes out-of-bounds row `indices[1] = 8 ≥ Cap = 8`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb1ELb0ELb0ELb0ELb0ELb0ELb1EEEvNS_16Flash_fwd_paramsE
open FA_2.flash_fwd_splitkv_kernel.«9d01eddd77».Disproof (summary)

namespace FA_2.flash_fwd_splitkv_kernel.«9d01eddd77».Disproof

/-! ## 1. `FA2/unfiled/kvcache_append_unattended_keys` -/

private def paramListUnattended : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 8192⟩),
  (16,  ⟨.w64, .int 262144⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 128⟩),
  (56,  ⟨.w64, .int 128⟩),
  (64,  ⟨.w64, .int 128⟩),
  (72,  ⟨.w64, .int 128⟩),
  (80,  ⟨.w64, .int 65536⟩),
  (88,  ⟨.w64, .int 65536⟩),
  (96,  ⟨.w32, .int 1⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 524288⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 128⟩),
  (144, ⟨.w64, .int 128⟩),
  (160, ⟨.w64, .int 1048576⟩),
  (176, ⟨.w32, .int 1⟩),
  (180, ⟨.w32, .int 1⟩),
  (184, ⟨.w32, .int 512⟩),
  (188, ⟨.w32, .int 512⟩),
  (192, ⟨.w32, .int 128⟩),
  (208, ⟨.w32, .int 0⟩),
  (212, ⟨.w32, .int 1⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 1024⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 2097152⟩),
  (272, ⟨.w64, .int 2621440⟩),
  (280, ⟨.w64, .int 0⟩),
  (288, ⟨.w64, .int 0⟩),
  (296, ⟨.w64, .int 128⟩),
  (304, ⟨.w64, .int 128⟩),
  (312, ⟨.w64, .int 65536⟩),
  (320, ⟨.w64, .int 65536⟩),
  (328, ⟨.w64, .int 0⟩),
  (336, ⟨.w64, .int 0⟩),
  (344, ⟨.w64, .int 0⟩),
  (352, ⟨.w64, .int 0⟩),
  (360, ⟨.w64, .int 0⟩),
  (368, ⟨.w32, .int 0⟩),
  (388, ⟨.w32, .int 128⟩),
  (392, ⟨.w32, .int 0⟩),
  (442, ⟨.w8,  .int 0⟩),
  (443, ⟨.w8,  .int 0⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private def paramListUnattendedInt : List (Nat × Width × ℤ) := [
  (0,   .w64, 4096),   (8,   .w64, 8192),    (16,  .w64, 262144),
  (24,  .w64, 0),      (32,  .w64, 0),       (40,  .w64, 0),
  (48,  .w64, 128),    (56,  .w64, 128),     (64,  .w64, 128),
  (72,  .w64, 128),    (80,  .w64, 65536),   (88,  .w64, 65536),
  (96,  .w32, 1),      (104, .w32, 1),       (112, .w64, 524288),
  (128, .w64, 0),      (136, .w64, 128),     (144, .w64, 128),
  (160, .w64, 1048576),(176, .w32, 1),       (180, .w32, 1),
  (184, .w32, 512),    (188, .w32, 512),     (192, .w32, 128),
  (208, .w32, 0),      (212, .w32, 1),       (224, .w64, 0),
  (232, .w64, 1024),   (240, .w64, 0),       (248, .w64, 0),
  (264, .w64, 2097152),(272, .w64, 2621440), (280, .w64, 0),
  (288, .w64, 0),      (296, .w64, 128),     (304, .w64, 128),
  (312, .w64, 65536),  (320, .w64, 65536),   (328, .w64, 0),
  (336, .w64, 0),      (344, .w64, 0),       (352, .w64, 0),
  (360, .w64, 0),      (368, .w32, 0),       (388, .w32, 128),
  (392, .w32, 0),      (442, .w8,  0),       (443, .w8,  0),
  (464, .w8,  0),      (465, .w8,  0)
]

private def L_unattended : Launch ℝ := {
  param := writeParams paramListUnattended
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

/-- Initial memory holding `cache_seqlens[0] = 0` at `cu_seqlens_k = 1024` (with `is_seqlens_k_cumulative = 0`). -/
private def M_unattended : Mem ℝ :=
  writeCells Mem.empty [(1024, ⟨.w32, .int 0⟩), (1028, ⟨.w32, .int 0⟩)]

private theorem hparams_unattended : ∀ p ∈ paramListUnattendedInt,
    MemRead.load L_unattended.param p.1 p.2.1 = some (.int p.2.2) := by
  intro p hp
  have h1 : ∀ a, L_unattended.param.rd a = paramListUnattended.lookup a :=
    rd_writeParams_lookup paramListUnattended
  simp only [paramListUnattendedInt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact load_of_rd_some (h1 _)

private def cellsUnattended : List (ℤ × Width × ℤ) :=
  [(1024, Width.w32, 0), (1028, Width.w32, 0)]

private theorem hcells_unattended : ∀ c ∈ cellsUnattended,
    0 ≤ c.1 ∧ M_unattended.load c.1.toNat c.2.1 = some (.int c.2.2) := by
  intro c hc
  have h1 : ∀ a, M_unattended.rd a = [(1024, ⟨.w32, .int 0⟩), (1028, ⟨.w32, .int 0⟩)].lookup a := by
    intro a; unfold M_unattended; rw [rd_writeCells_lookup, Mem.rd_empty]; cases List.lookup a _ <;> rfl
  simp only [cellsUnattended, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨by decide, load_of_rd_some (h1 _)⟩

/-- **Disproof of `FA2/unfiled/kvcache_append_unattended_keys`**:
Directly on the real PTX-emitted `9d01eddd77/Disproof/Summary.lean` (`Is_local = true, Append_KV = true`),
for `seqlen_q = 1, Cap = 512, cache_seqlens[0] = 0, seqlen_knew = 512, window_size_left = 128,
window_size_right = 0`, all 128 `Append_KV` cache writes (`W[0..127]`, `view ∈ {2, 3}`) execute
under the real PTX loop `loop.site = 550` whose bounds evaluate to:
- `n_block_min_append (t35) = 2` (clamped by sliding window instead of `0`),
- `n_block_max (t32) = 4`,
- `trips (t112) = 2` (only `iter ∈ {0, 1}`, i.e., `n_block ∈ {3, 2}`),
with the real PTX block-base key row `t45` evaluating to `384` at `iter = 0` and `256` at `iter = 1`
(and `W[0]`/`W[32]` row index `indices[1] = 384`), completely skipping key rows `0..255` (`n_block ∈ {0, 1}`). -/
theorem disproof_kvcache_append_unattended_keys :
    ∃ (wV wK : WriteEventSummary) (lpV lpK : LoopSummary),
      wV ∈ summary.writes ∧ wK ∈ summary.writes ∧
      wV.site = 562 ∧ wV.elem.view = 3 ∧ wV.loop = some lpV ∧
      wK.site = 1877 ∧ wK.elem.view = 2 ∧ wK.loop = some lpK ∧
      lpV.site = 550 ∧ lpK.site = 550 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 none 0) M_unattended t35 = some 2 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 none 0) M_unattended t32 = some 4 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 none 0) M_unattended lpV.entry = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 none 0) M_unattended lpV.trips = some 2 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 none 0) M_unattended lpK.trips = some 2 ∧
      -- Real PTX block start row t45 across the only 2 iterations is 384 and 256, never 0..255:
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 wV.loop 0) M_unattended t45 = some 384 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 wV.loop 1) M_unattended t45 = some 256 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 wV.loop 0) M_unattended (wV.elem.indices[1]!) = some 384 ∧
      evalInt (cutIterEnv zeroCutVal L_unattended ⟨0, 0, 0⟩ 0 wK.loop 0) M_unattended (wK.elem.indices[1]!) = some 384 := by
  refine ⟨summary.writes[0], summary.writes[32],
    { depth := 0, trips := t112, tripsHold := t113, site := 550, entry := t36 },
    { depth := 0, trips := t112, tripsHold := t113, site := 550, entry := t36 },
    List.getElem_mem .., List.getElem_mem ..,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 0) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 1) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 0) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_unattended hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 0) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_unattended hcells_unattended (by decide) (by decide)

/-! ## 2. `FA2/unfiled/kvcache_gqa_swap_out_and_knew` (`seqlen_knew = 16 > Cap = 8` OOB Write on `W[96]`) -/

private def paramListKnewOob : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 8192⟩),
  (16,  ⟨.w64, .int 262144⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 128⟩),
  (56,  ⟨.w64, .int 128⟩),
  (64,  ⟨.w64, .int 128⟩),
  (72,  ⟨.w64, .int 128⟩),
  (80,  ⟨.w64, .int 1024⟩),
  (88,  ⟨.w64, .int 1024⟩),
  (96,  ⟨.w32, .int 1⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 524288⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 128⟩),
  (144, ⟨.w64, .int 128⟩),
  (160, ⟨.w64, .int 1048576⟩),
  (176, ⟨.w32, .int 1⟩),
  (180, ⟨.w32, .int 1⟩),
  (184, ⟨.w32, .int 8⟩),
  (188, ⟨.w32, .int 16⟩),
  (192, ⟨.w32, .int 128⟩),
  (208, ⟨.w32, .int 16⟩),
  (212, ⟨.w32, .int 1⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 1024⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 2097152⟩),
  (272, ⟨.w64, .int 2621440⟩),
  (280, ⟨.w64, .int 0⟩),
  (288, ⟨.w64, .int 0⟩),
  (296, ⟨.w64, .int 128⟩),
  (304, ⟨.w64, .int 128⟩),
  (312, ⟨.w64, .int 2048⟩),
  (320, ⟨.w64, .int 2048⟩),
  (328, ⟨.w64, .int 4096⟩),
  (336, ⟨.w64, .int 4096⟩),
  (344, ⟨.w64, .int 0⟩),
  (352, ⟨.w64, .int 0⟩),
  (360, ⟨.w64, .int 0⟩),
  (368, ⟨.w32, .int 0⟩),
  (388, ⟨.w32, .int 128⟩),
  (392, ⟨.w32, .int 128⟩),
  (442, ⟨.w8,  .int 0⟩),
  (443, ⟨.w8,  .int 1⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private def paramListKnewOobInt : List (Nat × Width × ℤ) := [
  (0,   .w64, 4096),   (8,   .w64, 8192),    (16,  .w64, 262144),
  (24,  .w64, 0),      (32,  .w64, 0),       (40,  .w64, 0),
  (48,  .w64, 128),    (56,  .w64, 128),     (64,  .w64, 128),
  (72,  .w64, 128),    (80,  .w64, 1024),    (88,  .w64, 1024),
  (96,  .w32, 1),      (104, .w32, 1),       (112, .w64, 524288),
  (128, .w64, 0),      (136, .w64, 128),     (144, .w64, 128),
  (160, .w64, 1048576),(176, .w32, 1),       (180, .w32, 1),
  (184, .w32, 8),      (188, .w32, 16),      (192, .w32, 128),
  (208, .w32, 16),     (212, .w32, 1),       (224, .w64, 0),
  (232, .w64, 1024),   (240, .w64, 0),       (248, .w64, 0),
  (264, .w64, 2097152),(272, .w64, 2621440), (280, .w64, 0),
  (288, .w64, 0),      (296, .w64, 128),     (304, .w64, 128),
  (312, .w64, 2048),   (320, .w64, 2048),    (328, .w64, 4096),
  (336, .w64, 4096),   (344, .w64, 0),       (352, .w64, 0),
  (360, .w64, 0),      (368, .w32, 0),       (388, .w32, 128),
  (392, .w32, 128),    (442, .w8,  0),       (443, .w8,  1),
  (464, .w8,  0),      (465, .w8,  0)
]

private def L_knew_oob : Launch ℝ := {
  param := writeParams paramListKnewOob
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private theorem hparams_knew_oob : ∀ p ∈ paramListKnewOobInt,
    MemRead.load L_knew_oob.param p.1 p.2.1 = some (.int p.2.2) := by
  intro p hp
  have h1 : ∀ a, L_knew_oob.param.rd a = paramListKnewOob.lookup a :=
    rd_writeParams_lookup paramListKnewOob
  simp only [paramListKnewOobInt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact load_of_rd_some (h1 _)

/-- **Disproof of `FA2/unfiled/kvcache_gqa_swap_out_and_knew`**:
Directly on the real PTX-emitted `9d01eddd77/Disproof/Summary.lean`, when `mha_fwd_kvcache`
accepts `seqlen_knew = 16 > Cap = 8` (`cache_seqlens[0] = 0`, `rotary_dim = 16`,
`is_rotary_interleaved = 1`), the real PTX `k_cache` write `W[96]` (`site = 754`, `view = 2`,
guard `t4137`) fires at CTA `⟨0, 0, 0⟩`, `tid = 64`, `iter = 0` (`guard = 1`, `trips = 1`) and
writes out-of-bounds row `indices[1] = 8 ≥ Cap = 8`. -/
theorem disproof_kvcache_gqa_swap_out_and_knew :
    ∃ (w : WriteEventSummary) (lp : LoopSummary),
      w ∈ summary.writes ∧ w.site = 754 ∧ w.elem.view = 2 ∧ w.loop = some lp ∧
      evalInt (cutIterEnv zeroCutVal L_knew_oob ⟨0, 0, 0⟩ 64 none 0) M_unattended lp.entry = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_knew_oob ⟨0, 0, 0⟩ 64 none 0) M_unattended lp.trips = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_knew_oob ⟨0, 0, 0⟩ 64 w.loop 0) M_unattended w.guard = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_knew_oob ⟨0, 0, 0⟩ 64 w.loop 0) M_unattended (w.elem.indices[1]!) = some 8 := by
  refine ⟨summary.writes[96],
    { depth := 0, trips := t112, tripsHold := t113, site := 550, entry := t36 },
    List.getElem_mem .., rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_knew_oob hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := none) (cells := cellsUnattended) (fun _ h => nomatch h) hparams_knew_oob hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 0) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_knew_oob hcells_unattended (by decide) (by decide)
  · exact evalInt_of_mkConcreteEnv_cells (iterOpt := some 0) (cells := cellsUnattended) (fun _ h => by simp at h; subst h; rfl) hparams_knew_oob hcells_unattended (by decide) (by decide)

#print axioms disproof_kvcache_append_unattended_keys
#print axioms disproof_kvcache_gqa_swap_out_and_knew

end FA_2.flash_fwd_splitkv_kernel.«9d01eddd77».Disproof
