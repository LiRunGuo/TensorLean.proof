import FA3.FlashAttnFwdSm90.sm90_05d097d619.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA3/#3142` & `FA3/unfiled/paged_kv_seqlen_k_int32_overflow`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs on `FlashAttnFwdSm90` (`05d097d619`, `hdim=128`, `bf16`, `PagedKV=true`,
`Is_causal=false`, `Varlen=false`):

1. **`not_reads_land_issue3142` (`FA3/#3142`)**:
   When `page_table` has `shape_pagetable[1] = 0` (`param[388] = 0`, 0-column page table at
   `ptr_pagetable = 4096`) and `page_size = 176` (`param[96] = 176`, `blockN_per_page_size = 1`),
   `seqlen_k = 0 * 176 = 0` gives `n_block_max = ceil_div(0, 176) = 0`, so
   `n_block_max - 1 = -1`. In `PagedKVManager::load_page_table_TMA<true>(n_block_max - 1)`
   (`R[1]`, PTX site 2551, loop depth 0, `iter = 0 < trips = 1`), CTA `⟨0, 0, 0⟩`, `tid = 0`
   executes with `guard = 1` and reads out-of-bounds address `4092 = ptr_pagetable - 4`
   (`page_table[0][-1]`, before `[4096, 4096)`).

2. **`not_reads_land_paged_kv_seqlen_k_int32_overflow` (`FA3/unfiled/paged_kv_seqlen_k_int32_overflow`)**:
   When `page_size = 176` (`param[96] = 176`) and `max_num_pages_per_seq = 12201611`
   (`param[388] = 12201611`), `seqlen_k = 12201611 * 176 = 2147483536 = 2^31 - 112 < 2^31` fits
   in signed 32-bit `int32`. However, `ceil_div(seqlen_k, 176)` computes `(seqlen_k + 175) / 176`
   in 32-bit signed arithmetic: `2147483536 + 175 = 2147483711` wraps to `-2147483585`, yielding
   `n_block_max = -12201611` and `n_block_max - 1 = -12201612`. At `R[1]` (PTX site 2551,
   `iter = 0 < trips = 1`), CTA `⟨0, 0, 0⟩`, `tid = 0` executes with `guard = 1` and reads
   out-of-bounds address `18446744073660749264 ≡ 4096 - 12201612 * 4 (mod 2^64)`
   (`page_table[0][-12201612]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FA_3.FlashAttnFwdSm90.«05d097d619».Disproof

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof

/-! ## 1. Counterexample for `FA3/#3142` (0-column `page_table` reads `page_table[0][-1]`) -/

private def paramList3142 : List (Addr × Cell ℝ) := [
  (96,   ⟨.w32, .int 176⟩),   -- mainloop.shape_K[0] = page_size = 176 (= kBlockN)
  (376,  ⟨.w64, .int 4096⟩),  -- mainloop.ptr_pagetable = 4096 (non-null)
  (388,  ⟨.w32, .int 0⟩),     -- mainloop.shape_pagetable[1] = max_num_pages_per_seq = 0!
  (392,  ⟨.w64, .int 0⟩),     -- mainloop.stride_pagetable[0] = 0
  (412,  ⟨.w32, .int 1⟩),     -- mainloop.blockN_per_page_size_divmod.divisor = 1
  (416,  ⟨.w32, .int 0⟩),     -- mainloop.blockN_per_page_size_divmod.multiplier = 0
  (420,  ⟨.w32, .int 0⟩),     -- mainloop.blockN_per_page_size_divmod.shift_right = 0
  (1528, ⟨.w64, .int 0⟩),     -- mainloop.kv_batch_idx = nullptr
  (2276, ⟨.w32, .int 1⟩),     -- scheduler.total_blocks = 1
  (2280, ⟨.w32, .int 1⟩),     -- scheduler.m_block_divmod.divisor = 1
  (2284, ⟨.w32, .int 0⟩),     -- scheduler.m_block_divmod.multiplier = 0
  (2288, ⟨.w32, .int 0⟩),     -- scheduler.m_block_divmod.shift_right = 0
  (2292, ⟨.w32, .int 1⟩),     -- scheduler.head_divmod.divisor = 1
  (2296, ⟨.w32, .int 0⟩),     -- scheduler.head_divmod.multiplier = 0
  (2300, ⟨.w32, .int 0⟩)      -- scheduler.head_divmod.shift_right = 0
]

private def paramMem3142 : Mem ℝ := writeParams paramList3142

private theorem rd_paramMem3142 (a : Addr) :
    paramMem3142.rd a = paramList3142.lookup a :=
  rd_writeParams_lookup paramList3142 a

private def memCellsZero : List (Addr × Cell ℝ) := [
  (0, ⟨.w32, .int 0⟩)  -- dummy cell for dead branch of `selp (kv_batch_idx == 0) ...`
]

private def M_zero : Mem ℝ := writeParams memCellsZero

private theorem rd_M_zero (a : Addr) :
    M_zero.rd a = memCellsZero.lookup a :=
  rd_writeParams_lookup memCellsZero a

private def L_3142 : Launch ℝ := {
  param := paramMem3142
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨384, 1, 1⟩
}

private def env3142Params : List (Nat × Width × ℤ) := [
  (96,   .w32, 176),
  (376,  .w64, 4096),
  (388,  .w32, 0),
  (392,  .w64, 0),
  (412,  .w32, 1),
  (416,  .w32, 0),
  (420,  .w32, 0),
  (1528, .w64, 0),
  (2276, .w32, 1),
  (2280, .w32, 1),
  (2284, .w32, 0),
  (2288, .w32, 0),
  (2292, .w32, 1),
  (2296, .w32, 0),
  (2300, .w32, 0)
]

private def envZeroCells : List (ℤ × Width × ℤ) := [
  (0, .w32, 0)
]

private theorem evalInt_3142 {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnvGrid L_3142.nctaid ⟨0, 0, 0⟩ 0 (some 0) env3142Params envZeroCells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0) M_zero u = some z :=
  evalInt_of_mkConcreteEnvGrid_cells
    (fun z' hz' => by cases hz'; rfl)
    (by
      intro p hp
      simp [env3142Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3142 _).trans rfl)))
    (by
      intro c hc
      simp [envZeroCells] at hc
      subst hc
      exact ⟨by decide, load_of_rd_some ((rd_M_zero 0).trans rfl)⟩)
    hnoInit hev

/-- Formal disproof for `FA3/#3142`:
With `page_size = 176`, `shape_pagetable[1] = 0`, `ptr_pagetable = 4096`, CTA `⟨0, 0, 0⟩`,
`tid = 0`, `iter = 0 < trips = 1` executes `R[1]` (`site 2551`, `load_page_table_TMA(n_block_max - 1)`)
with `guard = 1` and reads out-of-bounds address `4092 = ptr_pagetable - 4` (`page_table[0][-1]`). -/
theorem not_reads_land_issue3142 :
    let r := summary.reads[1]'(by decide)
    r.site = 2551 ∧
    InGrid L_3142 summary.ntid ⟨0, 0, 0⟩ 0 ∧
    evalInt (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 r.loop 0) M_zero t51 = some 1 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 r.loop 0) M_zero t52 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 r.loop 0) M_zero r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 r.loop 0) M_zero r.addr = some 4092 ∧
    (4092 : ℤ) < 4096 := by
  refine ⟨rfl, ?_, evalInt_3142 rfl rfl, ?_, ?_, evalInt_3142 rfl rfl, by decide⟩
  · have hnt : summary.ntid = 384 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have ht : evalInt (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0)
        M_zero t52 = some 1 := evalInt_3142 rfl rfl
    rw [holdsIn_iff_evalInt ht]
  · have hg : evalInt (cutIterEnv zeroCutVal L_3142 ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0)
        M_zero (summary.reads[1]'(by decide)).guard = some 1 := evalInt_3142 rfl rfl
    rw [holdsIn_iff_evalInt hg]

/-! ## 2. Counterexample for `FA3/unfiled/paged_kv_seqlen_k_int32_overflow` -/

private def paramListPagedOverflow : List (Addr × Cell ℝ) := [
  (96,   ⟨.w32, .int 176⟩),       -- mainloop.shape_K[0] = page_size = 176 (= kBlockN)
  (376,  ⟨.w64, .int 4096⟩),      -- mainloop.ptr_pagetable = 4096
  (388,  ⟨.w32, .int 12201611⟩),  -- shape_pagetable[1] = 12201611 -> seqlen_k = 2^31 - 112 < 2^31
  (392,  ⟨.w64, .int 0⟩),         -- mainloop.stride_pagetable[0] = 0
  (412,  ⟨.w32, .int 1⟩),         -- mainloop.blockN_per_page_size_divmod.divisor = 1
  (416,  ⟨.w32, .int 0⟩),
  (420,  ⟨.w32, .int 0⟩),
  (1528, ⟨.w64, .int 0⟩),         -- mainloop.kv_batch_idx = nullptr
  (2276, ⟨.w32, .int 1⟩),         -- scheduler.total_blocks = 1
  (2280, ⟨.w32, .int 1⟩),
  (2284, ⟨.w32, .int 0⟩),
  (2288, ⟨.w32, .int 0⟩),
  (2292, ⟨.w32, .int 1⟩),
  (2296, ⟨.w32, .int 0⟩),
  (2300, ⟨.w32, .int 0⟩)
]

private def paramMemPagedOverflow : Mem ℝ := writeParams paramListPagedOverflow

private theorem rd_paramMemPagedOverflow (a : Addr) :
    paramMemPagedOverflow.rd a = paramListPagedOverflow.lookup a :=
  rd_writeParams_lookup paramListPagedOverflow a

private def L_pagedOverflow : Launch ℝ := {
  param := paramMemPagedOverflow
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨384, 1, 1⟩
}

private def envPagedOverflowParams : List (Nat × Width × ℤ) := [
  (96,   .w32, 176),
  (376,  .w64, 4096),
  (388,  .w32, 12201611),
  (392,  .w64, 0),
  (412,  .w32, 1),
  (416,  .w32, 0),
  (420,  .w32, 0),
  (1528, .w64, 0),
  (2276, .w32, 1),
  (2280, .w32, 1),
  (2284, .w32, 0),
  (2288, .w32, 0),
  (2292, .w32, 1),
  (2296, .w32, 0),
  (2300, .w32, 0)
]

private theorem evalInt_pagedOverflow {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnvGrid L_pagedOverflow.nctaid ⟨0, 0, 0⟩ 0 (some 0) envPagedOverflowParams envZeroCells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0) M_zero u = some z :=
  evalInt_of_mkConcreteEnvGrid_cells
    (fun z' hz' => by cases hz'; rfl)
    (by
      intro p hp
      simp [envPagedOverflowParams] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemPagedOverflow _).trans rfl)))
    (by
      intro c hc
      simp [envZeroCells] at hc
      subst hc
      exact ⟨by decide, load_of_rd_some ((rd_M_zero 0).trans rfl)⟩)
    hnoInit hev

/-- Formal disproof for `FA3/unfiled/paged_kv_seqlen_k_int32_overflow`:
With `page_size = 176` and `max_num_pages_per_seq = 12201611`, `seqlen_k = 2147483536 < 2^31`,
yet `(seqlen_k + 175) / 176` overflows signed 32-bit int to `-12201611`, so `R[1]` (`site 2551`)
executes with `guard = 1` and reads out-of-bounds wrapped address `18446744073660749264`
(`ptr_pagetable - 48,806,448`, i.e., `page_table[0][-12201612]`), outside `[4096, 4096 + 12201611 * 4)`. -/
theorem not_reads_land_paged_kv_seqlen_k_int32_overflow :
    let r := summary.reads[1]'(by decide)
    (12201611 : ℤ) * 176 = 2147483536 ∧
    (2147483536 : ℤ) < 2 ^ 31 ∧
    r.site = 2551 ∧
    InGrid L_pagedOverflow summary.ntid ⟨0, 0, 0⟩ 0 ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 r.loop 0) M_zero t51 = some 1 ∧
    HoldsIn (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 r.loop 0) M_zero t52 ∧
    HoldsIn (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 r.loop 0) M_zero r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 r.loop 0) M_zero r.addr = some 18446744073660749264 ∧
    (18446744073660749264 : ℤ) ≥ 4096 + 12201611 * 4 := by
  refine ⟨by decide, by decide, rfl, ?_, evalInt_pagedOverflow rfl rfl, ?_, ?_,
    evalInt_pagedOverflow rfl rfl, by decide⟩
  · have hnt : summary.ntid = 384 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have ht : evalInt (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0)
        M_zero t52 = some 1 := evalInt_pagedOverflow rfl rfl
    rw [holdsIn_iff_evalInt ht]
  · have hg : evalInt (cutIterEnv zeroCutVal L_pagedOverflow ⟨0, 0, 0⟩ 0 (summary.reads[1]'(by decide)).loop 0)
        M_zero (summary.reads[1]'(by decide)).guard = some 1 := evalInt_pagedOverflow rfl rfl
    rw [holdsIn_iff_evalInt hg]

#print axioms not_reads_land_issue3142
#print axioms not_reads_land_paged_kv_seqlen_k_int32_overflow

end FA_3.FlashAttnFwdSm90.«05d097d619».Disproof
