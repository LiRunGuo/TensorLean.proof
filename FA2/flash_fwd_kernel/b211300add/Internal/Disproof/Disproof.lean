import FA2.flash_fwd_kernel.b211300add.Internal.Structural.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA2/#3075`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof for `flash_fwd_kernel` (`b211300add`, `hdim=128`, `bf16`, `kBlockM=128`, `kBlockN=64`,
`Is_even_MN = true`, `Is_even_K = true`, `sm90`):

- **Bug (`FA2/#3075`)**: With `cache_leftpad` given and `cache_seqlens = None`, the host checks
  only `seqlen_q % kBlockM == 0 && seqlen_k % kBlockN == 0` (`flash_fwd_launch_template.h:65`)
  and dispatches the `Is_even_MN = true` kernel (`b211300add`), which omits key-row bounds
  checking. For `B = 2, H = 1, D = 128, seqlen_q = 128, seqlen_k = 64` (sequence 0's KV cache
  occupies `[4096, 20480)`) and `cache_leftpad[0] = 31`, `BlockInfo` shifts `K` by 31 rows
  (`actual_seqlen_k = 33`), yet the `Is_even_MN` kernel still loads a full 64-key block starting
  at row `31`:
  - `R[18]` (`site 210`): CTA `⟨0, 0, 0⟩`, `tid = 0` reads row `31` (`addr = 12032 = 4096 + 31 * 256`).
  - `R[24]` (`site 230`): CTA `⟨0, 0, 0⟩`, `tid = 0` fires with `guard = 1` and reads row `79 = 31 + 48`
    at byte address `24320 = 4096 + 79 * 128 * 2 ≥ 20480 = 4096 + 64 * 128 * 2` — 15 rows past
    the end of sequence 0's KV cache, directly into sequence 1's cache!
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FA_2.flash_fwd_kernel.«b211300add».Disproof

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open FA_2.flash_fwd_kernel.«b211300add».Structural

private def paramList3075 : List (Addr × Cell ℝ) := [
  (8,   ⟨.w64, .int 4096⟩),   -- params.k_ptr = 4096 (seq 0 lives in [4096, 20480))
  (32,  ⟨.w64, .int 8192⟩),   -- params.k_batch_stride = 64 * 128 = 8192 elements (16384 bytes)
  (56,  ⟨.w64, .int 128⟩),    -- params.k_row_stride = 128
  (80,  ⟨.w64, .int 128⟩),    -- params.k_head_stride = 128
  (104, ⟨.w32, .int 1⟩),      -- params.h_h_k_ratio = 1
  (180, ⟨.w32, .int 128⟩),    -- params.seqlen_q = 128 (multiple of kBlockM = 128!)
  (184, ⟨.w32, .int 64⟩),     -- params.seqlen_k = 64  (multiple of kBlockN = 64! -> Is_even_MN = true)
  (188, ⟨.w32, .int 0⟩),      -- params.seqlen_knew = 0
  (224, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_k = nullptr (cache_seqlens = None!)
  (240, ⟨.w64, .int 1024⟩),   -- params.leftpad_k = 1024 (non-null!)
  (248, ⟨.w64, .int 0⟩),      -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),      -- params.knew_ptr = nullptr
  (464, ⟨.w8,  .int 0⟩),      -- params.is_seqlens_k_cumulative = 0
  (465, ⟨.w8,  .int 1⟩)       -- params.is_causal / flag
]

private def paramMem3075 : Mem ℝ := writeParams paramList3075

private theorem rd_paramMem3075 (a : Addr) :
    paramMem3075.rd a = paramList3075.lookup a :=
  rd_writeParams_lookup paramList3075 a

private def memCells3075 : List (Addr × Cell ℝ) := [
  (1024, ⟨.w32, .int 31⟩)     -- cache_leftpad[0] = 31!
]

private def M_3075 : Mem ℝ := writeParams memCells3075

private theorem rd_M_3075 (a : Addr) :
    M_3075.rd a = memCells3075.lookup a :=
  rd_writeParams_lookup memCells3075 a

private def L_3075 : Launch ℝ := {
  param := paramMem3075
  nctaid := ⟨1, 2, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def env3075Params : List (Nat × Width × ℤ) := [
  (8,   .w64, 4096),
  (32,  .w64, 8192),
  (56,  .w64, 128),
  (80,  .w64, 128),
  (104, .w32, 1),
  (180, .w32, 128),
  (184, .w32, 64),
  (188, .w32, 0),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 1024),
  (248, .w64, 0),
  (264, .w64, 0),
  (464, .w8,  0),
  (465, .w8,  1)
]

private def env3075Cells : List (ℤ × Width × ℤ) := [
  (1024, .w32, 31)
]

private theorem evalInt_3075 {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 0 none env3075Params env3075Cells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_3075 ⟨0, 0, 0⟩ 0 none 0) M_3075 u = some z :=
  evalInt_of_mkConcreteEnv_cells (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3075Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3075 _).trans rfl)))
    (by
      intro c hc
      simp [env3075Cells] at hc
      subst hc
      exact ⟨by decide, load_of_rd_some ((rd_M_3075 1024).trans rfl)⟩)
    hnoInit hev

/-- Formal disproof for `FA2/#3075`:
With `seqlen_q = 128`, `seqlen_k = 64` (both multiples of `kBlockM = 128, kBlockN = 64`,
dispatching `Is_even_MN = true`), `cache_seqlens = None`, and `cache_leftpad[0] = 31`,
CTA `⟨0, 0, 0⟩`, `tid = 0` executes `R[24]` (`site 230`, `K` load) with `guard = 1` at byte
address `24320 = 4096 + 79 * 128 * 2 ≥ 20480 = 4096 + 64 * 128 * 2`, reading row `79`
(15 rows past sequence 0's end, directly into sequence 1's KV cache). -/
theorem not_reads_land_issue3075 :
    let r := summary.reads[24]'(by decide)
    r.site = 230 ∧
    InGrid L_3075 summary.ntid ⟨0, 0, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3075 ⟨0, 0, 0⟩ 0 none 0) M_3075 r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_3075 ⟨0, 0, 0⟩ 0 none 0) M_3075 r.addr = some 24320 ∧
    (24320 : ℤ) ≥ 4096 + 64 * 128 * 2 := by
  refine ⟨rfl, ?_, ?_, evalInt_3075 rfl rfl, by decide⟩
  · have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_3075 ⟨0, 0, 0⟩ 0 none 0) M_3075
        (summary.reads[24]'(by decide)).guard = some 1 := evalInt_3075 rfl rfl
    rw [holdsIn_iff_evalInt hg]

#print axioms not_reads_land_issue3075

end FA_2.flash_fwd_kernel.«b211300add».Disproof
