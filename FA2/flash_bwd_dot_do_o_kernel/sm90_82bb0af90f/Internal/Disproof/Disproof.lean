import FA2.flash_bwd_dot_do_o_kernel.sm90_82bb0af90f.Internal.Structural.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA2/#3162`, `FA2/unfiled/bwd_int32_row_stride_step_overflow`, `FA2/unfiled/zero_headdim_bwd_crash`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs on `flash_bwd_dot_do_o_kernel` (`82bb0af90f`, `Clear_dQaccum = true`, `kBlockM = 64`,
`kHeadDim = 128`, `bf16`, `sm90`):

1. **`not_writes_land_issue3162` (`FA2/#3162`)**:
   Re-exports the verified unconditional `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` counterexample
   from sibling `Structural/Structural.lean` (`dsoftmax_sum` 32-bit signed `int` overflow at
   `H * (total_q + 128 * B) = 2^32`, storing 8 GiB below `params.dsoftmax_sum`).

2. **`not_contiguous_dq_accum_bwd_int32_row_stride_step_overflow`
   (`FA2/unfiled/bwd_int32_row_stride_step_overflow`)**:
   In `compute_dot_do_o` (`flash_bwd_preprocess_kernel.h#L96`), `gdQaccum` is constructed with a
   32-bit `int` row stride `params.h * params.d_rounded`. For `B = 1, H = 1118482, D = 128,
   d_rounded = 128, seqlen_q = 16, seqlen_q_rounded = 128`, even `H * d_rounded = 143,165,696 < 2^31`,
   yet at `ctaid = ⟨0, 0, 0⟩, tid = 240` (row `blk_m = 15 < seqlen_q = 16`, `col = 0`), `W[2]`
   (`site 448`, `dq_accum` clear) computes `mad.lo.s32(143165696, 15, 0) = 2147485440`, which
   sign-extends via `cvt.s64.s32` to `-2147481856` and writes to `dq_accum_ptr - 8,589,927,424`
   (`18446744065119628288`) instead of the exact 64-bit address `dq_accum_ptr + 8,589,941,760`
   (`8589945856`).

3. **`not_null_safe_zero_headdim_bwd_crash` (`FA2/unfiled/zero_headdim_bwd_crash`)**:
   Because `mha_bwd` omits `head_size > 0`, `head_size = 0` passes validation with
   `d_rounded = round_multiple(0, 32) = 0` and 0-element allocation `dq_accum_ptr = nullptr (0x0)`.
   At `B = 1, H = 1, seqlen_q = 16, d_rounded = 0, dq_accum_ptr = 0`, `W[2]` (`site 448`) fires
   unconditionally at `ctaid = ⟨0, 0, 0⟩, tid = 0` (`guard = 1`) and stores to `addr = 0` (`nullptr`),
   crashing with `cudaErrorIllegalAddress`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash25flash_bwd_dot_do_o_kernelILb1E23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsE
open FA_2.flash_bwd_dot_do_o_kernel.«82bb0af90f».Structural (summary)

namespace FA_2.flash_bwd_dot_do_o_kernel.«82bb0af90f».Disproof

/-! ## 1. `FA2/#3162` (`dsoftmax_sum` 32-bit `int` Offset Overflow) -/

private def paramList3162 : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 32768⟩),  -- params.h = 32768
  (180, ⟨.w32, .int 65536⟩),  -- params.seqlen_q = 65536
  (196, ⟨.w32, .int 65536⟩),  -- params.seqlen_q_rounded = 65536
  (224, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_q = nullptr
  (464, ⟨.w8,  .int 0⟩),      -- params.unpadded_lse = 0
  (624, ⟨.w64, .int 32768⟩)   -- params.dsoftmax_sum = 32768
]

private def paramMem3162 : Mem ℝ := writeParams paramList3162

private theorem rd_paramMem3162 (a : Addr) :
    paramMem3162.rd a = paramList3162.lookup a :=
  rd_writeParams_lookup paramList3162 a

private def L3162 : Launch ℝ := {
  param := paramMem3162
  nctaid := ⟨1024, 2, 32768⟩
  ntid := some ⟨256, 1, 1⟩
}

private def env3162Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 32768),
  (180, .w32, 65536),
  (196, .w32, 65536),
  (224, .w64, 0),
  (464, .w8,  0),
  (624, .w64, 32768)
]

private theorem evalInt_3162 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 1, 0⟩ 0 none env3162Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3162 ⟨0, 1, 0⟩ 0 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3162Params] at hp
      rcases hp with h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3162 _).trans rfl)))
    hev

/-- Standalone formal disproof for `FA2/#3162`:
At `B = 2, H = 32768, seqlen_q = seqlen_q_rounded = 65536, dsoftmax_sum = 4096`, CTA `⟨0, 1, 0⟩`
(`bidb = 1, bidh = 0, m_block = 0`), `tid = 0` executes `W[0]` (`site 346`, `dsoftmax_sum`) with
`guard = 1`, computing `(1 * 32768 + 0) * 65536 = 2^31` in 32-bit `mul.lo.s32` and sign-extending
to `-2^31`, storing to `dsoftmax_sum - 8 GiB` (`18446744065119649792`) instead of `8589938688`. -/
theorem not_writes_land_issue3162 :
    let w := summary.writes[0]'(by decide)
    w.site = 346 ∧
    InGrid L3162 summary.ntid ⟨0, 1, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L3162 ⟨0, 1, 0⟩ 0 none 0) Mem.empty w.guard ∧
    evalInt (cutIterEnv zeroCutVal L3162 ⟨0, 1, 0⟩ 0 none 0) Mem.empty w.addr =
      some 18446744065119649792 ∧
    (18446744065119649792 : ℤ) ≠ 32768 + 32768 * 65536 * 4 := by
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L3162 ⟨0, 1, 0⟩ 0 none 0) Mem.empty
        (summary.writes[0]'(by decide)).guard = some 1 := evalInt_3162 rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_3162 rfl

/-! ## 2. `FA2/unfiled/bwd_int32_row_stride_step_overflow` (`gdQaccum` 32-bit Row Stride Overflow) -/

private def paramListBwdStride : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 1118482⟩),   -- params.h = 1118482 (H * 128 = 143165696 < 2^31)
  (180, ⟨.w32, .int 16⟩),        -- params.seqlen_q = 16
  (196, ⟨.w32, .int 128⟩),       -- params.seqlen_q_rounded = 128
  (204, ⟨.w32, .int 128⟩),       -- params.d_rounded = 128
  (224, ⟨.w64, .int 0⟩),         -- params.cu_seqlens_q = nullptr
  (504, ⟨.w64, .int 4096⟩)       -- params.dq_accum_ptr = 4096
]

private def paramMemBwdStride : Mem ℝ := writeParams paramListBwdStride

private theorem rd_paramMemBwdStride (a : Addr) :
    paramMemBwdStride.rd a = paramListBwdStride.lookup a :=
  rd_writeParams_lookup paramListBwdStride a

private def L_bwdStride : Launch ℝ := {
  param := paramMemBwdStride
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private def envBwdStrideParams : List (Nat × Width × ℤ) := [
  (96,  .w32, 1118482),
  (180, .w32, 16),
  (196, .w32, 128),
  (204, .w32, 128),
  (224, .w64, 0),
  (504, .w64, 4096)
]

private theorem evalInt_bwdStride {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 240 none envBwdStrideParams []) = some z) :
    evalInt (cutIterEnv zeroCutVal L_bwdStride ⟨0, 0, 0⟩ 240 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [envBwdStrideParams] at hp
      rcases hp with h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemBwdStride _).trans rfl)))
    hev

/-- Formal disproof for `FA2/unfiled/bwd_int32_row_stride_step_overflow`:
At `B = 1, H = 1118482, D = d_rounded = 128, seqlen_q = 16, dq_accum_ptr = 4096`, CTA `⟨0, 0, 0⟩`
thread `tid = 240` (`blk_m = 15 < seqlen_q = 16`, `col = 0`) executes `W[2]` (`site 448`,
`dq_accum` clear) with `guard = 1`, writing to wrapped address `18446744065119628288`
(`dq_accum_ptr - 8,589,927,424`) instead of the exact 64-bit contiguous address
`4096 + 15 * 1118482 * 128 * 4 = 8589945856`. -/
theorem not_contiguous_dq_accum_bwd_int32_row_stride_step_overflow :
    let w := summary.writes[2]'(by decide)
    w.site = 448 ∧
    InGrid L_bwdStride summary.ntid ⟨0, 0, 0⟩ 240 ∧
    HoldsIn (cutIterEnv zeroCutVal L_bwdStride ⟨0, 0, 0⟩ 240 none 0) Mem.empty w.guard ∧
    evalInt (cutIterEnv zeroCutVal L_bwdStride ⟨0, 0, 0⟩ 240 none 0) Mem.empty w.addr =
      some 18446744065119628288 ∧
    (18446744065119628288 : ℤ) ≠ 4096 + 15 * 1118482 * 128 * 4 := by
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_bwdStride ⟨0, 0, 0⟩ 240 none 0) Mem.empty
        (summary.writes[2]'(by decide)).guard = some 1 := evalInt_bwdStride rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_bwdStride rfl

/-! ## 3. `FA2/unfiled/zero_headdim_bwd_crash` (Unpredicated Store to `dq_accum_ptr = nullptr` at `D = 0`) -/

private def paramListZeroD : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 1⟩),    -- params.h = 1
  (180, ⟨.w32, .int 16⟩),   -- params.seqlen_q = 16
  (196, ⟨.w32, .int 128⟩),  -- params.seqlen_q_rounded = 128
  (204, ⟨.w32, .int 0⟩),    -- params.d_rounded = round_multiple(0, 32) = 0
  (224, ⟨.w64, .int 0⟩),    -- params.cu_seqlens_q = nullptr
  (504, ⟨.w64, .int 0⟩)     -- params.dq_accum_ptr = nullptr (0-element tensor!)
]

private def paramMemZeroD : Mem ℝ := writeParams paramListZeroD

private theorem rd_paramMemZeroD (a : Addr) :
    paramMemZeroD.rd a = paramListZeroD.lookup a :=
  rd_writeParams_lookup paramListZeroD a

private def L_zeroD : Launch ℝ := {
  param := paramMemZeroD
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private def envZeroDParams : List (Nat × Width × ℤ) := [
  (96,  .w32, 1),
  (180, .w32, 16),
  (196, .w32, 128),
  (204, .w32, 0),
  (224, .w64, 0),
  (504, .w64, 0)
]

private theorem evalInt_zeroD {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 0 none envZeroDParams []) = some z) :
    evalInt (cutIterEnv zeroCutVal L_zeroD ⟨0, 0, 0⟩ 0 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [envZeroDParams] at hp
      rcases hp with h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemZeroD _).trans rfl)))
    hev

/-- Formal disproof for `FA2/unfiled/zero_headdim_bwd_crash`:
When `head_size = 0` passes `mha_bwd`'s validation checks, `d_rounded = 0` and
`dq_accum_ptr = nullptr (0x0)`. At `ctaid = ⟨0, 0, 0⟩, tid = 0`, `W[2]` (`site 448`) fires
unconditionally (`guard = 1`) and issues a 4-byte global store to address `0` (`nullptr`),
causing `cudaErrorIllegalAddress`. -/
theorem not_null_safe_zero_headdim_bwd_crash :
    let w := summary.writes[2]'(by decide)
    w.site = 448 ∧
    InGrid L_zeroD summary.ntid ⟨0, 0, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L_zeroD ⟨0, 0, 0⟩ 0 none 0) Mem.empty w.guard ∧
    evalInt (cutIterEnv zeroCutVal L_zeroD ⟨0, 0, 0⟩ 0 none 0) Mem.empty w.addr = some 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_zeroD ⟨0, 0, 0⟩ 0 none 0) Mem.empty
        (summary.writes[2]'(by decide)).guard = some 1 := evalInt_zeroD rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_zeroD rfl

#print axioms not_writes_land_issue3162
#print axioms not_contiguous_dq_accum_bwd_int32_row_stride_step_overflow
#print axioms not_null_safe_zero_headdim_bwd_crash

end FA_2.flash_bwd_dot_do_o_kernel.«82bb0af90f».Disproof
