import FA3.FlashAttnBwdPreprocess.e518ceb6a5.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA3/unfiled/lse_dpsum_int32_batch_stride_overflow` & `FA3/#3151`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
counterexample proofs on `FlashAttnBwdPreprocess` (`e518ceb6a5`, `kBlockM = 64`, `kHeadDim = 128`,
`Clear_dQaccum = true`, `Varlen = false`):

1. **`not_contiguous_layout_lse_dpsum_int32_batch_stride_overflow` (`FA3/unfiled/lse_dpsum_int32_batch_stride_overflow`)**:
   Models the unpatched FA-3 host launch (`hopper/flash_bwd_launch_template.h#L59`):
   `stride_dPsum[2] = int64_t(int32_t(H * R))`. At `B = 2, H = 32768, Lq = 65536, R = 65536`,
   `H * R = 2^31` overflows `int32` to `-2^31`, so `W[0]` (`site 436`) at CTA `⟨0, 0, 1⟩, tid = 0`
   writes in-bounds `dsoftmax_sum[1, 0, 0]` to `ptr_dPsum - 8 GiB` (`18446744065119649792`)
   instead of the contiguous `(B, H, R)` tensor address `ptr_dPsum + 8 GiB` (`8589967360`).

2. **`not_contiguous_layout_issue3151_batch_stride` (`FA3/#3151`, host `int32` batch-stride overflow)**:
   Models the unpatched FA-3 host launch (`hopper/flash_bwd_launch_template.h#L66`):
   `stride_dQaccum[2] = int64_t(int32_t(H * R * D))`. At `B = 2, H = 32, D = 128, Lq = 524288, R = 524288`
   (the exact repro from `benchmarks/BugReports/FA3/3151/issue.md`), `H * R * D = 2^31` overflows
   `int32` to `-2^31`, so `W[5]` (`site 487`, `dq_accum`) at CTA `⟨0, 0, 1⟩, tid = 0` writes
   in-bounds `dq_accum[1, 0, 0, 0..1]` to `ptr_dQaccum - 8 GiB` instead of `ptr_dQaccum + 8 GiB`.

3. **`not_contiguous_layout_issue3151_block_offset` (`FA3/#3151`, device PTX `int32` block-offset overflow)**:
   Even when all host strides are exact 64-bit (`flash_bwd_preprocess_kernel.h#L233`), the kernel
   computes `m_block * (kBlockM * kHeadDim)` via 32-bit `shl.b32 ctaid.x, 13; cvt.s64.s32` (`t40`).
   At `B = 1, H = 1, D = 128, Lq = 16777280, R = 16777280` (`NM = 262145`), CTA `⟨262144, 0, 0⟩, tid = 0`
   writes in-bounds `dq_accum[0, 0, 16777216, 0..1]` to `ptr_dQaccum - 8 GiB` instead of
   `ptr_dQaccum + 8 GiB`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN7cutlass13device_kernelIN5flash22FlashAttnBwdPreprocessIN4cute5tupleIJNS3_1CILi64EEENS5_ILi128EEEEEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
open FA_3.FlashAttnBwdPreprocess.e518ceb6a5.Disproof (summary)

namespace FA_3.FlashAttnBwdPreprocess.e518ceb6a5.Disproof

/-- Faithful 32-bit C++ `int` multiplication widened to 64-bit unsigned two's complement
(matching `int64_t(int32_t(x))` in `hopper/flash_bwd_launch_template.h`). -/
def cInt32ToU64 (x : ℤ) : ℤ :=
  (signedBits .w32 (x % 2 ^ 32)) % 2 ^ 64

/-! ## 1. `FA3/unfiled/lse_dpsum_int32_batch_stride_overflow` (`W[0]`, `dPsum`) -/

private noncomputable def paramListDpsum : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w32, .int 65536⟩),      -- shape_O[0] = Lq = 65536
  (12,  ⟨.w32, .int 128⟩),        -- shape_O[1] = Dv = 128
  (16,  ⟨.w32, .int 32768⟩),      -- shape_O[2] = H = 32768
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 4096⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 32768⟩),      -- ptr_dPsum = 32768
  (104, ⟨.w64, .int 65536⟩),      -- stride_dPsum[1] = R = 65536
  (112, ⟨.w64, .int (cInt32ToU64 (32768 * 65536))⟩), -- unpatched int32(H * R) = -2^31 mod 2^64
  (120, ⟨.w64, .int 32768⟩),
  (128, ⟨.w64, .int 65536⟩),
  (136, ⟨.w64, .int (cInt32ToU64 (32768 * 65536))⟩),
  (144, ⟨.w64, .int 65536⟩),
  (152, ⟨.w64, .int 65536⟩),
  (160, ⟨.w64, .int (cInt32ToU64 (32768 * 65536))⟩),
  (168, ⟨.w64, .int 131072⟩),
  (192, ⟨.w64, .int 8388608⟩),
  (200, ⟨.w64, .int 274877906944⟩),
  (208, ⟨.w32, .int 2⟩),          -- num_batch = 2
  (216, ⟨.w64, .int 0⟩),
  (224, ⟨.w64, .int 0⟩)
]

private noncomputable def L_dpsum : Launch ℝ := {
  param := writeParams paramListDpsum
  nctaid := ⟨1024, 32768, 2⟩
  ntid := some ⟨256, 1, 1⟩
}

private theorem rd_L_dpsum (a : Addr) : L_dpsum.param.rd a = paramListDpsum.lookup a :=
  rd_writeParams_lookup paramListDpsum a

private theorem launchFits_L_dpsum : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_dpsum := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64),
    (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64),
    (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64),
    (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64),
    (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32),
    (16, Width.w32), (224, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_L_dpsum _).trans rfl) (by decide) (by decide))

/-- Formal disproof for `FA3/unfiled/lse_dpsum_int32_batch_stride_overflow`:
under the unpatched FA-3 host formula `stride_dPsum[2] = int64_t(int32_t(H * R))`
(`hopper/flash_bwd_launch_template.h#L59`), for `B = 2, H = 32768, R = 65536`, `W[0]` (`site 436`)
at CTA `⟨0, 0, 1⟩, tid = 0` executes for in-bounds element `dsoftmax_sum[1, 0, 0]` and stores at
`18446744065119649792` (`ptr_dPsum - 8 GiB`), strictly disagreeing with the contiguous `(B, H, R)`
element address `ptr_dPsum + (1 * 32768 * 65536) * 4 = 8589967360` (`ptr_dPsum + 8 GiB`). -/
theorem not_contiguous_layout_lse_dpsum_int32_batch_stride_overflow :
    let hlen : 0 < summary.writes.length := by decide
    let w := summary.writes[0]'hlen
    let env := cutIterEnv zeroCutVal L_dpsum ⟨0, 0, 1⟩ 0 none 0
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_dpsum ∧
    InGrid L_dpsum summary.ntid ⟨0, 0, 1⟩ 0 ∧
    HoldsIn env (Mem.empty (𝕜 := ℝ)) w.guard ∧
    w.elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [1, 0, 0] ∧
    evalInt env (Mem.empty (𝕜 := ℝ)) w.addr = some 18446744065119649792 ∧
    (18446744065119649792 : ℤ) ≠ (32768 + ((1 * 32768 + 0) * 65536 + 0) * 4) % 2 ^ 64 := by
  have hlen : 0 < summary.writes.length := by decide
  let env := cutIterEnv zeroCutVal L_dpsum ⟨0, 0, 1⟩ 0 none 0
  have hev : ∀ {u : SymTerm} {z : ℤ},
      u.eval (mkConcreteEnv ⟨0, 0, 1⟩ 0 none
        [(80, .w64, 32768), (104, .w64, 65536), (112, .w64, cInt32ToU64 (32768 * 65536))] []) = some z →
      evalInt env (Mem.empty (𝕜 := ℝ)) u = some z := by
    intro u z h
    exact evalInt_of_mkConcreteEnv (fun _ hc => by cases hc)
      (by
        intro p hp; simp at hp
        rcases hp with h1 | h2 | h3 <;> (subst_vars; exact load_of_rd_some ((rd_L_dpsum _).trans rfl)))
      h
  have hgd : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[0]'hlen).guard = some 1 := hev rfl
  have hilen : (summary.writes[0]'hlen).elem.indices.length = 3 := rfl
  have hidx : (summary.writes[0]'hlen).elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [1, 0, 0] := by
    have h0 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[0]'hlen).elem.indices[0]'(by omega)) = some 1 := hev rfl
    have h1 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[0]'hlen).elem.indices[1]'(by omega)) = some 0 := hev rfl
    have h2 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[0]'hlen).elem.indices[2]'(by omega)) = some 0 := hev rfl
    have hcons : (summary.writes[0]'hlen).elem.indices =
        [(summary.writes[0]'hlen).elem.indices[0]'(by omega),
         (summary.writes[0]'hlen).elem.indices[1]'(by omega),
         (summary.writes[0]'hlen).elem.indices[2]'(by omega)] := rfl
    change (summary.writes[0]'hlen).elem.indices.mapM (evalInt env (Mem.empty (𝕜 := ℝ))) = some [1, 0, 0]
    rw [hcons]; simp [h0, h1, h2]
  have had : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[0]'hlen).addr = some 18446744065119649792 := hev rfl
  exact ⟨launchFits_L_dpsum,
         ⟨by decide, by decide, by decide, by decide⟩,
         by rw [holdsIn_iff_evalInt hgd],
         hidx, had, by decide⟩

/-! ## 2. `FA3/#3151` Part 1: Host `int32` Batch-Stride Overflow on `dq_accum` (`W[5]`) -/

private noncomputable def paramList3151Stride : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w32, .int 524288⟩),     -- Lq = 524288 (repro.py 2 524288 32 128 32)
  (12,  ⟨.w32, .int 128⟩),
  (16,  ⟨.w32, .int 32⟩),         -- H = 32
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 4096⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 32768⟩),
  (104, ⟨.w64, .int 524288⟩),
  (112, ⟨.w64, .int 16777216⟩),
  (120, ⟨.w64, .int 32768⟩),
  (128, ⟨.w64, .int 524288⟩),
  (136, ⟨.w64, .int 16777216⟩),
  (144, ⟨.w64, .int 65536⟩),
  (152, ⟨.w64, .int 524288⟩),
  (160, ⟨.w64, .int 16777216⟩),
  (168, ⟨.w64, .int 32768⟩),      -- ptr_dQaccum = 32768
  (192, ⟨.w64, .int 67108864⟩),   -- stride_dQaccum[1] = R * D = 524288 * 128
  (200, ⟨.w64, .int (cInt32ToU64 (32 * 524288 * 128))⟩), -- unpatched int32(H * R * D) = -2^31 mod 2^64
  (208, ⟨.w32, .int 2⟩),          -- B = 2
  (216, ⟨.w64, .int 0⟩),
  (224, ⟨.w64, .int 0⟩)
]

private noncomputable def L_3151_stride : Launch ℝ := {
  param := writeParams paramList3151Stride
  nctaid := ⟨8192, 32, 2⟩
  ntid := some ⟨256, 1, 1⟩
}

private theorem rd_L_3151_stride (a : Addr) : L_3151_stride.param.rd a = paramList3151Stride.lookup a :=
  rd_writeParams_lookup paramList3151Stride a

private theorem launchFits_L_3151_stride : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_3151_stride := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64),
    (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64),
    (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64),
    (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64),
    (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32),
    (16, Width.w32), (224, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_L_3151_stride _).trans rfl) (by decide) (by decide))

/-- Formal disproof for `FA3/#3151` (host `int32` batch stride on `dq_accum`,
`hopper/flash_bwd_launch_template.h#L66`): at `B = 2, H = 32, R = 524288, D = 128`, `W[5]`
(`site 487`) at CTA `⟨0, 0, 1⟩, tid = 0` writes `dq_accum[1, 0, 0, 0..1]` at
`18446744065119649792` (`ptr_dQaccum - 8 GiB`) instead of `8589967360` (`ptr_dQaccum + 8 GiB`). -/
theorem not_contiguous_layout_issue3151_batch_stride :
    let hlen : 5 < summary.writes.length := by decide
    let w := summary.writes[5]'hlen
    let env := cutIterEnv zeroCutVal L_3151_stride ⟨0, 0, 1⟩ 0 none 0
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_3151_stride ∧
    InGrid L_3151_stride summary.ntid ⟨0, 0, 1⟩ 0 ∧
    HoldsIn env (Mem.empty (𝕜 := ℝ)) w.guard ∧
    w.elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [1, 0, 0, 0] ∧
    evalInt env (Mem.empty (𝕜 := ℝ)) w.addr = some 18446744065119649792 ∧
    (18446744065119649792 : ℤ) ≠ (32768 + (1 * 32 * 524288 * 128) * 4) % 2 ^ 64 := by
  have hlen : 5 < summary.writes.length := by decide
  let env := cutIterEnv zeroCutVal L_3151_stride ⟨0, 0, 1⟩ 0 none 0
  have hev : ∀ {u : SymTerm} {z : ℤ},
      u.eval (mkConcreteEnv ⟨0, 0, 1⟩ 0 none
        [(168, .w64, 32768), (192, .w64, 67108864), (200, .w64, cInt32ToU64 (32 * 524288 * 128))] []) = some z →
      evalInt env (Mem.empty (𝕜 := ℝ)) u = some z := by
    intro u z h
    exact evalInt_of_mkConcreteEnv (fun _ hc => by cases hc)
      (by
        intro p hp; simp at hp
        rcases hp with h1 | h2 | h3 <;> (subst_vars; exact load_of_rd_some ((rd_L_3151_stride _).trans rfl)))
      h
  have hgd : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[5]'hlen).guard = some 1 := hev rfl
  have hilen : (summary.writes[5]'hlen).elem.indices.length = 4 := rfl
  have hidx : (summary.writes[5]'hlen).elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [1, 0, 0, 0] := by
    have h0 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[0]'(by omega)) = some 1 := hev rfl
    have h1 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[1]'(by omega)) = some 0 := hev rfl
    have h2 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[2]'(by omega)) = some 0 := hev rfl
    have h3 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[3]'(by omega)) = some 0 := hev rfl
    have hcons : (summary.writes[5]'hlen).elem.indices =
        [(summary.writes[5]'hlen).elem.indices[0]'(by omega),
         (summary.writes[5]'hlen).elem.indices[1]'(by omega),
         (summary.writes[5]'hlen).elem.indices[2]'(by omega),
         (summary.writes[5]'hlen).elem.indices[3]'(by omega)] := rfl
    change (summary.writes[5]'hlen).elem.indices.mapM (evalInt env (Mem.empty (𝕜 := ℝ))) = some [1, 0, 0, 0]
    rw [hcons]; simp [h0, h1, h2, h3]
  have had : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[5]'hlen).addr = some 18446744065119649792 := hev rfl
  exact ⟨launchFits_L_3151_stride,
         ⟨by decide, by decide, by decide, by decide⟩,
         by rw [holdsIn_iff_evalInt hgd],
         hidx, had, by decide⟩

/-! ## 3. `FA3/#3151` Part 3: Pure Device PTX `int32` Block-Offset Overflow on `dq_accum` (`W[5]`, `t40`) -/

private noncomputable def paramList3151Block : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w32, .int 16777280⟩),   -- Lq = 2^24 + 64 = 16777280 (NM = 262145)
  (12,  ⟨.w32, .int 128⟩),
  (16,  ⟨.w32, .int 1⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 4096⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 32768⟩),
  (104, ⟨.w64, .int 16777280⟩),
  (112, ⟨.w64, .int 16777280⟩),
  (120, ⟨.w64, .int 32768⟩),
  (128, ⟨.w64, .int 16777280⟩),
  (136, ⟨.w64, .int 16777280⟩),
  (144, ⟨.w64, .int 65536⟩),
  (152, ⟨.w64, .int 16777280⟩),
  (160, ⟨.w64, .int 16777280⟩),
  (168, ⟨.w64, .int 32768⟩),      -- ptr_dQaccum = 32768
  (192, ⟨.w64, .int 2147491840⟩), -- exact 64-bit stride_dQaccum[1] = 16777280 * 128
  (200, ⟨.w64, .int 2147491840⟩), -- exact 64-bit stride_dQaccum[2] = 1 * 16777280 * 128
  (208, ⟨.w32, .int 1⟩),          -- B = 1
  (216, ⟨.w64, .int 0⟩),
  (224, ⟨.w64, .int 0⟩)
]

private noncomputable def L_3151_block : Launch ℝ := {
  param := writeParams paramList3151Block
  nctaid := ⟨262145, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private theorem rd_L_3151_block (a : Addr) : L_3151_block.param.rd a = paramList3151Block.lookup a :=
  rd_writeParams_lookup paramList3151Block a

private theorem launchFits_L_3151_block : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_3151_block := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64),
    (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64),
    (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64),
    (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64),
    (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32),
    (16, Width.w32), (224, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_L_3151_block _).trans rfl) (by decide) (by decide))

/-- Formal disproof for `FA3/#3151` (pure device-side `int32` block-offset overflow in `t40`,
`flash_bwd_preprocess_kernel.h#L233`): even with exact 64-bit host strides, at `B = 1, H = 1,
Lq = 16777280, R = 16777280`, CTA `⟨262144, 0, 0⟩, tid = 0` computes `shl.b32 262144, 13` which
sign-extends to `-2^31`, storing `dq_accum[0, 0, 16777216, 0..1]` at `18446744065119649792`
(`ptr_dQaccum - 8 GiB`) instead of `8589967360` (`ptr_dQaccum + 8 GiB`). -/
theorem not_contiguous_layout_issue3151_block_offset :
    let hlen : 5 < summary.writes.length := by decide
    let w := summary.writes[5]'hlen
    let env := cutIterEnv zeroCutVal L_3151_block ⟨262144, 0, 0⟩ 0 none 0
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_3151_block ∧
    InGrid L_3151_block summary.ntid ⟨262144, 0, 0⟩ 0 ∧
    HoldsIn env (Mem.empty (𝕜 := ℝ)) w.guard ∧
    w.elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [0, 0, 16777216, 0] ∧
    evalInt env (Mem.empty (𝕜 := ℝ)) w.addr = some 18446744065119649792 ∧
    (18446744065119649792 : ℤ) ≠ (32768 + (16777216 * 128) * 4) % 2 ^ 64 := by
  have hlen : 5 < summary.writes.length := by decide
  let env := cutIterEnv zeroCutVal L_3151_block ⟨262144, 0, 0⟩ 0 none 0
  have hev : ∀ {u : SymTerm} {z : ℤ},
      u.eval (mkConcreteEnv ⟨262144, 0, 0⟩ 0 none
        [(168, .w64, 32768), (192, .w64, 2147491840), (200, .w64, 2147491840)] []) = some z →
      evalInt env (Mem.empty (𝕜 := ℝ)) u = some z := by
    intro u z h
    exact evalInt_of_mkConcreteEnv (fun _ hc => by cases hc)
      (by
        intro p hp; simp at hp
        rcases hp with h1 | h2 | h3 <;> (subst_vars; exact load_of_rd_some ((rd_L_3151_block _).trans rfl)))
      h
  have hgd : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[5]'hlen).guard = some 1 := hev rfl
  have hilen : (summary.writes[5]'hlen).elem.indices.length = 4 := rfl
  have hidx : (summary.writes[5]'hlen).elem.indicesAt env (Mem.empty (𝕜 := ℝ)) = some [0, 0, 16777216, 0] := by
    have h0 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[0]'(by omega)) = some 0 := hev rfl
    have h1 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[1]'(by omega)) = some 0 := hev rfl
    have h2 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[2]'(by omega)) = some 16777216 := hev rfl
    have h3 : evalInt env (Mem.empty (𝕜 := ℝ)) ((summary.writes[5]'hlen).elem.indices[3]'(by omega)) = some 0 := hev rfl
    have hcons : (summary.writes[5]'hlen).elem.indices =
        [(summary.writes[5]'hlen).elem.indices[0]'(by omega),
         (summary.writes[5]'hlen).elem.indices[1]'(by omega),
         (summary.writes[5]'hlen).elem.indices[2]'(by omega),
         (summary.writes[5]'hlen).elem.indices[3]'(by omega)] := rfl
    change (summary.writes[5]'hlen).elem.indices.mapM (evalInt env (Mem.empty (𝕜 := ℝ))) = some [0, 0, 16777216, 0]
    rw [hcons]; simp [h0, h1, h2, h3]
  have had : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.writes[5]'hlen).addr = some 18446744065119649792 := hev rfl
  exact ⟨launchFits_L_3151_block,
         ⟨by decide, by decide, by decide, by decide⟩,
         by rw [holdsIn_iff_evalInt hgd],
         hidx, had, by decide⟩

/-! ## 4. `FA3/unfiled/flash_bwd_seqused_varlen` (`#3236`): Host Dispatches `Varlen = false` When `seqused_q != nullptr` -/

private noncomputable def paramListSeqused : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),       -- ptr_O = 4096
  (8,   ⟨.w32, .int 128⟩),        -- shape_O[0] = Lq = 128
  (12,  ⟨.w32, .int 128⟩),        -- shape_O[1] = Dv = 128
  (16,  ⟨.w32, .int 1⟩),          -- shape_O[2] = H = 1
  (24,  ⟨.w64, .int 128⟩),        -- stride_O[0] = 128
  (32,  ⟨.w64, .int 128⟩),        -- stride_O[2]
  (40,  ⟨.w64, .int 16384⟩),      -- stride_O[3]
  (48,  ⟨.w64, .int 65536⟩),      -- ptr_dO = 65536
  (56,  ⟨.w64, .int 128⟩),
  (64,  ⟨.w64, .int 128⟩),
  (72,  ⟨.w64, .int 16384⟩),
  (80,  ⟨.w64, .int 131072⟩),     -- ptr_dPsum
  (104, ⟨.w64, .int 128⟩),
  (112, ⟨.w64, .int 128⟩),
  (120, ⟨.w64, .int 163840⟩),     -- ptr_LSE
  (128, ⟨.w64, .int 128⟩),
  (136, ⟨.w64, .int 128⟩),
  (144, ⟨.w64, .int 196608⟩),     -- ptr_LSE_log2
  (152, ⟨.w64, .int 128⟩),
  (160, ⟨.w64, .int 128⟩),
  (168, ⟨.w64, .int 262144⟩),     -- ptr_dQaccum
  (192, ⟨.w64, .int 16384⟩),
  (200, ⟨.w64, .int 16384⟩),
  (208, ⟨.w32, .int 1⟩),          -- num_batch = 1
  (216, ⟨.w64, .int 0⟩),          -- dq_semaphore = 0
  (224, ⟨.w64, .int 0⟩),          -- cu_seqlens = 0
  (232, ⟨.w64, .int 1024⟩)        -- seqused = 1024 (non-NULL! holding seqused[0] = 1 < Lq = 128)
]

private noncomputable def L_seqused : Launch ℝ := {
  param := writeParams paramListSeqused
  nctaid := ⟨2, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private theorem rd_L_seqused (a : Addr) : L_seqused.param.rd a = paramListSeqused.lookup a :=
  rd_writeParams_lookup paramListSeqused a

private theorem launchFits_L_seqused : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_seqused := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64),
    (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64),
    (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64),
    (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64),
    (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32),
    (16, Width.w32), (224, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_L_seqused _).trans rfl) (by decide) (by decide))

/-- Formal disproof for `FA3/unfiled/flash_bwd_seqused_varlen` (`#3236`):
`run_mha_bwd_dispatch` (`hopper/flash_bwd_launch_template.h:299`) tests only
`cu_seqlens_q != nullptr || cu_seqlens_k != nullptr` and omits `seqused_q` / `seqused_k`,
dispatching the `Varlen = false` kernel (`e518ceb6a5`) even when `seqused_q != nullptr` (`param 232 = 1024`).
1. The compiled PTX kernel never reads `param 232` (`(232, Width.w64) ∉ summary.params`).
2. Even with `seqused_q[0] = 1` (`Lq = 128`), `reads[1]` (`site 69`, `O`) at CTA `⟨0, 0, 0⟩, tid = 16`
   has guard `1` and loads unused tail row `i = 1 ≥ seqused_q[0] = 1` (`indices = [0, 1, 0, 0]`,
   address `4096 + 128 * 2 = 4352`), feeding unmasked tail rows into `dPsum` and `LSE_log2`. -/
theorem not_seqused_ignored_flash_bwd_seqused_varlen :
    let hlen : 1 < summary.reads.length := by decide
    let r := summary.reads[1]'hlen
    let env := cutIterEnv zeroCutVal L_seqused ⟨0, 0, 0⟩ 16 none 0
    (232, Width.w64) ∉ summary.params ∧
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_seqused ∧
    InGrid L_seqused summary.ntid ⟨0, 0, 0⟩ 16 ∧
    HoldsIn env (Mem.empty (𝕜 := ℝ)) r.guard ∧
    evalInt env (Mem.empty (𝕜 := ℝ)) r.addr = some 4352 ∧
    ({ view := 0, indices := [t10, t15, t11, t125] } : ViewElem).indicesAt env (Mem.empty (𝕜 := ℝ)) = some [0, 1, 0, 0] := by
  have hlen : 1 < summary.reads.length := by decide
  let env := cutIterEnv zeroCutVal L_seqused ⟨0, 0, 0⟩ 16 none 0
  have hev : ∀ {u : SymTerm} {z : ℤ},
      u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 16 none
        [(0, .w64, 4096), (8, .w32, 128), (12, .w32, 128), (24, .w64, 128), (32, .w64, 128), (40, .w64, 16384)] []) = some z →
      evalInt env (Mem.empty (𝕜 := ℝ)) u = some z := by
    intro u z h
    exact evalInt_of_mkConcreteEnv (fun _ hc => by cases hc)
      (by
        intro p hp; simp at hp
        rcases hp with h1 | h2 | h3 | h4 | h5 | h6 <;> (subst_vars; exact load_of_rd_some ((rd_L_seqused _).trans rfl)))
      h
  have hgd : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.reads[1]'hlen).guard = some 1 := hev rfl
  have had : evalInt env (Mem.empty (𝕜 := ℝ)) (summary.reads[1]'hlen).addr = some 4352 := hev rfl
  have hidx : ({ view := 0, indices := [t10, t15, t11, t125] } : ViewElem).indicesAt env (Mem.empty (𝕜 := ℝ)) = some [0, 1, 0, 0] := by
    have h0 : evalInt env (Mem.empty (𝕜 := ℝ)) t10 = some 0 := hev rfl
    have h1 : evalInt env (Mem.empty (𝕜 := ℝ)) t15 = some 1 := hev rfl
    have h2 : evalInt env (Mem.empty (𝕜 := ℝ)) t11 = some 0 := hev rfl
    have h3 : evalInt env (Mem.empty (𝕜 := ℝ)) t125 = some 0 := hev rfl
    change [t10, t15, t11, t125].mapM (evalInt env (Mem.empty (𝕜 := ℝ))) = some [0, 1, 0, 0]
    simp [h0, h1, h2, h3]
  refine ⟨by decide, launchFits_L_seqused, ⟨by decide, by decide, by decide, by decide⟩,
    by rw [holdsIn_iff_evalInt hgd], had, hidx⟩

#print axioms not_contiguous_layout_lse_dpsum_int32_batch_stride_overflow
#print axioms not_contiguous_layout_issue3151_batch_stride
#print axioms not_contiguous_layout_issue3151_block_offset
#print axioms not_seqused_ignored_flash_bwd_seqused_varlen

end FA_3.FlashAttnBwdPreprocess.e518ceb6a5.Disproof
