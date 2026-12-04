import FA3.FlashAttnFwdCombine.sm90_9eb69f6733.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA3/#3192`, `FA3/#3138`, `FA3/#3194`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs on `FlashAttnFwdCombine` (`9eb69f6733`, `Varlen = false`, `kBlockM = 16`, `kBlockK = 64`,
`kMaxSplits = 16`, `fp32`):

1. **`not_elements_written_issue3192` (`FA3/#3192`, unmodified `memSpec`)**:
   For `B = 1, H = 8, Dv = 4, seqlen_q = 268435455, numSplits = 2`, we have
   `seqlen_q * H = 2147483640 < 2^31` — satisfying every precondition of the **unmodified**
   `FlashAttnFwdCombine_spec` (including line 233 `shape_LSE_partial[0] * shape_LSE_partial[2] < 2^31`).
   Yet inside the PTX kernel, `t2 = add.s32(mul.lo.s32(8, 268435455), 15)` overflows signed 32-bit
   arithmetic to `-2147483641`, so `cdiv(seqlen * H, 16) = (t2 + 15) >> 4 = -134217727 < 0`.
   Consequently, `t3` (`ctaid.x < -134217727`) evaluates to `0` for **every** CTA and thread in the
   grid, every write guard (`W[0..4]`) evaluates to `0`, and no element of `o` or `softmax_lse` is
   ever written (`¬ summary.ElementsWritten (memSpec (𝕜 := ℝ))`).

2. **`not_read_event_lands_issue3138` (`FA3/#3138`, unpatched host `mha_combine`)**:
   `mha_combine` only checks `stride(-1) == 1` (`flash_api.cpp:1587, 1620`), allowing a sliced view
   with `Dv = 4, seqlen_q = 2, stride_O_partial[0] = 130` (`130 % 4 ≠ 0`). At `ctaid = ⟨0,0,0⟩`,
   `tid = 16` (`i = 1, h = 0, e = 0`), `reads[3]` (`site 157`, 16-byte `cp.async`) reads address
   `4096 + 130 * 4 = 4616` (`4616 % 16 = 8 ≠ 0`), refuting `ReadEventLands` on the unpatched host
   launch (explicitly documenting that `origin/main` subsequently added 16-byte alignment `holds`
   at `flash_fwd_combine_kernel.lean:155-160`).

3. **`not_launch_fits_issue3194` (`FA3/#3194`, unmodified `Pre` & `grid`)**:
   At `B = 65536`, `FlashAttnFwdCombine_spec.Pre` (`B ≤ 2^31 - 32`) holds and the host grid formula
   sets `gridDim.z = B = 65536`, which violates CUDA's `gridDim.z < 2^16 = 65536` limit
   (`¬ summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3194`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel (FlashAttnFwdCombine_spec)
open FA_3.FlashAttnFwdCombine.«9eb69f6733».Disproof (summary)

namespace FA_3.FlashAttnFwdCombine.«9eb69f6733».Disproof

/-! ## 1. Unconditional Counterexample for `FA3/#3192` (`¬ RunValAllStructuralUnder` on Unmodified `memSpec`) -/

private def paramList3192 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w32, .int 1⟩),           -- params.b = 1
  (8,   ⟨.w64, .int 4096⟩),        -- ptr_O_partial = 4096 (% 16 = 0)
  (16,  ⟨.w32, .int 2⟩),           -- shape_O_partial[0] = seqlen = 2
  (20,  ⟨.w32, .int 4⟩),           -- shape_O_partial[1] = Dv = 4 (% 4 = 0)
  (24,  ⟨.w32, .int 2⟩),           -- shape_O_partial[2] = numSplits = 2
  (28,  ⟨.w32, .int 1073741820⟩),  -- shape_O_partial[3] = H = 1073741820
  (32,  ⟨.w32, .int 1⟩),           -- shape_O_partial[4] = B = 1
  (40,  ⟨.w64, .int 0⟩),           -- stride_O_partial[0] = 0 (% 4 = 0)
  (48,  ⟨.w64, .int 0⟩),           -- stride_O_partial[2] = 0 (% 4 = 0)
  (56,  ⟨.w64, .int 0⟩),           -- stride_O_partial[3] = 0 (% 4 = 0)
  (64,  ⟨.w64, .int 0⟩),           -- stride_O_partial[4] = 0 (% 4 = 0)
  (72,  ⟨.w64, .int 8192⟩),        -- ptr_LSE_partial = 8192
  (80,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[0] = seqlen = 2
  (84,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[1] = numSplits = 2
  (88,  ⟨.w32, .int 1073741820⟩),  -- shape_LSE_partial[2] = H = 1073741820
  (92,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[3] = B = 1
  (96,  ⟨.w64, .int 0⟩),           -- stride_LSE_partial[1] = 0
  (104, ⟨.w64, .int 0⟩),           -- stride_LSE_partial[2] = 0
  (112, ⟨.w64, .int 0⟩),           -- stride_LSE_partial[3] = 0
  (120, ⟨.w64, .int 12288⟩),       -- ptr_O = 12288 (% 16 = 0)
  (128, ⟨.w64, .int 0⟩),           -- stride_O[0] = 0 (% 4 = 0)
  (136, ⟨.w64, .int 0⟩),           -- stride_O[2] = 0 (% 4 = 0)
  (144, ⟨.w64, .int 0⟩),           -- stride_O[3] = 0 (% 4 = 0)
  (152, ⟨.w64, .int 16384⟩),       -- ptr_LSE = 16384
  (160, ⟨.w64, .int 0⟩),           -- stride_LSE[1] = 0
  (168, ⟨.w64, .int 0⟩),           -- stride_LSE[2] = 0
  (176, ⟨.w32, .int 2⟩),           -- seqlen_divmod.divisor = 2
  (180, ⟨.w32, .int 2147483648⟩),  -- seqlen_divmod.multiplier = (2^32 + 1) / 2
  (184, ⟨.w32, .int 0⟩),           -- seqlen_divmod.shift_right = 0
  (188, ⟨.w32, .int 1073741820⟩),  -- head_divmod.divisor
  (192, ⟨.w32, .int 2147483648⟩),  -- head_divmod.multiplier
  (196, ⟨.w32, .int 29⟩),          -- head_divmod.shift_right
  (200, ⟨.w64, .int 0⟩),           -- cu_seqlens = 0
  (208, ⟨.w64, .int 0⟩),           -- seqused = 0
  (216, ⟨.w64, .int 0⟩),           -- num_splits_dynamic_ptr = 0
  (224, ⟨.w64, .int 0⟩),           -- varlen_batch_idx_ptr = 0
  (232, ⟨.w64, .int 0⟩)            -- semaphore_to_reset = 0
]

private def paramMem3192 : Mem ℝ := writeParams paramList3192

private theorem rd_paramMem3192 (a : Addr) :
    paramMem3192.rd a = paramList3192.lookup a :=
  rd_writeParams_lookup paramList3192 a

private def L3192 : Launch ℝ := {
  param := paramMem3192
  nctaid := ⟨134217728, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private def memCells3192 : List (Addr × Cell ℝ) := [
  (4096,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (4100,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (4104,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (4108,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (8192,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (8196,  ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (12288, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (12292, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (12296, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (12300, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (16384, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (16388, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩)
]

private noncomputable def M3192 : Mem ℝ := writeParams memCells3192

private theorem rd_M3192 (a : Addr) :
    M3192.rd a = memCells3192.lookup a :=
  rd_writeParams_lookup memCells3192 a

private theorem memIntFits_M3192 : MemIntFits M3192 :=
  memIntFits_of_rd_num M3192 (by
    intro b c h
    rw [rd_M3192] at h
    simp only [memCells3192, List.lookup] at h
    repeat (split at h; · cases h; exact ⟨_, _, rfl⟩)
    cases h)

private theorem launchFits_L3192 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3192 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Or.inl (paramFits_of_rd_int ((rd_paramMem3192 _).trans rfl) (by decide) (by decide))

private def sz3192 : Sizes :=
  { B := 1, H := 1073741820, Dv := 4, seqlen_q := fun _ => 2, numSplits := fun _ => 2 }

private def s3192 : (memSpec (𝕜 := ℝ)).State sz3192 :=
  { o := fun _ _ _ _ => (0 : ℝ), softmax_lse := fun _ _ _ => ((0 : ℝ) : WithBot ℝ) }

private def i3192 : (memSpec (𝕜 := ℝ)).In sz3192 :=
  { oaccum := fun _ _ _ _ _ => (0 : ℝ), softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ) }

set_option maxHeartbeats 16000000 in
private theorem pre_3192 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3192) params binding L3192).pre s3192 i3192 M3192 := by
  have i0   := (intAt?_of_rd_int ((rd_paramMem3192 0).trans rfl)).2
  have i8   := (intAt?_of_rd_int ((rd_paramMem3192 8).trans rfl)).2
  have i16  := (intAt?_of_rd_int ((rd_paramMem3192 16).trans rfl)).2
  have i20  := (intAt?_of_rd_int ((rd_paramMem3192 20).trans rfl)).2
  have i24  := (intAt?_of_rd_int ((rd_paramMem3192 24).trans rfl)).2
  have i28  := (intAt?_of_rd_int ((rd_paramMem3192 28).trans rfl)).2
  have i32  := (intAt?_of_rd_int ((rd_paramMem3192 32).trans rfl)).2
  have i40  := (intAt?_of_rd_int ((rd_paramMem3192 40).trans rfl)).2
  have i48  := (intAt?_of_rd_int ((rd_paramMem3192 48).trans rfl)).2
  have i56  := (intAt?_of_rd_int ((rd_paramMem3192 56).trans rfl)).2
  have i64  := (intAt?_of_rd_int ((rd_paramMem3192 64).trans rfl)).2
  have i72  := (intAt?_of_rd_int ((rd_paramMem3192 72).trans rfl)).2
  have i80  := (intAt?_of_rd_int ((rd_paramMem3192 80).trans rfl)).2
  have i84  := (intAt?_of_rd_int ((rd_paramMem3192 84).trans rfl)).2
  have i88  := (intAt?_of_rd_int ((rd_paramMem3192 88).trans rfl)).2
  have i92  := (intAt?_of_rd_int ((rd_paramMem3192 92).trans rfl)).2
  have i96  := (intAt?_of_rd_int ((rd_paramMem3192 96).trans rfl)).2
  have i104 := (intAt?_of_rd_int ((rd_paramMem3192 104).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3192 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3192 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3192 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3192 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3192 144).trans rfl)).2
  have i152 := (intAt?_of_rd_int ((rd_paramMem3192 152).trans rfl)).2
  have i160 := (intAt?_of_rd_int ((rd_paramMem3192 160).trans rfl)).2
  have i168 := (intAt?_of_rd_int ((rd_paramMem3192 168).trans rfl)).2
  have i176 := (intAt?_of_rd_int ((rd_paramMem3192 176).trans rfl)).2
  have i180 := (intAt?_of_rd_int ((rd_paramMem3192 180).trans rfl)).2
  have i184 := (intAt?_of_rd_int ((rd_paramMem3192 184).trans rfl)).2
  have i200 := (intAt?_of_rd_int ((rd_paramMem3192 200).trans rfl)).2
  have i208 := (intAt?_of_rd_int ((rd_paramMem3192 208).trans rfl)).2
  have i216 := (intAt?_of_rd_int ((rd_paramMem3192 216).trans rfl)).2
  have i224 := (intAt?_of_rd_int ((rd_paramMem3192 224).trans rfl)).2
  have i232 := (intAt?_of_rd_int ((rd_paramMem3192 232).trans rfl)).2
  have deref_fp32 : ∀ {e : Layout.Expr} {p : ℤ},
      eval binding params L3192 M3192 e = some (.pointer p (.float .fp32)) →
      (p = 4096 ∨ p = 4100 ∨ p = 4104 ∨ p = 4108 ∨ p = 8192 ∨ p = 8196 ∨
       p = 12288 ∨ p = 12292 ∨ p = 12296 ∨ p = 12300 ∨ p = 16384 ∨ p = 16388) →
      SrcValue.Same (M3192[eval binding params L3192 M3192 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p hev hp
    change SrcValue.Same (deref M3192 (eval binding params L3192 M3192 e)) _
    rw [hev]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
        Numerics.FloatFormat.fp32, SrcType.decode, SrcValue.Same, Option.bind_some, ↓reduceIte]
      rw [load_of_rd_some (by rw [rd_M3192]; rfl)]
      rfl
  have hs_sd1 : "params.seqlen_divmod" ++ ".divisor" = "params.seqlen_divmod.divisor" := rfl
  have hs_sd2 : "params.seqlen_divmod" ++ ".multiplier" = "params.seqlen_divmod.multiplier" := rfl
  have hs_sd3 : "params.seqlen_divmod" ++ ".shift_right" = "params.seqlen_divmod.shift_right" := rfl
  have ht_sop0 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 0)).toString = "params.stride_O_partial[0]" := rfl
  have ht_sop2 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 2)).toString = "params.stride_O_partial[2]" := rfl
  have ht_sop3 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 3)).toString = "params.stride_O_partial[3]" := rfl
  have ht_sop4 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 4)).toString = "params.stride_O_partial[4]" := rfl
  have ht_slp1 : ((Layout.Expr.var "params.stride_LSE_partial").get (Layout.Expr.lit 1)).toString = "params.stride_LSE_partial[1]" := rfl
  have ht_slp2 : ((Layout.Expr.var "params.stride_LSE_partial").get (Layout.Expr.lit 2)).toString = "params.stride_LSE_partial[2]" := rfl
  have ht_slp3 : ((Layout.Expr.var "params.stride_LSE_partial").get (Layout.Expr.lit 3)).toString = "params.stride_LSE_partial[3]" := rfl
  have ht_so0  : ((Layout.Expr.var "params.stride_O").get (Layout.Expr.lit 0)).toString = "params.stride_O[0]" := rfl
  have ht_so2  : ((Layout.Expr.var "params.stride_O").get (Layout.Expr.lit 2)).toString = "params.stride_O[2]" := rfl
  have ht_so3  : ((Layout.Expr.var "params.stride_O").get (Layout.Expr.lit 3)).toString = "params.stride_O[3]" := rfl
  have ht_sl1  : ((Layout.Expr.var "params.stride_LSE").get (Layout.Expr.lit 1)).toString = "params.stride_LSE[1]" := rfl
  have ht_sl2  : ((Layout.Expr.var "params.stride_LSE").get (Layout.Expr.lit 2)).toString = "params.stride_LSE[2]" := rfl
  have ht_sho1 : ((Layout.Expr.var "params.shape_O_partial").get (Layout.Expr.lit 1)).toString = "params.shape_O_partial[1]" := rfl
  have ht_shl0 : ((Layout.Expr.var "params.shape_LSE_partial").get (Layout.Expr.lit 0)).toString = "params.shape_LSE_partial[0]" := rfl
  have ht_shl1 : ((Layout.Expr.var "params.shape_LSE_partial").get (Layout.Expr.lit 1)).toString = "params.shape_LSE_partial[1]" := rfl
  have ht_shl2 : ((Layout.Expr.var "params.shape_LSE_partial").get (Layout.Expr.lit 2)).toString = "params.shape_LSE_partial[2]" := rfl
  have hb_sop0 : binding "params.stride_O_partial[0]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 40 (.int .w64 true)) := rfl
  have hb_sop2 : binding "params.stride_O_partial[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 48 (.int .w64 true)) := rfl
  have hb_sop3 : binding "params.stride_O_partial[3]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 56 (.int .w64 true)) := rfl
  have hb_sop4 : binding "params.stride_O_partial[4]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 64 (.int .w64 true)) := rfl
  have hb_slp1 : binding "params.stride_LSE_partial[1]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 96 (.int .w64 true)) := rfl
  have hb_slp2 : binding "params.stride_LSE_partial[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 104 (.int .w64 true)) := rfl
  have hb_slp3 : binding "params.stride_LSE_partial[3]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 112 (.int .w64 true)) := rfl
  have hb_so0  : binding "params.stride_O[0]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 128 (.int .w64 true)) := rfl
  have hb_so2  : binding "params.stride_O[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 136 (.int .w64 true)) := rfl
  have hb_so3  : binding "params.stride_O[3]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 144 (.int .w64 true)) := rfl
  have hb_sl1  : binding "params.stride_LSE[1]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 160 (.int .w64 true)) := rfl
  have hb_sl2  : binding "params.stride_LSE[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 168 (.int .w64 true)) := rfl
  have hb_sho1 : binding "params.shape_O_partial[1]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 20 (.int .w32 true)) := rfl
  have hb_shl0 : binding "params.shape_LSE_partial[0]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 80 (.int .w32 true)) := rfl
  have hb_shl1 : binding "params.shape_LSE_partial[1]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 84 (.int .w32 true)) := rfl
  have hb_shl2 : binding "params.shape_LSE_partial[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 88 (.int .w32 true)) := rfl
  have hLp : L3192.param = paramMem3192 := rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnFwdCombine_spec,
    Spec.Lowering.lower, sz3192, s3192, i3192]
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, fun _ _ _ _ _ => by unfold sigmaRange; norm_num, fun _ _ _ _ x hx => ?_⟩
    have hx0 : x = 0 := (WithBot.coe_inj.mp hx).symm
    subst hx0; unfold sigmaRange; constructor <;> norm_num
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 0: input.oaccum
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e_v, he_lt⟩, ⟨⟩⟩
      change e_v < 4 at he_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have he_cases : e_v = 0 ∨ e_v = 1 ∨ e_v = 2 ∨ e_v = 3 := by omega
      rcases he_cases with rfl | rfl | rfl | rfl <;>
        exact deref_fp32
          (by lowered_simp [↓ht_sop0, ↓ht_sop2, ↓ht_sop3, ↓ht_sop4, hb_sop0, hb_sop2, hb_sop3, hb_sop4,
                Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits,
                i8, i40, i48, i56, i64, i200, i224])
          (by omega)
    · -- 1: input.softmax_lseaccum
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_fp32
        (by lowered_simp [↓ht_slp1, ↓ht_slp2, ↓ht_slp3, hb_slp1, hb_slp2, hb_slp3,
              Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits,
              i72, i96, i104, i112, i200, i224])
        (by omega)
    · -- 2: seqlen_q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨⟩⟩
      lowered_simp [↓ht_shl0, hb_shl0, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp,
        signedBits, i80, i200, i208, i224]
    · -- 3: numSplits
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨⟩⟩
      lowered_simp [↓ht_shl1, hb_shl1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp,
        signedBits, i84, i216]
    · -- 4: B
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i0]
    · -- 5: H
      lowered_simp [↓ht_shl2, hb_shl2, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i88]
    · -- 6: Dv
      lowered_simp [↓ht_sho1, hb_sho1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i20]
    · -- 7: Dv % 4 = 0
      lowered_simp [↓ht_sho1, hb_sho1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i20]
      decide
    · -- 8: O_partial 16B alignment
      lowered_simp [↓ht_sop0, ↓ht_sop2, ↓ht_sop3, ↓ht_sop4, hb_sop0, hb_sop2, hb_sop3, hb_sop4,
        Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i8, i40, i48, i56, i64]
      decide
    · -- 9: O 16B alignment
      lowered_simp [↓ht_so0, ↓ht_so2, ↓ht_so3, hb_so0, hb_so2, hb_so3,
        Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i120, i128, i136, i144]
      decide
    · -- 10: numSplits ≤ kMaxSplits
      lowered_simp [↓ht_shl1, hb_shl1, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i84]
    · -- 11: num_splits_dynamic_ptr
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i216]
    · -- 12: Varlen ↔ cu_seqlens ∨ seqused
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i200, i208]
    · -- 13: Varlen → cu_seqlens ≠ 0
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp]
    · -- 14: cu_seqlens align
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i200]
    · -- 15: seqused align
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i208]
    · -- 16: num_splits_dynamic_ptr align
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i216]
    · -- 17: varlen_batch_idx_ptr align
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i224]
    · -- 18: cu_seqlens / seqused bounds
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i200, i208]
    · -- 19: seqused ≤ cu_seqlens diff
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i200, i208]
    · -- 20: cu_seqlens ≤ total_q
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i200]
    · -- 21: varlen_batch_idx_ptr in range
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i224]
    · -- 22: varlen_batch_idx_ptr injective
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i224]
    · -- 23: semaphore_to_reset = 0
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i232]
    · -- 24: seqlen_divmod.divisor = shape_LSE_partial[0]
      lowered_simp [↓ht_shl0, hb_shl0, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i80, i176]
    · -- 25: fastDivmod seqlen_divmod
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits,
        Layout.Expr.fastDivmod, hs_sd1, hs_sd2, hs_sd3, i176, i180, i184]
      decide
    · -- 26: seqlen * H < 2^31
      lowered_simp [↓ht_shl0, ↓ht_shl2, hb_shl0, hb_shl2, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits, i80, i88]
    · -- 27: scheduler_params (Varlen = 0)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp]
    · -- 28: Varlen algo = 0 grid bound
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp]
    · -- 29: grid
      have hLn : L3192.nctaid = ⟨134217728, 1, 1⟩ := rfl
      lowered_simp [↓ht_sho1, ↓ht_shl0, ↓ht_shl2, hb_sho1, hb_shl0, hb_shl2,
        Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, hLn, signedBits, i0, i20, i80, i88]
      decide
    · -- 30: block
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3192]
    · -- 31: state.o
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e_v, he_lt⟩, ⟨⟩⟩
      change e_v < 4 at he_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have he_cases : e_v = 0 ∨ e_v = 1 ∨ e_v = 2 ∨ e_v = 3 := by omega
      rcases he_cases with rfl | rfl | rfl | rfl <;>
        exact deref_fp32
          (by lowered_simp [↓ht_so0, ↓ht_so2, ↓ht_so3, hb_so0, hb_so2, hb_so3,
                Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp, signedBits,
                i120, i128, i136, i144, i200, i224])
          (by omega)
    · -- 32: state.softmax_lse
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_fp32
        (by lowered_simp [↓ht_sl1, ↓ht_sl2, hb_sl1, hb_sl2, Option.isSome_some, ↓reduceSrcVarFast, ↓reduceBindingIsSome,
              srcVarFromOpt, params, hLp, signedBits, i152, i160, i168, i200, i224])
        (by omega)

private def rv3192 : RunVal ℝ := {}

/-- Under `L3192`, `t3` evaluates to `0` for EVERY valid CTA `cid` in the grid, because
`t2 = add.s32(mul.lo.s32(8, 268435455), 15)` wraps to `-2147483641` and `(t2 + 15) >> 4 = -134217727 < 0`,
while `0 ≤ cid.x < 134217728 < 2^31`. -/
private theorem evalRunVal_t3_zero_3192 (cid : Dim3) (t : Nat) (hcx : cid.x < 134217728) :
    evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t3 = some (.int 0) := by
  have hp88 : withRunVal rv3192 (threadEnv L3192 cid t) (Var.param 88 Width.w32) = some (.int 1073741820) :=
    load_of_rd_some ((rd_paramMem3192 88).trans rfl)
  have hp80 : withRunVal rv3192 (threadEnv L3192 cid t) (Var.param 80 Width.w32) = some (.int 2) :=
    load_of_rd_some ((rd_paramMem3192 80).trans rfl)
  have ht2 : evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t2 = some (.int 2147483655) := by
    simp [t2, t1, evalRunVal, hp88, hp80,
      Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have hbound : evalRunVal rv3192 (threadEnv L3192 cid t) M3192
      (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2)
          (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
            (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 31))
            (SymTerm.const 28)))
        (SymTerm.const 4)) = some (.int 4160749569) := by
    simp only [evalRunVal, ht2, Bind.bind, Option.bind_some]
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have hge : toSigned .w32 (cid.x : ℤ) ≥ toSigned .w32 4160749569 := by
    simp only [toSigned, Width.bits]
    omega
  have hcmp : evalRunVal rv3192 (threadEnv L3192 cid t) M3192
      (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 })
        (SymTerm.var (Var.sreg SReg.ctaidX))
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2)
            (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
              (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 31))
              (SymTerm.const 28)))
          (SymTerm.const 4))) = some (.int 1) := by
    change (do
      let va ← withRunVal rv3192 (threadEnv L3192 cid t) (Var.sreg SReg.ctaidX)
      let vb ← evalRunVal rv3192 (threadEnv L3192 cid t) M3192
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2)
            (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
              (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 31))
              (SymTerm.const 28)))
          (SymTerm.const 4))
      Fn2.evalVal (withRunVal rv3192 (threadEnv L3192 cid t)) M3192
        (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) va vb) = some (.int 1)
    rw [hbound]
    simp [withRunVal, threadEnv, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, ITy.read, Val.bits?, hge]
  change (do
    let v ← evalRunVal rv3192 (threadEnv L3192 cid t) M3192
      (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 })
        (SymTerm.var (Var.sreg SReg.ctaidX))
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2)
            (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
              (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 31))
              (SymTerm.const 28)))
          (SymTerm.const 4)))
    Fn1.evalVal M3192 Fn1.pnot v) = some (.int 0)
  rw [hcmp]; rfl

private theorem evalRunVal_t10_zero_3192 (cid : Dim3) (t : Nat)
    (hcx : cid.x < 134217728) (hcz : cid.z < 1) :
    evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t10 = some (.int 0) := by
  have hcz0 : cid.z = 0 := by omega
  have hp0 : withRunVal rv3192 (threadEnv L3192 cid t) (Var.param 0 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMem3192 0).trans rfl)
  have ht0 : evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t0 = some (.int 1) := by
    rw [t0]
    simp only [evalRunVal, hp0, Bind.bind, Option.bind_some]
    simp [withRunVal, threadEnv, hcz0, Fn1.evalVal, Fn2.evalVal, Fn1.isData, Fn2.isData,
      Fn1.eval, Fn2.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have ht3 := evalRunVal_t3_zero_3192 cid t hcx
  have ht4 : evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t4 = some (.int 0) := by
    rw [t4]; dsimp only [evalRunVal]; rw [ht0, ht3]; rfl
  rw [t10]; dsimp only [evalRunVal]; rw [ht4]; rfl

private theorem cutValSatisfiesRV_3192 :
    summary.CutValSatisfiesRV L3192 M3192 rv3192 := by
  intro f hf cid t hgrid
  have hcx : cid.x < 134217728 := hgrid.1
  have hcz : cid.z < 1 := hgrid.2.2.1
  have ht10 := evalRunVal_t10_zero_3192 cid t hcx hcz
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · -- 0 ≤ t92 ∧ t92 < 2^32 (t92 = rv3192.cuts 313 ... = 0)
    have h92 : evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t92 = some (.int 0) := by
      simp [t92, t91, evalRunVal, withRunVal, threadEnv,
        Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Val.bits?, rv3192, zeroCutVal]
    dsimp only [HoldsInRV, evalRunVal]
    simp only [h92, Bind.bind, Option.bind_some]
    rfl
  · -- (¬ t10) ∨ ...  since t10 = 0, ¬ t10 = 1, and Kleene `pbin .or` short-circuits immediately!
    dsimp only [HoldsInRV, evalRunVal]
    rw [ht10]; rfl

set_option maxHeartbeats 16000000 in
/-- Formal disproof of unconditional `summary.RunValAllStructuralUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ _ => True)`
due to `FA3/#3192`: for `B = 1, H = 8, Dv = 4, seqlen_q = 268435455, numSplits = 2`,
`seqlen_q * H = 2147483640 < 2^31` satisfies the unmodified `FlashAttnFwdCombine_spec` precondition,
yet `t2 = seqlen_q * H + 15` overflows `int32` to `-2147483641`, making `t3 = 0` for every CTA so no
output element is written (`elements_written` fails). -/
theorem not_elements_written_issue3192 :
    ¬ summary.RunValAllStructuralUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ _ => True) := by
  intro hAll
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3192 := fun _ hd => nomatch hd
  have hEW1 := hAll.elements_written 1 rfl L3192 M3192 sz3192 s3192 i3192 rv3192 trivial
    launchFits_L3192 memIntFits_M3192 hS pre_3192 cutValSatisfiesRV_3192
    _ rfl _ rfl ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨⟩⟩
  obtain ⟨w, hw_mem, _, cid, t, iter, _, hgrid, hiter, hgd, _, _⟩ := hEW1
  have hcx : cid.x < 134217728 := hgrid.1
  have hcz : cid.z < 1 := hgrid.2.2.1
  have ht10 := evalRunVal_t10_zero_3192 cid t hcx hcz
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
  rcases hw_mem with rfl | rfl | rfl | rfl | rfl
  · -- W[0] (site 310): guard = t11 && ..., t11 = t10 && ...
    have hiter0 : iter = 0 := hiter
    subst hiter0
    have h11 : evalRunVal rv3192 (threadEnv L3192 cid t) M3192 t11 = some (.int 0) := by
      simp [t11, evalRunVal, ht10]
    simp [HoldsInRV, LoopSummary.envAt, evalRunVal, h11] at hgd
  all_goals
    -- W[1..4] (site 594): guard = t46 = t10 && t45
    have hiter0 : iter = 0 := hiter
    subst hiter0
    simp [HoldsInRV, LoopSummary.envAt, t46, evalRunVal, ht10] at hgd

/-! ## 2. Counterexample for `FA3/#3138` (Unpatched Host Misaligned 16-Byte `cp.async` Load `reads[3]`) -/

private def paramList3138 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w32, .int 1⟩),           -- B = 1
  (8,   ⟨.w64, .int 4096⟩),        -- ptr_O_partial = 4096
  (16,  ⟨.w32, .int 2⟩),           -- seqlen = 2
  (20,  ⟨.w32, .int 4⟩),           -- Dv = 4 (% 4 = 0)
  (24,  ⟨.w32, .int 2⟩),           -- numSplits = 2
  (28,  ⟨.w32, .int 1⟩),           -- H = 1
  (32,  ⟨.w32, .int 1⟩),           -- B = 1
  (40,  ⟨.w64, .int 130⟩),         -- stride_O_partial[0] = 130 (NOT divisible by 4! allowed by mha_combine)
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 8192⟩),
  (80,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[0] = 2
  (84,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[1] = 2
  (88,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[2] = 1
  (92,  ⟨.w32, .int 1⟩),
  (96,  ⟨.w64, .int 0⟩),
  (104, ⟨.w64, .int 0⟩),
  (112, ⟨.w64, .int 0⟩),
  (120, ⟨.w64, .int 12288⟩),
  (128, ⟨.w64, .int 4⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (152, ⟨.w64, .int 16384⟩),
  (160, ⟨.w64, .int 0⟩),
  (168, ⟨.w64, .int 0⟩),
  (176, ⟨.w32, .int 2⟩),           -- seqlen_divmod.divisor = 2
  (180, ⟨.w32, .int 2147483648⟩),  -- seqlen_divmod.multiplier
  (184, ⟨.w32, .int 0⟩),           -- seqlen_divmod.shift_right = 0
  (188, ⟨.w32, .int 1⟩),
  (192, ⟨.w32, .int 0⟩),
  (196, ⟨.w32, .int 0⟩),
  (200, ⟨.w64, .int 0⟩),
  (208, ⟨.w64, .int 0⟩),
  (216, ⟨.w64, .int 0⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 0⟩)
]

private def paramMem3138 : Mem ℝ := writeParams paramList3138

private theorem rd_paramMem3138 (a : Addr) :
    paramMem3138.rd a = paramList3138.lookup a :=
  rd_writeParams_lookup paramList3138 a

private def L3138 : Launch ℝ := {
  param := paramMem3138
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private def sz3138 : Sizes :=
  { B := 1, H := 1, Dv := 4, seqlen_q := fun _ => 2, numSplits := fun _ => 2 }

private def s3138 : (memSpec (𝕜 := ℝ)).State sz3138 :=
  { o := fun _ _ _ _ => (0 : ℝ), softmax_lse := fun _ _ _ => ((0 : ℝ) : WithBot ℝ) }

private def i3138 : (memSpec (𝕜 := ℝ)).In sz3138 :=
  { oaccum := fun _ _ _ _ _ => (0 : ℝ), softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ) }

private def env3138Params : List (Nat × Width × ℤ) := [
  (0,   .w32, 1),
  (8,   .w64, 4096),
  (20,  .w32, 4),
  (40,  .w64, 130),
  (56,  .w64, 0),
  (64,  .w64, 0),
  (80,  .w32, 2),
  (84,  .w32, 2),
  (88,  .w32, 1),
  (176, .w32, 2),
  (216, .w64, 0),
  (224, .w64, 0)
]

private theorem evalInt_3138 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 16 none env3138Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3138Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3138 _).trans rfl)))
    hev

set_option maxHeartbeats 8000000 in
/-- Formal disproof of `ReadEventLands` on `reads[3]` (`site 157`, 16-byte `cp.async`) for the
unpatched `mha_combine` host launch (`FA3/#3138`): with `Dv = 4, seqlen_q = 2, stride_O_partial[0] = 130`,
thread `tid = 16` (`i = 1, h = 0, e = 0`) issues a 16-byte load at address `4096 + 130 * 4 = 4616`,
which is misaligned (`4616 % 16 = 8 ≠ 0`). -/
theorem not_read_event_lands_issue3138 :
    ¬ summary.ReadEventLands (memSpec (𝕜 := ℝ)) L3138 Mem.empty sz3138 s3138 i3138 zeroCutVal
        (summary.reads[3]'(by decide)) := by
  intro hRL
  have hgrid : InGrid L3138 summary.ntid ⟨0, 0, 0⟩ 16 := by
    have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨-, hstep⟩ := hRL ⟨0, 0, 0⟩ 16 hgrid
  have hloop : (summary.reads[3]'(by decide)).loop = none := rfl
  have hgd_ev : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty
      (summary.reads[3]'(by decide)).guard = some 1 := evalInt_3138 rfl
  have hgd : HoldsIn (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty
      (summary.reads[3]'(by decide)).guard := by
    rw [holdsIn_iff_evalInt hgd_ev]
  obtain ⟨view, hv, f_layout, hfl, idx, hidx, start, hstart, hsp, hrun⟩ :=
    hstep 0 rfl (by rwa [hloop]) _ rfl
  rw [hloop] at hidx hstart
  have hidx_ev : (summary.reads[3]'(by decide)).lift =
      .elems { view := 0, indices := [t27, SymTerm.const 0, t32, t33, t54] } 4 := rfl
  have hidx_val : ({ view := 0, indices := [t27, SymTerm.const 0, t32, t33, t54] } : ViewElem).indicesAt
      (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty = some [0, 0, 0, 1, 0] := by
    have h0 : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty t27 = some 0 := evalInt_3138 rfl
    have h1 : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty (SymTerm.const 0) = some 0 := evalInt_3138 rfl
    have h2 : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty t32 = some 0 := evalInt_3138 rfl
    have h3 : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty t33 = some 1 := evalInt_3138 rfl
    have h4 : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty t54 = some 0 := evalInt_3138 rfl
    change [t27, SymTerm.const 0, t32, t33, t54].mapM _ = some [0, 0, 0, 1, 0]
    simp [h0, h1, h2, h3, h4]
  have had_ev : evalInt (cutIterEnv zeroCutVal L3138 ⟨0, 0, 0⟩ 16 none 0) Mem.empty
      (summary.reads[3]'(by decide)).addr = some 4616 := evalInt_3138 rfl
  rw [hidx_val, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, sz3138] at hv
  injection hv with hv_eq; subst hv_eq
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  have hrun0 := (hrun 0 hsp).2 ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨⟩⟩ rfl
  obtain ⟨p, target, w_t, hev_p, hw_t, hbytes, hp_eq, halign⟩ := hrun0
  have i8   := (intAt?_of_rd_int ((rd_paramMem3138 8).trans rfl)).2
  have i40  := (intAt?_of_rd_int ((rd_paramMem3138 40).trans rfl)).2
  have i48  := (intAt?_of_rd_int ((rd_paramMem3138 48).trans rfl)).2
  have i56  := (intAt?_of_rd_int ((rd_paramMem3138 56).trans rfl)).2
  have i64  := (intAt?_of_rd_int ((rd_paramMem3138 64).trans rfl)).2
  have i200 := (intAt?_of_rd_int ((rd_paramMem3138 200).trans rfl)).2
  have i224 := (intAt?_of_rd_int ((rd_paramMem3138 224).trans rfl)).2
  have ht_sop0 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 0)).toString = "params.stride_O_partial[0]" := rfl
  have ht_sop2 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 2)).toString = "params.stride_O_partial[2]" := rfl
  have ht_sop3 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 3)).toString = "params.stride_O_partial[3]" := rfl
  have ht_sop4 : ((Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 4)).toString = "params.stride_O_partial[4]" := rfl
  have hb_sop0 : binding "params.stride_O_partial[0]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 40 (.int .w64 true)) := rfl
  have hb_sop2 : binding "params.stride_O_partial[2]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 48 (.int .w64 true)) := rfl
  have hb_sop3 : binding "params.stride_O_partial[3]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 56 (.int .w64 true)) := rfl
  have hb_sop4 : binding "params.stride_O_partial[4]" = some (.param "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0" 64 (.int .w64 true)) := rfl
  have hLp3138 : L3138.param = paramMem3138 := rfl
  have hev_p' : eval binding params L3138 Mem.empty
      (Layout.Expr.var "params.ptr_O_partial" +
       (Layout.Expr.lit 0 * (Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 2) +
        ((Layout.Expr.var "Varlen").ite
          ((Layout.Expr.var "params.cu_seqlens").ite
            ((Layout.Expr.var "params.cu_seqlens").get
              ((Layout.Expr.var "params.varlen_batch_idx_ptr").ite
                ((Layout.Expr.var "params.varlen_batch_idx_ptr").get (Layout.Expr.lit 0))
                (Layout.Expr.lit 0)) *
             (Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 0))
            (Layout.Expr.lit 0))
          ((Layout.Expr.var "params.varlen_batch_idx_ptr").ite
            ((Layout.Expr.var "params.varlen_batch_idx_ptr").get (Layout.Expr.lit 0))
            (Layout.Expr.lit 0) *
           (Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 4))) +
        Layout.Expr.lit 1 * (Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 0) +
        Layout.Expr.lit 0 * (Layout.Expr.var "params.stride_O_partial").get (Layout.Expr.lit 3) +
        Layout.Expr.lit 0)) = some (.pointer p target) := hev_p
  lowered_simp [↓ht_sop0, ↓ht_sop2, ↓ht_sop3, ↓ht_sop4, hb_sop0, hb_sop2, hb_sop3, hb_sop4,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hLp3138, signedBits,
    i8, i40, i48, i56, i64, i200, i224] at hev_p'
  injection hev_p' with hpt; injection hpt with hp_eq2 ht_eq
  subst hp_eq2; subst ht_eq
  rcases halign with hspan1 | ⟨hmod, _⟩
  · cases hspan1
  · simp [summary] at hmod

/-! ## 3. Counterexample for `FA3/#3194` (`B = 65536` Violates CUDA `gridDim.z < 2^16` Limit) -/

private def L3194 : Launch ℝ := {
  param := paramMem3138
  nctaid := ⟨1, 1, 65536⟩
  ntid := some ⟨256, 1, 1⟩
}

/-- Formal disproof of `LaunchFits` for `FA3/#3194`: `B = 65536` satisfies `FlashAttnFwdCombine_spec.Pre`
(`65536 ≤ 2^31 - 32`), yet placing `B` in `gridDim.z` exceeds CUDA's 16-bit `gridDim.z < 2^16` bound. -/
theorem not_launch_fits_issue3194 :
    65536 ≤ 2 ^ 31 - 32 ∧ ¬ summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3194 := by
  refine ⟨by decide, fun hLF => ?_⟩
  have hz : L3194.nctaid.z < 2 ^ 16 := hLF.2.2.2.2.1
  change 65536 < 2 ^ 16 at hz
  omega

/-! ## 4. Counterexample for `FA3/unfiled/combine_num_splits_one_uninitialized` (`num_splits == 1`, `num_splits_dynamic_ptr == 0`) -/

private def paramListNS1 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w32, .int 1⟩),           -- B = 1
  (8,   ⟨.w64, .int 4096⟩),        -- ptr_O_partial = 4096
  (16,  ⟨.w32, .int 1⟩),           -- seqlen = 1
  (20,  ⟨.w32, .int 4⟩),           -- Dv = 4
  (24,  ⟨.w32, .int 1⟩),           -- numSplits = 1 (standalone mha_combine)
  (28,  ⟨.w32, .int 1⟩),           -- H = 1
  (32,  ⟨.w32, .int 1⟩),           -- B = 1
  (40,  ⟨.w64, .int 4⟩),
  (48,  ⟨.w64, .int 4⟩),
  (56,  ⟨.w64, .int 4⟩),
  (64,  ⟨.w64, .int 4⟩),
  (72,  ⟨.w64, .int 8192⟩),
  (80,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[0] = 1
  (84,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[1] = numSplits = 1
  (88,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[2] = H = 1
  (92,  ⟨.w32, .int 1⟩),
  (96,  ⟨.w64, .int 1⟩),
  (104, ⟨.w64, .int 1⟩),
  (112, ⟨.w64, .int 1⟩),
  (120, ⟨.w64, .int 12288⟩),
  (128, ⟨.w64, .int 4⟩),
  (136, ⟨.w64, .int 4⟩),
  (144, ⟨.w64, .int 4⟩),
  (152, ⟨.w64, .int 16384⟩),
  (160, ⟨.w64, .int 1⟩),
  (168, ⟨.w64, .int 1⟩),
  (176, ⟨.w32, .int 1⟩),           -- seqlen_divmod.divisor = 1
  (180, ⟨.w32, .int 0⟩),
  (184, ⟨.w32, .int 0⟩),
  (188, ⟨.w32, .int 1⟩),
  (192, ⟨.w32, .int 0⟩),
  (196, ⟨.w32, .int 0⟩),
  (200, ⟨.w64, .int 0⟩),           -- cu_seqlens = nullptr
  (208, ⟨.w64, .int 0⟩),           -- seqused = nullptr
  (216, ⟨.w64, .int 0⟩),           -- num_splits_dynamic_ptr = nullptr (standalone mha_combine!)
  (224, ⟨.w64, .int 0⟩),           -- varlen_batch_idx_ptr = nullptr
  (232, ⟨.w64, .int 0⟩)            -- semaphore_to_reset = nullptr
]

private def paramMemNS1 : Mem ℝ := writeParams paramListNS1

private theorem rd_paramMemNS1 (a : Addr) :
    paramMemNS1.rd a = paramListNS1.lookup a :=
  rd_writeParams_lookup paramListNS1 a

private def L_NS1 : Launch ℝ := {
  param := paramMemNS1
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨256, 1, 1⟩
}

private theorem launchFits_L_NS1 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_NS1 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Or.inl (paramFits_of_rd_int ((rd_paramMemNS1 _).trans rfl) (by decide) (by decide))

private theorem evalRunVal_t10_zero_NS1 (rv : RunVal ℝ) (M : Mem ℝ) (cid : Dim3) (t : Nat)
    (hcx : cid.x < 1) (hcz : cid.z < 1) :
    evalRunVal rv (threadEnv L_NS1 cid t) M t10 = some (.int 0) := by
  have hcx0 : cid.x = 0 := by omega
  have hcz0 : cid.z = 0 := by omega
  have hp0 : withRunVal rv (threadEnv L_NS1 cid t) (Var.param 0 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMemNS1 0).trans rfl)
  have hp80 : withRunVal rv (threadEnv L_NS1 cid t) (Var.param 80 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMemNS1 80).trans rfl)
  have hp88 : withRunVal rv (threadEnv L_NS1 cid t) (Var.param 88 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMemNS1 88).trans rfl)
  have hp216 : withRunVal rv (threadEnv L_NS1 cid t) (Var.param 216 Width.w64) = some (.int 0) :=
    load_of_rd_some ((rd_paramMemNS1 216).trans rfl)
  have hp84 : withRunVal rv (threadEnv L_NS1 cid t) (Var.param 84 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMemNS1 84).trans rfl)
  have ht0 : evalRunVal rv (threadEnv L_NS1 cid t) M t0 = some (.int 1) := by
    rw [t0]; simp only [evalRunVal, hp0, Bind.bind, Option.bind_some]
    simp [withRunVal, threadEnv, hcz0, Fn1.evalVal, Fn2.evalVal, Fn1.isData, Fn2.isData,
      Fn1.eval, Fn2.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have ht2 : evalRunVal rv (threadEnv L_NS1 cid t) M t2 = some (.int 16) := by
    simp [t2, t1, evalRunVal, hp80, hp88,
      Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have ht3 : evalRunVal rv (threadEnv L_NS1 cid t) M t3 = some (.int 1) := by
    rw [t3]; dsimp only [evalRunVal]
    simp only [ht2, Bind.bind, Option.bind_some]
    simp [withRunVal, threadEnv, hcx0, Fn1.evalVal, Fn2.evalVal, Fn1.isData, Fn2.isData,
      Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have ht4 : evalRunVal rv (threadEnv L_NS1 cid t) M t4 = some (.int 1) := by
    rw [t4]; dsimp only [evalRunVal]; rw [ht0, ht3]; rfl
  have ht5 : evalRunVal rv (threadEnv L_NS1 cid t) M t5 = some (.int 1) := by
    simp [t5, evalRunVal, hp216, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  have ht8 : evalRunVal rv (threadEnv L_NS1 cid t) M t8 = some (.int 1) := by
    rw [t8]; dsimp only [evalRunVal]
    rw [ht5]; simp only [Bind.bind, Option.bind_some, hp84]
    rfl
  have ht9 : evalRunVal rv (threadEnv L_NS1 cid t) M t9 = some (.int 0) := by
    rw [t9]; dsimp only [evalRunVal]
    rw [ht8]
    simp [Fn1.evalVal, Fn2.evalVal, Fn1.isData, Fn2.isData, Fn1.eval, Fn2.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
  rw [t10]; dsimp only [evalRunVal]
  rw [ht4, ht9]; rfl

/-- Formal disproof for `FA3/unfiled/combine_num_splits_one_uninitialized`:
In standalone `mha_combine` (`num_splits_dynamic_ptr = nullptr`, `num_splits = 1`),
`L_NS1` satisfies `LaunchFits`, yet `t9 = ¬(num_splits < 2)` evaluates to `0` and therefore
`t10 = 0` for **every** CTA, thread, initial memory `M`, and `RunVal`. Consequently, **not a
single write event** (`W[0..4]`) in `summary.writes` can fire — leaving caller-allocated
`out` and `softmax_lse` completely uninitialized. -/
theorem not_writes_combine_num_splits_one :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_NS1 ∧
    ∀ (rv : RunVal ℝ) (M : Mem ℝ) (w : WriteEventSummary), w ∈ summary.writes →
      ∀ (cid : Dim3) (t : Nat) (iter : ℕ),
        InGrid L_NS1 summary.ntid cid t →
        ¬ HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L_NS1 cid t) iter) M w.guard := by
  refine ⟨launchFits_L_NS1, ?_⟩
  intro rv M w hw cid t iter hgrid hgd
  have ht10 := evalRunVal_t10_zero_NS1 rv M cid t hgrid.1 hgrid.2.2.1
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have h11 : evalRunVal rv (threadEnv L_NS1 cid t) M t11 = some (.int 0) := by
      simp [t11, evalRunVal, ht10]
    simp [HoldsInRV, LoopSummary.envAt, evalRunVal, h11] at hgd
  all_goals
    simp [HoldsInRV, LoopSummary.envAt, t46, evalRunVal, ht10] at hgd

#print axioms not_elements_written_issue3192
#print axioms not_read_event_lands_issue3138
#print axioms not_launch_fits_issue3194
#print axioms not_writes_combine_num_splits_one

end FA_3.FlashAttnFwdCombine.«9eb69f6733».Disproof
