import FA2.flash_fwd_splitkv_kernel.sm90_48a997bdd5.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproofs (`FA2/#3096` & `FA2/#3004`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproofs of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` for
`flash_fwd_splitkv_kernel` (`48a997bdd5`, `Split = 0`, `Append_KV = 0`, `Is_even_K = 1`,
`Is_even_MN = 0`):

1. **`not_writes_land_issue3096` (`FA2/#3096`)**:
   For `B = 2, Hk = 32768, G = 1, D = 128, seqlen_q = 65536, Cap = 128, Nsplit = 1`, CTA
   `⟨0, 1, 0⟩`, `tid = 0` writes in-bounds `softmax_lse[0, 1, 0, 0]` (`W[0]`, PTX site 3119).
   The kernel computes `(bidb * h + bidh) * seqlen_q` in 32-bit `mul.lo.s32` (`32768 * 65536 = 2^31`)
   and sign-extends via `cvt.s64.s32` to `-2^31`, storing at `softmax_lse_ptr - 8 GiB`
   (`18446744065119649792`) instead of `softmax_lse_ptr + 8 GiB` (`8589967360`).

2. **`not_writes_land_issue3004` (`FA2/#3004`)**:
   For `B = 2, Hk = 2, G = 1, D = 128, seqlen_q = [1, 1], total_q = 2, Cap = 256, Nsplit = 1`
   with `unpadded_lse = 1`, `cu_seqlens_q = [0, 1, 2]`, `cu_seqlens_k = [0, 0, 0]`,
   `is_seqlens_k_cumulative = 1`, and paged KV (`block_table = [0, 0]`, `page_block_size = 256`),
   `seqlen_k = 0` triggers the early-return store path (`W[34]`, PTX site 217). Because the early
   return ignores `unpadded_lse` and indexes `(bidb * h + bidh) * seqlen_q`, CTA `⟨0, 1, 0⟩`,
   `tid = 0` writes out-of-bounds index `[0, 2, 0, 0]` at `softmax_lse_ptr + 8` instead of
   `softmax_lse_ptr + 4`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_kernel_spec)
open FA_2.flash_fwd_splitkv_kernel.«48a997bdd5».Disproof (summary)

namespace FA_2.flash_fwd_splitkv_kernel.«48a997bdd5».Disproof

/-! ## Shared Helpers -/

private theorem rd_bf16_128_ex :
    ∃ m : Mem ℝ,
      (∀ k < 128, m.rd (4096 + k * 2) = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) ∧
      (∀ a, m.rd a = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ ∨ m.rd a = none) :=
  exists_mem_of_range (𝕜 := ℝ) 4096 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ (by decide) 128

private theorem launchFits_of_all_int {L : Launch ℝ}
    (hnt : L.ntid = some ⟨128, 1, 1⟩)
    (hx : L.nctaid.x < 2 ^ 31) (hy : L.nctaid.y < 2 ^ 16) (hz : L.nctaid.z < 2 ^ 16)
    (hmap : ∀ a : Addr, L.param.rd a = (L.param.rd a))
    (hlist : ∀ p ∈ summary.params,
      ∃ z, L.param.rd p.1 = some ⟨p.2, .int z⟩ ∧ 0 ≤ z ∧ z < 2 ^ p.2.bits) :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L := by
  refine ⟨hnt, rfl, hx, hy, hz, fun p hp => ?_⟩
  obtain ⟨z, hrd, h0, hlt⟩ := hlist p hp
  exact Or.inl (paramFits_of_rd_int hrd h0 hlt)

/-! ## 1. Counterexample for `FA2/#3096` (`int32` LSE Offset Overflow on `W[0]`) -/

private noncomputable def paramList3096 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 4096⟩),
  (16,  ⟨.w64, .int 4096⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 0⟩),
  (88,  ⟨.w64, .int 0⟩),
  (96,  ⟨.w32, .int 32768⟩),
  (100, ⟨.w32, .int 32768⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 8192⟩),
  (120, ⟨.w64, .int 0⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (152, ⟨.w64, .int 0⟩),
  (160, ⟨.w64, .int 32768⟩),
  (168, ⟨.w64, .int 0⟩),
  (176, ⟨.w32, .int 2⟩),
  (180, ⟨.w32, .int 65536⟩),
  (184, ⟨.w32, .int 128⟩),
  (188, ⟨.w32, .int 0⟩),
  (192, ⟨.w32, .int 128⟩),
  (196, ⟨.w32, .int 65536⟩),
  (200, ⟨.w32, .int 128⟩),
  (204, ⟨.w32, .int 128⟩),
  (208, ⟨.w32, .int 0⟩),
  (212, ⟨.w32, .int 0⟩),
  (216, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (220, ⟨.w32, .num .fp32 ((1 / Real.log 2 : ℝ) : ExtReal ℝ)⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 0⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (256, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 0⟩),
  (272, ⟨.w64, .int 0⟩),
  (280, ⟨.w64, .int 0⟩),
  (288, ⟨.w64, .int 0⟩),
  (296, ⟨.w64, .int 0⟩),
  (304, ⟨.w64, .int 0⟩),
  (312, ⟨.w64, .int 0⟩),
  (320, ⟨.w64, .int 0⟩),
  (328, ⟨.w64, .int 0⟩),
  (336, ⟨.w64, .int 0⟩),
  (344, ⟨.w64, .int 0⟩),
  (352, ⟨.w64, .int 0⟩),
  (360, ⟨.w64, .int 0⟩),
  (368, ⟨.w32, .int 1⟩),
  (372, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (376, ⟨.w8,  .int 255⟩),
  (380, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (384, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (388, ⟨.w32, .int 4294967295⟩),
  (392, ⟨.w32, .int 4294967295⟩),
  (396, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (432, ⟨.w64, .int 0⟩),
  (440, ⟨.w8,  .int 1⟩),
  (441, ⟨.w8,  .int 0⟩),
  (442, ⟨.w8,  .int 1⟩),
  (443, ⟨.w8,  .int 0⟩),
  (444, ⟨.w32, .int 1⟩),
  (448, ⟨.w64, .int 0⟩),
  (456, ⟨.w64, .int 0⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private noncomputable def paramMem3096 : Mem ℝ := writeParams paramList3096

private theorem rd_paramMem3096 (a : Addr) : paramMem3096.rd a = paramList3096.lookup a :=
  rd_writeParams_lookup paramList3096 a

private noncomputable def L3096 : Launch ℝ := {
  param := paramMem3096
  nctaid := ⟨1024, 2, 32768⟩
  ntid := some ⟨128, 1, 1⟩
}

private def sz3096 : Sizes := {
  B := 2, Hk := 32768, G := 1, D := 128, seqlen_q := fun _ => 65536,
  Ln := 0, Cap := 128, Ro := 0, R2 := 0, Nsplit := 1, appends := false
}

private def s3096 : (memSpec (𝕜 := ℝ)).State sz3096 := {
  k := fun _ _ _ _ => (0 : ℝ)
  v := fun _ _ _ _ => (0 : ℝ)
}

private def i3096 : (memSpec (𝕜 := ℝ)).In sz3096 := {
  q := fun _ _ _ _ => (0 : ℝ)
  cache_seqlens := fun _ => 128
  leftpad_k := fun _ => 0
  block_table := fun _ _ => 0
  scale_softmax := 1
  window_size_left := -1
  window_size_right := -1
  softcap := 0
  alibi_slopes := none
  knew := fun _ _ _ _ => (0 : ℝ)
  vnew := fun _ _ _ _ => (0 : ℝ)
  rotary := none
  splitLen := 128
}

private noncomputable def M3096 : Mem ℝ := rd_bf16_128_ex.choose

private theorem M3096_hit (k : Nat) (hk : k < 128) :
    M3096.rd (4096 + k * 2) = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ :=
  rd_bf16_128_ex.choose_spec.1 k hk

private theorem memIntFits_M3096 : MemIntFits M3096 := by
  refine memIntFits_of_rd_num M3096 fun b c hc => ?_
  dsimp only [M3096] at hc
  rcases rd_bf16_128_ex.choose_spec.2 b with h | h
  · have heq := Option.some.inj (hc.symm.trans h)
    subst heq; exact ⟨.bf16, ((0 : ℝ) : ExtReal ℝ), rfl⟩
  · rw [h] at hc; nomatch hc

private theorem launchFits_L3096 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3096 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64),
    (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32),
    (344, Width.w64), (352, Width.w64), (360, Width.w64), (368, Width.w32), (0, Width.w64),
    (24, Width.w64), (48, Width.w64), (72, Width.w64), (8, Width.w64), (32, Width.w64),
    (56, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (40, Width.w64),
    (64, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (96, Width.w32),
    (212, Width.w32), (465, Width.w8), (112, Width.w64), (136, Width.w64), (128, Width.w64),
    (144, Width.w64), (280, Width.w64), (296, Width.w64), (312, Width.w64), (272, Width.w64),
    (288, Width.w64), (304, Width.w64), (320, Width.w64), (328, Width.w64), (208, Width.w32),
    (336, Width.w64), (176, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem3096 _).trans rfl) (by decide) (by decide))

set_option maxHeartbeats 16000000 in
private theorem pre_3096 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3096) params binding L3096).pre s3096 i3096 M3096 := by
  have i0   := (intAt?_of_rd_int ((rd_paramMem3096 0).trans rfl)).2
  have i8   := (intAt?_of_rd_int ((rd_paramMem3096 8).trans rfl)).2
  have i16  := (intAt?_of_rd_int ((rd_paramMem3096 16).trans rfl)).2
  have i24  := (intAt?_of_rd_int ((rd_paramMem3096 24).trans rfl)).2
  have i32  := (intAt?_of_rd_int ((rd_paramMem3096 32).trans rfl)).2
  have i40  := (intAt?_of_rd_int ((rd_paramMem3096 40).trans rfl)).2
  have i48  := (intAt?_of_rd_int ((rd_paramMem3096 48).trans rfl)).2
  have i56  := (intAt?_of_rd_int ((rd_paramMem3096 56).trans rfl)).2
  have i64  := (intAt?_of_rd_int ((rd_paramMem3096 64).trans rfl)).2
  have i72  := (intAt?_of_rd_int ((rd_paramMem3096 72).trans rfl)).2
  have i80  := (intAt?_of_rd_int ((rd_paramMem3096 80).trans rfl)).2
  have i88  := (intAt?_of_rd_int ((rd_paramMem3096 88).trans rfl)).2
  have i96  := (intAt?_of_rd_int ((rd_paramMem3096 96).trans rfl)).2
  have i100 := (intAt?_of_rd_int ((rd_paramMem3096 100).trans rfl)).2
  have i104 := (intAt?_of_rd_int ((rd_paramMem3096 104).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3096 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3096 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3096 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3096 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3096 144).trans rfl)).2
  have i152 := (intAt?_of_rd_int ((rd_paramMem3096 152).trans rfl)).2
  have i160 := (intAt?_of_rd_int ((rd_paramMem3096 160).trans rfl)).2
  have i168 := (intAt?_of_rd_int ((rd_paramMem3096 168).trans rfl)).2
  have i176 := (intAt?_of_rd_int ((rd_paramMem3096 176).trans rfl)).2
  have i180 := (intAt?_of_rd_int ((rd_paramMem3096 180).trans rfl)).2
  have i184 := (intAt?_of_rd_int ((rd_paramMem3096 184).trans rfl)).2
  have i188 := (intAt?_of_rd_int ((rd_paramMem3096 188).trans rfl)).2
  have i192 := (intAt?_of_rd_int ((rd_paramMem3096 192).trans rfl)).2
  have i196 := (intAt?_of_rd_int ((rd_paramMem3096 196).trans rfl)).2
  have i200 := (intAt?_of_rd_int ((rd_paramMem3096 200).trans rfl)).2
  have i204 := (intAt?_of_rd_int ((rd_paramMem3096 204).trans rfl)).2
  have i208 := (intAt?_of_rd_int ((rd_paramMem3096 208).trans rfl)).2
  have i212 := (intAt?_of_rd_int ((rd_paramMem3096 212).trans rfl)).2
  have l216 := load_of_rd_some ((rd_paramMem3096 216).trans rfl)
  have l220 := load_of_rd_some ((rd_paramMem3096 220).trans rfl)
  have i224 := (intAt?_of_rd_int ((rd_paramMem3096 224).trans rfl)).2
  have i232 := (intAt?_of_rd_int ((rd_paramMem3096 232).trans rfl)).2
  have i240 := (intAt?_of_rd_int ((rd_paramMem3096 240).trans rfl)).2
  have i248 := (intAt?_of_rd_int ((rd_paramMem3096 248).trans rfl)).2
  have i256 := (intAt?_of_rd_int ((rd_paramMem3096 256).trans rfl)).2
  have i264 := (intAt?_of_rd_int ((rd_paramMem3096 264).trans rfl)).2
  have i272 := (intAt?_of_rd_int ((rd_paramMem3096 272).trans rfl)).2
  have i280 := (intAt?_of_rd_int ((rd_paramMem3096 280).trans rfl)).2
  have i288 := (intAt?_of_rd_int ((rd_paramMem3096 288).trans rfl)).2
  have i296 := (intAt?_of_rd_int ((rd_paramMem3096 296).trans rfl)).2
  have i304 := (intAt?_of_rd_int ((rd_paramMem3096 304).trans rfl)).2
  have i312 := (intAt?_of_rd_int ((rd_paramMem3096 312).trans rfl)).2
  have i320 := (intAt?_of_rd_int ((rd_paramMem3096 320).trans rfl)).2
  have i328 := (intAt?_of_rd_int ((rd_paramMem3096 328).trans rfl)).2
  have i336 := (intAt?_of_rd_int ((rd_paramMem3096 336).trans rfl)).2
  have i344 := (intAt?_of_rd_int ((rd_paramMem3096 344).trans rfl)).2
  have i352 := (intAt?_of_rd_int ((rd_paramMem3096 352).trans rfl)).2
  have i360 := (intAt?_of_rd_int ((rd_paramMem3096 360).trans rfl)).2
  have i368 := (intAt?_of_rd_int ((rd_paramMem3096 368).trans rfl)).2
  have l372 := load_of_rd_some ((rd_paramMem3096 372).trans rfl)
  have i376 := (intAt?_of_rd_int ((rd_paramMem3096 376).trans rfl)).2
  have l380 := load_of_rd_some ((rd_paramMem3096 380).trans rfl)
  have l384 := load_of_rd_some ((rd_paramMem3096 384).trans rfl)
  have i388 := (intAt?_of_rd_int ((rd_paramMem3096 388).trans rfl)).2
  have i392 := (intAt?_of_rd_int ((rd_paramMem3096 392).trans rfl)).2
  have l396 := load_of_rd_some ((rd_paramMem3096 396).trans rfl)
  have i432 := (intAt?_of_rd_int ((rd_paramMem3096 432).trans rfl)).2
  have i440 := (intAt?_of_rd_int ((rd_paramMem3096 440).trans rfl)).2
  have i441 := (intAt?_of_rd_int ((rd_paramMem3096 441).trans rfl)).2
  have i442 := (intAt?_of_rd_int ((rd_paramMem3096 442).trans rfl)).2
  have i443 := (intAt?_of_rd_int ((rd_paramMem3096 443).trans rfl)).2
  have i444 := (intAt?_of_rd_int ((rd_paramMem3096 444).trans rfl)).2
  have i448 := (intAt?_of_rd_int ((rd_paramMem3096 448).trans rfl)).2
  have i456 := (intAt?_of_rd_int ((rd_paramMem3096 456).trans rfl)).2
  have i464 := (intAt?_of_rd_int ((rd_paramMem3096 464).trans rfl)).2
  have i465 := (intAt?_of_rd_int ((rd_paramMem3096 465).trans rfl)).2
  have hM_load : ∀ k < 128, MemRead.load M3096 (4096 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (M3096_hit k hk)
  have deref_bf16 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3096 M3096 e = some (.pointer p (.float .bf16)) →
      k < 128 →
      p = 4096 + (k : ℤ) * 2 →
      SrcValue.Same (M3096[eval binding params L3096 M3096 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (4096 + (k : ℤ) * 2 < 0) := by omega
    have haddr_eq : (4096 + (k : ℤ) * 2).toNat = 4096 + k * 2 := by omega
    change SrcValue.Same (deref M3096 (eval binding params L3096 M3096 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec,
    Spec.Lowering.lower, sz3096, s3096, i3096, L3096]
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => ⟨by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                     by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                     fun _ h => by cases h⟩,
            ⟨by decide, by decide⟩,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            ⟨by norm_num, by norm_num⟩,
            ⟨by norm_num, by norm_num⟩,
            Or.inl rfl,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h⟩
  · simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- input.q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨i_v, _⟩, ⟨h_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change d_v < 128 at hd_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 (k := d_v)
        (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
              signedBits, i0, i24, i48, i72, i224])
        hd_lt (by push_cast; ring)
    · -- seqlen_q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
        signedBits, i180, i224]
    · -- cache_seqlens
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
        signedBits, i184, i232, i240, i248, i442]
    · -- leftpad_k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
        signedBits, i240]
    · -- block_table
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨q_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
        signedBits, i352]
    · -- scale_softmax
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096, l216,
        SrcType.decode]
    · -- window_size_left
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096, signedBits, i388]
    · -- window_size_right
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096, signedBits, i392]
    · -- softcap
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096, l396,
        SrcType.decode]
    · -- alibi_slopes (none)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨⟩⟩
      have hnone : (⌞(none : Option ℝ)⌟ : Option (SrcValue ℝ)) = none := by
        unfold Spec.Lowering.srcValue; dsimp only
        split_ifs with h
        · rw [Subsingleton.elim h rfl]; rfl
        · rfl
      simp [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Option.entries, HasEntries.entriesOf,
        HasSpecEntryType.specEntryType, hnone, SrcValue.Same]
    · -- knew (Ln = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨_, ⟨_, h0⟩, _⟩; exact nomatch h0
    · -- vnew (Ln = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨_, ⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.cos (Ro = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.sin (Ro = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.interleaved (none)
      have hnoneB : (⌞(none : Option Bool)⌟ : Option (SrcValue ℝ)) = none := by
        unfold Spec.Lowering.srcValue; dsimp only
        split_ifs with h
        · rw [Subsingleton.elim h rfl]; rfl
        · rfl
      simp [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.Lowering.Tolerance.holds_none,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, HasSpecEntryType.specEntryType, hnoneB, SrcValue.Same]
    · -- state.k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨p_v, _⟩, ⟨g_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change d_v < 128 at hd_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 (k := d_v)
        (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
              signedBits, i8, i32, i56, i80, i232, i344, i352, i442])
        hd_lt (by push_cast; ring)
    · -- state.v
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨p_v, _⟩, ⟨g_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change d_v < 128 at hd_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 (k := d_v)
        (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
              signedBits, i16, i40, i64, i88, i232, i344, i352, i442])
        hd_lt (by push_cast; ring)
    all_goals
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096, signedBits,
        SrcType.decode,
        i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104,
        i112, i120, i128, i136, i144, i152, i160, i168, i176, i180, i184, i188, i192, i196,
        i200, i204, i208, i212, l216, l220, i224, i232, i240, i248, i256, i264, i272, i280,
        i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, l372, i376, l380,
        l384, i388, i392, l396, i432, i440, i441, i442, i443, i444, i448, i456, i464, i465,
        Spec.trigger]
      try rfl
      try (simp; try decide)

private def env3096Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 32768),
  (160, .w64, 32768),
  (180, .w32, 65536),
  (184, .w32, 128),
  (188, .w32, 0),
  (212, .w32, 0),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (442, .w8,  1),
  (464, .w8,  0),
  (465, .w8,  0)
]

private theorem evalInt_3096 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 1, 0⟩ 0 none env3096Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3096 ⟨0, 1, 0⟩ 0 none 0) M3096 u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3096Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3096 _).trans rfl)))
    hev

set_option maxHeartbeats 16000000 in
/-- Formal disproof of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` due to `FA2/#3096`:
at `B = 2, H = 32768, Lq = 65536, Cap = 128`, CTA `⟨0, 1, 0⟩`, `tid = 0` writes in-bounds
`softmax_lse[0, 1, 0, 0]` (`W[0]`, PTX site 3119), but 32-bit `mul.lo.s32(32768, 65536)` wraps to
`-2^31`, storing at `18446744065119649792` (`softmax_lse_ptr - 8 GiB`) instead of `8589967360`
(`softmax_lse_ptr + 8 GiB`). -/
theorem not_writes_land_issue3096 :
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3096 := fun _ hd => nomatch hd
  have hcuts : summary.CutValSatisfies L3096 M3096 zeroCutVal :=
    summary.cutValSatisfies_of_nil rfl
  have hlen : 0 < summary.writes.length := by
    have h : summary.writes.length = 38 := rfl
    omega
  have hw0_mem : summary.writes[0]'hlen ∈ summary.writes := List.getElem_mem hlen
  have hland0 := hWL L3096 M3096 sz3096 s3096 i3096 zeroCutVal
    launchFits_L3096 memIntFits_M3096 hS pre_3096 hcuts (summary.writes[0]'hlen) hw0_mem
  have hgrid : InGrid L3096 summary.ntid ⟨0, 1, 0⟩ 0 := by
    have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv zeroCutVal L3096 ⟨0, 1, 0⟩ 0 none 0
  have hloop : (summary.writes[0]'hlen).loop = none := rfl
  have hgd_ev : evalInt env M3096 (summary.writes[0]'hlen).guard = some 1 :=
    evalInt_3096 rfl
  have hgd : HoldsIn env M3096 (summary.writes[0]'hlen).guard := by
    rw [holdsIn_iff_evalInt hgd_ev]
  have hilen : (summary.writes[0]'hlen).elem.indices.length = 3 := rfl
  have hidx_ev : (summary.writes[0]'hlen).elem.indicesAt env M3096 = some [1, 0, 0] := by
    have h0 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[0]'(by omega)) = some 1 := evalInt_3096 rfl
    have h1 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[1]'(by omega)) = some 0 := evalInt_3096 rfl
    have h2 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[2]'(by omega)) = some 0 := evalInt_3096 rfl
    have hcons : (summary.writes[0]'hlen).elem.indices =
        [(summary.writes[0]'hlen).elem.indices[0]'(by omega),
         (summary.writes[0]'hlen).elem.indices[1]'(by omega),
         (summary.writes[0]'hlen).elem.indices[2]'(by omega)] := rfl
    change (summary.writes[0]'hlen).elem.indices.mapM (evalInt env M3096) = some [1, 0, 0]
    rw [hcons]; simp [h0, h1, h2]
  have had_ev : evalInt env M3096 (summary.writes[0]'hlen).addr = some 18446744065119649792 :=
    evalInt_3096 rfl
  obtain ⟨-, hstep⟩ := hland0 ⟨0, 1, 0⟩ 0 hgrid
  obtain ⟨view, hv1, f_layout, hfl, idx, hidx, start, hstart, hsp, -, hrun⟩ :=
    hstep 0 rfl (by rwa [hloop]) _ rfl
  rw [hloop] at hidx hstart
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec, sz3096] at hv1
  injection hv1 with hv1_eq; subst hv1_eq
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  rcases hrun with hrun | ⟨-, hpad⟩
  · obtain ⟨e_wit, he_wit⟩ := Spec.Shape.InShape.exists_toInts (hrun 0 hsp).1
    obtain ⟨p, _, _, hev_p, _, _, hst_eq, _⟩ := (hrun 0 hsp).2 e_wit he_wit
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sz3096] at e_wit he_wit hev_p
    rcases e_wit with ⟨b_f, h_f, i_f, ⟨⟩⟩
    simp only [bumpLast, Nat.cast_zero, add_zero, Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he_wit
    have hb_v : b_f.val = 1 := by have := he_wit.1; omega
    have hh_v : h_f.val = 0 := by have := he_wit.2.1; omega
    have hi_v : i_f.val = 0 := by have := he_wit.2.2; omega
    have i96  := (intAt?_of_rd_int ((rd_paramMem3096 96).trans rfl)).2
    have i160 := (intAt?_of_rd_int ((rd_paramMem3096 160).trans rfl)).2
    have i176 := (intAt?_of_rd_int ((rd_paramMem3096 176).trans rfl)).2
    have i180 := (intAt?_of_rd_int ((rd_paramMem3096 180).trans rfl)).2
    have i212 := (intAt?_of_rd_int ((rd_paramMem3096 212).trans rfl)).2
    have i224 := (intAt?_of_rd_int ((rd_paramMem3096 224).trans rfl)).2
    have i464 := (intAt?_of_rd_int ((rd_paramMem3096 464).trans rfl)).2
    have i465 := (intAt?_of_rd_int ((rd_paramMem3096 465).trans rfl)).2
    change eval binding params L3096 M3096
        (Layout.Expr.var "params.softmax_lse_ptr" +
          ((Layout.Expr.var "params.seqlenq_ngroups_swapped").ite
            (((((Layout.Expr.lit (h_f : ℤ)).mul (Layout.Expr.var "params.seqlen_q")).add (Layout.Expr.lit (i_f : ℤ))).mul
              (Layout.Expr.var "params.b")).add (Layout.Expr.lit (b_f : ℤ)))
            ((Layout.Expr.var "params.unpadded_lse").ite
              ((((Layout.Expr.lit (h_f : ℤ)).mul (Layout.Expr.var "params.total_q")).add (Layout.Expr.lit (i_f : ℤ))).add
                ((Layout.Expr.var "params.cu_seqlens_q").ite
                  ((Layout.Expr.var "params.cu_seqlens_q")[b_f])
                  ((Layout.Expr.lit (b_f : ℤ)).mul (Layout.Expr.var "params.seqlen_q"))))
              (((((Layout.Expr.lit (b_f : ℤ)).mul (Layout.Expr.var "params.h")).add (Layout.Expr.lit (h_f : ℤ))).mul
                (Layout.Expr.var "params.seqlen_q")).add (Layout.Expr.lit (i_f : ℤ)))))) =
        some (.pointer p _) at hev_p
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
      signedBits, i96, i160, i176, i180, i212, i224, i464, i465, hb_v, hh_v, hi_v] at hev_p
    rw [← hev_p.1] at hst_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hst_eq
    revert hst_eq; decide
  · have hnot_in := (hpad 0 hsp).1
    dsimp (config := { instances := true }) only [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sz3096] at hnot_in
    exact hnot_in (by
      simp only [Nat.cast_zero, add_zero, Spec.Shape.InShape]
      exact ⟨by decide, by decide, by decide, trivial⟩)

/-! ## 2. Counterexample for `FA2/#3004` (Early-Return `unpadded_lse` OOB Store on `W[34]`) -/

private noncomputable def paramList3004 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 4096⟩),
  (16,  ⟨.w64, .int 4096⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 0⟩),
  (88,  ⟨.w64, .int 0⟩),
  (96,  ⟨.w32, .int 2⟩),
  (100, ⟨.w32, .int 2⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 8192⟩),
  (120, ⟨.w64, .int 0⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (152, ⟨.w64, .int 0⟩),
  (160, ⟨.w64, .int 32768⟩),
  (168, ⟨.w64, .int 0⟩),
  (176, ⟨.w32, .int 2⟩),
  (180, ⟨.w32, .int 1⟩),
  (184, ⟨.w32, .int 256⟩),
  (188, ⟨.w32, .int 0⟩),
  (192, ⟨.w32, .int 128⟩),
  (196, ⟨.w32, .int 128⟩),
  (200, ⟨.w32, .int 256⟩),
  (204, ⟨.w32, .int 128⟩),
  (208, ⟨.w32, .int 0⟩),
  (212, ⟨.w32, .int 2⟩),
  (216, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (220, ⟨.w32, .num .fp32 ((1 / Real.log 2 : ℝ) : ExtReal ℝ)⟩),
  (224, ⟨.w64, .int 1024⟩),
  (232, ⟨.w64, .int 1056⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (256, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 0⟩),
  (272, ⟨.w64, .int 0⟩),
  (280, ⟨.w64, .int 0⟩),
  (288, ⟨.w64, .int 0⟩),
  (296, ⟨.w64, .int 0⟩),
  (304, ⟨.w64, .int 0⟩),
  (312, ⟨.w64, .int 0⟩),
  (320, ⟨.w64, .int 0⟩),
  (328, ⟨.w64, .int 0⟩),
  (336, ⟨.w64, .int 0⟩),
  (344, ⟨.w64, .int 0⟩),
  (352, ⟨.w64, .int 1088⟩),
  (360, ⟨.w64, .int 1⟩),
  (368, ⟨.w32, .int 256⟩),
  (372, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (376, ⟨.w8,  .int 255⟩),
  (380, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (384, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (388, ⟨.w32, .int 4294967295⟩),
  (392, ⟨.w32, .int 4294967295⟩),
  (396, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (432, ⟨.w64, .int 0⟩),
  (440, ⟨.w8,  .int 1⟩),
  (441, ⟨.w8,  .int 0⟩),
  (442, ⟨.w8,  .int 1⟩),
  (443, ⟨.w8,  .int 0⟩),
  (444, ⟨.w32, .int 1⟩),
  (448, ⟨.w64, .int 0⟩),
  (456, ⟨.w64, .int 0⟩),
  (464, ⟨.w8,  .int 1⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private noncomputable def paramMem3004 : Mem ℝ := writeParams paramList3004

private theorem rd_paramMem3004 (a : Addr) : paramMem3004.rd a = paramList3004.lookup a :=
  rd_writeParams_lookup paramList3004 a

private noncomputable def L3004 : Launch ℝ := {
  param := paramMem3004
  nctaid := ⟨1, 2, 2⟩
  ntid := some ⟨128, 1, 1⟩
}

private def sz3004 : Sizes := {
  B := 2, Hk := 2, G := 1, D := 128, seqlen_q := fun _ => 1,
  Ln := 0, Cap := 256, Ro := 0, R2 := 0, Nsplit := 1, appends := false
}

private def s3004 : (memSpec (𝕜 := ℝ)).State sz3004 := {
  k := fun _ _ _ _ => (0 : ℝ)
  v := fun _ _ _ _ => (0 : ℝ)
}

private def i3004 : (memSpec (𝕜 := ℝ)).In sz3004 := {
  q := fun _ _ _ _ => (0 : ℝ)
  cache_seqlens := fun _ => 0
  leftpad_k := fun _ => 0
  block_table := fun _ _ => 0
  scale_softmax := 1
  window_size_left := -1
  window_size_right := -1
  softcap := 0
  alibi_slopes := none
  knew := fun _ _ _ _ => (0 : ℝ)
  vnew := fun _ _ _ _ => (0 : ℝ)
  rotary := none
  splitLen := 256
}

private noncomputable def cells3004 : List (Addr × Cell ℝ) := [
  (1024, ⟨.w32, .int 0⟩),
  (1028, ⟨.w32, .int 1⟩),
  (1032, ⟨.w32, .int 2⟩),
  (1056, ⟨.w32, .int 0⟩),
  (1060, ⟨.w32, .int 0⟩),
  (1064, ⟨.w32, .int 0⟩),
  (1088, ⟨.w32, .int 0⟩),
  (1092, ⟨.w32, .int 0⟩)
]

private theorem M3004_ex :
    ∃ m : Mem ℝ,
      (∀ k < 128, m.rd (4096 + k * 2) = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) ∧
      (∀ a, cells3004.lookup a ≠ none → m.rd a = cells3004.lookup a) ∧
      (∀ a, m.rd a = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ ∨
            (∃ p ∈ cells3004, m.rd a = some p.2) ∨ m.rd a = none) :=
  exists_mem_of_range_and_cells (𝕜 := ℝ) 4096 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ (by decide) 128
    cells3004 (by
      intro p hp
      simp [cells3004] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> left <;> decide)

private noncomputable def M3004 : Mem ℝ := M3004_ex.choose

private theorem M3004_hit (k : Nat) (hk : k < 128) :
    M3004.rd (4096 + k * 2) = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ :=
  M3004_ex.choose_spec.1 k hk

private theorem M3004_cell (a : Addr) (c : Cell ℝ) (h : cells3004.lookup a = some c) :
    M3004.rd a = some c :=
  (M3004_ex.choose_spec.2.1 a (by rw [h]; exact Option.some_ne_none c)).trans h

private theorem memIntFits_M3004 : MemIntFits M3004 := by
  refine memIntFits_of_rd_bounded M3004 fun b c hc => ?_
  dsimp only [M3004] at hc
  rcases M3004_ex.choose_spec.2.2 b with h | ⟨p, hp, h⟩ | h
  · have heq := Option.some.inj (hc.symm.trans h)
    subst heq; exact Or.inl ⟨.bf16, ((0 : ℝ) : ExtReal ℝ), rfl⟩
  · have heq := Option.some.inj (hc.symm.trans h)
    subst heq
    simp [cells3004] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Or.inr ⟨_, rfl, by decide, by decide⟩
  · rw [h] at hc; nomatch hc

private theorem launchFits_L3004 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3004 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64),
    (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32),
    (344, Width.w64), (352, Width.w64), (360, Width.w64), (368, Width.w32), (0, Width.w64),
    (24, Width.w64), (48, Width.w64), (72, Width.w64), (8, Width.w64), (32, Width.w64),
    (56, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (40, Width.w64),
    (64, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (96, Width.w32),
    (212, Width.w32), (465, Width.w8), (112, Width.w64), (136, Width.w64), (128, Width.w64),
    (144, Width.w64), (280, Width.w64), (296, Width.w64), (312, Width.w64), (272, Width.w64),
    (288, Width.w64), (304, Width.w64), (320, Width.w64), (328, Width.w64), (208, Width.w32),
    (336, Width.w64), (176, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem3004 _).trans rfl) (by decide) (by decide))

set_option maxHeartbeats 16000000 in
private theorem pre_3004 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3004) params binding L3004).pre s3004 i3004 M3004 := by
  have i0   := (intAt?_of_rd_int ((rd_paramMem3004 0).trans rfl)).2
  have i8   := (intAt?_of_rd_int ((rd_paramMem3004 8).trans rfl)).2
  have i16  := (intAt?_of_rd_int ((rd_paramMem3004 16).trans rfl)).2
  have i24  := (intAt?_of_rd_int ((rd_paramMem3004 24).trans rfl)).2
  have i32  := (intAt?_of_rd_int ((rd_paramMem3004 32).trans rfl)).2
  have i40  := (intAt?_of_rd_int ((rd_paramMem3004 40).trans rfl)).2
  have i48  := (intAt?_of_rd_int ((rd_paramMem3004 48).trans rfl)).2
  have i56  := (intAt?_of_rd_int ((rd_paramMem3004 56).trans rfl)).2
  have i64  := (intAt?_of_rd_int ((rd_paramMem3004 64).trans rfl)).2
  have i72  := (intAt?_of_rd_int ((rd_paramMem3096 72).trans rfl)).2
  have i72' := (intAt?_of_rd_int ((rd_paramMem3004 72).trans rfl)).2
  have i80  := (intAt?_of_rd_int ((rd_paramMem3004 80).trans rfl)).2
  have i88  := (intAt?_of_rd_int ((rd_paramMem3004 88).trans rfl)).2
  have i96  := (intAt?_of_rd_int ((rd_paramMem3004 96).trans rfl)).2
  have i100 := (intAt?_of_rd_int ((rd_paramMem3004 100).trans rfl)).2
  have i104 := (intAt?_of_rd_int ((rd_paramMem3004 104).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3004 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3004 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3004 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3004 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3004 144).trans rfl)).2
  have i152 := (intAt?_of_rd_int ((rd_paramMem3004 152).trans rfl)).2
  have i160 := (intAt?_of_rd_int ((rd_paramMem3004 160).trans rfl)).2
  have i168 := (intAt?_of_rd_int ((rd_paramMem3004 168).trans rfl)).2
  have i176 := (intAt?_of_rd_int ((rd_paramMem3004 176).trans rfl)).2
  have i180 := (intAt?_of_rd_int ((rd_paramMem3004 180).trans rfl)).2
  have i184 := (intAt?_of_rd_int ((rd_paramMem3004 184).trans rfl)).2
  have i188 := (intAt?_of_rd_int ((rd_paramMem3004 188).trans rfl)).2
  have i192 := (intAt?_of_rd_int ((rd_paramMem3004 192).trans rfl)).2
  have i196 := (intAt?_of_rd_int ((rd_paramMem3004 196).trans rfl)).2
  have i200 := (intAt?_of_rd_int ((rd_paramMem3004 200).trans rfl)).2
  have i204 := (intAt?_of_rd_int ((rd_paramMem3004 204).trans rfl)).2
  have i208 := (intAt?_of_rd_int ((rd_paramMem3004 208).trans rfl)).2
  have i212 := (intAt?_of_rd_int ((rd_paramMem3004 212).trans rfl)).2
  have l216 := load_of_rd_some ((rd_paramMem3004 216).trans rfl)
  have l220 := load_of_rd_some ((rd_paramMem3004 220).trans rfl)
  have i224 := (intAt?_of_rd_int ((rd_paramMem3004 224).trans rfl)).2
  have i232 := (intAt?_of_rd_int ((rd_paramMem3004 232).trans rfl)).2
  have i240 := (intAt?_of_rd_int ((rd_paramMem3004 240).trans rfl)).2
  have i248 := (intAt?_of_rd_int ((rd_paramMem3004 248).trans rfl)).2
  have i256 := (intAt?_of_rd_int ((rd_paramMem3004 256).trans rfl)).2
  have i264 := (intAt?_of_rd_int ((rd_paramMem3004 264).trans rfl)).2
  have i272 := (intAt?_of_rd_int ((rd_paramMem3004 272).trans rfl)).2
  have i280 := (intAt?_of_rd_int ((rd_paramMem3004 280).trans rfl)).2
  have i288 := (intAt?_of_rd_int ((rd_paramMem3004 288).trans rfl)).2
  have i296 := (intAt?_of_rd_int ((rd_paramMem3004 296).trans rfl)).2
  have i304 := (intAt?_of_rd_int ((rd_paramMem3004 304).trans rfl)).2
  have i312 := (intAt?_of_rd_int ((rd_paramMem3004 312).trans rfl)).2
  have i320 := (intAt?_of_rd_int ((rd_paramMem3004 320).trans rfl)).2
  have i328 := (intAt?_of_rd_int ((rd_paramMem3004 328).trans rfl)).2
  have i336 := (intAt?_of_rd_int ((rd_paramMem3004 336).trans rfl)).2
  have i344 := (intAt?_of_rd_int ((rd_paramMem3004 344).trans rfl)).2
  have i352 := (intAt?_of_rd_int ((rd_paramMem3004 352).trans rfl)).2
  have i360 := (intAt?_of_rd_int ((rd_paramMem3004 360).trans rfl)).2
  have i368 := (intAt?_of_rd_int ((rd_paramMem3004 368).trans rfl)).2
  have l372 := load_of_rd_some ((rd_paramMem3004 372).trans rfl)
  have i376 := (intAt?_of_rd_int ((rd_paramMem3004 376).trans rfl)).2
  have l380 := load_of_rd_some ((rd_paramMem3004 380).trans rfl)
  have l384 := load_of_rd_some ((rd_paramMem3004 384).trans rfl)
  have i388 := (intAt?_of_rd_int ((rd_paramMem3004 388).trans rfl)).2
  have i392 := (intAt?_of_rd_int ((rd_paramMem3004 392).trans rfl)).2
  have l396 := load_of_rd_some ((rd_paramMem3004 396).trans rfl)
  have i432 := (intAt?_of_rd_int ((rd_paramMem3004 432).trans rfl)).2
  have i440 := (intAt?_of_rd_int ((rd_paramMem3004 440).trans rfl)).2
  have i441 := (intAt?_of_rd_int ((rd_paramMem3004 441).trans rfl)).2
  have i442 := (intAt?_of_rd_int ((rd_paramMem3004 442).trans rfl)).2
  have i443 := (intAt?_of_rd_int ((rd_paramMem3004 443).trans rfl)).2
  have i444 := (intAt?_of_rd_int ((rd_paramMem3004 444).trans rfl)).2
  have i448 := (intAt?_of_rd_int ((rd_paramMem3004 448).trans rfl)).2
  have i456 := (intAt?_of_rd_int ((rd_paramMem3004 456).trans rfl)).2
  have i464 := (intAt?_of_rd_int ((rd_paramMem3004 464).trans rfl)).2
  have i465 := (intAt?_of_rd_int ((rd_paramMem3004 465).trans rfl)).2
  have m1024 := (intAt?_of_rd_int (M3004_cell 1024 _ rfl)).2
  have m1028 := (intAt?_of_rd_int (M3004_cell 1028 _ rfl)).2
  have m1032 := (intAt?_of_rd_int (M3004_cell 1032 _ rfl)).2
  have m1056 := (intAt?_of_rd_int (M3004_cell 1056 _ rfl)).2
  have m1060 := (intAt?_of_rd_int (M3004_cell 1060 _ rfl)).2
  have m1064 := (intAt?_of_rd_int (M3004_cell 1064 _ rfl)).2
  have m1088 := (intAt?_of_rd_int (M3004_cell 1088 _ rfl)).2
  have m1092 := (intAt?_of_rd_int (M3004_cell 1092 _ rfl)).2
  have h256 : Int.tdiv 256 256 = 1 := rfl
  have h1032 : (1024 + ((1 + 1 : Nat) : ℤ) * 4).toNat = 1032 := rfl
  have h1064 : (1056 + ((1 + 1 : Nat) : ℤ) * 4).toNat = 1064 := rfl
  have h1032_nn : (0 : ℤ) ≤ 1024 + ((1 + 1 : Nat) : ℤ) * 4 := by decide
  have h1064_nn : (0 : ℤ) ≤ 1056 + ((1 + 1 : Nat) : ℤ) * 4 := by decide
  have hM_load : ∀ k < 128, MemRead.load M3004 (4096 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (M3004_hit k hk)
  have deref_bf16 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3004 M3004 e = some (.pointer p (.float .bf16)) →
      k < 128 →
      p = 4096 + (k : ℤ) * 2 →
      SrcValue.Same (M3004[eval binding params L3004 M3004 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (4096 + (k : ℤ) * 2 < 0) := by omega
    have haddr_eq : (4096 + (k : ℤ) * 2).toNat = 4096 + k * 2 := by omega
    change SrcValue.Same (deref M3004 (eval binding params L3004 M3004 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec,
    Spec.Lowering.lower, sz3004, s3004, i3004, L3004]
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => ⟨by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                     by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                     fun _ h => by cases h⟩,
            ⟨by decide, by decide⟩,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            fun _ _ _ _ => by unfold sigmaRange; norm_num,
            ⟨by norm_num, by norm_num⟩,
            ⟨by norm_num, by norm_num⟩,
            Or.inl rfl,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h⟩
  · simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- input.q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨i_v, _⟩, ⟨h_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt; change d_v < 128 at hd_lt
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
      rcases hb_cases with rfl | rfl <;>
        exact deref_bf16 (k := d_v)
          (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
                signedBits, SrcType.decode, i0, i24, i48, i72', i224, m1024, m1028])
          hd_lt (by push_cast; ring)
    · -- seqlen_q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt
      have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
      rcases hb_cases with rfl | rfl <;>
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
          signedBits, SrcType.decode, h1032, h1032_nn, i180, i224, m1024, m1028, m1032]
    · -- cache_seqlens
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt
      have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
      rcases hb_cases with rfl | rfl <;>
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
          signedBits, SrcType.decode, h1064, h1064_nn, i184, i232, i240, i248, i442, m1056, m1060, m1064]
    · -- leftpad_k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
        signedBits, i240]
    · -- block_table
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨q_v, hq_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt; change q_v < 256 at hq_lt
      by_cases hq0 : q_v = 0
      · subst hq0
        have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
        rcases hb_cases with rfl | rfl <;>
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
            signedBits, SrcType.decode, h256, i184, i352, i360, i368, m1088, m1092]
      · have hq_mul : ¬ ((q_v : ℤ) * 256 < 256) := by omega
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
          signedBits, SrcType.decode, h256, i184, i352, i360, i368, hq_mul]
    · -- scale_softmax
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004, l216,
        SrcType.decode]
    · -- window_size_left
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004, signedBits, i388]
    · -- window_size_right
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004, signedBits, i392]
    · -- softcap
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004, l396,
        SrcType.decode]
    · -- alibi_slopes (none)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨⟩⟩
      have hnone : (⌞(none : Option ℝ)⌟ : Option (SrcValue ℝ)) = none := by
        unfold Spec.Lowering.srcValue; dsimp only
        split_ifs with h
        · rw [Subsingleton.elim h rfl]; rfl
        · rfl
      simp [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Option.entries, HasEntries.entriesOf,
        HasSpecEntryType.specEntryType, hnone, SrcValue.Same]
    · -- knew (Ln = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨_, ⟨_, h0⟩, _⟩; exact nomatch h0
    · -- vnew (Ln = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨_, ⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.cos (Ro = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.sin (Ro = 0)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨_, h0⟩, _⟩; exact nomatch h0
    · -- rotary.interleaved (none)
      have hnoneB : (⌞(none : Option Bool)⌟ : Option (SrcValue ℝ)) = none := by
        unfold Spec.Lowering.srcValue; dsimp only
        split_ifs with h
        · rw [Subsingleton.elim h rfl]; rfl
        · rfl
      simp [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.Lowering.Tolerance.holds_none,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, HasSpecEntryType.specEntryType, hnoneB, SrcValue.Same]
    · -- state.k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨p_v, hp_lt⟩, ⟨g_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt; change p_v < 256 at hp_lt; change d_v < 128 at hd_lt
      have hp_tdiv : (p_v : ℤ).tdiv 256 = 0 := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
      rcases hb_cases with rfl | rfl <;>
        exact deref_bf16 (k := d_v)
          (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
                signedBits, SrcType.decode, i8, i32, i56, i80, i352, i360, i368, hp_tdiv, m1088, m1092])
          hd_lt (by push_cast; ring)
    · -- state.v
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨p_v, hp_lt⟩, ⟨g_v, _⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change b_v < 2 at hb_lt; change p_v < 256 at hp_lt; change d_v < 128 at hd_lt
      have hp_tdiv : (p_v : ℤ).tdiv 256 = 0 := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hb_cases : b_v = 0 ∨ b_v = 1 := by omega
      rcases hb_cases with rfl | rfl <;>
        exact deref_bf16 (k := d_v)
          (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004,
                signedBits, SrcType.decode, i16, i40, i64, i88, i352, i360, i368, hp_tdiv, m1088, m1092])
          hd_lt (by push_cast; ring)
    all_goals
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3004, signedBits,
        SrcType.decode,
        i0, i8, i16, i24, i32, i40, i48, i56, i64, i72', i80, i88, i96, i100, i104,
        i112, i120, i128, i136, i144, i152, i160, i168, i176, i180, i184, i188, i192, i196,
        i200, i204, i208, i212, l216, l220, i224, i232, i240, i248, i256, i264, i272, i280,
        i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, l372, i376, l380,
        l384, i388, i392, l396, i432, i440, i441, i442, i443, i444, i448, i456, i464, i465,
        m1024, m1028, m1032, m1056, m1060, m1064, m1088, m1092, Spec.trigger]
      try rfl
      try (simp [m1024, m1028, m1032, m1056, m1060, m1064, m1088, m1092]; try decide)

private def env3004Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 2),
  (160, .w64, 32768),
  (180, .w32, 1),
  (184, .w32, 256),
  (188, .w32, 0),
  (212, .w32, 2),
  (224, .w64, 1024),
  (232, .w64, 1056),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (442, .w8,  1),
  (464, .w8,  1),
  (465, .w8,  0)
]

private def env3004Cells : List (ℤ × Width × ℤ) := [
  (1024, .w32, 0),
  (1028, .w32, 1),
  (1032, .w32, 2),
  (1056, .w32, 0),
  (1060, .w32, 0),
  (1064, .w32, 0)
]

private theorem evalInt_3004 {u : SymTerm} {z : ℤ}
    (hno : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnv ⟨0, 1, 0⟩ 0 none env3004Params env3004Cells) = some z) :
    evalInt (cutIterEnv zeroCutVal L3004 ⟨0, 1, 0⟩ 0 none 0) M3004 u = some z :=
  evalInt_of_mkConcreteEnv_cells (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3004Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3004 _).trans rfl)))
    (by
      intro c hc
      simp [env3004Cells] at hc
      rcases hc with h | h | h | h | h | h <;>
        (subst h; exact ⟨by decide, load_of_rd_some (M3004_cell _ _ rfl)⟩))
    hno hev

set_option maxHeartbeats 16000000 in
/-- Formal disproof of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` due to `FA2/#3004`:
with `B = 2, H = 2, seqlen_q = [1, 1], total_q = 2, unpadded_lse = 1`, `cu_seqlens_q = [0, 1, 2]`,
`cu_seqlens_k = [0, 0, 0]`, and paged KV, `seqlen_k = 0` triggers the early-return LSE store
(`W[34]`, PTX site 217). Ignoring `unpadded_lse`, CTA `⟨0, 1, 0⟩`, `tid = 0` computes element index
`[0, 2, 0, 0]` (`b = 2 ≥ B = 2`, out-of-shape) and writes `softmax_lse_ptr + 8` instead of
`softmax_lse_ptr + 4`. -/
theorem not_writes_land_issue3004 :
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3004 := fun _ hd => nomatch hd
  have hcuts : summary.CutValSatisfies L3004 M3004 zeroCutVal :=
    summary.cutValSatisfies_of_nil rfl
  have hlen : 34 < summary.writes.length := by
    have h : summary.writes.length = 38 := rfl
    omega
  have hw34_mem : summary.writes[34]'hlen ∈ summary.writes := List.getElem_mem hlen
  have hland34 := hWL L3004 M3004 sz3004 s3004 i3004 zeroCutVal
    launchFits_L3004 memIntFits_M3004 hS pre_3004 hcuts (summary.writes[34]'hlen) hw34_mem
  have hgrid : InGrid L3004 summary.ntid ⟨0, 1, 0⟩ 0 := by
    have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv zeroCutVal L3004 ⟨0, 1, 0⟩ 0 none 0
  have hloop : (summary.writes[34]'hlen).loop = none := rfl
  have hgd_ev : evalInt env M3004 (summary.writes[34]'hlen).guard = some 1 :=
    evalInt_3004 rfl rfl
  have hgd : HoldsIn env M3004 (summary.writes[34]'hlen).guard := by
    rw [holdsIn_iff_evalInt hgd_ev]
  have hilen : (summary.writes[34]'hlen).elem.indices.length = 3 := rfl
  have hidx_ev : (summary.writes[34]'hlen).elem.indicesAt env M3004 = some [2, 0, 0] := by
    have h0 : evalInt env M3004 ((summary.writes[34]'hlen).elem.indices[0]'(by omega)) = some 2 := evalInt_3004 rfl rfl
    have h1 : evalInt env M3004 ((summary.writes[34]'hlen).elem.indices[1]'(by omega)) = some 0 := evalInt_3004 rfl rfl
    have h2 : evalInt env M3004 ((summary.writes[34]'hlen).elem.indices[2]'(by omega)) = some 0 := evalInt_3004 rfl rfl
    have hcons : (summary.writes[34]'hlen).elem.indices =
        [(summary.writes[34]'hlen).elem.indices[0]'(by omega),
         (summary.writes[34]'hlen).elem.indices[1]'(by omega),
         (summary.writes[34]'hlen).elem.indices[2]'(by omega)] := rfl
    change (summary.writes[34]'hlen).elem.indices.mapM (evalInt env M3004) = some [2, 0, 0]
    rw [hcons]; simp [h0, h1, h2]
  have had_ev : evalInt env M3004 (summary.writes[34]'hlen).addr = some 32776 :=
    evalInt_3004 rfl rfl
  obtain ⟨-, hstep⟩ := hland34 ⟨0, 1, 0⟩ 0 hgrid
  obtain ⟨view, hv1, f_layout, hfl, idx, hidx, start, hstart, hsp, -, hrun⟩ :=
    hstep 0 rfl (by rwa [hloop]) _ rfl
  rw [hloop] at hidx hstart
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec, sz3004] at hv1
  injection hv1 with hv1_eq; subst hv1_eq
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  rcases hrun with hrun | ⟨hbuf, -⟩
  · have hin := (hrun 0 hsp).1
    dsimp (config := { instances := true }) only [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sz3004] at hin
    simp only [Nat.cast_zero, add_zero, Spec.Shape.InShape] at hin
    obtain ⟨hb2, _, _, _⟩ := hin
    omega
  · simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withBuffer,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hbuf
    have hb0 := hbuf.1
    dsimp only [MemSpec.of, memSpec] at hb0
    lowered_simp [↓reduceBindingIsSome] at hb0

/-! ## 3. Counterexample for `FA2/#3039` (GQA Decode + Paged KV + `Split = 0` Ignores `seqlenq_ngroups_swapped`) -/

private def paramList3039 : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 2⟩),      -- params.h = 2
  (160, ⟨.w64, .int 24576⟩),  -- params.softmax_lse_ptr = 24576
  (176, ⟨.w32, .int 2⟩),      -- params.b = 2
  (180, ⟨.w32, .int 2⟩),      -- params.seqlen_q = 2 (reshaped ngroups = 2)
  (184, ⟨.w32, .int 128⟩),    -- params.seqlen_k = 128
  (212, ⟨.w32, .int 4⟩),      -- params.total_q = 4
  (224, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_k = nullptr
  (240, ⟨.w64, .int 0⟩),      -- params.leftpad_k = nullptr
  (248, ⟨.w64, .int 0⟩),      -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),      -- params.knew_ptr = nullptr
  (352, ⟨.w64, .int 4096⟩),   -- params.block_table != nullptr (paged KV)
  (360, ⟨.w64, .int 1⟩),      -- params.block_table_batch_stride = 1
  (368, ⟨.w32, .int 128⟩),    -- params.page_block_size = 128
  (372, ⟨.w32, .int 1⟩),      -- params.num_splits = 1
  (442, ⟨.w8,  .int 1⟩),      -- params.is_seqlens_k_cumulative = 1
  (464, ⟨.w8,  .int 1⟩),      -- params.unpadded_lse = 1
  (465, ⟨.w8,  .int 1⟩)       -- params.seqlenq_ngroups_swapped = 1 (GQA decode!)
]

private def paramMem3039 : Mem ℝ := writeParams paramList3039

private theorem rd_paramMem3039 (a : Addr) :
    paramMem3039.rd a = paramList3039.lookup a :=
  rd_writeParams_lookup paramList3039 a

private def L3039 : Launch ℝ := {
  param := paramMem3039
  nctaid := ⟨1, 2, 2⟩
  ntid := some ⟨128, 1, 1⟩
}

private def env3039Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 2),
  (160, .w64, 24576),
  (176, .w32, 2),
  (180, .w32, 2),
  (184, .w32, 128),
  (212, .w32, 4),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (372, .w32, 1),
  (442, .w8,  1),
  (464, .w8,  1),
  (465, .w8,  1)
]

private theorem evalInt_3039 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 1, 0⟩ 0 none env3039Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3039 ⟨0, 1, 0⟩ 0 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3039Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3039 _).trans rfl)))
    hev

/-- Formal disproof for `FA2/#3039`:
With `Split = 0`, paged KV, `unpadded_lse = 1`, and `seqlenq_ngroups_swapped = 1` (GQA decode:
`B = 2, H = 2, seqlen_q = 2`), CTA `⟨0, 1, 0⟩` (`bidb = 1, bidh = 0`), `tid = 0` executes `W[0]`
(`site 3119`, `softmax_lse`) with `guard = 1`, writing to `24576 + (0 * 4 + 1 * 2 + 0) * 4 = 24584`
instead of the host-expected transposed GQA-decode slot `24576 + ((0 * 2 + 0) * 2 + 1) * 4 = 24580`. -/
theorem not_writes_land_issue3039 :
    let w := summary.writes[0]'(by decide)
    w.site = 3119 ∧
    InGrid L3039 summary.ntid ⟨0, 1, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L3039 ⟨0, 1, 0⟩ 0 none 0) Mem.empty w.guard ∧
    evalInt (cutIterEnv zeroCutVal L3039 ⟨0, 1, 0⟩ 0 none 0) Mem.empty w.addr = some 24584 ∧
    (24584 : ℤ) ≠ 24576 + ((0 * 2 + 0) * 2 + 1) * 4 := by
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L3039 ⟨0, 1, 0⟩ 0 none 0) Mem.empty
        (summary.writes[0]'(by decide)).guard = some 1 := evalInt_3039 rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_3039 rfl

/-! ## 4. Counterexample for `FA2/unfiled/zero_seqlen_q_launch_error` (`gridDim.x = 0`) -/

private def L_zeroSeqlenQ : Launch ℝ := {
  param := Mem.empty
  nctaid := ⟨0, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

/-- Formal disproof for `FA2/unfiled/zero_seqlen_q_launch_error`:
When `seqlen_q = 0` and `seqlen_k > 0`, `mha_fwd_kvcache` / `mha_fwd` launches with
`gridDim.x = ceil_div(0, 64) = 0`, violating CUDA's `0 < gridDim.x` launch constraint
(`cudaErrorInvalidConfiguration`) and admitting zero valid CTAs. -/
theorem not_launch_fits_zero_seqlen_q :
    (0 + 64 - 1) / 64 = 0 ∧
    ¬ (0 < L_zeroSeqlenQ.nctaid.x) ∧
    ∀ cid t, ¬ InGrid L_zeroSeqlenQ summary.ntid cid t := by
  refine ⟨by decide, by decide, ?_⟩
  intro cid t hgrid
  have hx : cid.x < 0 := hgrid.1
  omega

/-! ## 5. Counterexample for `FA2/unfiled/paged_kv_seqlen_k_int32_overflow` -/

private def paramListPagedOvf : List (Addr × Cell ℝ) := [
  (180, ⟨.w32, .int 1⟩),           -- params.seqlen_q = 1
  (184, ⟨.w32, .int 2147483584⟩),  -- params.seqlen_k = 2^31 - 64 < 2^31 (positive int32!)
  (224, ⟨.w64, .int 0⟩),           -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 0⟩),           -- params.cu_seqlens_k = nullptr
  (240, ⟨.w64, .int 0⟩),           -- params.leftpad_k = nullptr
  (248, ⟨.w64, .int 0⟩),           -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),           -- params.knew_ptr = nullptr
  (352, ⟨.w64, .int 4096⟩),        -- params.block_table != nullptr
  (360, ⟨.w64, .int 16777216⟩),    -- params.block_table_batch_stride
  (368, ⟨.w32, .int 128⟩),         -- params.page_block_size = 128
  (372, ⟨.w32, .int 1⟩),           -- params.num_splits = 1
  (442, ⟨.w8,  .int 1⟩)            -- params.is_seqlens_k_cumulative = 1
]

private def paramMemPagedOvf : Mem ℝ := writeParams paramListPagedOvf

private theorem rd_paramMemPagedOvf (a : Addr) :
    paramMemPagedOvf.rd a = paramListPagedOvf.lookup a :=
  rd_writeParams_lookup paramListPagedOvf a

private def L_pagedOvf : Launch ℝ := {
  param := paramMemPagedOvf
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def envPagedOvfParams : List (Nat × Width × ℤ) := [
  (180, .w32, 1),
  (184, .w32, 2147483584),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (352, .w64, 4096),
  (360, .w64, 16777216),
  (368, .w32, 128),
  (372, .w32, 1),
  (442, .w8,  1)
]

private theorem evalInt_pagedOvf {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 0 none envPagedOvfParams []) = some z) :
    evalInt (cutIterEnv zeroCutVal L_pagedOvf ⟨0, 0, 0⟩ 0 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [envPagedOvfParams] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemPagedOvf _).trans rfl)))
    hev

/-- Formal disproof for `FA2/unfiled/paged_kv_seqlen_k_int32_overflow`:
With positive 32-bit `seqlen_k = 2^31 - 64 = 2147483584` and `kBlockN = 128`,
`t24 = add.s32(2147483584, 127)` overflows signed 32-bit arithmetic to `-2147483585`, turning
`n_block_max` (`t25`) negative (`-16777215` = `4278190081` u32). Consequently `t27 = 0`, so the
normal-path K/V read (`R[6]`), `block_table` read (`R[22]`), and normal `softmax_lse` store (`W[0]`)
all have `guard = 0` — silently skipping all 2.14 billion keys and taking the early exit. -/
theorem not_kv_read_paged_kv_seqlen_k_int32_overflow :
    (2147483584 : ℤ) < 2 ^ 31 ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOvf ⟨0, 0, 0⟩ 0 none 0) Mem.empty t27 = some 0 ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOvf ⟨0, 0, 0⟩ 0 none 0) Mem.empty (summary.reads[6]'(by decide)).guard = some 0 ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOvf ⟨0, 0, 0⟩ 0 none 0) Mem.empty (summary.reads[22]'(by decide)).guard = some 0 ∧
    evalInt (cutIterEnv zeroCutVal L_pagedOvf ⟨0, 0, 0⟩ 0 none 0) Mem.empty (summary.writes[0]'(by decide)).guard = some 0 :=
  ⟨by decide, evalInt_pagedOvf rfl, evalInt_pagedOvf rfl, evalInt_pagedOvf rfl, evalInt_pagedOvf rfl⟩

/-! ## 6. Counterexample for `FA2/unfiled/varlen_paged_kv_block_table_oob` (`#3246`) -/

private def paramListBtOob : List (Addr × Cell ℝ) := [
  (180, ⟨.w32, .int 1⟩),     -- params.seqlen_q = 1
  (184, ⟨.w32, .int 512⟩),   -- params.seqlen_k = 512 (exceeds 1-col block_table capacity = 256!)
  (224, ⟨.w64, .int 0⟩),     -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 0⟩),     -- params.cu_seqlens_k = nullptr
  (240, ⟨.w64, .int 0⟩),     -- params.leftpad_k = nullptr
  (248, ⟨.w64, .int 0⟩),     -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),     -- params.knew_ptr = nullptr
  (352, ⟨.w64, .int 4096⟩),  -- params.block_table = 4096 (1-column buffer: [4096, 4100))
  (360, ⟨.w64, .int 1⟩),     -- params.block_table_batch_stride = 1
  (368, ⟨.w32, .int 256⟩),   -- params.page_block_size = 256
  (372, ⟨.w32, .int 1⟩),     -- params.num_splits = 1
  (442, ⟨.w8,  .int 1⟩)      -- params.is_seqlens_k_cumulative = 1
]

private def paramMemBtOob : Mem ℝ := writeParams paramListBtOob

private theorem rd_paramMemBtOob (a : Addr) :
    paramMemBtOob.rd a = paramListBtOob.lookup a :=
  rd_writeParams_lookup paramListBtOob a

private def L_btOob : Launch ℝ := {
  param := paramMemBtOob
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def envBtOobParams : List (Nat × Width × ℤ) := [
  (180, .w32, 1),
  (184, .w32, 512),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (352, .w64, 4096),
  (360, .w64, 1),
  (368, .w32, 256),
  (372, .w32, 1),
  (442, .w8,  1)
]

private theorem evalInt_btOob {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 0 none envBtOobParams []) = some z) :
    evalInt (cutIterEnv zeroCutVal L_btOob ⟨0, 0, 0⟩ 0 none 0) Mem.empty u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [envBtOobParams] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemBtOob _).trans rfl)))
    hev

/-- Formal disproof for `FA2/unfiled/varlen_paged_kv_block_table_oob` (`#3246`):
With a 1-column `block_table` at `[4096, 4100)` (`page_block_size = 256`, capacity = `256`) and
`seqlen_k = 512`, CTA `⟨0, 0, 0⟩`, `tid = 0` executes `R[49]` (`site 1083`, `block_table` read)
with `guard = 1` and reads out-of-bounds address `4100` (`block_table[0, 1]`, past `[4096, 4100)`). -/
theorem not_reads_land_varlen_paged_kv_block_table_oob :
    let r := summary.reads[49]'(by decide)
    r.site = 1083 ∧
    InGrid L_btOob summary.ntid ⟨0, 0, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L_btOob ⟨0, 0, 0⟩ 0 none 0) Mem.empty r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_btOob ⟨0, 0, 0⟩ 0 none 0) Mem.empty r.addr = some 4100 ∧
    (4100 : ℤ) ≥ 4096 + 1 * 4 := by
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_btOob ⟨0, 0, 0⟩ 0 none 0) Mem.empty
        (summary.reads[49]'(by decide)).guard = some 1 := evalInt_btOob rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_btOob rfl

/-! ## 7. Counterexample for `FA2/unfiled/kvcache_unpaged_seqlens_oob` -/

private def paramListUnpagedOob : List (Addr × Cell ℝ) := [
  (8,   ⟨.w64, .int 4096⟩),   -- params.k_ptr = 4096
  (32,  ⟨.w64, .int 4096⟩),   -- params.k_batch_stride = 32 * 128 = 4096 (8192 bytes per batch slot)
  (56,  ⟨.w64, .int 128⟩),    -- params.k_row_stride = 128
  (80,  ⟨.w64, .int 128⟩),    -- params.k_head_stride = 128
  (104, ⟨.w32, .int 1⟩),      -- params.h_h_k_ratio = 1
  (180, ⟨.w32, .int 1⟩),      -- params.seqlen_q = 1
  (184, ⟨.w32, .int 32⟩),     -- params.seqlen_k = 32 (cache capacity = 32 rows per batch slot!)
  (224, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 1024⟩),   -- params.cu_seqlens_k = 1024 (cache_seqlens array)
  (240, ⟨.w64, .int 0⟩),      -- params.leftpad_k = nullptr
  (248, ⟨.w64, .int 0⟩),      -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),      -- params.knew_ptr = nullptr
  (344, ⟨.w64, .int 0⟩),      -- params.cache_batch_idx = nullptr
  (352, ⟨.w64, .int 0⟩),      -- params.block_table = nullptr (unpaged!)
  (372, ⟨.w32, .int 1⟩),      -- params.num_splits = 1
  (442, ⟨.w8,  .int 0⟩)       -- params.is_seqlens_k_cumulative = 0 (cache_seqlens mode)
]

private def paramMemUnpagedOob : Mem ℝ := writeParams paramListUnpagedOob

private theorem rd_paramMemUnpagedOob (a : Addr) :
    paramMemUnpagedOob.rd a = paramListUnpagedOob.lookup a :=
  rd_writeParams_lookup paramListUnpagedOob a

private def memCellsUnpagedOob : List (Addr × Cell ℝ) := [
  (1024, ⟨.w32, .int 72⟩)  -- cache_seqlens[0] = 72 > seqlen_k = 32!
]

private def M_unpagedOob : Mem ℝ := writeParams memCellsUnpagedOob

private theorem rd_M_unpagedOob (a : Addr) :
    M_unpagedOob.rd a = memCellsUnpagedOob.lookup a :=
  rd_writeParams_lookup memCellsUnpagedOob a

private def L_unpagedOob : Launch ℝ := {
  param := paramMemUnpagedOob
  nctaid := ⟨1, 2, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def envUnpagedOobParams : List (Nat × Width × ℤ) := [
  (8,   .w64, 4096),
  (32,  .w64, 4096),
  (56,  .w64, 128),
  (80,  .w64, 128),
  (104, .w32, 1),
  (180, .w32, 1),
  (184, .w32, 32),
  (224, .w64, 0),
  (232, .w64, 1024),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (344, .w64, 0),
  (352, .w64, 0),
  (372, .w32, 1),
  (442, .w8,  0)
]

private def envUnpagedOobCells : List (ℤ × Width × ℤ) := [
  (1024, .w32, 72)
]

private theorem evalInt_unpagedOob {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 0 none envUnpagedOobParams envUnpagedOobCells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_unpagedOob ⟨0, 0, 0⟩ 0 none 0) M_unpagedOob u = some z :=
  evalInt_of_mkConcreteEnv_cells (fun _ h => by cases h)
    (by
      intro p hp
      simp [envUnpagedOobParams] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMemUnpagedOob _).trans rfl)))
    (by
      intro c hc
      simp [envUnpagedOobCells] at hc
      subst hc
      exact ⟨by decide, load_of_rd_some ((rd_M_unpagedOob 1024).trans rfl)⟩)
    hnoInit hev

/-- Formal disproof for `FA2/unfiled/kvcache_unpaged_seqlens_oob`:
On an unpaged KV cache of capacity `seqlen_k = 32` rows per batch slot (`[4096, 12288)` for slot 0),
passing `cache_seqlens[0] = 72 > 32` causes CTA `⟨0, 0, 0⟩`, `tid = 0` to execute `R[25]`
(`site 464`, `k_cache` read at row 64) with `guard = 1` at byte address `20480 = 4096 + 64 * 128 * 2` —
reading past slot 0 (`[4096, 12288)`) directly into batch slot 2 (`k_cache[2, 0, 0, 0..7]`). -/
theorem not_reads_land_kvcache_unpaged_seqlens_oob :
    let r := summary.reads[25]'(by decide)
    r.site = 464 ∧
    InGrid L_unpagedOob summary.ntid ⟨0, 0, 0⟩ 0 ∧
    HoldsIn (cutIterEnv zeroCutVal L_unpagedOob ⟨0, 0, 0⟩ 0 none 0) M_unpagedOob r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_unpagedOob ⟨0, 0, 0⟩ 0 none 0) M_unpagedOob r.addr = some 20480 ∧
    (20480 : ℤ) ≥ 4096 + 32 * 128 * 2 := by
  refine ⟨rfl, ?_, ?_, ?_, by decide⟩
  · have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_unpagedOob ⟨0, 0, 0⟩ 0 none 0) M_unpagedOob
        (summary.reads[25]'(by decide)).guard = some 1 := evalInt_unpagedOob rfl rfl
    rw [holdsIn_iff_evalInt hg]
  · exact evalInt_unpagedOob rfl rfl

/-! ## 8. Counterexample for `FA2/#3097` (Unchecked `cache_batch_idx` Length OOB Read) -/

private def paramList3097 : List (Addr × Cell ℝ) := [
  (8,   ⟨.w64, .int 16384⟩),  -- params.k_ptr = 16384
  (32,  ⟨.w64, .int 16384⟩),  -- params.k_batch_stride = 128 * 128 = 16384
  (56,  ⟨.w64, .int 128⟩),    -- params.k_row_stride = 128
  (80,  ⟨.w64, .int 128⟩),    -- params.k_head_stride = 128
  (104, ⟨.w32, .int 1⟩),      -- params.h_h_k_ratio = 1
  (180, ⟨.w32, .int 1⟩),      -- params.seqlen_q = 1
  (184, ⟨.w32, .int 128⟩),    -- params.seqlen_k = 128
  (224, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_q = nullptr
  (232, ⟨.w64, .int 0⟩),      -- params.cu_seqlens_k = nullptr
  (240, ⟨.w64, .int 0⟩),      -- params.leftpad_k = nullptr
  (248, ⟨.w64, .int 0⟩),      -- params.seqused_k = nullptr
  (264, ⟨.w64, .int 0⟩),      -- params.knew_ptr = nullptr
  (344, ⟨.w64, .int 4096⟩),   -- params.cache_batch_idx = 4096 (short 2-elem tensor: [4096, 4104)!)
  (352, ⟨.w64, .int 0⟩),      -- params.block_table = nullptr
  (372, ⟨.w32, .int 1⟩),      -- params.num_splits = 1
  (442, ⟨.w8,  .int 1⟩)       -- params.is_seqlens_k_cumulative = 1
]

private def paramMem3097 : Mem ℝ := writeParams paramList3097

private theorem rd_paramMem3097 (a : Addr) :
    paramMem3097.rd a = paramList3097.lookup a :=
  rd_writeParams_lookup paramList3097 a

private def memCells3097 : List (Addr × Cell ℝ) := [
  (4104, ⟨.w32, .int 3⟩)  -- adjacent memory past 2-element cache_batch_idx[0..1] holds 3!
]

private def M_3097 : Mem ℝ := writeParams memCells3097

private theorem rd_M_3097 (a : Addr) :
    M_3097.rd a = memCells3097.lookup a :=
  rd_writeParams_lookup memCells3097 a

private def L_3097 : Launch ℝ := {
  param := paramMem3097
  nctaid := ⟨1, 4, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def env3097Params : List (Nat × Width × ℤ) := [
  (8,   .w64, 16384),
  (32,  .w64, 16384),
  (56,  .w64, 128),
  (80,  .w64, 128),
  (104, .w32, 1),
  (180, .w32, 1),
  (184, .w32, 128),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (344, .w64, 4096),
  (352, .w64, 0),
  (372, .w32, 1),
  (442, .w8,  1)
]

private def env3097Cells : List (ℤ × Width × ℤ) := [
  (4104, .w32, 3)
]

private theorem evalInt_3097 {u : SymTerm} {z : ℤ}
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnv ⟨0, 2, 0⟩ 0 none env3097Params env3097Cells) = some z) :
    evalInt (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097 u = some z :=
  evalInt_of_mkConcreteEnv_cells (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3097Params] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3097 _).trans rfl)))
    (by
      intro c hc
      simp [env3097Cells] at hc
      subst hc
      exact ⟨by decide, load_of_rd_some ((rd_M_3097 4104).trans rfl)⟩)
    hnoInit hev

/-- Formal disproof for `FA2/#3097`:
When `B = 4` and `cache_batch_idx` has only 2 entries (`[4096, 4104)`), CTA `⟨0, 2, 0⟩`
(`bidb = 2 ≥ 2`), `tid = 0` computes `t495 = 4104 ≥ 4096 + 2 * 4` (out of bounds of
`cache_batch_idx`), loads adjacent memory `M[4104] = 3`, and issues `R[17]` (`site 405`, `k_cache`)
at byte address `16384 + 3 * 16384 * 2 = 114688` (cache row 3) with `guard = 1`. -/
theorem not_bounds_checked_issue3097 :
    let r := summary.reads[17]'(by decide)
    r.site = 405 ∧
    InGrid L_3097 summary.ntid ⟨0, 2, 0⟩ 0 ∧
    evalInt (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097 t494 = some 1 ∧
    evalInt (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097 t495 = some 4104 ∧
    (4104 : ℤ) ≥ 4096 + 2 * 4 ∧
    HoldsIn (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097 r.guard ∧
    evalInt (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097 r.addr = some 114688 := by
  refine ⟨rfl, ?_, evalInt_3097 rfl rfl, evalInt_3097 rfl rfl, by decide, ?_, evalInt_3097 rfl rfl⟩
  · have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hg : evalInt (cutIterEnv zeroCutVal L_3097 ⟨0, 2, 0⟩ 0 none 0) M_3097
        (summary.reads[17]'(by decide)).guard = some 1 := evalInt_3097 rfl rfl
    rw [holdsIn_iff_evalInt hg]

#print axioms not_writes_land_issue3096
#print axioms not_writes_land_issue3004
#print axioms not_writes_land_issue3039
#print axioms not_launch_fits_zero_seqlen_q
#print axioms not_kv_read_paged_kv_seqlen_k_int32_overflow
#print axioms not_reads_land_varlen_paged_kv_block_table_oob
#print axioms not_reads_land_kvcache_unpaged_seqlens_oob
#print axioms not_bounds_checked_issue3097

end FA_2.flash_fwd_splitkv_kernel.«48a997bdd5».Disproof
