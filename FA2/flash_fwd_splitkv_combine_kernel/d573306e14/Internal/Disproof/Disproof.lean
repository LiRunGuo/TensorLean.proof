import FA2.flash_fwd_splitkv_combine_kernel.d573306e14.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA2/unfiled/splitkv_combine_int32_rows` & `FA2/#3096`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` for
`flash_fwd_splitkv_combine_kernel` (`d573306e14`, `kBlockM = 4`, `kLogMaxSplits = 4`).

Unlike Issue `#3190` (tail rows when `B * H * Lq` is not a multiple of `kBlockM`), this
counterexample satisfies `B * H * Lq = 2^32 ≡ 0 (mod 4)` and evaluates an **in-bounds** row
`[b=1, h=0, i=0]` (`row = 2^31 < B * H * Lq = 2^32`) at CTA `⟨536870912, 0, 0⟩`, `tid = 0`.
Because the kernel computes `row` via 32-bit `shl.b32 ctaid.x, 2` and sign-extends via
`cvt.s64.s32`, `row = 2^31` wraps to `-2^31`, writing `softmax_lse` at
`softmax_lse_ptr - 8 GiB` (`18446744065119649792`) instead of `softmax_lse_ptr + 8 GiB`
(`8589967360`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi1ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec)
open FA_2.flash_fwd_splitkv_combine_kernel.d573306e14.Disproof (summary)

namespace FA_2.flash_fwd_splitkv_combine_kernel.d573306e14.Disproof

/-! ## 1. Concrete Counterexample Launch (`B = 2, H = 32768, Lq = 65536, Nsplit = 2`) -/

private noncomputable def paramList3096 : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 32768⟩),
  (112, ⟨.w64, .int 4096⟩),
  (120, ⟨.w64, .int 65536⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (160, ⟨.w64, .int 32768⟩),
  (168, ⟨.w64, .int 65536⟩),
  (176, ⟨.w32, .int 2⟩),
  (180, ⟨.w32, .int 65536⟩),
  (192, ⟨.w32, .int 128⟩),
  (204, ⟨.w32, .int 128⟩),
  (444, ⟨.w32, .int 2⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private noncomputable def paramMem3096 : Mem ℝ := writeParams paramList3096

private theorem rd_paramMem3096 (a : Addr) : paramMem3096.rd a = paramList3096.lookup a :=
  rd_writeParams_lookup paramList3096 a

private noncomputable def L3096 : Launch ℝ := {
  param := paramMem3096
  nctaid := ⟨1073741824, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def sz3096 : Sizes := {
  B := 2, H := 32768, Lq := 65536, D := 128, Nsplit := 2
}

private def s3096 : (memSpec (𝕜 := ℝ)).State sz3096 := ()

private def i3096 : (memSpec (𝕜 := ℝ)).In sz3096 := {
  oaccum := fun _ _ _ _ _ => (0 : ℝ)
  softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ)
}

private theorem M3096_ex :
    ∃ m : Mem ℝ,
      (∀ k < 2 ^ 41, m.rd (65536 + k * 4) = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩) ∧
      (∀ a, m.rd a = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ ∨ m.rd a = none) :=
  exists_mem_of_range (𝕜 := ℝ) 65536 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ (by decide) (2 ^ 41)

private noncomputable def M3096 : Mem ℝ := M3096_ex.choose

private theorem M3096_hit (k : Nat) (hk : k < 2 ^ 41) :
    M3096.rd (65536 + k * 4) = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ :=
  M3096_ex.choose_spec.1 k hk

private theorem memIntFits_M3096 : MemIntFits M3096 := by
  refine memIntFits_of_rd_num M3096 fun b c hc => ?_
  dsimp only [M3096] at hc
  rcases M3096_ex.choose_spec.2 b with h | h
  · have heq := Option.some.inj (hc.symm.trans h)
    subst heq; exact ⟨.fp32, ((0 : ℝ) : ExtReal ℝ), rfl⟩
  · rw [h] at hc; nomatch hc

private theorem launchFits_L3096 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3096 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(444, Width.w32), (96, Width.w32), (176, Width.w32), (180, Width.w32),
    (168, Width.w64), (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64),
    (465, Width.w8), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem3096 _).trans rfl) (by decide) (by decide))

set_option maxHeartbeats 8000000 in
private theorem pre_3096 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3096) params binding L3096).pre s3096 i3096 M3096 := by
  have i96  := (intAt?_of_rd_int ((rd_paramMem3096 96).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3096 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3096 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3096 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3096 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3096 144).trans rfl)).2
  have i160 := (intAt?_of_rd_int ((rd_paramMem3096 160).trans rfl)).2
  have i168 := (intAt?_of_rd_int ((rd_paramMem3096 168).trans rfl)).2
  have i176 := (intAt?_of_rd_int ((rd_paramMem3096 176).trans rfl)).2
  have i180 := (intAt?_of_rd_int ((rd_paramMem3096 180).trans rfl)).2
  have i192 := (intAt?_of_rd_int ((rd_paramMem3096 192).trans rfl)).2
  have i204 := (intAt?_of_rd_int ((rd_paramMem3096 204).trans rfl)).2
  have i444 := (intAt?_of_rd_int ((rd_paramMem3096 444).trans rfl)).2
  have i464 := (intAt?_of_rd_int ((rd_paramMem3096 464).trans rfl)).2
  have i465 := (intAt?_of_rd_int ((rd_paramMem3096 465).trans rfl)).2
  have hM_load : ∀ k < 2 ^ 41, MemRead.load M3096 (65536 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (M3096_hit k hk)
  have deref_fp32 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3096 M3096 e = some (.pointer p (.float .fp32)) →
      k < 2 ^ 41 →
      p = 65536 + (k : ℤ) * 4 →
      SrcValue.Same (M3096[eval binding params L3096 M3096 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (65536 + (k : ℤ) * 4 < 0) := by omega
    have haddr_eq : (65536 + (k : ℤ) * 4).toNat = 65536 + k * 4 := by omega
    change SrcValue.Same (deref M3096 (eval binding params L3096 M3096 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower, sz3096, s3096, i3096, L3096]
  refine ⟨⟨fun _ _ _ _ _ => by unfold sigmaRange; norm_num,
           fun _ _ _ _ x hx => by
             have hx0 : (0 : ℝ) = x := WithBot.coe_eq_coe.mp hx
             subst hx0; unfold sigmaRange; constructor <;> norm_num⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- oaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 2 at hb_lt; change h_v < 32768 at hh_lt
    change i_v < 65536 at hi_lt; change d_v < 128 at hd_lt
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := (((s_v * 2 + b_v) * 32768 + h_v) * 65536 + i_v) * 128 + d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
            signedBits, i120, i176, i96, i180, i204])
      (by omega) (by push_cast; ring)
  · -- softmax_lseaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 2 at hb_lt; change h_v < 32768 at hh_lt; change i_v < 65536 at hi_lt
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := ((s_v * 2 + b_v) * 32768 + h_v) * 65536 + i_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
            signedBits, i168, i176, i96, i180])
      (by omega) (by push_cast; ring)
  all_goals
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      i96, i112, i120, i128, i136, i144, i176, i180, i192, i204, i444, i464, i465]
    try decide

/-! ## 2. Concrete Thread Evaluation & Main Disproof Theorem -/

private def env3096Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 32768),
  (160, .w64, 32768),
  (176, .w32, 2),
  (180, .w32, 65536),
  (464, .w8,  0),
  (465, .w8,  0)
]

private theorem evalInt_3096 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨536870912, 0, 0⟩ 0 none env3096Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3096 ⟨536870912, 0, 0⟩ 0 none 0) M3096 u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3096Params] at hp
      rcases hp with h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3096 _).trans rfl)))
    hev

set_option maxHeartbeats 16000000 in
/-- Formal disproof of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` due to
`FA2/unfiled/splitkv_combine_int32_rows` (and `FA2/#3096` in `flash_fwd_splitkv_combine_kernel`):
for `B = 2, H = 32768, Lq = 65536, Nsplit = 2` (`B * H * Lq = 2^32 ≡ 0 (mod 4)`, avoiding `#3190`),
thread `tid = 0` in CTA `⟨536870912, 0, 0⟩` writes in-bounds element `softmax_lse[1, 0, 0]`
(`row = 2^31 < 2^32`), but `shl.b32 ctaid.x, 2` sign-extends to `-2^31`, storing at
`18446744065119649792` (`softmax_lse_ptr - 8 GiB`) instead of `8589967360`
(`softmax_lse_ptr + 8 GiB`). -/
theorem not_writes_land_splitkv_combine_int32_rows :
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3096 := fun _ hd => nomatch hd
  have hcuts : summary.CutValSatisfies L3096 M3096 zeroCutVal :=
    summary.cutValSatisfies_of_nil rfl
  have hlen : 0 < summary.writes.length := by
    have h : summary.writes.length = 4 := rfl
    omega
  have hw0_mem : summary.writes[0]'hlen ∈ summary.writes := List.getElem_mem hlen
  have hland0 := hWL L3096 M3096 sz3096 s3096 i3096 zeroCutVal
    launchFits_L3096 memIntFits_M3096 hS pre_3096 hcuts (summary.writes[0]'hlen) hw0_mem
  have hgrid : InGrid L3096 summary.ntid ⟨536870912, 0, 0⟩ 0 := by
    have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv zeroCutVal L3096 ⟨536870912, 0, 0⟩ 0 none 0
  have hloop : (summary.writes[0]'hlen).loop = none := rfl
  have hgd_ev : evalInt env M3096 (summary.writes[0]'hlen).guard = some 1 :=
    evalInt_3096 rfl
  have hgd : HoldsIn env M3096 (summary.writes[0]'hlen).guard := by
    rw [holdsIn_iff_evalInt hgd_ev]
  have hilen : (summary.writes[0]'hlen).elem.indices.length = 3 := rfl
  have hidx_ev : (summary.writes[0]'hlen).elem.indicesAt env M3096 = some [1, 0, 0] := by
    have h0 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[0]'(by omega)) = some 1 :=
      evalInt_3096 rfl
    have h1 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[1]'(by omega)) = some 0 :=
      evalInt_3096 rfl
    have h2 : evalInt env M3096 ((summary.writes[0]'hlen).elem.indices[2]'(by omega)) = some 0 :=
      evalInt_3096 rfl
    have hcons : (summary.writes[0]'hlen).elem.indices =
        [(summary.writes[0]'hlen).elem.indices[0]'(by omega),
         (summary.writes[0]'hlen).elem.indices[1]'(by omega),
         (summary.writes[0]'hlen).elem.indices[2]'(by omega)] := rfl
    change (summary.writes[0]'hlen).elem.indices.mapM (evalInt env M3096) = some [1, 0, 0]
    rw [hcons]; simp [h0, h1, h2]
  have had_ev : evalInt env M3096 (summary.writes[0]'hlen).addr = some 18446744065119649792 :=
    evalInt_3096 rfl
  obtain ⟨-, hstep⟩ := hland0 ⟨536870912, 0, 0⟩ 0 hgrid
  obtain ⟨view, hv1, f_layout, hfl, idx, hidx, start, hstart, hsp, -, hrun⟩ :=
    hstep 0 rfl (by rwa [hloop]) _ rfl
  rw [hloop] at hidx hstart
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec, sz3096] at hv1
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
    have i464 := (intAt?_of_rd_int ((rd_paramMem3096 464).trans rfl)).2
    have i465 := (intAt?_of_rd_int ((rd_paramMem3096 465).trans rfl)).2
    change eval binding params L3096 M3096
        (Layout.Expr.var "params.softmax_lse_ptr" +
          ((Layout.Expr.var "params.seqlenq_ngroups_swapped").ite
            (((((Layout.Expr.lit (h_f : ℤ)).mul (Layout.Expr.var "params.seqlen_q")).add (Layout.Expr.lit (i_f : ℤ))).mul
                  (Layout.Expr.var "params.b")).add (Layout.Expr.lit (b_f : ℤ)))
            ((Layout.Expr.var "params.unpadded_lse").ite
              (((((Layout.Expr.lit (h_f : ℤ)).mul (Layout.Expr.var "params.b")).add (Layout.Expr.lit (b_f : ℤ))).mul
                    (Layout.Expr.var "params.seqlen_q")).add (Layout.Expr.lit (i_f : ℤ)))
              (((((Layout.Expr.lit (b_f : ℤ)).mul (Layout.Expr.var "params.h")).add (Layout.Expr.lit (h_f : ℤ))).mul
                    (Layout.Expr.var "params.seqlen_q")).add (Layout.Expr.lit (i_f : ℤ)))))) =
        some (.pointer p _) at hev_p
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3096,
      signedBits, i96, i160, i176, i180, i464, i465, hb_v, hh_v, hi_v] at hev_p
    rw [← hev_p.1] at hst_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hst_eq
    revert hst_eq; decide
  · have hnot_in := (hpad 0 hsp).1
    dsimp (config := { instances := true }) only [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sz3096] at hnot_in
    exact hnot_in (by
      simp only [Nat.cast_zero, add_zero, Spec.Shape.InShape]
      exact ⟨by decide, by decide, by decide, trivial⟩)

/-! ## 2. Standalone Counterexample for `FA2/#3190` (`softmax_lse` Tail OOB Write when `(B * H * Lq) % kBlockM ≠ 0`) -/

private noncomputable def paramList3190 : List (Addr × Cell ℝ) := [
  (96,  ⟨.w32, .int 1⟩),      -- params.h = 1
  (112, ⟨.w64, .int 16384⟩),  -- params.o_ptr
  (120, ⟨.w64, .int 4096⟩),   -- params.oaccum_ptr
  (128, ⟨.w64, .int 128⟩),    -- params.o_batch_stride
  (136, ⟨.w64, .int 128⟩),    -- params.o_row_stride
  (144, ⟨.w64, .int 128⟩),    -- params.o_head_stride
  (160, ⟨.w64, .int 24576⟩),  -- params.softmax_lse_ptr
  (168, ⟨.w64, .int 4096⟩),   -- params.softmax_lseaccum_ptr
  (176, ⟨.w32, .int 1⟩),      -- params.b = 1
  (180, ⟨.w32, .int 1⟩),      -- params.seqlen_q = 1  (B * H * Lq = 1, NOT divisible by kBlockM = 4!)
  (192, ⟨.w32, .int 128⟩),    -- params.d = 128
  (204, ⟨.w32, .int 128⟩),    -- params.d_rounded = 128
  (444, ⟨.w32, .int 2⟩),      -- params.num_splits = 2
  (464, ⟨.w8,  .int 0⟩),      -- params.unpadded_lse = 0
  (465, ⟨.w8,  .int 0⟩)       -- params.seqlenq_ngroups_swapped = 0
]

private noncomputable def paramMem3190 : Mem ℝ := writeParams paramList3190

private theorem rd_paramMem3190 (a : Addr) :
    paramMem3190.rd a = paramList3190.lookup a :=
  rd_writeParams_lookup paramList3190 a

private noncomputable def L3190 : Launch ℝ := {
  param := paramMem3190
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def sz3190 : Sizes := {
  B := 1, H := 1, Lq := 1, D := 128, Nsplit := 2
}

private def s3190 : (memSpec (𝕜 := ℝ)).State sz3190 := ()

private def i3190 : (memSpec (𝕜 := ℝ)).In sz3190 := {
  oaccum := fun _ _ _ _ _ => (0 : ℝ)
  softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ)
}

private theorem M3190_ex :
    ∃ m : Mem ℝ,
      (∀ k < 256, m.rd (4096 + k * 4) = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩) ∧
      (∀ a, m.rd a = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ ∨ m.rd a = none) :=
  exists_mem_of_range (𝕜 := ℝ) 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ (by decide) 256

private noncomputable def M3190 : Mem ℝ := M3190_ex.choose

private theorem M3190_hit (k : Nat) (hk : k < 256) :
    M3190.rd (4096 + k * 4) = some ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ :=
  M3190_ex.choose_spec.1 k hk

private theorem memIntFits_M3190 : MemIntFits M3190 := by
  refine memIntFits_of_rd_num M3190 fun b c hc => ?_
  dsimp only [M3190] at hc
  rcases M3190_ex.choose_spec.2 b with h | h
  · have heq := Option.some.inj (hc.symm.trans h)
    subst heq; exact ⟨.fp32, ((0 : ℝ) : ExtReal ℝ), rfl⟩
  · rw [h] at hc; nomatch hc

private theorem launchFits_L3190 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3190 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : summary.params = [(444, Width.w32), (96, Width.w32), (176, Width.w32), (180, Width.w32),
    (168, Width.w64), (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64),
    (465, Width.w8), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem3190 _).trans rfl) (by decide) (by decide))

set_option maxHeartbeats 8000000 in
private theorem pre_3190 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3190) params binding L3190).pre s3190 i3190 M3190 := by
  have i96  := (intAt?_of_rd_int ((rd_paramMem3190 96).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3190 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3190 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3190 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3190 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3190 144).trans rfl)).2
  have i160 := (intAt?_of_rd_int ((rd_paramMem3190 160).trans rfl)).2
  have i168 := (intAt?_of_rd_int ((rd_paramMem3190 168).trans rfl)).2
  have i176 := (intAt?_of_rd_int ((rd_paramMem3190 176).trans rfl)).2
  have i180 := (intAt?_of_rd_int ((rd_paramMem3190 180).trans rfl)).2
  have i192 := (intAt?_of_rd_int ((rd_paramMem3190 192).trans rfl)).2
  have i204 := (intAt?_of_rd_int ((rd_paramMem3190 204).trans rfl)).2
  have i444 := (intAt?_of_rd_int ((rd_paramMem3190 444).trans rfl)).2
  have i464 := (intAt?_of_rd_int ((rd_paramMem3190 464).trans rfl)).2
  have i465 := (intAt?_of_rd_int ((rd_paramMem3190 465).trans rfl)).2
  have hM_load : ∀ k < 256, MemRead.load M3190 (4096 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (M3190_hit k hk)
  have deref_fp32 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3190 M3190 e = some (.pointer p (.float .fp32)) →
      k < 256 →
      p = 4096 + (k : ℤ) * 4 →
      SrcValue.Same (M3190[eval binding params L3190 M3190 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (4096 + (k : ℤ) * 4 < 0) := by omega
    have haddr_eq : (4096 + (k : ℤ) * 4).toNat = 4096 + k * 4 := by omega
    change SrcValue.Same (deref M3190 (eval binding params L3190 M3190 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower, sz3190, s3190, i3190, L3190]
  refine ⟨⟨fun _ _ _ _ _ => by unfold sigmaRange; norm_num,
           fun _ _ _ _ x hx => by
             have hx0 : (0 : ℝ) = x := WithBot.coe_eq_coe.mp hx
             subst hx0; unfold sigmaRange; constructor <;> norm_num⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt
    change i_v < 1 at hi_lt; change d_v < 128 at hd_lt
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := (((s_v * 1 + b_v) * 1 + h_v) * 1 + i_v) * 128 + d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3190,
            signedBits, i120, i176, i96, i180, i204])
      (by omega) (by push_cast; ring)
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 1 at hi_lt
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := ((s_v * 1 + b_v) * 1 + h_v) * 1 + i_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3190,
            signedBits, i168, i176, i96, i180])
      (by omega) (by push_cast; ring)
  all_goals
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      i96, i112, i120, i128, i136, i144, i176, i180, i192, i204, i444, i464, i465]
    try decide

private def env3190Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 1),
  (160, .w64, 24576),
  (176, .w32, 1),
  (180, .w32, 1),
  (444, .w32, 2),
  (464, .w8,  0),
  (465, .w8,  0)
]

private theorem evalInt_3190 {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ⟨0, 0, 0⟩ 2 none env3190Params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L3190 ⟨0, 0, 0⟩ 2 none 0) M3190 u = some z :=
  evalInt_of_mkConcreteEnv (fun _ h => by cases h)
    (by
      intro p hp
      simp [env3190Params] at hp
      rcases hp with h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3190 _).trans rfl)))
    hev

set_option maxHeartbeats 16000000 in
/-- Formal disproof of unconditional `summary.WritesLand (memSpec (𝕜 := ℝ))` due to `FA2/#3190`:
For `B = 1, H = 1, Lq = 1, Nsplit = 2` (`B * H * Lq = 1 < kBlockM = 4`), `softmax_lse` has only 1
element at address `24576` (`[24576, 24580)`), yet CTA `⟨0, 0, 0⟩` thread `tid = 2` executes `W[0]`
with `guard = 1` and stores 4 bytes out of bounds at index `[1, 0, 0]` (`1 ≮ B = 1`, address `24580`). -/
theorem not_writes_land_issue3190 :
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3190 := fun _ hd => nomatch hd
  have hcuts : summary.CutValSatisfies L3190 M3190 zeroCutVal :=
    summary.cutValSatisfies_of_nil rfl
  have hlen : 0 < summary.writes.length := by
    have h : summary.writes.length = 4 := rfl
    omega
  have hw0_mem : summary.writes[0]'hlen ∈ summary.writes := List.getElem_mem hlen
  have hland0 := hWL L3190 M3190 sz3190 s3190 i3190 zeroCutVal
    launchFits_L3190 memIntFits_M3190 hS pre_3190 hcuts (summary.writes[0]'hlen) hw0_mem
  have hgrid : InGrid L3190 summary.ntid ⟨0, 0, 0⟩ 2 := by
    have hnt : summary.ntid = 128 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv zeroCutVal L3190 ⟨0, 0, 0⟩ 2 none 0
  have hloop : (summary.writes[0]'hlen).loop = none := rfl
  have hgd_ev : evalInt env M3190 (summary.writes[0]'hlen).guard = some 1 :=
    evalInt_3190 rfl
  have hgd : HoldsIn env M3190 (summary.writes[0]'hlen).guard := by
    rw [holdsIn_iff_evalInt hgd_ev]
  have hilen : (summary.writes[0]'hlen).elem.indices.length = 3 := rfl
  have hidx_ev : (summary.writes[0]'hlen).elem.indicesAt env M3190 = some [1, 0, 0] := by
    have h0 : evalInt env M3190 ((summary.writes[0]'hlen).elem.indices[0]'(by omega)) = some 1 :=
      evalInt_3190 rfl
    have h1 : evalInt env M3190 ((summary.writes[0]'hlen).elem.indices[1]'(by omega)) = some 0 :=
      evalInt_3190 rfl
    have h2 : evalInt env M3190 ((summary.writes[0]'hlen).elem.indices[2]'(by omega)) = some 0 :=
      evalInt_3190 rfl
    have hcons : (summary.writes[0]'hlen).elem.indices =
        [(summary.writes[0]'hlen).elem.indices[0]'(by omega),
         (summary.writes[0]'hlen).elem.indices[1]'(by omega),
         (summary.writes[0]'hlen).elem.indices[2]'(by omega)] := rfl
    change (summary.writes[0]'hlen).elem.indices.mapM (evalInt env M3190) = some [1, 0, 0]
    rw [hcons]; simp [h0, h1, h2]
  obtain ⟨-, hstep⟩ := hland0 ⟨0, 0, 0⟩ 2 hgrid
  obtain ⟨view, hv1, _, _, idx, hidx, _, _, hsp, -, hrun⟩ :=
    hstep 0 rfl (by rwa [hloop]) _ rfl
  rw [hloop] at hidx
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec, sz3190] at hv1
  injection hv1 with hv1_eq; subst hv1_eq
  rcases hrun with hrun | ⟨hbuf, -⟩
  · have hin := (hrun 0 hsp).1
    dsimp (config := { instances := true }) only [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, sz3190] at hin
    simp only [Nat.cast_zero, add_zero, Spec.Shape.InShape] at hin
    obtain ⟨h1, _, _, _⟩ := hin
    omega
  · simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withBuffer,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hbuf
    have hno : ((memSpec (𝕜 := ℝ)).binding "params.softmax_lse_ptr.shape[0]").isSome = false := by decide
    rw [hno] at hbuf
    exact Bool.noConfusion hbuf.1

#print axioms not_writes_land_splitkv_combine_int32_rows
#print axioms not_writes_land_issue3190

end FA_2.flash_fwd_splitkv_combine_kernel.d573306e14.Disproof
