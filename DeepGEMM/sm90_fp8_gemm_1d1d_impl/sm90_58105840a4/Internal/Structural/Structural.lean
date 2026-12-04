import DeepGEMM.sm90_fp8_gemm_1d1d_impl.sm90_58105840a4.Internal.Structural.Summary
import Reconstruct.StructuralReplay

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_fp8_gemm_1d1d_impl` (`58105840a4`, Normal fp8 1D1D persistent TMA GEMM with fp32 TMA
reduce-add epilogue). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open _ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d
  (sm90_fp8_gemm_1d1d_impl_spec)
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types (GemmType)

namespace DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».Structural

/-! ## 1. Bitwise & Arithmetic Helpers -/

private theorem nat_and_255 (x : Nat) : x &&& 255 = x % 256 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 8
  simpa using this

private theorem nat_and_134217720 (x : Nat) (hx : x < 2 ^ 27) :
    x &&& 134217720 = (x / 8) * 8 := by
  have h := int_and_highMask_eq (x := (x : ℤ)) (w := 27) (k := 3)
    (Int.natCast_nonneg x) (by exact_mod_cast hx) (by decide)
  have h1 : (2 ^ 27 - 2 ^ 3 : ℤ).toNat = 134217720 := by decide
  rw [h1, Int.toNat_natCast] at h
  exact_mod_cast h

private theorem nat_and_1073741792 (x : Nat) (hx : x < 2 ^ 30) :
    x &&& 1073741792 = (x / 32) * 32 := by
  have h := int_and_highMask_eq (x := (x : ℤ)) (w := 30) (k := 5)
    (Int.natCast_nonneg x) (by exact_mod_cast hx) (by decide)
  have h1 : (2 ^ 30 - 2 ^ 5 : ℤ).toNat = 1073741792 := by decide
  rw [h1, Int.toNat_natCast] at h
  exact_mod_cast h

section EvalHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_eq_one_of_holdsIn {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm}
    (h : HoldsIn env M₀ t) : evalInt env M₀ t = some 1 := by
  unfold HoldsIn at h
  simp [evalInt, h]

private theorem evalInt_setp_eq_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp .eq { basic := .b, width := .w64 }) a b) =
      some (if va = vb then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Option.map_some]
  simp

private theorem evalInt_sub_s64_wrap {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 }) a b) =
      some ((va - vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w64) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some]

private theorem evalInt_div_s64_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some (va % 2 ^ 64)) (hb : evalInt env M₀ b = some vb)
    (hva_lo : -(2 ^ 63 : ℤ) ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : 0 < vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .div { basic := .s, width := .w64 }) a b) =
      some ((va.tdiv vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  have hsb : toSigned .w64 vb = vb := toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega)
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_w64_emod_eq_self hva_lo hva_hi, hsb,
    show vb ≠ 0 by omega, show ¬ (vb = -1) by omega, Width.bits, Option.map_some, and_false, or_false]

private theorem evalInt_max_s64_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some (vb % 2 ^ 64))
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : -(2 ^ 63 : ℤ) ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) a b) =
      some ((max va vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega),
    toSigned_w64_emod_eq_self hvb_lo hvb_hi, Width.bits, Option.map_some]

private theorem evalInt_sub_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hge : vb ≤ va) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) a b) =
      some (va - vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private theorem evalInt_sub_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hge : vb ≤ va) (hhi : va - vb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .b, width := .w64 }) a b) =
      some (va - vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false, ↓reduceIte,
    Width.bits, Option.map_some, Int.emod_eq_of_lt (b := 2 ^ 64) (by omega) hhi]

private theorem evalInt_mulLo_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hhi : va * vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) a b) =
      some (va * vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some,
    Int.emod_eq_of_lt (b := 2 ^ 32) (by nlinarith) hhi]

private theorem evalInt_madLo_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b c : SymTerm} {va vb vc : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hc : evalInt env M₀ c = some vc)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hvc_lo : 0 ≤ vc) (hvc_hi : vc < 2 ^ 31) (hhi : va * vb + vc < 2 ^ 32) :
    evalInt env M₀ (.app3 (.madLo { basic := .s, width := .w32 }) a b c) =
      some (va * vb + vc) := by
  rw [evalInt]; dsimp only [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    evalVal_of_evalInt hc, Option.bind_some, fn3_evalVal_madLo, Fn3.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvc_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some,
    Int.emod_eq_of_lt (b := 2 ^ 32) (by nlinarith) hhi]

private theorem evalInt_div_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 32) (hvb_pos : 0 < vb) :
    evalInt env M₀ (.app2 (.ibin .div { basic := .u, width := .w32 }) a b) =
      some (va / vb) := by
  rw [evalInt, SymTerm.evalVal]
  have hq_lo : 0 ≤ va / vb := Int.ediv_nonneg hva_lo hvb_pos.le
  have hq_hi : va / vb < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self vb hva_lo) hva_hi
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Option.map_some, show vb ≠ 0 by omega, ↓reduceIte,
    Int.tdiv_eq_ediv_of_nonneg hva_lo, Int.emod_eq_of_lt hq_lo hq_hi]

private theorem evalInt_rem_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hvb_pos : 0 < vb) (hvb_le : vb ≤ 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .rem { basic := .u, width := .w32 }) a b) =
      some (va % vb) := by
  rw [evalInt, SymTerm.evalVal]
  have hr_lo : 0 ≤ va % vb := Int.emod_nonneg va (by omega)
  have hr_hi : va % vb < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos va hvb_pos) hvb_le
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Option.map_some, show vb ≠ 0 by omega, ↓reduceIte,
    Int.tmod_eq_emod_of_nonneg hva_lo, Int.emod_eq_of_lt hr_lo hr_hi]

private theorem evalInt_setp_eq_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) =
      some (if va = vb then 1 else 0) := by
  rw [evalInt_setp_s (c := .eq) (w := .w64) ha hb]
  rw [toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega),
      toSigned_eq_self (w := .w64) hvb_lo (by simp [Width.bits]; omega)]
  simp [Cmp.eval]

/-- Generic 2D TMA address evaluation: `(base + col * elemBytes) + row * ((stride / elemBytes) * elemBytes)`. -/
private theorem eval_tma_2d_addr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {off elemBytes colIdx rowIdx : Nat} {colTerm rowTerm : SymTerm}
    {m : TensorMap} {sm : Nat}
    (hbase_e : evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ))
    (hstr_e : evalInt env M₀ (.var (.tmapStride off 1)) = some (sm : ℤ))
    (helem_pos : 0 < elemBytes) (helem_dvd : elemBytes ∣ 16)
    (hsm_mod : sm % 16 = 0) (hsm_lt : sm < 2 ^ 40) (hbase : m.base < 2 ^ 64)
    (hcol_lt : colIdx < 2 ^ 31) (hrow_lt : rowIdx < 2 ^ 31)
    (hcol_eval : evalInt env M₀ colTerm = some (colIdx : ℤ))
    (hrow_eval : evalInt env M₀ rowTerm = some (rowIdx : ℤ)) :
    evalInt env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase off))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) colTerm) (.const elemBytes)))
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) rowTerm)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes))
            (.const elemBytes))))
      = some (((m.base : ℤ) + ((rowIdx : ℤ) * (sm / elemBytes : ℕ) + colIdx) * elemBytes) % 2 ^ 64) := by
  have helem_hi : (elemBytes : ℤ) ≤ 16 := by
    have := Nat.le_of_dvd (by decide) helem_dvd; omega
  have hcol64 := evalInt_cvt_s32_s64_of_lt hcol_eval (by omega) (by omega)
  have hrow64 := evalInt_cvt_s32_s64_of_lt hrow_eval (by omega) (by omega)
  have hcolBytes : evalInt env M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) colTerm) (.const elemBytes)) =
      some ((colIdx : ℤ) * elemBytes) := by
    rw [evalInt_mulLo64 hcol64 (evalInt_const env M₀ elemBytes), Option.some.injEq]
    have : (colIdx : ℤ) * elemBytes < 2 ^ 64 := by nlinarith
    have : 0 ≤ (colIdx : ℤ) * elemBytes := by positivity
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hb1 := evalInt_add64 (bas := .u) hbase_e hcolBytes
  have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes)) =
      some ((sm / elemBytes : ℕ) : ℤ) := by
    rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by omega)]; norm_cast
  have hsm_mul : evalInt env M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
        (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes))
        (.const elemBytes)) =
      some (((sm / elemBytes : ℕ) : ℤ) * elemBytes) := by
    rw [evalInt_mulLo64 hsd (evalInt_const env M₀ elemBytes), Option.some.injEq]
    have hle : (sm / elemBytes : ℕ) * elemBytes ≤ sm := Nat.div_mul_le_self sm elemBytes
    have : ((sm / elemBytes : ℕ) : ℤ) * elemBytes < 2 ^ 64 := by omega
    have : 0 ≤ ((sm / elemBytes : ℕ) : ℤ) * elemBytes := by positivity
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hrowBytes := evalInt_mulLo64 (bas := .u) hrow64 hsm_mul
  rw [evalInt_add64 (bas := .u) hb1 hrowBytes, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

end EvalHelpers

/-! ## 2. Launch, View Forms & Spec Precondition Extraction -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda rfl ?_ hL
  let p4 : Param := params[4]'(by decide)
  have hp4 : p4 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  intro p hp
  simp only [summary, List.mem_singleton] at hp
  subst hp
  exact ⟨"shape_m", _, 0, .int .w32 false, p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨t, M, N, K, G, Ks⟩
  cases t <;>
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay <;>
    cases hlay
  all_goals
    refine ⟨?_, ?_⟩
    · intro view hv
      dsimp only at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      repeat (first | (rcases hv with rfl | hv; · rfl) | (rw [hv]; rfl))
    · intro view hv
      dsimp only at hv
      simp only [List.mem_singleton] at hv
      rw [hv]
      refine ⟨rfl, ?_⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
        Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  ht       : sz.t = .normal
  hload_32 : MemRead.load L.param 32 .w32 = some (.int (sz.M : ℤ))
  hM_pos   : 0 < sz.M
  hM_lt    : sz.M < 2 ^ 31
  hN       : sz.N = 4096
  hK       : sz.K = 4096
  hG       : sz.G = 1
  hgx      : L.nctaid.x = 132
  hma      : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, sz.M] ∧
               ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
               ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb      : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w8 ∧ mb.dims = [4096, 4096] ∧
               mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
               ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40
  hmsfa    : ∃ msfa : TensorMap, L.tmaps 320 = some msfa ∧ msfa.elem = .w32 ∧
               msfa.dims = [(sz.M + 3) / 4 * 4, 32] ∧
               msfa.wellFormed = true ∧ msfa.base < 2 ^ 64 ∧
               ∃ ssfa : Nat, msfa.strides = [ssfa] ∧ ssfa % 16 = 0 ∧ ssfa < 2 ^ 40
  hmsfb    : ∃ msfb : TensorMap, L.tmaps 448 = some msfb ∧ msfb.elem = .w32 ∧
               msfb.dims = [4096, 32] ∧
               msfb.wellFormed = true ∧ msfb.base < 2 ^ 64 ∧
               ∃ ssfb : Nat, msfb.strides = [ssfb] ∧ ssfb % 16 = 0 ∧ ssfb < 2 ^ 40
  hmcd     : ∃ mcd : TensorMap, L.tmaps 576 = some mcd ∧ mcd.elem = .w32 ∧ mcd.dims = [4096, sz.M] ∧
               mcd.wellFormed = true ∧ mcd.base < 2 ^ 64 ∧
               ∃ scd : Nat, mcd.strides = [scd] ∧ scd % 16 = 0 ∧ scd < 2 ^ 40

private theorem eval_and_of_toInt {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {v : ℤ}
    (h : (eval binding params L M₀ (a.and b)).bind SrcValue.toInt = some v) (hv : v ≠ 0) :
    (∃ va, (eval binding params L M₀ a).bind SrcValue.toInt = some va ∧ va ≠ 0) ∧
    (∃ vb, (eval binding params L M₀ b).bind SrcValue.toInt = some vb ∧ vb ≠ 0) := by
  simp only [eval, Option.bind_eq_bind] at h
  cases hea : eval binding params L M₀ a with
  | none => simp [hea] at h
  | some sva =>
    rw [hea, Option.bind_some] at h
    cases hta : sva.toInt with
    | none => simp [hta] at h
    | some va =>
      rw [hta, Option.bind_some] at h
      split_ifs at h with h0
      · simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
        exact absurd h.symm hv
      · cases heb : eval binding params L M₀ b with
        | none => simp [heb] at h
        | some svb =>
          rw [heb, Option.bind_some] at h
          cases htb : svb.toInt with
          | none => simp [htb] at h
          | some vb =>
            rw [htb, Option.bind_some] at h
            split_ifs at h with hb0
            · exact ⟨⟨va, by simp [hea, hta], h0⟩, ⟨vb, by simp [heb, htb], hb0⟩⟩
            · simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
              exact absurd h.symm hv

private theorem eval_and_ne_real {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Spec.Layout.Expr} {r}
    (h : eval binding params L M₀ (a.and b) = some (.real r)) : False := by
  simp only [Spec.Lowering.eval, Option.bind_eq_bind, Option.pure_def] at h
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at h
  | some va =>
    rw [ha, Option.bind_some] at h
    cases hat : va.toInt with
    | none => simp [hat] at h
    | some xa =>
      rw [hat, Option.bind_some] at h
      split_ifs at h with h0
      · cases h
      · cases hb : eval binding params L M₀ b with
        | none => simp [hb] at h
        | some vb =>
          rw [hb, Option.bind_some] at h
          cases hbt : vb.toInt with
          | none => simp [hbt] at h
          | some xb => simp [hbt] at h

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hload32_all := hL.intParam_facts (off := 32) (w := .w32)
    (by simp [summary]) (by decide)
  obtain ⟨hload32, hint32, hp32_lo, hp32_hi⟩ := hload32_all
  have hpre_orig := hpre
  rcases sz with ⟨t, M, N, K, G, Ks⟩
  have hpre_raw := hpre
  cases t with
  | mGroupedContiguous =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d1d_impl_spec] at hpre_raw
  | mGroupedMasked =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d1d_impl_spec] at hpre_raw
  | batched =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d1d_impl_spec] at hpre_raw
  | kGroupedContiguous =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d1d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, hgt_in, _⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
  | normal =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d1d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, hM_in, hN_in, hK_in, hG_in, hGrid_in, _, hHolds_in⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint32] at hM_in hN_in hK_in hG_in hGrid_in
    have hp32_eq : paramInt L 32 .w32 = (M : ℤ) := by omega
    have hN_eq : N = 4096 := by omega
    have hK_eq : K = 4096 := by omega
    have hG_eq : G = 1 := by omega
    have hgx_eq : L.nctaid.x = 132 := by omega
    have hHolds_toInt : (eval binding params L M₀
        ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
          ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
              (((Layout.Expr.var "shape_m").lt 2147483648).and
                (((Layout.Expr.var "shape_n").lt 2147483648).and
                  ((Layout.Expr.var "shape_k").lt 2147483648))))))).bind SrcValue.toInt = some 1 := by
      have hH0 : SrcValue.Same (eval binding params L M₀
          ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
              ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
                (((Layout.Expr.var "shape_m").lt 2147483648).and
                  (((Layout.Expr.var "shape_n").lt 2147483648).and
                    ((Layout.Expr.var "shape_k").lt 2147483648))))))) (some (.int 1)) := by
        have h := hHolds_in PUnit.unit
        simp only [absent, srcValue, HasSpecEntryType.specEntryType, SpecEntryType.type,
          SpecEntryType.lower, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ↓reduceDIte,
          Option.isNone_some, cast_eq] at h
        exact h
      cases he : eval binding params L M₀ _ with
      | none =>
        rw [he] at hH0; dsimp only [SrcValue.Same] at hH0; cases hH0
      | some sv =>
        rw [he] at hH0
        cases sv with
        | int z =>
          simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0
          subst hH0; rfl
        | pointer _ _ =>
          dsimp only [SrcValue.Same] at hH0; cases hH0
        | real _ => exact False.elim (eval_and_ne_real he)
        | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
    obtain ⟨⟨va0, hva0, hva0_ne⟩, ⟨v1, hv1, hv1_ne⟩⟩ := eval_and_of_toInt hHolds_toInt (by decide)
    obtain ⟨-, ⟨v2, hv2, hv2_ne⟩⟩ := eval_and_of_toInt hv1 hv1_ne
    obtain ⟨-, ⟨v3, hv3, hv3_ne⟩⟩ := eval_and_of_toInt hv2 hv2_ne
    obtain ⟨⟨va3, hva3, hva3_ne⟩, -⟩ := eval_and_of_toInt hv3 hv3_ne
    have hM_pos : 0 < M := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint32] at hva0
      split_ifs at hva0 with hlt
      · omega
      · cases hva0; exact absurd rfl hva0_ne
    have hM_lt : M < 2 ^ 31 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint32] at hva3
      split_ifs at hva3 with hlt
      · omega
      · cases hva3; exact absurd rfl hva3_ne
    rw [hp32_eq] at hload32
    dsimp only [memSpec, MemSpec.of] at hSp
    obtain ⟨_, _, _, _, _, hall⟩ := hSp
    have ⟨_, _, _, htmaps, _, _, _⟩ := hall { t := .normal, M, N, K, G, Ks } s i hpre_orig
    obtain ⟨ht_in, _⟩ := htmaps _ rfl
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at ht_in
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
    rcases ht_in with ⟨ha_map, hsfa_map, hb_map, hsfb_map, hcd_map, _⟩
    have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, M] ∧
        ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
        ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
      have hv := ha_map.1 _ rfl ⟨⟨0, hM_pos⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_a_base" rfl _ 0 (.float .e4m3fn) rfl
        (params[7]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : ma.dims = [4096, M] := by
        cases hd0 : ma.dims with
        | nil => simp [hd0] at hext'
        | cons d0 ds =>
          cases ds with
          | nil => simp [hd0] at hext'
          | cons d1 ds2 =>
            cases ds2 with
            | nil =>
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq] at hext'
              cases hext'; rfl
            | cons _ _ => simp [hd0] at hext'
      have hmw := hT 64 ma hma_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
        cases hs : ma.strides with
        | nil => simp [hs] at hslen
        | cons sa ss =>
          cases ss with
          | nil => exact ⟨sa, rfl, hsf sa (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : ma.elem = .w8 := by
        change some Width.w8 = some ma.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hsa⟩
    have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w8 ∧ mb.dims = [4096, 4096] ∧
        mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
        ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
      have hv := hb_map.1 _ rfl ⟨⟨0, show 0 < N by omega⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_b_base" rfl _ 0 (.float .e4m3fn) rfl
        (params[8]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : mb.dims = [4096, 4096] := by
        cases hd0 : mb.dims with
        | nil => simp [hd0] at hext'
        | cons d0 ds =>
          cases ds with
          | nil => simp [hd0] at hext'
          | cons d1 ds2 =>
            cases ds2 with
            | nil =>
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq] at hext'
              cases hext'; rfl
            | cons _ _ => simp [hd0] at hext'
      have hmw := hT 192 mb hmb_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
        cases hs : mb.strides with
        | nil => simp [hs] at hslen
        | cons sb ss =>
          cases ss with
          | nil => exact ⟨sb, rfl, hsf sb (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : mb.elem = .w8 := by
        change some Width.w8 = some mb.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hsb⟩
    have hmsfa : ∃ msfa : TensorMap, L.tmaps 320 = some msfa ∧ msfa.elem = .w32 ∧
        msfa.dims = [(M + 3) / 4 * 4, 32] ∧
        msfa.wellFormed = true ∧ msfa.base < 2 ^ 64 ∧
        ∃ ssfa : Nat, msfa.strides = [ssfa] ∧ ssfa % 16 = 0 ∧ ssfa < 2 ^ 40 := by
      have hv := hsfa_map.1 _ rfl
        ⟨⟨0, show 0 < (M + 3) / 4 * 4 by omega⟩, ⟨0, show 0 < (K + 127) / 128 by omega⟩, ⟨⟩⟩
        "tensor_map_sfa" rfl _ 0 (.float .fp32) rfl
        (params[9]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨msfa, hmsfa_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : msfa.dims = [(M + 3) / 4 * 4, 32] := by
        cases hd0 : msfa.dims with
        | nil => simp [hd0] at hext'
        | cons d0 ds =>
          cases ds with
          | nil => simp [hd0] at hext'
          | cons d1 ds2 =>
            cases ds2 with
            | nil =>
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq] at hext'
              rcases hext' with ⟨hd0_eq, hd1_eq⟩
              congr 1 <;> omega
            | cons _ _ => simp [hd0] at hext'
      have hmw := hT 320 msfa hmsfa_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hssfa : ∃ ssfa : Nat, msfa.strides = [ssfa] ∧ ssfa % 16 = 0 ∧ ssfa < 2 ^ 40 := by
        cases hs : msfa.strides with
        | nil => simp [hs] at hslen
        | cons ssfa ss =>
          cases ss with
          | nil => exact ⟨ssfa, rfl, hsf ssfa (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : msfa.elem = .w32 := by
        change some Width.w32 = some msfa.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨msfa, hmsfa_eq, helem', hdims, hmw.1, hmw.2.1, hssfa⟩
    have hmsfb : ∃ msfb : TensorMap, L.tmaps 448 = some msfb ∧ msfb.elem = .w32 ∧
        msfb.dims = [4096, 32] ∧
        msfb.wellFormed = true ∧ msfb.base < 2 ^ 64 ∧
        ∃ ssfb : Nat, msfb.strides = [ssfb] ∧ ssfb % 16 = 0 ∧ ssfb < 2 ^ 40 := by
      have hv := hsfb_map.1 _ rfl
        ⟨⟨0, show 0 < (N + 3) / 4 * 4 by omega⟩, ⟨0, show 0 < (K + 127) / 128 by omega⟩, ⟨⟩⟩
        "tensor_map_sfb" rfl _ 0 (.float .fp32) rfl
        (params[10]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨msfb, hmsfb_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : msfb.dims = [4096, 32] := by
        cases hd0 : msfb.dims with
        | nil => simp [hd0] at hext'
        | cons d0 ds =>
          cases ds with
          | nil => simp [hd0] at hext'
          | cons d1 ds2 =>
            cases ds2 with
            | nil =>
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq] at hext'
              rcases hext' with ⟨hd0_eq, hd1_eq⟩
              congr 1 <;> omega
            | cons _ _ => simp [hd0] at hext'
      have hmw := hT 448 msfb hmsfb_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hssfb : ∃ ssfb : Nat, msfb.strides = [ssfb] ∧ ssfb % 16 = 0 ∧ ssfb < 2 ^ 40 := by
        cases hs : msfb.strides with
        | nil => simp [hs] at hslen
        | cons ssfb ss =>
          cases ss with
          | nil => exact ⟨ssfb, rfl, hsf ssfb (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : msfb.elem = .w32 := by
        change some Width.w32 = some msfb.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨msfb, hmsfb_eq, helem', hdims, hmw.1, hmw.2.1, hssfb⟩
    have hmcd : ∃ mcd : TensorMap, L.tmaps 576 = some mcd ∧ mcd.elem = .w32 ∧ mcd.dims = [4096, M] ∧
        mcd.wellFormed = true ∧ mcd.base < 2 ^ 64 ∧
        ∃ scd : Nat, mcd.strides = [scd] ∧ scd % 16 = 0 ∧ scd < 2 ^ 40 := by
      have hv := hcd_map.1 _ rfl
        ⟨⟨0, show 0 < GemmType.dGroups G .normal by simp [GemmType.dGroups]⟩, ⟨0, hM_pos⟩, ⟨0, show 0 < N by omega⟩, ⟨⟩⟩
        "tensor_map_cd" rfl _ 0 (.float .fp32) rfl
        (params[11]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨mcd, hmcd_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : mcd.dims = [4096, M] := by
        cases hd0 : mcd.dims with
        | nil => simp [hd0] at hext'
        | cons d0 ds =>
          cases ds with
          | nil => simp [hd0] at hext'
          | cons d1 ds2 =>
            cases ds2 with
            | nil =>
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq] at hext'
              cases hext'; rfl
            | cons _ _ => simp [hd0] at hext'
      have hmw := hT 576 mcd hmcd_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hscd : ∃ scd : Nat, mcd.strides = [scd] ∧ scd % 16 = 0 ∧ scd < 2 ^ 40 := by
        cases hs : mcd.strides with
        | nil => simp [hs] at hslen
        | cons scd ss =>
          cases ss with
          | nil => exact ⟨scd, rfl, hsf scd (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : mcd.elem = .w32 := by
        change some Width.w32 = some mcd.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨mcd, hmcd_eq, helem', hdims, hmw.1, hmw.2.1, hscd⟩
    exact ⟨rfl, hload32, hM_pos, hM_lt, hN_eq, hK_eq, hG_eq, hgx_eq, hma, hmb, hmsfa, hmsfb, hmcd⟩

/-! ## 3. Persistent Scheduler & Tile Coordinate Replay -/

private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hpM : env (.param 32 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let numBlocks : Nat := mBlk * 32
    let q : Nat := if cid.x < numBlocks then (numBlocks - cid.x - 1) / 132 else 0
    evalInt env M₀ t1 = some (mBlk : ℤ) ∧
    evalInt env M₀ t2 = some (numBlocks : ℤ) ∧
    evalInt env M₀ t3 = some (if cid.x < numBlocks then 1 else 0) ∧
    evalInt env M₀ t26 = some ((q + 1 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t27 ∧
    evalInt env M₀ t65 = some ((q + 1 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t66 := by
  intro mBlk numBlocks q
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hnb_lo : 32 ≤ numBlocks := by dsimp [numBlocks]; omega
  have hnb_hi : numBlocks ≤ 2 ^ 29 := by dsimp [numBlocks]; omega
  have hpM_e : evalInt env M₀ (.var (.param 32 .w32)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hpM]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have ht0 : evalInt env M₀ t0 = some ((sz.M + 127 : ℕ) : ℤ) := by
    dsimp only [t0]
    rw [evalInt_add32 hpM_e (evalInt_const env M₀ 127), Option.some.injEq]; push_cast; omega
  have ht1 : evalInt env M₀ t1 = some (mBlk : ℤ) := by
    dsimp only [t1]
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) ht0, Option.some.injEq]
    dsimp [mBlk]; omega
  have ht2 : evalInt env M₀ t2 = some (numBlocks : ℤ) := by
    dsimp only [t2]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht1, Option.some.injEq]
    dsimp [numBlocks]; push_cast; omega
  have ht3 : evalInt env M₀ t3 = some (if cid.x < numBlocks then 1 else 0) := by
    dsimp only [t3]
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hcx_e ht2
    rw [evalInt_pnot hge, Option.some.injEq]
    simp only [Cmp.eval]
    by_cases h : cid.x < numBlocks
    · have : ¬ ((cid.x : ℤ) ≥ (numBlocks : ℤ)) := by omega
      simp [h, this]
    · have : (cid.x : ℤ) ≥ (numBlocks : ℤ) := by omega
      simp [h, this]
  have ht22 : evalInt env M₀ t22 = some (numBlocks : ℤ) := by
    dsimp only [t22]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t0 (.const 2)) = some (((sz.M + 127) / 4 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht0, Option.some.injEq]; omega
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t0 (.const 2)) (.const 1073741792)) =
        some (numBlocks : ℤ) := by
      rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (1073741792 : ℤ).toNat = 1073741792 from rfl]
      rw [nat_and_1073741792 ((sz.M + 127) / 4) (by omega)]
      dsimp [numBlocks, mBlk]; congr 1; omega
    exact evalInt_cvt_u32_u64 hand (by omega) (by omega)
  have ht2_64 : evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t2) = some (numBlocks : ℤ) :=
    evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
  have ht23 : evalInt env M₀ t23 = some ((132 + cid.x : ℕ) : ℤ) := by
    dsimp only [t23]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.const 132) (.var (.sreg .ctaidX))) =
        some ((132 + cid.x : ℕ) : ℤ) := by
      rw [evalInt_add32 (evalInt_const env M₀ 132) hcx_e, Option.some.injEq]; push_cast; omega
    exact evalInt_cvt_u32_u64 hadd (by omega) (by omega)
  -- Shared persistent trip-count derivation for any term evaluating to `numBlocks` in u64
  have htrip_core : ∀ (nbT : SymTerm),
      evalInt env M₀ nbT = some (numBlocks : ℤ) →
      let subT := SymTerm.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t23
      let addT := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) subT (.const 131)
      let divT := SymTerm.app2 (.ibin .div ⟨.s, .w64⟩) addT (.const 132)
      let maxT := SymTerm.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0) divT
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) maxT (.const 1)) = some ((q + 1 : ℕ) : ℤ) ∧
      HoldsIn env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT))
        (.const 4294967295)) := by
    intro nbT hnbT
    dsimp only
    have hsub := evalInt_sub_s64_wrap hnbT ht23 (by omega) (by omega) (by omega) (by omega)
    have hadd_raw : evalInt env M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t23) (.const 131)) =
        some (((numBlocks : ℤ) - (132 + cid.x : ℕ) + 131) % 2 ^ 64) := by
      rw [evalInt_add64 hsub (evalInt_const env M₀ 131), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    set d : ℤ := (numBlocks : ℤ) - (132 + cid.x : ℕ) + 131 with hd_def
    have hd_lo : -(2 ^ 63 : ℤ) ≤ d := by omega
    have hd_hi : d < 2 ^ 63 := by omega
    have hdiv := evalInt_div_s64_signed hadd_raw (evalInt_const env M₀ 132) hd_lo hd_hi (by decide) (by decide)
    have hq_tdiv : max (0 : ℤ) (d.tdiv 132) = (q : ℤ) := by
      dsimp only [q]
      split_ifs with hlt
      · have hd_nn : 0 ≤ d := by omega
        rw [Int.tdiv_eq_ediv_of_nonneg hd_nn]
        have : 0 ≤ d / 132 := Int.ediv_nonneg hd_nn (by decide)
        rw [max_eq_right this]; omega
      · have hd_neg : -132 < d ∧ d < 0 := by omega
        have htdiv0 : d.tdiv 132 = 0 := by
          rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]
          have : d / 132 = -1 := by omega
          have : d % 132 ≠ 0 := by omega
          split_ifs <;> omega
        rw [htdiv0]; simp
    have htdiv_lo : -(2 ^ 63 : ℤ) ≤ d.tdiv 132 := by
      have : -1 ≤ d.tdiv 132 := by
        by_cases hnn : 0 ≤ d
        · rw [Int.tdiv_eq_ediv_of_nonneg hnn]; omega
        · rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]; split_ifs <;> omega
      omega
    have htdiv_hi : d.tdiv 132 < 2 ^ 63 := by
      by_cases hnn : 0 ≤ d
      · rw [Int.tdiv_eq_ediv_of_nonneg hnn]; omega
      · rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]; split_ifs <;> omega
    have hmax := evalInt_max_s64_signed (evalInt_const env M₀ 0) hdiv (by decide) (by decide) htdiv_lo htdiv_hi
    rw [hq_tdiv, Int.emod_eq_of_lt (by omega) (by dsimp [q]; split_ifs <;> omega)] at hmax
    have hq_hi : q ≤ numBlocks := by dsimp [q]; split_ifs <;> omega
    constructor
    · rw [evalInt_add64 hmax (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega
    · set maxT := SymTerm.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
        (.app2 (.ibin .div ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t23) (.const 131))
          (.const 132))
      have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT) =
          some ((132 * q : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 (evalInt_const env M₀ 132) hmax, Option.some.injEq]; push_cast; omega
      have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT)) =
          some ((132 + cid.x + 132 * q : ℕ) : ℤ) := by
        rw [evalInt_add64 ht23 hmul, Option.some.injEq]; push_cast; omega
      have hbound : 132 + cid.x + 132 * q ≤ 4294967295 := by
        dsimp [q]; split_ifs with hlt
        · have : 132 * ((numBlocks - cid.x - 1) / 132) ≤ numBlocks - cid.x - 1 := Nat.mul_div_le _ _
          omega
        · omega
      have hle := evalInt_setp_s (c := .le) (w := .w64) hadd (evalInt_const env M₀ 4294967295)
      rw [toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (w := .w64) (by decide) (by simp [Width.bits])] at hle
      have hle' : evalInt env M₀
          (.app2 (.setp .le ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT))
            (.const 4294967295)) = some 1 := by
        rw [hle, Option.some.injEq]
        simp only [Cmp.eval, decide_eq_true_eq]
        have : ((132 + cid.x + 132 * q : ℕ) : ℤ) ≤ 4294967295 := by omega
        split_ifs with hc
        · rfl
        · exact absurd this hc
      exact evalVal_of_evalInt hle'
  obtain ⟨ht26, ht27⟩ := htrip_core t22 ht22
  obtain ⟨ht65, ht66⟩ := htrip_core (.app1 (.cvt false .w32 false .w64 .w64) t2) ht2_64
  exact ⟨ht1, ht2, ht3, ht26, ht27, ht65, ht66⟩

private theorem eval_tile_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hcx_nb : cid.x < ((sz.M + 127) / 128) * 32)
    (hiter0 : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1)
    (hpM : env (.param 32 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter0 * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    bIdx < mBlk * 32 ∧ 1 ≤ gSize ∧ gSize ≤ 8 ∧ nBlk < 32 ∧ mBase + mOff < mBlk ∧
    evalInt env M₀ t6 = some (bIdx : ℤ) ∧
    evalInt env M₀ t7 = some ((bIdx % 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t8 = some (mBase : ℤ) ∧
    evalInt env M₀ t9 = some (gSize : ℤ) ∧
    evalInt env M₀ t13 = some (((mOff + mBase) * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t48 = some (mBase : ℤ) ∧
    evalInt env M₀ t49 = some (gSize : ℤ) ∧
    evalInt env M₀ t50 = some (nBlk : ℤ) ∧
    evalInt env M₀ t52 = some (((mOff + mBase) * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t82 = some ((nBlk * 128 : ℕ) : ℤ) ∧
    (iter0 ≠ 0 → evalInt env M₀ t5 = some (bIdx : ℤ)) := by
  intro mBlk bIdx mBase gSize nBlk mOff
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hbIdx_lt : bIdx < mBlk * 32 := by
    have hmul : iter0 * 132 ≤ ((mBlk * 32 - cid.x - 1) / 132) * 132 :=
      Nat.mul_le_mul_right 132 (by omega)
    have hdiv : ((mBlk * 32 - cid.x - 1) / 132) * 132 ≤ mBlk * 32 - cid.x - 1 :=
      Nat.div_mul_le_self _ _
    dsimp [bIdx]; omega
  have hmBase_lt : mBase < mBlk := by dsimp [mBase]; omega
  have hgSize_lo : 1 ≤ gSize := by dsimp [gSize]; omega
  have hgSize_hi : gSize ≤ 8 := by dsimp [gSize]; omega
  have hmod_lt : bIdx % 256 < gSize * 32 := by
    dsimp [gSize]
    by_cases h8 : mBlk - mBase ≤ 8
    · rw [Nat.min_eq_left h8]
      have : mBase * 32 + bIdx % 256 = bIdx := by dsimp [mBase]; omega
      omega
    · rw [Nat.min_eq_right (by omega)]; omega
  have hnBlk_lt : nBlk < 32 := by
    dsimp [nBlk]
    exact (Nat.div_lt_iff_lt_mul hgSize_lo).mpr (by omega)
  have hmOff_lt : mBase + mOff < mBlk := by
    have : mOff < gSize := Nat.mod_lt _ hgSize_lo
    dsimp [gSize] at this; omega
  obtain ⟨ht1, -, -, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM hcx
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit0]
  have hiter0_hi : iter0 < 2 ^ 24 := by omega
  have ht5_nz : iter0 ≠ 0 → evalInt env M₀ t5 = some (bIdx : ℤ) := by
    intro hz
    dsimp only [t5, t4]
    have hsub := evalInt_sub_b64 hit0_e (evalInt_const env M₀ 1) (by omega) (by omega)
    have hmul := evalInt_mulLo_s32 hsub (evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide) (by omega)
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1))
        (.const 1)) = some (iter0 : ℤ) := by
      rw [evalInt_add32 hmul (evalInt_const env M₀ 1), Option.some.injEq]; omega
    have hmad := evalInt_madLo_s32 hadd (evalInt_const env M₀ 132) hcx_e
      (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [hmad, Option.some.injEq]; dsimp [bIdx]; push_cast; ring
  have ht6 : evalInt env M₀ t6 = some (bIdx : ℤ) := by
    dsimp only [t6]
    have hcond := evalInt_setp_eq_b64 hit0_e (evalInt_const env M₀ 0)
    by_cases hz : iter0 = 0
    · have hcond1 : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 })
          (SymTerm.var (Var.iter 0)) (SymTerm.const 0)).evalVal env M₀ = some (.int 1) := by
        have := evalVal_of_evalInt hcond; simp [hz] at this; exact this
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_true hcond1]
      simp only [SymTerm.evalVal, hcx]; dsimp [bIdx]; simp [hz]
    · have hcond0 : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 })
          (SymTerm.var (Var.iter 0)) (SymTerm.const 0)).evalVal env M₀ = some (.int 0) := by
        have := evalVal_of_evalInt hcond; simp [hz] at this; exact this
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_false hcond0]
      exact ht5_nz hz
  have ht7 : evalInt env M₀ t7 = some ((bIdx % 256 : ℕ) : ℤ) := by
    dsimp only [t7]
    rw [evalInt_and32_b ht6 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
  have ht8 : evalInt env M₀ t8 = some (mBase : ℤ) := by
    dsimp only [t8]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t6 (.const 8)) = some ((bIdx / 256 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (8 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht6, Option.some.injEq]; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (3 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hshr, Option.some.injEq]
    dsimp [mBase]; push_cast; omega
  have ht9 : evalInt env M₀ t9 = some (gSize : ℤ) := by
    dsimp only [t9]
    have hsub := evalInt_sub_s32 ht1 ht8 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_min_u32 hsub (evalInt_const env M₀ 8), Option.some.injEq]
    dsimp [gSize]; omega
  have ht13 : evalInt env M₀ t13 = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
    dsimp only [t13]
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t9) = some (mOff : ℤ) := by
      rw [evalInt_rem_u32 ht7 ht9 (by omega) (by omega) (by omega)]; rfl
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t9) t8) =
        some ((mOff + mBase : ℕ) : ℤ) := by
      rw [evalInt_add32 hrem ht8, Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
  have ht48 : evalInt env M₀ t48 = some (mBase : ℤ) := by
    dsimp only [t48]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t6 (.const 5)) = some ((bIdx / 32 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (5 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht6, Option.some.injEq]; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl]
    rw [nat_and_134217720 (bIdx / 32) (by omega)]
    dsimp [mBase]; congr 1; omega
  have ht49 : evalInt env M₀ t49 = some (gSize : ℤ) := by
    dsimp only [t49]
    have hsub := evalInt_sub_s32 ht1 ht48 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_min_u32 hsub (evalInt_const env M₀ 8), Option.some.injEq]
    dsimp [gSize]; omega
  have ht50 : evalInt env M₀ t50 = some (nBlk : ℤ) := by
    dsimp only [t50]
    rw [evalInt_div_u32 ht7 ht49 (by omega) (by omega) (by omega), Option.some.injEq]
    dsimp [nBlk]
  have ht52 : evalInt env M₀ t52 = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
    dsimp only [t52, t51]
    have hmul_eq : nBlk * gSize + mOff = bIdx % 256 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (bIdx % 256) gSize
    have hng_hi : (nBlk : ℤ) * (gSize : ℤ) < 2 ^ 31 := by
      have : nBlk * gSize ≤ bIdx % 256 := by omega
      have : ((nBlk * gSize : ℕ) : ℤ) < 2 ^ 31 := by omega
      simpa using this
    have hmul := evalInt_mulLo_s32 ht50 ht49 (Int.natCast_nonneg _) (by omega) (by omega) (by omega) (by omega)
    have hmul_sub : ((bIdx % 256 : ℕ) : ℤ) - (nBlk : ℤ) * (gSize : ℤ) = (mOff : ℤ) := by
      have : ((nBlk * gSize + mOff : ℕ) : ℤ) = ((bIdx % 256 : ℕ) : ℤ) := by exact_mod_cast hmul_eq
      push_cast at this; omega
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t7 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t50 t49)) =
        some (mOff : ℤ) := by
      rw [evalInt_sub_s32 ht7 hmul (by omega) (by omega) (by nlinarith) hng_hi (by omega), hmul_sub]
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) t7 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t50 t49)) t48) =
        some ((mOff + mBase : ℕ) : ℤ) := by
      rw [evalInt_add32 hsub ht48, Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
  have ht82 : evalInt env M₀ t82 = some ((nBlk * 128 : ℕ) : ℤ) := by
    dsimp only [t82]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht50, Option.some.injEq]
    have hnn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
    have hlt : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
    push_cast; omega
  exact ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, ht6, ht7, ht8, ht9, ht13,
    ht48, ht49, ht50, ht52, ht82, ht5_nz⟩

/-- Shared evaluation of the `selp (iter0 == 0)` scale-factor row indices `t79` (for `sfa`)
and `t90` (for `sfb`). -/
private theorem eval_sf_row_indices {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {iter0 box : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hcx_nb : cid.x < ((sz.M + 127) / 128) * 32)
    (hiter0 : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1)
    (hbox_lt : box < 128)
    (hpM : env (.param 32 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ)))
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter0 * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    evalInt env M₀ t79 = some (((mOff + mBase) * 128 + box % 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t90 = some ((nBlk * 128 + box % 128 : ℕ) : ℤ) := by
  intro mBlk bIdx mBase gSize nBlk mOff
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  obtain ⟨ht1, -, -, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM hcx
  obtain ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, _, _, _, _, _, _, _, _, _, _, ht5_nz⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0 hpM hcx hit0
  change bIdx < mBlk * 32 at hbIdx_lt
  change 1 ≤ gSize at hgSize_lo
  change gSize ≤ 8 at hgSize_hi
  change nBlk < 32 at hnBlk_lt
  change mBase + mOff < mBlk at hmOff_lt
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit0]
  have ht10 : evalInt env M₀ t10 = some ((box % 128 : ℕ) : ℤ) := by
    dsimp only [t10]
    rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]
    norm_cast
  have ht73 : evalInt env M₀ t73 = some ((box % 128 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht10 (by omega) (by omega)
  have ht67 := evalInt_setp_eq_s64 hit0_e (evalInt_const env M₀ 0)
    (Int.natCast_nonneg _) (by omega) (by decide) (by decide)
  have hbranch : ∀ (srcT : SymTerm),
      evalInt env M₀ srcT = some (bIdx : ℤ) →
      let remT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) srcT (.const 255)
      let baseT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) (.const 134217720)
      let gsT := SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t1 baseT) (.const 8)
      let mOff128 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128)
      let mSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) mOff128 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128))
      let n128 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT)) (.const 128)
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) mSum t73) = some (((mOff + mBase) * 128 + box % 128 : ℕ) : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) n128 t73) = some ((nBlk * 128 + box % 128 : ℕ) : ℤ) := by
    intro srcT hsrc
    dsimp only
    set remT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) srcT (.const 255)
    set baseT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) (.const 134217720)
    set gsT := SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t1 baseT) (.const 8)
    have hrem : evalInt env M₀ remT = some ((bIdx % 256 : ℕ) : ℤ) := by
      dsimp only [remT]
      rw [evalInt_and32_b hsrc (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
    have hbase : evalInt env M₀ baseT = some (mBase : ℤ) := by
      dsimp only [baseT]
      have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) = some ((bIdx / 32 : ℕ) : ℤ) := by
        change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (5 : ℕ))) = _
        rw [evalInt_shr32_u (by decide) hsrc, Option.some.injEq]; omega
      rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl]
      rw [nat_and_134217720 (bIdx / 32) (by omega)]
      dsimp [mBase]; congr 1; omega
    have hgs : evalInt env M₀ gsT = some (gSize : ℤ) := by
      dsimp only [gsT]
      have hsub := evalInt_sub_s32 ht1 hbase (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [evalInt_min_u32 hsub (evalInt_const env M₀ 8), Option.some.injEq]
      dsimp [gSize]; omega
    have hmOff_e : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT) = some (mOff : ℤ) := by
      rw [evalInt_rem_u32 hrem hgs (by omega) (by omega) (by omega)]; rfl
    have hnBlk_e : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT) = some (nBlk : ℤ) := by
      rw [evalInt_div_u32 hrem hgs (by omega) (by omega) (by omega)]; norm_cast
    have hmOff64 := evalInt_cvt_s32_s64_of_lt hmOff_e (by omega) (by omega)
    have hbase64 := evalInt_cvt_s32_s64_of_lt hbase (by omega) (by omega)
    have hnBlk64 := evalInt_cvt_s32_s64_of_lt hnBlk_e (Int.natCast_nonneg _) (by omega)
    have hmOff128 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128)) = some ((mOff * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hmOff64 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    have hbase128 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128)) = some ((mBase * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hbase64 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    have hmSum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128))) = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 hmOff128 hbase128, Option.some.injEq]; push_cast; omega
    have hn128 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT)) (.const 128)) = some ((nBlk * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hnBlk64 (evalInt_const env M₀ 128), Option.some.injEq]
      have : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
      have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
      push_cast; omega
    constructor
    · rw [evalInt_add64 hmSum ht73, Option.some.injEq]; push_cast; omega
    · rw [evalInt_add64 hn128 ht73, Option.some.injEq]
      have : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
      have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
      push_cast; omega
  by_cases hz : iter0 = 0
  · have hcond1 : t67.evalVal env M₀ = some (.int 1) := by
      have := evalVal_of_evalInt ht67; simp [hz] at this; exact this
    have hsrc : evalInt env M₀ (.var (.sreg .ctaidX)) = some (bIdx : ℤ) := by
      rw [hcx_e]; dsimp [bIdx]; simp [hz]
    obtain ⟨hm, hn⟩ := hbranch (.var (.sreg .ctaidX)) hsrc
    constructor
    · dsimp only [t79]
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_true hcond1]; exact hm
    · dsimp only [t90]
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_true hcond1]; exact hn
  · have hcond0 : t67.evalVal env M₀ = some (.int 0) := by
      have := evalVal_of_evalInt ht67; simp [hz] at this; exact this
    obtain ⟨hm, hn⟩ := hbranch t5 (ht5_nz hz)
    constructor
    · dsimp only [t79]
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_false hcond0]; exact hm
    · dsimp only [t90]
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_false hcond0]; exact hn

/-! ## 4. Structural Proof Obligations -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s i cuts _ _ _ _ _ _ cl hcl
  simp [summary] at hcl

/-- Helper discharging both `no_padding` and `writes_land` for either write (`rowOff = 0` or `64`). -/
private theorem eval_write_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hit : LoopSummary.InIteration (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 })
      (cutThreadEnv cuts L cid t) M₀ iter)
    (hbox : box < 8192)
    (hgd_t3 : HoldsIn (cutIterBoxEnv cuts L cid t
        (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box) M₀ t3) :
    let env := cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    let colIdx : Nat := nBlk * 128 + box % 128
    let row0 : Nat := (mOff + mBase) * 128 + box / 128
    let row1 : Nat := (mOff + mBase) * 128 + 64 + box / 128
    colIdx < 4096 ∧ row0 < 2 ^ 31 ∧ row1 < 2 ^ 31 ∧
    evalInt env M₀ t11 = some (colIdx : ℤ) ∧
    evalInt env M₀ t18 = some (colIdx : ℤ) ∧
    evalInt env M₀ t16 = some (row0 : ℤ) ∧
    evalInt env M₀ t20 = some (row0 : ℤ) ∧
    evalInt env M₀ t40 = some (row1 : ℤ) ∧
    evalInt env M₀ t42 = some (row1 : ℤ) := by
  intro env mBlk bIdx mBase gSize nBlk mOff colIdx row0 row1
  have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, ht26_t, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  dsimp only [LoopSummary.InIteration] at hit
  obtain ⟨n, hn, hiter_lt⟩ := hit
  rw [ht26_t, Option.some.injEq] at hn; subst hn
  have hpM_e : env (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
  obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
  have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
    have h1 := evalInt_eq_one_of_holdsIn hgd_t3
    rw [ht3_e, Option.some.injEq] at h1
    by_contra hnot; simp [hnot] at h1
  have hiter_lt' : iter < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
    simp only [hcx_nb, ↓reduceIte] at hiter_lt; omega
  obtain ⟨_, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, _, ht7, ht8, ht9, ht13, _, _, _, _, _, _⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter_lt' hpM_e hcx_e hit0_e
  change mBase + mOff < mBlk at hmOff_lt
  change nBlk < 32 at hnBlk_lt
  change 1 ≤ gSize at hgSize_lo
  change gSize ≤ 8 at hgSize_hi
  change evalInt env M₀ t13 = some (((mOff + mBase) * 128 : ℕ) : ℤ) at ht13
  change evalInt env M₀ t7 = some ((bIdx % 256 : ℕ) : ℤ) at ht7
  change evalInt env M₀ t9 = some (gSize : ℤ) at ht9
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hcol_lt : colIdx < 4096 := by dsimp [colIdx]; omega
  have hrow0_s32 : row0 < 2 ^ 31 := by dsimp [row0]; omega
  have hrow1_s32 : row1 < 2 ^ 31 := by dsimp [row1]; omega
  have ht10 : evalInt env M₀ t10 = some ((box % 128 : ℕ) : ℤ) := by
    dsimp only [t10]
    rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]
    norm_cast
  have ht11 : evalInt env M₀ t11 = some (colIdx : ℤ) := by
    dsimp only [t11]
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) t7 t9) = some (nBlk : ℤ) := by
      rw [evalInt_div_u32 ht7 ht9 (by omega) (by omega) (by omega)]; rfl
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .div ⟨.u, .w32⟩) t7 t9) (.const 7)) =
        some ((nBlk * 128 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
      rw [evalInt_shl32 (by decide) hdiv, Option.some.injEq]
      have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
      push_cast; omega
    rw [evalInt_add32 hshl ht10, Option.some.injEq]; dsimp [colIdx]; push_cast; omega
  have ht18 : evalInt env M₀ t18 = some (colIdx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht11 (by omega) (by omega)
  have ht15 : evalInt env M₀ t15 = some ((box / 128 : ℕ) : ℤ) := by
    dsimp only [t15, t14]
    have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
    rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 64) (by omega) (by decide) (by decide), Option.some.injEq]
    omega
  have ht16 : evalInt env M₀ t16 = some (row0 : ℤ) := by
    dsimp only [t16]
    rw [evalInt_add32 ht13 ht15, Option.some.injEq]; dsimp [row0]; push_cast; omega
  have ht20 : evalInt env M₀ t20 = some (row0 : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht16 (by omega) (by omega)
  have ht40 : evalInt env M₀ t40 = some (row1 : ℤ) := by
    dsimp only [t40]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t13 (.const 64)) =
        some (((mOff + mBase) * 128 + 64 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht13 (evalInt_const env M₀ 64), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha ht15, Option.some.injEq]; dsimp [row1]; push_cast; omega
  have ht42 : evalInt env M₀ t42 = some (row1 : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht40 (by omega) (by omega)
  exact ⟨hcol_lt, hrow0_s32, hrow1_s32, ht11, ht18, ht16, ht20, ht40, ht42⟩

private theorem no_padding :
    ∀ w ∈ summary.writes,
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
        (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  dsimp only [memSpec, MemSpec.of]
  intro w hw L M₀ sz s i cuts hL hT _ hSp hpre _ layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  have F := extract_pre_facts hL hT hSp hpre
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  obtain ⟨mcd, hmcd, _, hmcd_dims, _, _, _⟩ := F.hmcd
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · -- Write 0 (`rowOff = 0`)
    dsimp only [InBox] at hit hbox hgd hidx ho ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol_lt, _, _, _, ht18, ht16, ht20, _, _⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 128
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 128
    set env := cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 576 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hmcd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht16 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hidx_val : idx = [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht18] at hidx
      exact hidx.symm
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F s i
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hrow_lt_M hcol_lt hidx_val
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at ho; injection ho with ho_eq; rcases ho_eq with rfl
    refine ⟨0, by decide, ?_⟩
    rw [hidx_val]
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withTolerance,
      Spec.Shape.InShape, hdG]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- Write 1 (`rowOff = 64`)
    dsimp only [InBox] at hit hbox hgd hidx ho ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol_lt, _, _, _, ht18, _, _, ht40, ht42⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 128
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + 64 + box / 128
    set env := cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 576 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hmcd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht40 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hidx_val : idx = [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht42, ht18] at hidx
      exact hidx.symm
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F s i
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hrow_lt_M hcol_lt hidx_val
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at ho; injection ho with ho_eq; rcases ho_eq with rfl
    refine ⟨0, by decide, ?_⟩
    rw [hidx_val]
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withTolerance,
      Spec.Shape.InShape, hdG]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.BoxWritesLand, StructuralSummary.BoxWriteEventLands,
    memSpec, MemSpec.of]
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ w hw
  have F := extract_pre_facts hL hT hSp hpre
  obtain ⟨mcd, hmcd, _, hmcd_dims, _, hmcd_base, scd, hscd, hscd_mod, hscd_lt⟩ := F.hmcd
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · -- Write 0
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, -, -, ht27_t, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨fun _ => ht27_t, ?_⟩
    intro iter hit box hbox hgd layout hlay
    dsimp only [InBox] at hbox
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol_lt, hrow0_s32, _, ht11, ht18, ht16, ht20, _, _⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 128
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 128
    set env := cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 576 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hmcd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht16 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 576)) = some (mcd.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 576 1)) = some (scd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hscd]
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t19)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t20) (t21))) =
        some (((mcd.base : ℤ) + ((rowIdx : ℤ) * (scd / 4 : ℕ) + colIdx) * 4) % 2 ^ 64) := by
      dsimp only [t19, t18, t20, t21]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hscd_mod hscd_lt hmcd_base
        (by omega) hrow0_s32 ht11 ht16
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [SymTerm.const 0, t20, t18] } env M₀ =
        some [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht18]
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hdG]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨eg, em, en, ⟨⟩⟩
    change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heg, hem, hen⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_11" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmcd, hscd, hem, hen]
  · -- Write 1
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, -, -, ht27_t, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨fun _ => ht27_t, ?_⟩
    intro iter hit box hbox hgd layout hlay
    dsimp only [InBox] at hbox
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol_lt, _, hrow1_s32, ht11, ht18, _, _, ht40, ht42⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 128
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + 64 + box / 128
    set env := cutIterBoxEnv cuts L cid t
      (some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 576 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hmcd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht40 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 576)) = some (mcd.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 576 1)) = some (scd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmcd, hscd]
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t19)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t42) (t21))) =
        some (((mcd.base : ℤ) + ((rowIdx : ℤ) * (scd / 4 : ℕ) + colIdx) * 4) % 2 ^ 64) := by
      dsimp only [t19, t18, t42, t21]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hscd_mod hscd_lt hmcd_base
        (by omega) hrow1_s32 ht11 ht40
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [SymTerm.const 0, t42, t18] } env M₀ =
        some [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht42, ht18]
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hdG]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨eg, em, en, ⟨⟩⟩
    change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heg, hem, hen⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_11" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmcd, hscd, hem, hen]

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

private theorem summary_writes_len : summary.writes.length = 2 := by decide
private theorem summary_write0_span : (summary.writes[0]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_write1_span : (summary.writes[1]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_isAtomic_0 : summary.isAtomicAccumView 0 = true := by decide

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.boxOneWriter_of_elems_noPadding_pre (memSpec (𝕜 := 𝕜)) _ no_padding
  intro n₁ n₂ h₁ h₂ hle
  have h1 : n₁ = 0 ∨ n₁ = 1 := by rw [summary_writes_len] at h₁; omega
  have h2 : n₂ = 0 ∨ n₂ = 1 := by rw [summary_writes_len] at h₂; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜))
      summary_write0_span summary_write0_span rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜))
      summary_write0_span summary_write1_span rfl
  · omega
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜))
      summary_write1_span summary_write1_span rfl

theorem elements_written : summary.NestedBoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedBoxElementsWritten, StructuralSummary.NestedBoxElementsWrittenOn,
    memSpec, MemSpec.of]
  intro k hk L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  have ht_eq := F.ht
  clear hL hT hM hSp hpre hcuts F s i
  rcases sz with ⟨t', M', N', K', G', Ks'⟩
  dsimp only at ht_eq; subst ht_eq
  dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  cases k with
  | zero => rw [summary_isAtomic_0] at hk; exact absurd hk (by decide)
  | succ k' => dsimp only at hview; simp [List.getElem?_cons_succ] at hview

/-! ### Read-Event Helpers (4 Tensor Kinds × 4 Unrolled K-Stages) -/

private def readLoop : LoopSummary :=
  { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1,
    site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }

private theorem read_sfa_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {kb32 kb64 : SymTerm}
    (hj : j < 4)
    (hkb32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 →
      evalInt env M₀ kb32 = some ((iter1 * 4 + j : ℕ) : ℤ))
    (hkb64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      iter1 < 8 →
      evalInt env M₀ kb64 = some ((iter1 * 4 + j : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54)
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kb32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kb32) (SymTerm.var (Var.tmapDim 320 1)))))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t62))
        bytes := 4
        loop := some readLoop
        boxElems := some 128
        lift := .elems ({ view := 1, indices := [t79, kb64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht65_t, ht66_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht66_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht65_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 8 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 128) box
    have hpM_e : env (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨hgd_t54, _⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_m_lt⟩ := holdsIn_pbin_and_elim hgd_t54
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, _, _, _, hmOff_lt, _, _, _, _, _, _, _, _, ht52, _, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    obtain ⟨ht79, _⟩ := eval_sf_row_indices F hcx_lt hcx_nb hiter0_lt' hbox hpM_e hcx_e hit0_e hbox_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set mOff : Nat := (bIdx % 256) % gSize
    set mIdx : Nat := (mOff + mBase) * 128 + box % 128
    set kbIdx : Nat := iter1 * 4 + j
    have hM_lt := F.hM_lt
    have hm_s32 : mIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [mIdx]; omega
    have hkb_lt : kbIdx < 32 := by dsimp [kbIdx]; omega
    have ht10 : evalInt env M₀ t10 = some ((box % 128 : ℕ) : ℤ) := by
      dsimp only [t10]
      rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ht53 : evalInt env M₀ t53 = some (mIdx : ℤ) := by
      dsimp only [t53]
      rw [evalInt_add32 ht52 ht10, Option.some.injEq]; dsimp [mIdx]; push_cast; omega
    obtain ⟨msfa, hmsfa, _, hmsfa_dims, _, hmsfa_base, ssfa, hssfa, hssfa_mod, hssfa_lt⟩ := F.hmsfa
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some (((sz.M + 3) / 4 * 4 : ℕ) : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa, hmsfa_dims]
    have hm_lt_pad : mIdx < (sz.M + 3) / 4 * 4 := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht53 hdim0
      have h1 := evalInt_eq_one_of_holdsIn hgd_m_lt
      rw [hcmp, Option.some.injEq] at h1
      simp only [Cmp.eval, decide_eq_true_eq] at h1
      split_ifs at h1 with hlt
      · omega
      · exact absurd h1 (by decide)
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (msfa.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (ssfa : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa, hssfa]
    have hkb32_e := hkb32 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have hkb64_e := hkb64 env iter1 hit1_e hiter1_lt'
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t62))) =
        some (((msfa.base : ℤ) + ((kbIdx : ℤ) * (ssfa / 4 : ℕ) + mIdx) * 4) % 2 ^ 64) := by
      dsimp only [t60, t62]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hssfa_mod hssfa_lt hmsfa_base
        hm_s32 (by omega) ht53 hkb32_e
    have helem_idx : ViewElem.indicesAt { view := 1, indices := [t79, kb64] } env M₀ =
        some [(mIdx : ℤ), (kbIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht79, hkb64_e, mIdx, kbIdx]
    have ht_eq := F.ht; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hK hm_lt_pad
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨em, ekb, ⟨⟩⟩
    change [((em : ℕ) : ℤ), ((ekb : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hem, hekb⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmsfa, hssfa, hem, hekb]
    congr 1; ring

private theorem read_sfb_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {kb32 kb64 : SymTerm}
    (hj : j < 4)
    (hkb32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 →
      evalInt env M₀ kb32 = some ((iter1 * 4 + j : ℕ) : ℤ))
    (hkb64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      iter1 < 8 →
      evalInt env M₀ kb64 = some ((iter1 * 4 + j : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84)
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kb32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kb32) (SymTerm.var (Var.tmapDim 448 1)))))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t87))
        bytes := 4
        loop := some readLoop
        boxElems := some 128
        lift := .elems ({ view := 3, indices := [t90, kb64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht65_t, ht66_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht66_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht65_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 8 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 128) box
    have hpM_e : env (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    obtain ⟨hgd_t3, _⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, _, _, hnBlk_lt, _, _, _, _, _, _, _, _, _, _, ht82, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    obtain ⟨_, ht90⟩ := eval_sf_row_indices F hcx_lt hcx_nb hiter0_lt' hbox hpM_e hcx_e hit0_e hbox_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set nBlk : Nat := (bIdx % 256) / gSize
    set nIdx : Nat := nBlk * 128 + box % 128
    set kbIdx : Nat := iter1 * 4 + j
    have hn_lt : nIdx < 4096 := by dsimp [nIdx]; omega
    have hkb_lt : kbIdx < 32 := by dsimp [kbIdx]; omega
    have ht10 : evalInt env M₀ t10 = some ((box % 128 : ℕ) : ℤ) := by
      dsimp only [t10]
      rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ht83 : evalInt env M₀ t83 = some (nIdx : ℤ) := by
      dsimp only [t83]
      rw [evalInt_add32 ht82 ht10, Option.some.injEq]; dsimp [nIdx]; push_cast; omega
    obtain ⟨msfb, hmsfb, _, _, _, hmsfb_base, ssfb, hssfb, hssfb_mod, hssfb_lt⟩ := F.hmsfb
    have hbase_e : evalInt env M₀ (.var (.tmapBase 448)) = some (msfb.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfb]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 448 1)) = some (ssfb : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfb, hssfb]
    have hkb32_e := hkb32 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have hkb64_e := hkb64 env iter1 hit1_e hiter1_lt'
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t87))) =
        some (((msfb.base : ℤ) + ((kbIdx : ℤ) * (ssfb / 4 : ℕ) + nIdx) * 4) % 2 ^ 64) := by
      dsimp only [t86, t87]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hssfb_mod hssfb_lt hmsfb_base
        (by omega) (by omega) ht83 hkb32_e
    have helem_idx : ViewElem.indicesAt { view := 3, indices := [t90, kb64] } env M₀ =
        some [(nIdx : ℤ), (kbIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht90, hkb64_e, nIdx, kbIdx]
    have ht_eq := F.ht; have hN := F.hN; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hK
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨en, ekb, ⟨⟩⟩
    change [((en : ℕ) : ℤ), ((ekb : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hen, hekb⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_sfb.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_10" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmsfb, hssfb, hen, hekb]
    congr 1; ring

private theorem read_a_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {k32 k64 : SymTerm}
    (hj : j < 4)
    (hk32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 →
      evalInt env M₀ k32 = some ((iter1 * 512 + j * 128 + box % 128 : ℕ) : ℤ))
    (hk64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 →
      evalInt env M₀ k64 = some ((iter1 * 512 + j * 128 + box % 128 : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and))
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (k32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (k32) (SymTerm.var (Var.tmapDim 64 0))))
            (t96))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 64))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t99)
        bytes := 1
        loop := some readLoop
        boxElems := some 16384
        lift := .elems ({ view := 0, indices := [t103, k64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht65_t, ht66_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht66_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht65_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 8 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 16384) box
    have hpM_e : env (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_t96⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_t96
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, hgSize_lo, hgSize_hi, _, hmOff_lt, _, ht7, _, _, _, ht48, ht49, _, ht52, _, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set mOff : Nat := (bIdx % 256) % gSize
    set rowIdx : Nat := (mOff + mBase) * 128 + box / 128
    set kIdx : Nat := iter1 * 512 + j * 128 + box % 128
    have hM_lt := F.hM_lt
    have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
    have hrow_s32 : rowIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [rowIdx]; omega
    have ht94 : evalInt env M₀ t94 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t94, t14]
      have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
      rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide), Option.some.injEq]
      omega
    have ht95 : evalInt env M₀ t95 = some (rowIdx : ℤ) := by
      dsimp only [t95]
      rw [evalInt_add32 ht52 ht94, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    have ht103 : evalInt env M₀ t103 = some (rowIdx : ℤ) := by
      dsimp only [t103, t101, t102, t100]
      have hc94 := evalInt_cvt_s32_s64_of_lt ht94 (by omega) (by omega)
      have hc48 := evalInt_cvt_s32_s64_of_lt ht48 (by omega) (by omega)
      have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t49) = some (mOff : ℤ) := by
        rw [evalInt_rem_u32 ht7 ht49 (by omega) (by omega) (by omega)]; rfl
      have hcrem := evalInt_cvt_s32_s64_of_lt hrem (by omega) (by omega)
      have hm48 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t48) (.const 128)) = some ((mBase * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hc48 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      have hmOff : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t49)) (.const 128)) = some ((mOff * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hcrem (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app1 (.cvt true .w32 false .w64 .w64) t94)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t48) (.const 128))) = some ((box / 128 + mBase * 128 : ℕ) : ℤ) := by
        rw [evalInt_add64 hc94 hm48, Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 ha1 hmOff, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    obtain ⟨ma, hma, _, hma_dims, _, hma_base, sa, hsa, hsa_mod, hsa_lt⟩ := F.hma
    have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht95 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hsa]
    have hk32_e := hk32 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have hk64_e := hk64 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 64))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t99)) =
        some (((ma.base : ℤ) + ((rowIdx : ℤ) * (sa / 1 : ℕ) + kIdx) * 1) % 2 ^ 64) := by
      dsimp only [t99]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsa_mod hsa_lt hma_base
        (by omega) hrow_s32 hk32_e ht95
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [t103, k64] } env M₀ =
        some [(rowIdx : ℤ), (kIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht103, hk64_e, kIdx]
    have ht_eq := F.ht; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hK hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨em, ek, ⟨⟩⟩
    change [((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hem, hek⟩ := he
    refine ⟨_, .float .e4m3fn, .w8, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_a_base.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_7" 0 (.stride 0 1) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hma, hsa, hem, hek]

private theorem read_b_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {k32 k64 : SymTerm}
    (hj : j < 4)
    (hk32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 →
      evalInt env M₀ k32 = some ((iter1 * 512 + j * 128 + box % 128 : ℕ) : ℤ))
    (hk64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 →
      evalInt env M₀ k64 = some ((iter1 * 512 + j * 128 + box % 128 : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and))
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (k32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (k32) (SymTerm.var (Var.tmapDim 192 0))))
            (t107))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 192))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t109)
        bytes := 1
        loop := some readLoop
        boxElems := some 16384
        lift := .elems ({ view := 2, indices := [t110, k64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht65_t, ht66_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht66_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht65_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 8 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 16384) box
    have hpM_e : env (.param 32 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    obtain ⟨hgd_t3, _⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, _, _, hnBlk_lt, _, _, _, _, _, _, _, _, ht50, _, ht82, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set nBlk : Nat := (bIdx % 256) / gSize
    set rowIdx : Nat := nBlk * 128 + box / 128
    set kIdx : Nat := iter1 * 512 + j * 128 + box % 128
    have hrow_lt : rowIdx < 4096 := by dsimp [rowIdx]; omega
    have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
    have ht94 : evalInt env M₀ t94 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t94, t14]
      have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
      rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide), Option.some.injEq]
      omega
    have ht106 : evalInt env M₀ t106 = some (rowIdx : ℤ) := by
      dsimp only [t106]
      rw [evalInt_add32 ht82 ht94, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    have ht110 : evalInt env M₀ t110 = some (rowIdx : ℤ) := by
      dsimp only [t110, t100]
      have hc94 := evalInt_cvt_s32_s64_of_lt ht94 (by omega) (by omega)
      have hc50 := evalInt_cvt_s32_s64_of_lt ht50 (by omega) (by omega)
      have hm50 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t50) (.const 128)) = some ((nBlk * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hc50 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 hc94 hm50, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    obtain ⟨mb, hmb, _, _, _, hmb_base, sb, hsb, hsb_mod, hsb_lt⟩ := F.hmb
    have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
    have hk32_e := hk32 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have hk64_e := hk64 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 192))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t109)) =
        some (((mb.base : ℤ) + ((rowIdx : ℤ) * (sb / 1 : ℕ) + kIdx) * 1) % 2 ^ 64) := by
      dsimp only [t109]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsb_mod hsb_lt hmb_base
        (by omega) (by omega) hk32_e ht106
    have helem_idx : ViewElem.indicesAt { view := 2, indices := [t110, k64] } env M₀ =
        some [(rowIdx : ℤ), (kIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht110, hk64_e, kIdx]
    have ht_eq := F.ht; have hN := F.hN; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G', Ks'⟩
    dsimp only at ht_eq hN hK
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d1d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨en, ek, ⟨⟩⟩
    change [((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hen, hek⟩ := he
    refine ⟨_, .float .e4m3fn, .w8, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_b_base.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d1d_implILj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj4ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EfEEvP13__nv_fp8_e4m3S3_PiP14CUtensorMap_stjjjS5_S5_S5_S5_S5__param_8" 0 (.stride 0 1) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmb, hsb, hen, hek]

/-! ### K-Stage Index Evaluators (`kb` for `sfa`/`sfb`, `k` for `a`/`b`) -/

private theorem eval_t55 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 8) :
    evalInt env M₀ t55 = some ((iter1 * 4 : ℕ) : ℤ) := by
  dsimp only [t55]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  rw [evalInt_mulLo_s32 hit1_e (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide) (by omega),
    Option.some.injEq]; push_cast; ring

private theorem eval_t56 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {box : Nat}
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) (hbox_lt : box < 128) :
    evalInt env M₀ t56 = some 0 := by
  dsimp only [t56, t14]
  have hdiv := evalInt_div_u32 hbox (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
  rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 1) (by omega) (by decide) (by decide), Option.some.injEq]
  omega

private theorem eval_t81 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 8) :
    evalInt env M₀ t81 = some ((iter1 * 4 : ℕ) : ℤ) := by
  dsimp only [t81, t80]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hc := evalInt_cvt_s32_s64_of_lt hit1_e (by omega) (by omega)
  rw [evalInt_mulLo64 hc (evalInt_const env M₀ 4), Option.some.injEq]; push_cast; omega

private theorem eval_t91 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 8) :
    evalInt env M₀ t91 = some ((384 + iter1 * 512 : ℕ) : ℤ) := by
  dsimp only [t91]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hmul := evalInt_mulLo_s32 hit1_e (evalInt_const env M₀ 512) (by omega) (by omega) (by decide) (by decide) (by omega)
  rw [evalInt_add32 (evalInt_const env M₀ 384) hmul, Option.some.injEq]; push_cast; omega

private theorem eval_t104 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 8) :
    evalInt env M₀ t104 = some ((iter1 * 512 : ℕ) : ℤ) := by
  dsimp only [t104, t80]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hc := evalInt_cvt_s32_s64_of_lt hit1_e (by omega) (by omega)
  rw [evalInt_mulLo64 hc (evalInt_const env M₀ 512), Option.some.injEq]; push_cast; omega

private theorem eval_t73 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {box : Nat}
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) (hbox_lt : box < 16384) :
    evalInt env M₀ t73 = some ((box % 128 : ℕ) : ℤ) := by
  dsimp only [t73, t10]
  have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
    rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
  exact evalInt_cvt_s32_s64_of_lt hrem (by omega) (by omega)

theorem read_events_land : summary.NestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ r hr
  have F := extract_pre_facts hL hT hSp hpre
  have hkb0_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 → evalInt env M₀ t57 = some ((iter1 * 4 + 0 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t57]
    rw [evalInt_add32 (eval_t55 hit1 h1) (eval_t56 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb1_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 → evalInt env M₀ t111 = some ((iter1 * 4 + 1 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t111]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t55 (.const 1)) = some ((iter1 * 4 + 1 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t55 hit1 h1) (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (eval_t56 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb2_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 → evalInt env M₀ t123 = some ((iter1 * 4 + 2 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t123]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t55 (.const 2)) = some ((iter1 * 4 + 2 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t55 hit1 h1) (evalInt_const env M₀ 2), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (eval_t56 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb3_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 128 → evalInt env M₀ t135 = some ((iter1 * 4 + 3 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t135]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t55 (.const 3)) = some ((iter1 * 4 + 3 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t55 hit1 h1) (evalInt_const env M₀ 3), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (eval_t56 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb0_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → iter1 < 8 → evalInt env M₀ t81 = some ((iter1 * 4 + 0 : ℕ) : ℤ) := by
    intro env iter1 hit1 h1; rw [eval_t81 hit1 h1]; simp
  have hkb1_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → iter1 < 8 → evalInt env M₀ t115 = some ((iter1 * 4 + 1 : ℕ) : ℤ) := by
    intro env iter1 hit1 h1; dsimp only [t115]
    rw [evalInt_add64 (evalInt_const env M₀ 1) (eval_t81 hit1 h1), Option.some.injEq]; push_cast; omega
  have hkb2_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → iter1 < 8 → evalInt env M₀ t127 = some ((iter1 * 4 + 2 : ℕ) : ℤ) := by
    intro env iter1 hit1 h1; dsimp only [t127]
    rw [evalInt_add64 (evalInt_const env M₀ 2) (eval_t81 hit1 h1), Option.some.injEq]; push_cast; omega
  have hkb3_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → iter1 < 8 → evalInt env M₀ t139 = some ((iter1 * 4 + 3 : ℕ) : ℤ) := by
    intro env iter1 hit1 h1; dsimp only [t139]
    rw [evalInt_add64 (evalInt_const env M₀ 3) (eval_t81 hit1 h1), Option.some.injEq]; push_cast; omega
  have hk0_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t92 = some ((iter1 * 512 + 0 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t92, t10]
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t91 (.const 4294966912)) = some ((iter1 * 512 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t91 hit1 h1) (evalInt_const env M₀ 4294966912), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha hrem, Option.some.injEq]; push_cast; omega
  have hk1_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t117 = some ((iter1 * 512 + 1 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t117, t10]
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t91 (.const 4294967040)) = some ((iter1 * 512 + 128 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t91 hit1 h1) (evalInt_const env M₀ 4294967040), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha hrem, Option.some.injEq]; push_cast; omega
  have hk2_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t129 = some ((iter1 * 512 + 2 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t129, t10]
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t91 (.const 4294967168)) = some ((iter1 * 512 + 256 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t91 hit1 h1) (evalInt_const env M₀ 4294967168), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha hrem, Option.some.injEq]; push_cast; omega
  have hk3_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t141 = some ((iter1 * 512 + 3 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t141, t10]
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    rw [evalInt_add32 (eval_t91 hit1 h1) hrem, Option.some.injEq]; push_cast; omega
  have hk0_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t105 = some ((iter1 * 512 + 0 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t105]
    rw [evalInt_add64 (eval_t104 hit1 h1) (eval_t73 hbox hb), Option.some.injEq]; push_cast; omega
  have hk1_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t121 = some ((iter1 * 512 + 1 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t121]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 128) t104) = some ((128 + iter1 * 512 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 128) (eval_t104 hit1 h1), Option.some.injEq]; push_cast; omega
    rw [evalInt_add64 ha (eval_t73 hbox hb), Option.some.injEq]; push_cast; omega
  have hk2_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t133 = some ((iter1 * 512 + 2 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t133]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 256) t104) = some ((256 + iter1 * 512 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 256) (eval_t104 hit1 h1), Option.some.injEq]; push_cast; omega
    rw [evalInt_add64 ha (eval_t73 hbox hb), Option.some.injEq]; push_cast; omega
  have hk3_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 8 → box < 16384 → evalInt env M₀ t145 = some ((iter1 * 512 + 3 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t145]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 384) t104) = some ((384 + iter1 * 512 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 384) (eval_t104 hit1 h1), Option.some.injEq]; push_cast; omega
    rw [evalInt_add64 ha (eval_t73 hbox hb), Option.some.injEq]; push_cast; omega
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read_sfa_lands F (j := 0) (by decide) hkb0_32 hkb0_64
  · exact read_sfb_lands F (j := 0) (by decide) hkb0_32 hkb0_64
  · exact read_a_lands F (j := 0) (by decide) hk0_32 hk0_64
  · exact read_b_lands F (j := 0) (by decide) hk0_32 hk0_64
  · exact read_sfa_lands F (j := 1) (by decide) hkb1_32 hkb1_64
  · exact read_sfb_lands F (j := 1) (by decide) hkb1_32 hkb1_64
  · exact read_a_lands F (j := 1) (by decide) hk1_32 hk1_64
  · exact read_b_lands F (j := 1) (by decide) hk1_32 hk1_64
  · exact read_sfa_lands F (j := 2) (by decide) hkb2_32 hkb2_64
  · exact read_sfb_lands F (j := 2) (by decide) hkb2_32 hkb2_64
  · exact read_a_lands F (j := 2) (by decide) hk2_32 hk2_64
  · exact read_b_lands F (j := 2) (by decide) hk2_32 hk2_64
  · exact read_sfa_lands F (j := 3) (by decide) hkb3_32 hkb3_64
  · exact read_sfb_lands F (j := 3) (by decide) hkb3_32 hkb3_64
  · exact read_a_lands F (j := 3) (by decide) hk3_32 hk3_64
  · exact read_b_lands F (j := 3) (by decide) hk3_32 hk3_64

/-! ## 5. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.NestedBoxAllStructural (memSpec (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold
  writes_land := writes_land
  read_events_land := read_events_land
  one_writer := one_writer
  elements_written := elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».Structural
