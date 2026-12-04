import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.Structural.Summary
import Reconstruct.StructuralReplay

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_fp8_gemm_1d2d_impl` (`a66a19d11f`, Normal fp8 1D2D persistent TMA GEMM with bf16 TMA store
epilogue and global `sfb` loads). -/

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
open _ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d
  (sm90_fp8_gemm_1d2d_impl_spec sfbGroups)
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types (GemmType)

namespace DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Structural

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

private theorem holdsIn_pbin_and_intro {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 1) (hb : evalInt env M₀ b = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  rfl

private theorem evalInt_setp_eq_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp .eq { basic := .b, width := .w64 }) a b) =
      some (if va = vb then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Option.map_some]
  simp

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

private theorem evalInt_rem_s64_nonneg {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_lo : 0 < vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .rem { basic := .s, width := .w64 }) a b) =
      some (va % vb) := by
  rw [evalInt, SymTerm.evalVal]
  have hsa : toSigned .w64 va = va := toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega)
  have hsb : toSigned .w64 vb = vb := toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega)
  have hr_lo : 0 ≤ va % vb := Int.emod_nonneg va (by omega)
  have hr_hi : va % vb < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos va hvb_lo) (by omega)
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, hsa, hsb,
    show vb ≠ 0 by omega, show ¬ (vb = -1) by omega, Width.bits, Option.map_some, and_false, or_false,
    Int.tmod_eq_emod_of_nonneg hva_lo]
  rw [Int.emod_eq_of_lt hr_lo hr_hi]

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
  let p0 : Param := params[0]'(by decide)
  let p2 : Param := params[2]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hp2 : p2 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  intro p hp
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨"shape_m", _, 0, .int .w32 false, p2, rfl, hp2, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"sfb", _, 0, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨t, M, N, K, G⟩
  cases t <;>
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay <;>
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
      dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      try norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  ht       : sz.t = .normal
  hload_16 : MemRead.load L.param 16 .w32 = some (.int (sz.M : ℤ))
  hload_0  : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0   : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hp0_lo   : 0 ≤ paramInt L 0 .w64
  hp0_hi   : paramInt L 0 .w64 < 2 ^ 64
  hM_pos   : 0 < sz.M
  hM_lt    : sz.M < 2 ^ 31
  hN       : sz.N = 4096
  hK       : sz.K = 4096
  hG       : sz.G = 1
  hgx      : L.nctaid.x = 132
  hgy      : L.nctaid.y = 1
  hgz      : L.nctaid.z = 1
  hma      : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, sz.M] ∧
               ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
               ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb      : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w8 ∧ mb.dims = [4096, 4096] ∧
               mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
               ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40
  hmd      : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, sz.M] ∧
               md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
               ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40
  hmsfa    : ∃ msfa : TensorMap, L.tmaps 448 = some msfa ∧ msfa.elem = .w32 ∧
               msfa.dims = [(sz.M + 3) / 4 * 4, 32] ∧
               msfa.wellFormed = true ∧ msfa.base < 2 ^ 64 ∧
               ∃ ssfa : Nat, msfa.strides = [ssfa] ∧ ssfa % 16 = 0 ∧ ssfa < 2 ^ 40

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
  have hload16_all := hL.intParam_facts (off := 16) (w := .w32)
    (by simp [summary]) (by decide)
  obtain ⟨hload16, hint16, hp16_lo, hp16_hi⟩ := hload16_all
  have hload0_all := hL.intParam_facts (off := 0) (w := .w64)
    (by simp [summary]) (by decide)
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ := hload0_all
  have hpre_orig := hpre
  rcases sz with ⟨t, M, N, K, G⟩
  have hpre_raw := hpre
  cases t with
  | kGroupedContiguous =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec] at hpre_raw
  | mGroupedContiguous =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, hgt_in, _⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
  | mGroupedMasked =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, hgt_in, _⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
  | batched =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
  | normal =>
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_gemm_1d2d_impl_spec,
      Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
    rcases hpre_raw with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, hM_in, hN_in, hK_in, hG_in, hGrid_in, _, hHolds_in⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint16] at hM_in hN_in hK_in hG_in hGrid_in
    have hp16_eq : paramInt L 16 .w32 = (M : ℤ) := by omega
    have hN_eq : N = 4096 := by omega
    have hK_eq : K = 4096 := by omega
    have hG_eq : G = 1 := by omega
    have hgx_eq : L.nctaid.x = 132 := by omega
    have hgy_eq : L.nctaid.y = 1 := by omega
    have hgz_eq : L.nctaid.z = 1 := by omega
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
      | none => rw [he] at hH0; dsimp only [SrcValue.Same] at hH0; cases hH0
      | some sv =>
        rw [he] at hH0
        cases sv with
        | int z => simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0; subst hH0; rfl
        | pointer _ _ => dsimp only [SrcValue.Same] at hH0; cases hH0
        | real _ => exact False.elim (eval_and_ne_real he)
        | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
    obtain ⟨⟨va0, hva0, hva0_ne⟩, ⟨v1, hv1, hv1_ne⟩⟩ := eval_and_of_toInt hHolds_toInt (by decide)
    obtain ⟨-, ⟨v2, hv2, hv2_ne⟩⟩ := eval_and_of_toInt hv1 hv1_ne
    obtain ⟨-, ⟨v3, hv3, hv3_ne⟩⟩ := eval_and_of_toInt hv2 hv2_ne
    obtain ⟨⟨va3, hva3, hva3_ne⟩, -⟩ := eval_and_of_toInt hv3 hv3_ne
    have hM_pos : 0 < M := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint16] at hva0
      split_ifs at hva0 with hlt
      · omega
      · cases hva0; exact absurd rfl hva0_ne
    have hM_lt : M < 2 ^ 31 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint16] at hva3
      split_ifs at hva3 with hlt
      · omega
      · cases hva3; exact absurd rfl hva3_ne
    rw [hp16_eq] at hload16
    dsimp only [memSpec, MemSpec.of] at hSp
    obtain ⟨_, _, _, _, _, hall⟩ := hSp
    have ⟨_, _, _, htmaps, _, _, _⟩ := hall { t := .normal, M, N, K, G } s i hpre_orig
    obtain ⟨ht_in, _⟩ := htmaps _ rfl
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at ht_in
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
    rcases ht_in with ⟨ha_map, hsfa_map, hb_map, _, hd_map, _⟩
    have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, M] ∧
        ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
        ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
      have hv := ha_map.1 _ rfl ⟨⟨0, hM_pos⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .e4m3fn) rfl
        (params[5]'(by decide)) (List.getElem_mem _) rfl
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
      have hv := hb_map.1 _ rfl ⟨⟨0, show 0 < N by omega⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .e4m3fn) rfl
        (params[6]'(by decide)) (List.getElem_mem _) rfl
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
    have hmd : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, M] ∧
        md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
        ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
      have hv := hd_map.1 _ rfl
        ⟨⟨0, show 0 < GemmType.dGroups G .normal by simp [GemmType.dGroups]⟩, ⟨0, hM_pos⟩, ⟨0, show 0 < N by omega⟩, ⟨⟩⟩
        "tensor_map_d" rfl _ 0 (.float .bf16) rfl
        (params[7]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
      have hext' := hext _ rfl
      have hdims : md.dims = [4096, M] := by
        cases hd0 : md.dims with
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
      have hmw := hT 320 md hmd_eq
      obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
      rw [hdims] at hslen
      have hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
        cases hs : md.strides with
        | nil => simp [hs] at hslen
        | cons sd ss =>
          cases ss with
          | nil => exact ⟨sd, rfl, hsf sd (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
      have helem' : md.elem = .w16 := by
        change some Width.w16 = some md.elem at helem; exact (Option.some.inj helem).symm
      exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hsd⟩
    have hmsfa : ∃ msfa : TensorMap, L.tmaps 448 = some msfa ∧ msfa.elem = .w32 ∧
        msfa.dims = [(M + 3) / 4 * 4, 32] ∧
        msfa.wellFormed = true ∧ msfa.base < 2 ^ 64 ∧
        ∃ ssfa : Nat, msfa.strides = [ssfa] ∧ ssfa % 16 = 0 ∧ ssfa < 2 ^ 40 := by
      have hv := hsfa_map.1 _ rfl
        ⟨⟨0, show 0 < GemmType.dGroups G .normal by simp [GemmType.dGroups]⟩,
         ⟨0, show 0 < (M + 3) / 4 * 4 by omega⟩, ⟨0, show 0 < (K + 127) / 128 by omega⟩, ⟨⟩⟩
        "tensor_map_sfa" rfl _ 0 (.float .fp32) rfl
        (params[8]'(by decide)) (List.getElem_mem _) rfl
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
      have hmw := hT 448 msfa hmsfa_eq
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
    exact ⟨rfl, hload16, hload0, hint0, hp0_lo, hp0_hi, hM_pos, hM_lt, hN_eq, hK_eq, hG_eq,
      hgx_eq, hgy_eq, hgz_eq, hma, hmb, hmd, hmsfa⟩

/-! ## 3. Persistent Scheduler & Tile Coordinate Replay -/

private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hpM : env (.param 16 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let numBlocks : Nat := mBlk * 32
    let q : Nat := if cid.x < numBlocks then (numBlocks - cid.x - 1) / 132 else 0
    evalInt env M₀ t1 = some (mBlk : ℤ) ∧
    evalInt env M₀ t2 = some (numBlocks : ℤ) ∧
    evalInt env M₀ t3 = some (if cid.x < numBlocks then 1 else 0) ∧
    evalInt env M₀ t27 = some ((q + 1 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t28 ∧
    evalInt env M₀ t87 = some ((q + 1 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t88 := by
  intro mBlk numBlocks q
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hnb_lo : 32 ≤ numBlocks := by dsimp [numBlocks]; omega
  have hnb_hi : numBlocks ≤ 2 ^ 29 := by dsimp [numBlocks]; omega
  have hpM_e : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.M : ℤ) := by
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
  have ht23 : evalInt env M₀ t23 = some (numBlocks : ℤ) := by
    dsimp only [t23]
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
  have ht24 : evalInt env M₀ t24 = some ((132 + cid.x : ℕ) : ℤ) := by
    dsimp only [t24]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.const 132) (.var (.sreg .ctaidX))) =
        some ((132 + cid.x : ℕ) : ℤ) := by
      rw [evalInt_add32 (evalInt_const env M₀ 132) hcx_e, Option.some.injEq]; push_cast; omega
    exact evalInt_cvt_u32_u64 hadd (by omega) (by omega)
  have htrip_core : ∀ (nbT : SymTerm),
      evalInt env M₀ nbT = some (numBlocks : ℤ) →
      let maxT := SymTerm.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
        (.app2 (.ibin .div ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t24) (.const 131))
          (.const 132))
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) maxT (.const 1)) = some ((q + 1 : ℕ) : ℤ) ∧
      HoldsIn env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t24 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT))
        (.const 4294967295)) := by
    intro nbT hnbT
    dsimp only
    have hsub := evalInt_sub_s64_wrap hnbT ht24 (by omega) (by omega) (by omega) (by omega)
    have hadd_raw : evalInt env M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t24) (.const 131)) =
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
    set maxT := SymTerm.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
      (.app2 (.ibin .div ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) nbT t24) (.const 131))
        (.const 132))
    constructor
    · rw [evalInt_add64 hmax (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega
    · have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT) =
          some ((132 * q : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 (evalInt_const env M₀ 132) hmax, Option.some.injEq]; push_cast; omega
      have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t24 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT)) =
          some ((132 + cid.x + 132 * q : ℕ) : ℤ) := by
        rw [evalInt_add64 ht24 hmul, Option.some.injEq]; push_cast; omega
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
            (.app2 (.ibin .add ⟨.s, .w64⟩) t24 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) maxT))
            (.const 4294967295)) = some 1 := by
        rw [hle, Option.some.injEq]
        simp only [Cmp.eval, decide_eq_true_eq]
        have : ((132 + cid.x + 132 * q : ℕ) : ℤ) ≤ 4294967295 := by omega
        split_ifs with hc
        · rfl
        · exact absurd this hc
      exact evalVal_of_evalInt hle'
  obtain ⟨ht27, ht28⟩ := htrip_core t23 ht23
  obtain ⟨ht87, ht88⟩ := htrip_core (.app1 (.cvt false .w32 false .w64 .w64) t2) ht2_64
  exact ⟨ht1, ht2, ht3, ht27, ht28, ht87, ht88⟩

private theorem eval_tile_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hcx_nb : cid.x < ((sz.M + 127) / 128) * 32)
    (hiter0 : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1)
    (hpM : env (.param 16 .w32) = some (.int (sz.M : ℤ)))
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
    evalInt env M₀ t10 = some (nBlk : ℤ) ∧
    evalInt env M₀ t11 = some ((nBlk * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t16 = some (((mOff + mBase) * 128 : ℕ) : ℤ) ∧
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
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t6 (.const 5)) = some ((bIdx / 32 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (5 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht6, Option.some.injEq]; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl]
    rw [nat_and_134217720 (bIdx / 32) (by omega)]
    dsimp [mBase]; congr 1; omega
  have ht9 : evalInt env M₀ t9 = some (gSize : ℤ) := by
    dsimp only [t9]
    have hsub := evalInt_sub_s32 ht1 ht8 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_min_u32 hsub (evalInt_const env M₀ 8), Option.some.injEq]
    dsimp [gSize]; omega
  have ht10 : evalInt env M₀ t10 = some (nBlk : ℤ) := by
    dsimp only [t10]
    rw [evalInt_div_u32 ht7 ht9 (by omega) (by omega) (by omega), Option.some.injEq]
    dsimp [nBlk]
  have ht11 : evalInt env M₀ t11 = some ((nBlk * 128 : ℕ) : ℤ) := by
    dsimp only [t11]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht10, Option.some.injEq]
    have hnn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
    have hlt : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
    push_cast; omega
  have ht16 : evalInt env M₀ t16 = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
    dsimp only [t16, t15]
    have hmul_eq : nBlk * gSize + mOff = bIdx % 256 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (bIdx % 256) gSize
    have hng_hi : (nBlk : ℤ) * (gSize : ℤ) < 2 ^ 31 := by
      have : nBlk * gSize ≤ bIdx % 256 := by omega
      have : ((nBlk * gSize : ℕ) : ℤ) < 2 ^ 31 := by omega
      simpa using this
    have hmul := evalInt_mulLo_s32 ht10 ht9 (Int.natCast_nonneg _) (by omega) (by omega) (by omega) (by omega)
    have hmul_sub : ((bIdx % 256 : ℕ) : ℤ) - (nBlk : ℤ) * (gSize : ℤ) = (mOff : ℤ) := by
      have : ((nBlk * gSize + mOff : ℕ) : ℤ) = ((bIdx % 256 : ℕ) : ℤ) := by exact_mod_cast hmul_eq
      push_cast at this; omega
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t7 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t10 t9)) =
        some (mOff : ℤ) := by
      rw [evalInt_sub_s32 ht7 hmul (by omega) (by omega) (by nlinarith) hng_hi (by omega), hmul_sub]
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) t7 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t10 t9)) t8) =
        some ((mOff + mBase : ℕ) : ℤ) := by
      rw [evalInt_add32 hsub ht8, Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
  exact ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, ht6, ht7, ht8, ht9, ht10, ht11, ht16, ht5_nz⟩

/-- Shared evaluation of `t110` (`sfa` row index under `selp (iter0 == 0)`). -/
private theorem eval_t110 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {iter0 box : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hcx_nb : cid.x < ((sz.M + 127) / 128) * 32)
    (hiter0 : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1)
    (hbox_lt : box < 128)
    (hpM : env (.param 16 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ)))
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter0 * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let mOff : Nat := (bIdx % 256) % gSize
    evalInt env M₀ t110 = some (((mOff + mBase) * 128 + box % 128 : ℕ) : ℤ) := by
  intro mBlk bIdx mBase gSize mOff
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  obtain ⟨ht1, -, -, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM hcx
  obtain ⟨hbIdx_lt, hgSize_lo, hgSize_hi, _, hmOff_lt, _, _, _, _, _, _, _, ht5_nz⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0 hpM hcx hit0
  change bIdx < mBlk * 32 at hbIdx_lt
  change 1 ≤ gSize at hgSize_lo
  change gSize ≤ 8 at hgSize_hi
  change mBase + mOff < mBlk at hmOff_lt
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit0]
  have ht75 : evalInt env M₀ t75 = some ((box % 128 : ℕ) : ℤ) := by
    dsimp only [t75]
    rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
  have ht95 : evalInt env M₀ t95 = some ((box % 128 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht75 (by omega) (by omega)
  have ht60 := evalInt_setp_eq_s64 hit0_e (evalInt_const env M₀ 0)
    (Int.natCast_nonneg _) (by omega) (by decide) (by decide)
  have hbranch : ∀ (srcT : SymTerm),
      evalInt env M₀ srcT = some (bIdx : ℤ) →
      let remT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) srcT (.const 255)
      let baseT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) (.const 134217720)
      let gsT := SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t1 baseT) (.const 8)
      let mOff128 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128)
      let base128 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128)
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) mOff128 base128) t95) =
        some (((mOff + mBase) * 128 + box % 128 : ℕ) : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) base128 mOff128) t95) =
        some (((mOff + mBase) * 128 + box % 128 : ℕ) : ℤ) := by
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
    have hmOff64 := evalInt_cvt_s32_s64_of_lt hmOff_e (by omega) (by omega)
    have hbase64 := evalInt_cvt_s32_s64_of_lt hbase (by omega) (by omega)
    have hmOff128 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128)) = some ((mOff * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hmOff64 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    have hbase128 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128)) = some ((mBase * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hbase64 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    have hs1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128))) = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 hmOff128 hbase128, Option.some.injEq]; push_cast; omega
    have hs2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) baseT) (.const 128))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) remT gsT)) (.const 128))) = some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 hbase128 hmOff128, Option.some.injEq]; push_cast; omega
    constructor
    · rw [evalInt_add64 hs1 ht95, Option.some.injEq]; push_cast; omega
    · rw [evalInt_add64 hs2 ht95, Option.some.injEq]; push_cast; omega
  dsimp only [t110]
  change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
  by_cases hz : iter0 = 0
  · have hcond1 : t60.evalVal env M₀ = some (.int 1) := by
      have := evalVal_of_evalInt ht60; simp [hz] at this; exact this
    have hsrc : evalInt env M₀ (.var (.sreg .ctaidX)) = some (bIdx : ℤ) := by
      rw [hcx_e]; dsimp [bIdx]; simp [hz]
    rw [evalVal_selp_true hcond1]
    exact (hbranch (.var (.sreg .ctaidX)) hsrc).1
  · have hcond0 : t60.evalVal env M₀ = some (.int 0) := by
      have := evalVal_of_evalInt ht60; simp [hz] at this; exact this
    rw [evalVal_selp_false hcond0]
    exact (hbranch t5 (ht5_nz hz)).2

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

private def writeLoop : LoopSummary :=
  { depth := 0, trips := t27, tripsHold := t28, site := 367, entry := t3 }

private theorem eval_write_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hit : LoopSummary.InIteration (some writeLoop) (cutThreadEnv cuts L cid t) M₀ iter)
    (hbox : box < 8192)
    (hgd_t3 : HoldsIn (cutIterBoxEnv cuts L cid t (some writeLoop) iter (some 8192) box) M₀ t3) :
    let env := cutIterBoxEnv cuts L cid t (some writeLoop) iter (some 8192) box
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    let col0 : Nat := nBlk * 128 + box % 64
    let col1 : Nat := nBlk * 128 + 64 + box % 64
    let rowIdx : Nat := (mOff + mBase) * 128 + box / 64
    col0 < 4096 ∧ col1 < 4096 ∧ rowIdx < 2 ^ 31 ∧
    evalInt env M₀ t13 = some (col0 : ℤ) ∧
    evalInt env M₀ t19 = some (col0 : ℤ) ∧
    evalInt env M₀ t40 = some (col1 : ℤ) ∧
    evalInt env M₀ t42 = some (col1 : ℤ) ∧
    evalInt env M₀ t17 = some (rowIdx : ℤ) ∧
    evalInt env M₀ t20 = some (rowIdx : ℤ) := by
  intro env mBlk bIdx mBase gSize nBlk mOff col0 col1 rowIdx
  have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, ht27_t, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  dsimp only [LoopSummary.InIteration, writeLoop] at hit
  obtain ⟨n, hn, hiter_lt⟩ := hit
  rw [ht27_t, Option.some.injEq] at hn; subst hn
  have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop, cutThreadEnv, withCutVal, threadEnv]
  have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
  obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
  have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
    have h1 := evalInt_eq_one_of_holdsIn hgd_t3
    rw [ht3_e, Option.some.injEq] at h1
    by_contra hnot; simp [hnot] at h1
  have hiter_lt' : iter < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
    simp only [hcx_nb, ↓reduceIte] at hiter_lt; omega
  obtain ⟨_, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, _, _, _, _, _, ht11, ht16, _⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter_lt' hpM_e hcx_e hit0_e
  change mBase + mOff < mBlk at hmOff_lt
  change nBlk < 32 at hnBlk_lt
  change evalInt env M₀ t11 = some ((nBlk * 128 : ℕ) : ℤ) at ht11
  change evalInt env M₀ t16 = some (((mOff + mBase) * 128 : ℕ) : ℤ) at ht16
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hcol0_lt : col0 < 4096 := by dsimp [col0]; omega
  have hcol1_lt : col1 < 4096 := by dsimp [col1]; omega
  have hrow_s32 : rowIdx < 2 ^ 31 := by dsimp [rowIdx]; omega
  have ht12 : evalInt env M₀ t12 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t12]
    rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by decide) (by decide)]; norm_cast
  have ht13 : evalInt env M₀ t13 = some (col0 : ℤ) := by
    dsimp only [t13]
    rw [evalInt_add32 ht11 ht12, Option.some.injEq]; dsimp [col0]; push_cast; omega
  have ht19 : evalInt env M₀ t19 = some (col0 : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht13 (by omega) (by omega)
  have ht40 : evalInt env M₀ t40 = some (col1 : ℤ) := by
    dsimp only [t40]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t11 (.const 64)) = some ((nBlk * 128 + 64 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht11 (evalInt_const env M₀ 64), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha ht12, Option.some.injEq]; dsimp [col1]; push_cast; omega
  have ht42 : evalInt env M₀ t42 = some (col1 : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht40 (by omega) (by omega)
  have ht17 : evalInt env M₀ t17 = some (rowIdx : ℤ) := by
    dsimp only [t17]
    have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by omega) (by decide)
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩)
        (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) (.const 128)) = some ((box / 64 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide), Option.some.injEq]; omega
    rw [evalInt_add32 ht16 hrem, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
  have ht20 : evalInt env M₀ t20 = some (rowIdx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht17 (by omega) (by omega)
  exact ⟨hcol0_lt, hcol1_lt, hrow_s32, ht13, ht19, ht40, ht42, ht17, ht20⟩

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
  obtain ⟨md, hmd, _, hmd_dims, _, _, _⟩ := F.hmd
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · -- Write 0 (`colOff = 0`)
    dsimp only [InBox] at hit hbox hgd hidx ho ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol0_lt, _, _, _, ht19, _, _, ht17, ht20⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    dsimp only [writeLoop] at ht17 ht19 ht20
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 64
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 64
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t27, tripsHold := t28, site := 367, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht17 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hidx_val : idx = [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht19] at hidx
      exact hidx.symm
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F s i
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN hrow_lt_M hcol0_lt hidx_val
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at ho; injection ho with ho_eq; rcases ho_eq with rfl
    refine ⟨0, by decide, ?_⟩
    rw [hidx_val]
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBox,
      Spec.Shape.InShape, hdG]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- Write 1 (`colOff = 64`)
    dsimp only [InBox] at hit hbox hgd hidx ho ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨_, hcol1_lt, _, _, _, _, ht42, ht17, ht20⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    dsimp only [writeLoop] at ht17 ht20 ht42
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + 64 + box % 64
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 64
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t27, tripsHold := t28, site := 367, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht17 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hidx_val : idx = [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht42] at hidx
      exact hidx.symm
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F s i
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN hrow_lt_M hcol1_lt hidx_val
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at ho; injection ho with ho_eq; rcases ho_eq with rfl
    refine ⟨0, by decide, ?_⟩
    rw [hidx_val]
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBox,
      Spec.Shape.InShape, hdG]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.BoxWritesLand, StructuralSummary.BoxWriteEventLands,
    memSpec, MemSpec.of]
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ w hw
  have F := extract_pre_facts hL hT hSp hpre
  obtain ⟨md, hmd, _, hmd_dims, _, hmd_base, sd, hsd, hsd_mod, hsd_lt⟩ := F.hmd
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · -- Write 0
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, -, -, ht28_t, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨fun _ => ht28_t, ?_⟩
    intro iter hit box hbox hgd layout hlay
    dsimp only [InBox] at hit hbox hgd ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨hcol0_lt, _, hrow_s32, ht13, ht19, _, _, ht17, ht20⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    dsimp only [writeLoop] at ht13 ht17 ht19 ht20
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 64
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 64
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t27, tripsHold := t28, site := 367, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht17 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr : evalInt env M₀ t22 =
        some (((md.base : ℤ) + ((rowIdx : ℤ) * (sd / 2 : ℕ) + colIdx) * 2) % 2 ^ 64) := by
      dsimp only [t22, t19, t20, t21]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsd_mod hsd_lt hmd_base
        (by omega) hrow_s32 ht13 ht17
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [SymTerm.const 0, t20, t19] } env M₀ =
        some [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht19]
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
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
    refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_7" 0 (.stride 0 2) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmd, hsd, hem, hen]
  · -- Write 1
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, -, -, ht28_t, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨fun _ => ht28_t, ?_⟩
    intro iter hit box hbox hgd layout hlay
    dsimp only [InBox] at hit hbox hgd ⊢
    obtain ⟨hgd_t3, hgd_rest⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_row
    obtain ⟨_, hcol1_lt, hrow_s32, _, _, ht40, ht42, ht17, ht20⟩ := eval_write_coords F hcx_lt hit hbox hgd_t3
    dsimp only [writeLoop] at ht17 ht20 ht40 ht42
    set colIdx : Nat := (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + 64 + box % 64
    set rowIdx : Nat := ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 64
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t27, tripsHold := t28, site := 367, entry := t3 }) iter (some 8192) box
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht17 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr : evalInt env M₀ t43 =
        some (((md.base : ℤ) + ((rowIdx : ℤ) * (sd / 2 : ℕ) + colIdx) * 2) % 2 ^ 64) := by
      dsimp only [t43, t42, t20, t21]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsd_mod hsd_lt hmd_base
        (by omega) hrow_s32 ht40 ht17
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [SymTerm.const 0, t20, t42] } env M₀ =
        some [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht20, ht42]
    have ht_eq := F.ht; have hN := F.hN
    clear hL hT hSp hpre F
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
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
    refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_7" 0 (.stride 0 2) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmd, hsd, hem, hen]

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

private theorem summary_writes_len : summary.writes.length = 2 := by decide
private theorem summary_write0_span : (summary.writes[0]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_write1_span : (summary.writes[1]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_write0_bytes : (summary.writes[0]'(by rw [summary_writes_len]; decide)).bytes = 2 := by decide
private theorem summary_write1_bytes : (summary.writes[1]'(by rw [summary_writes_len]; decide)).bytes = 2 := by decide

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.boxOneWriter_of_elems_noPadding_pre (memSpec (𝕜 := 𝕜)) _ no_padding
  intro n₁ n₂ h₁ h₂ hle
  have h1 : n₁ = 0 ∨ n₁ = 1 := by rw [summary_writes_len] at h₁; omega
  have h2 : n₂ = 0 ∨ n₂ = 1 := by rw [summary_writes_len] at h₂; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write0_span summary_write0_span rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write0_span summary_write1_span
      (by rw [summary_write0_bytes, summary_write1_bytes])
  · omega
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write1_span summary_write1_span rfl

theorem elements_written : summary.NestedBoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedBoxElementsWritten, StructuralSummary.NestedBoxElementsWrittenOn,
    memSpec, MemSpec.of]
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  have ht_eq := F.ht; have hN := F.hN; have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
  have hk0 : k = 0 := by
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq; subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases k with
    | zero => rfl
    | succ k' => dsimp only at hview; simp [List.getElem?_cons_succ] at hview
  subst hk0
  have hview_shape : ∃ (m n : Nat), m < sz.M ∧ n < 4096 ∧ idx.toInts = [0, (m : ℤ), (n : ℤ)] := by
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN; subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hview_eq; subst hview_eq
    rcases idx with ⟨eg, em, en, ⟨⟩⟩
    have heg : eg.val = 0 := by have hlt : eg.val < 1 := eg.isLt; omega
    exact ⟨em.val, en.val, em.isLt, by have := en.isLt; omega,
      by change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _; simp [heg]⟩
  obtain ⟨m, n, hm_lt, hn_lt, hidx_toInts⟩ := hview_shape
  set mBlk : Nat := (sz.M + 127) / 128
  set mTile : Nat := m / 128
  set nTile : Nat := n / 128
  set mGroup : Nat := mTile / 8
  set mBase : Nat := mGroup * 8
  set mOff : Nat := mTile % 8
  set gSize : Nat := min (mBlk - mBase) 8
  set bIdx : Nat := mGroup * 256 + nTile * gSize + mOff
  have hmTile_lt : mTile < mBlk := by dsimp [mTile, mBlk]; omega
  have hnTile_lt : nTile < 32 := by dsimp [nTile]; omega
  have hgSize_pos : 0 < gSize := by dsimp [gSize, mBase, mGroup]; omega
  have hgSize_le8 : gSize ≤ 8 := Nat.min_le_right _ _
  have hmOff_lt : mOff < gSize := by dsimp [mOff, gSize, mBase, mGroup]; omega
  have hrem_lt256 : nTile * gSize + mOff < 256 := by nlinarith
  have hbIdx_div256 : bIdx / 256 = mGroup := by dsimp only [bIdx]; omega
  have hbIdx_mod256 : bIdx % 256 = nTile * gSize + mOff := by dsimp only [bIdx]; omega
  have hbIdx_lt : bIdx < mBlk * 32 := by
    have hmBase_le : mGroup * 8 ≤ mBlk := by dsimp [mGroup]; omega
    have hmOff_le : mOff < mBlk - mGroup * 8 := by dsimp [mOff, mGroup]; omega
    have hsum : mBlk = mGroup * 8 + (mBlk - mGroup * 8) := by omega
    dsimp only [bIdx, gSize, mBase]
    by_cases h : mBlk - mGroup * 8 ≤ 8
    · rw [Nat.min_eq_left h]; nlinarith
    · rw [Nat.min_eq_right (by omega)]; omega
  set cid : Dim3 := ⟨bIdx % 132, 0, 0⟩
  set iter : Nat := bIdx / 132
  have hcx_lt : cid.x < 132 := Nat.mod_lt _ (by decide)
  have hcx_nb : cid.x < mBlk * 32 := lt_of_le_of_lt (Nat.mod_le _ _) hbIdx_lt
  have hbIdx_eq : cid.x + iter * 132 = bIdx := by dsimp [cid, iter]; omega
  have hiter_lt : iter < (mBlk * 32 - cid.x - 1) / 132 + 1 := by omega
  have hgrid : InGrid L summary.ntid cid 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [F.hgx]; exact hcx_lt
    · rw [F.hgy]; dsimp [cid]; omega
    · rw [F.hgz]; dsimp [cid]; omega
    · dsimp [summary]; decide
  set box : Nat := (m % 128) * 64 + (n % 64)
  have hbox_lt : box < 8192 := by dsimp [box]; omega
  have hpM_t : cutThreadEnv cuts L cid 0 (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid 0 (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, ht27_t, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  have hit_pf : LoopSummary.InIteration (some writeLoop) (cutThreadEnv cuts L cid 0) M₀ iter := by
    dsimp only [LoopSummary.InIteration, writeLoop]
    refine ⟨_, ht27_t, ?_⟩
    have hcx_nb' : cid.x < (sz.M + 127) / 128 * 32 := hcx_nb
    simp only [hcx_nb', ↓reduceIte]; exact_mod_cast hiter_lt
  set env := cutIterBoxEnv cuts L cid 0 (some writeLoop) iter (some 8192) box
  have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop, cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
  have hgd_t3_1 : evalInt env M₀ t3 = some 1 := by
    rw [ht3_e]; have hcx_nb' : cid.x < (sz.M + 127) / 128 * 32 := hcx_nb; simp [hcx_nb']
  have hgd_t3 : HoldsIn env M₀ t3 := evalVal_of_evalInt hgd_t3_1
  obtain ⟨_, _, _, ht13, ht19, ht40, ht42, ht17, ht20⟩ := eval_write_coords F hcx_lt hit_pf hbox_lt hgd_t3
  -- Simplify tile coordinates back to `(m, n)`
  have hnBlk_eq : (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = nTile := by
    rw [hbIdx_eq, hbIdx_div256, hbIdx_mod256]
    change (nTile * gSize + mOff) / gSize = nTile
    rw [Nat.mul_comm, Nat.mul_add_div hgSize_pos, Nat.div_eq_of_lt hmOff_lt, add_zero]
  have hmOff_eq : (cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = mOff := by
    rw [hbIdx_eq, hbIdx_div256, hbIdx_mod256]
    change (nTile * gSize + mOff) % gSize = mOff
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmOff_lt]
  have hrow_eq : ((cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 +
      (cid.x + iter * 132) / 256 * 8) * 128 + box / 64 = m := by
    rw [hmOff_eq, hbIdx_eq, hbIdx_div256]
    dsimp only [mOff, mGroup, mTile, box]; omega
  rw [hrow_eq] at ht17 ht20
  obtain ⟨md, hmd, _, hmd_dims, _, _, _⟩ := F.hmd
  have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 4096 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop,
      cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, writeLoop,
      cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
  have ht18_1 : evalInt env M₀ t18 = some 1 := by
    dsimp only [t18]
    have hge := evalInt_setp_s (c := .ge) (w := .w32) ht17 (evalInt_const env M₀ 0)
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits])] at hge
    have hge1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t17 (.const 0)) = some 1 := by
      rw [hge, Option.some.injEq]; simp [Cmp.eval]
    have hlt := evalInt_setp_u (c := .lt) (w := .w32) ht17 hdim1
    have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t17 (.var (.tmapDim 320 1))) = some 1 := by
      rw [hlt, Option.some.injEq]; simp [Cmp.eval, show (m : ℤ) < (sz.M : ℤ) by omega]
    exact holdsIn_pbin_and_intro hge1 hlt1
  by_cases hlow : n % 128 < 64
  · -- Write 0 covers `n % 128 < 64`
    have hcol_eq : (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + box % 64 = n := by
      rw [hnBlk_eq]; dsimp only [nTile, box]; omega
    rw [hcol_eq] at ht13 ht19
    refine ⟨summary.writes[0]'(by rw [summary_writes_len]; decide), List.getElem_mem _, rfl,
      cid, 0, iter, box, hgrid, hit_pf, hbox_lt, ?_, by simp [summary, runPos], ?_⟩
    · -- HoldsIn write0.guard
      have ht14_1 : evalInt env M₀ t14 = some 1 := by
        dsimp only [t14]
        have hge := evalInt_setp_s (c := .ge) (w := .w32) ht13 (evalInt_const env M₀ 0)
        rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
            toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits])] at hge
        have hge1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t13 (.const 0)) = some 1 := by
          rw [hge, Option.some.injEq]; simp [Cmp.eval]
        have hlt := evalInt_setp_u (c := .lt) (w := .w32) ht13 hdim0
        have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t13 (.var (.tmapDim 320 0))) = some 1 := by
          rw [hlt, Option.some.injEq]; simp [Cmp.eval, show (n : ℤ) < 4096 by omega]
        exact holdsIn_pbin_and_intro hge1 hlt1
      exact evalVal_of_evalInt (holdsIn_pbin_and_intro hgd_t3_1 (holdsIn_pbin_and_intro ht14_1 ht18_1))
    · -- indicesAt
      rw [hidx_toInts]
      dsimp only [writeLoop] at ht20 ht19
      simp [summary, ViewElem.indicesAt, evalInt_const, ht20, ht19, env, writeLoop, bumpLast, runPos]
  · -- Write 1 covers `64 ≤ n % 128`
    have hcol_eq : (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 * 128 + 64 + box % 64 = n := by
      rw [hnBlk_eq]; dsimp only [nTile, box]; omega
    rw [hcol_eq] at ht40 ht42
    refine ⟨summary.writes[1]'(by rw [summary_writes_len]; decide), List.getElem_mem _, rfl,
      cid, 0, iter, box, hgrid, hit_pf, hbox_lt, ?_, by simp [summary, runPos], ?_⟩
    · -- HoldsIn write1.guard
      have ht41_1 : evalInt env M₀ t41 = some 1 := by
        dsimp only [t41]
        have hge := evalInt_setp_s (c := .ge) (w := .w32) ht40 (evalInt_const env M₀ 0)
        rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
            toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits])] at hge
        have hge1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t40 (.const 0)) = some 1 := by
          rw [hge, Option.some.injEq]; simp [Cmp.eval]
        have hlt := evalInt_setp_u (c := .lt) (w := .w32) ht40 hdim0
        have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t40 (.var (.tmapDim 320 0))) = some 1 := by
          rw [hlt, Option.some.injEq]; simp [Cmp.eval, show (n : ℤ) < 4096 by omega]
        exact holdsIn_pbin_and_intro hge1 hlt1
      exact evalVal_of_evalInt (holdsIn_pbin_and_intro hgd_t3_1 (holdsIn_pbin_and_intro ht41_1 ht18_1))
    · rw [hidx_toInts]
      dsimp only [writeLoop] at ht20 ht42
      simp [summary, ViewElem.indicesAt, evalInt_const, ht20, ht42, env, writeLoop, bumpLast, runPos]

/-! ### Read-Event Helpers (`sfb` Global Loads + 3 TMA Tensor Kinds × 8 K-Stages) -/

private theorem read_sfb_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {gdRest : SymTerm} :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 389
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t51) (gdRest)
        addr := t59
        bytes := 4
        loop := some writeLoop
        lift := .elems ({ view := 3, indices := [SymTerm.const 0, t71, t72] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have ht_lt : t < 384 := by have := hg.2.2.2; dsimp [summary] at this; exact this
  have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, ht27_t, ht28_t, -, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨trivial, fun outers houters _ => by
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, writeLoop] at houters
    subst houters; exact ht28_t⟩, ?_⟩
  intro outers houters iter0 hit0 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, writeLoop] at houters
  subst houters
  dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, writeLoop] at hit0
  obtain ⟨n0, hn0, hiter0_lt⟩ := hit0
  rw [ht27_t, Option.some.injEq] at hn0; subst hn0
  set env := cutNestedIterBoxEnv cuts L cid t (some writeLoop) [] iter0 none box
  have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
      writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp0_e : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
      writeLoop, cutThreadEnv, withCutVal, threadEnv]
  have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨hgd_t51, _⟩ := holdsIn_pbin_and_elim hgd
  obtain ⟨hgd_t3, hgd_t50⟩ := holdsIn_pbin_and_elim hgd_t51
  obtain ⟨hgd_ge32, hgd_le63⟩ := holdsIn_pbin_and_elim hgd_t50
  -- Extract `32 ≤ t < 64` from `t50`
  have ht_ge32 : 32 ≤ t := by
    have hlt := evalInt_setp_u (c := .lt) (w := .w32) htid_e (evalInt_const env M₀ 32)
    have hpn := evalInt_pnot hlt
    have h1 := evalInt_eq_one_of_holdsIn hgd_ge32
    rw [hpn, Option.some.injEq] at h1
    by_contra hnot
    simp [Cmp.eval, show (t : ℤ) < 32 by omega] at h1
  have ht49 : evalInt env M₀ t49 = some ((t - 32 : ℕ) : ℤ) := by
    dsimp only [t49]
    rw [evalInt_add32 htid_e (evalInt_const env M₀ 4294967264), Option.some.injEq]; omega
  have ht_lt64 : t < 64 := by
    have hgt := evalInt_setp_u (c := .gt) (w := .w32) ht49 (evalInt_const env M₀ 31)
    have hpn := evalInt_pnot hgt
    have h1 := evalInt_eq_one_of_holdsIn hgd_le63
    rw [hpn, Option.some.injEq] at h1
    by_contra hnot
    simp [Cmp.eval, show (31 : ℤ) < ((t - 32 : ℕ) : ℤ) by omega] at h1
  obtain ⟨ht1, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
  have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
    have h1 := evalInt_eq_one_of_holdsIn hgd_t3
    rw [ht3_e, Option.some.injEq] at h1
    by_contra hnot; simp [hnot] at h1
  have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
    simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
  obtain ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, _, _, _, _, _, ht10, _, _, ht5_nz⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
  set mBlk : Nat := (sz.M + 127) / 128
  set bIdx : Nat := cid.x + iter0 * 132
  set mBase : Nat := (bIdx / 256) * 8
  set gSize : Nat := min (mBlk - mBase) 8
  set nBlk : Nat := (bIdx % 256) / gSize
  set lane : Nat := t - 32
  change bIdx < mBlk * 32 at hbIdx_lt
  change 1 ≤ gSize at hgSize_lo
  change gSize ≤ 8 at hgSize_hi
  change nBlk < 32 at hnBlk_lt
  change evalInt env M₀ t10 = some (nBlk : ℤ) at ht10
  have hlane_lt : lane < 32 := by dsimp [lane]; omega
  -- Evaluate `t59 = param(0) + ((lane + nBlk * 32) << 2)`
  have ht58 : evalInt env M₀ t58 = some ((nBlk * 32 + lane : ℕ) : ℤ) := by
    dsimp only [t58]
    have h49_64 := evalInt_cvt_u32_u64 ht49 (by omega) (by omega)
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t10 (.const 5)) = some ((nBlk * 32 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (5 : ℕ))) = _
      rw [evalInt_shl32 (by decide) ht10, Option.some.injEq]
      have : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
      have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
      push_cast; omega
    have hshl64 := evalInt_cvt_u32_u64 hshl (by omega) (by omega)
    rw [evalInt_add64 h49_64 hshl64, Option.some.injEq]
    have : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
    have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
    dsimp [lane]; push_cast; omega
  have ht59 : evalInt env M₀ t59 = some ((paramInt L 0 .w64 + ((nBlk * 32 + lane : ℕ) : ℤ) * 4) % 2 ^ 64) := by
    dsimp only [t59]
    have hshl2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) t58 (.const 2)) = some (((nBlk * 32 + lane : ℕ) : ℤ) * 4) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const (2 : ℕ))) = _
      rw [evalInt_shl64 (by decide) ht58, Option.some.injEq]
      have : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
      have : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
      push_cast; omega
    rw [evalInt_add64 hp0_e hshl2]
  -- Evaluate `t71 = nBlk` and `t72 = lane`
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hcx_val : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx_e]
  have hit0_val : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0_e]
  have ht60 := evalInt_setp_eq_s64 hit0_val (evalInt_const env M₀ 0)
    (Int.natCast_nonneg _) (by omega) (by decide) (by decide)
  have hlin_branch : ∀ (srcT : SymTerm),
      evalInt env M₀ srcT = some (bIdx : ℤ) →
      let remT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) srcT (.const 255)
      let baseT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) (.const 134217720)
      let gsT := SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t1 baseT) (.const 8)
      let n32T := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT)) (.const 32)
      let linT := SymTerm.app2 (.ibin .sub ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) n32T (.var .tid)) (.const 32)
      evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) linT (.const 32)) = some (nBlk : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) linT (.const 32)) = some (lane : ℤ) := by
    intro srcT hsrc
    dsimp only
    set remT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) srcT (.const 255)
    set baseT := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) srcT (.const 5)) (.const 134217720)
    set gsT := SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t1 baseT) (.const 8)
    set n32T := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT)) (.const 32)
    set linT := SymTerm.app2 (.ibin .sub ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) n32T (.var .tid)) (.const 32)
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
    have hn_e : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) remT gsT) = some (nBlk : ℤ) := by
      rw [evalInt_div_u32 hrem hgs (by omega) (by omega) (by omega)]; norm_cast
    have hn_nn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
    have hn_lt32 : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
    have hn64 := evalInt_cvt_u32_u64 hn_e hn_nn (by omega)
    have hn32 : evalInt env M₀ n32T = some ((nBlk * 32 : ℕ) : ℤ) := by
      dsimp only [n32T]
      rw [evalInt_mulLo64 hn64 (evalInt_const env M₀ 32), Option.some.injEq]; push_cast; omega
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) n32T (.var .tid)) = some ((nBlk * 32 + t : ℕ) : ℤ) := by
      rw [evalInt_add64 hn32 htid_e, Option.some.injEq]; push_cast; omega
    have hlin : evalInt env M₀ linT = some ((nBlk * 32 + lane : ℕ) : ℤ) := by
      dsimp only [linT]
      have hs := evalInt_sub_s64_wrap hadd (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide)
      rw [hs, Option.some.injEq]; dsimp [lane]; omega
    constructor
    · have hlin' : evalInt env M₀ linT = some (((nBlk * 32 + lane : ℕ) : ℤ) % 2 ^ 64) := by
        rw [hlin, Int.emod_eq_of_lt (by omega) (by omega)]
      have hd := evalInt_div_s64_signed hlin' (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide)
      rw [hd, Option.some.injEq, Int.tdiv_eq_ediv_of_nonneg (by omega)]; push_cast; omega
    · rw [evalInt_rem_s64_nonneg hlin (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide),
        Option.some.injEq]; push_cast; omega
  have ht71_72 : evalInt env M₀ t71 = some (nBlk : ℤ) ∧ evalInt env M₀ t72 = some (lane : ℤ) := by
    by_cases hz : iter0 = 0
    · have hcond1 : t60.evalVal env M₀ = some (.int 1) := by
        have := evalVal_of_evalInt ht60; simp [hz] at this; exact this
      have hsrc : evalInt env M₀ (.var (.sreg .ctaidX)) = some (bIdx : ℤ) := by
        rw [hcx_val]; dsimp [bIdx]; simp [hz]
      obtain ⟨hdiv, hrem⟩ := hlin_branch (.var (.sreg .ctaidX)) hsrc
      constructor
      · dsimp only [t71]
        change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
        rw [evalVal_selp_true hcond1]; exact hdiv
      · dsimp only [t72]
        change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
        rw [evalVal_selp_true hcond1]; exact hrem
    · have hcond0 : t60.evalVal env M₀ = some (.int 0) := by
        have := evalVal_of_evalInt ht60; simp [hz] at this; exact this
      obtain ⟨hdiv, hrem⟩ := hlin_branch t5 (ht5_nz hz)
      constructor
      · dsimp only [t71]
        change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
        rw [evalVal_selp_false hcond0]; exact hdiv
      · dsimp only [t72]
        change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
        rw [evalVal_selp_false hcond0]; exact hrem
  have helem_idx : ViewElem.indicesAt { view := 3, indices := [SymTerm.const 0, t71, t72] } env M₀ =
      some [0, (nBlk : ℤ), (lane : ℤ)] := by
    simp [ViewElem.indicesAt, evalInt_const, ht71_72.1, ht71_72.2]
  have ht_eq := F.ht; have hN := F.hN; have hK := F.hK; have hint0 := F.hint_0
  clear F
  dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
  rcases sz with ⟨t', M', N', K', G'⟩
  dsimp only at ht_eq hN hK
  subst ht_eq
  dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, _, helem_idx, _, ht59, by decide, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hsG : sfbGroups G' .normal = 1 := rfl
  have hnBlk_nn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
  have hnBlk_hi : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
  have hlane_nn : (0 : ℤ) ≤ lane := Int.natCast_nonneg _
  have hlane_hi : (lane : ℤ) < 32 := by exact_mod_cast hlane_lt
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hsG]
  refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨eg, enb, ekb, ⟨⟩⟩
  change [((eg : ℕ) : ℤ), ((enb : ℕ) : ℤ), ((ekb : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heg, henb, hekb⟩ := he
  refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint0, henb, hekb]
  rw [hK]; push_cast; rfl

private def readLoop : LoopSummary :=
  { depth := 1, trips := SymTerm.const 4, tripsHold := SymTerm.const 1,
    site := 112, entry := SymTerm.const 1, outers := [(98, t87, t88)] }

private theorem read_a_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {k32 k64 : SymTerm}
    (hj : j < 8)
    (hk32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 →
      evalInt env M₀ k32 = some ((iter1 * 1024 + j * 128 + box % 128 : ℕ) : ℤ))
    (hk64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 →
      evalInt env M₀ k64 = some ((iter1 * 1024 + j * 128 + box % 128 : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and))
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (k32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (k32) (SymTerm.var (Var.tmapDim 64 0))))
            (t81))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 64))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t84)
        bytes := 1
        loop := some readLoop
        boxElems := some 16384
        lift := .elems ({ view := 0, indices := [t92, k64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht87_t, ht88_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht88_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht87_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 4 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 16384) box
    have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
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
    obtain ⟨-, hgd_t81⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and_elim hgd_t81
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, hgSize_lo, hgSize_hi, _, hmOff_lt, _, ht7, ht8, ht9, _, _, ht16, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set mOff : Nat := (bIdx % 256) % gSize
    set rowIdx : Nat := (mOff + mBase) * 128 + box / 128
    set kIdx : Nat := iter1 * 1024 + j * 128 + box % 128
    have hM_lt := F.hM_lt
    have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
    have hrow_s32 : rowIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [rowIdx]; omega
    have ht79 : evalInt env M₀ t79 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t79, t78]
      have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
      rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide), Option.some.injEq]; omega
    have ht80 : evalInt env M₀ t80 = some (rowIdx : ℤ) := by
      dsimp only [t80]
      rw [evalInt_add32 ht16 ht79, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    have ht92 : evalInt env M₀ t92 = some (rowIdx : ℤ) := by
      dsimp only [t92, t90, t91, t89]
      have hc79 := evalInt_cvt_s32_s64_of_lt ht79 (by omega) (by omega)
      have hc8 := evalInt_cvt_s32_s64_of_lt ht8 (by omega) (by omega)
      have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t9) = some (mOff : ℤ) := by
        rw [evalInt_rem_u32 ht7 ht9 (by omega) (by omega) (by omega)]; rfl
      have hcrem := evalInt_cvt_s32_s64_of_lt hrem (by omega) (by omega)
      have hm8 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t8) (.const 128)) = some ((mBase * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hc8 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      have hmOff : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) t7 t9)) (.const 128)) = some ((mOff * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hcrem (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app1 (.cvt true .w32 false .w64 .w64) t79)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t8) (.const 128))) = some ((box / 128 + mBase * 128 : ℕ) : ℤ) := by
        rw [evalInt_add64 hc79 hm8, Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 ha1 hmOff, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    obtain ⟨ma, hma, _, hma_dims, _, hma_base, sa, hsa, hsa_mod, hsa_lt⟩ := F.hma
    have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht80 hdim1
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
          (t84)) =
        some (((ma.base : ℤ) + ((rowIdx : ℤ) * (sa / 1 : ℕ) + kIdx) * 1) % 2 ^ 64) := by
      dsimp only [t84]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsa_mod hsa_lt hma_base
        (by omega) hrow_s32 hk32_e ht80
    have helem_idx : ViewElem.indicesAt { view := 0, indices := [t92, k64] } env M₀ =
        some [(rowIdx : ℤ), (kIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht92, hk64_e, kIdx]
    have ht_eq := F.ht; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hK hrow_lt_M
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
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
    have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_5" 0 (.stride 0 1) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hma, hsa, hem, hek]

private theorem read_sfa_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {kb32 kb64 : SymTerm}
    (hj : j < 8)
    (hkb32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 128 →
      evalInt env M₀ kb32 = some ((iter1 * 8 + j : ℕ) : ℤ))
    (hkb64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      iter1 < 4 →
      evalInt env M₀ kb64 = some ((iter1 * 8 + j : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and)) (t98)
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kb32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kb32) (SymTerm.var (Var.tmapDim 448 1)))))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t103)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t104))
        bytes := 4
        loop := some readLoop
        boxElems := some 128
        lift := .elems ({ view := 1, indices := [SymTerm.const 0, t110, kb64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht87_t, ht88_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht88_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht87_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 4 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 128) box
    have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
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
    obtain ⟨hgd_t98, _⟩ := holdsIn_pbin_and_elim hgd_rest
    obtain ⟨-, hgd_m_lt⟩ := holdsIn_pbin_and_elim hgd_t98
    obtain ⟨-, -, ht3_e, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t3
      rw [ht3_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
    obtain ⟨_, _, _, _, hmOff_lt, _, _, _, _, _, _, ht16, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    have ht110 := eval_t110 F hcx_lt hcx_nb hiter0_lt' hbox hpM_e hcx_e hit0_e hbox_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set mOff : Nat := (bIdx % 256) % gSize
    set mIdx : Nat := (mOff + mBase) * 128 + box % 128
    set kbIdx : Nat := iter1 * 8 + j
    have hM_lt := F.hM_lt
    have hm_s32 : mIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [mIdx]; omega
    have hkb_lt : kbIdx < 32 := by dsimp [kbIdx]; omega
    have ht75 : evalInt env M₀ t75 = some ((box % 128 : ℕ) : ℤ) := by
      dsimp only [t75]
      rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
    have ht97 : evalInt env M₀ t97 = some (mIdx : ℤ) := by
      dsimp only [t97]
      rw [evalInt_add32 ht16 ht75, Option.some.injEq]; dsimp [mIdx]; push_cast; omega
    obtain ⟨msfa, hmsfa, _, hmsfa_dims, _, hmsfa_base, ssfa, hssfa, hssfa_mod, hssfa_lt⟩ := F.hmsfa
    have hdim0 : evalInt env M₀ (.var (.tmapDim 448 0)) = some (((sz.M + 3) / 4 * 4 : ℕ) : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa, hmsfa_dims]
    have hm_lt_pad : mIdx < (sz.M + 3) / 4 * 4 := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht97 hdim0
      have h1 := evalInt_eq_one_of_holdsIn hgd_m_lt
      rw [hcmp, Option.some.injEq] at h1
      simp only [Cmp.eval, decide_eq_true_eq] at h1
      split_ifs at h1 with hlt
      · omega
      · exact absurd h1 (by decide)
    have hbase_e : evalInt env M₀ (.var (.tmapBase 448)) = some (msfa.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 448 1)) = some (ssfa : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmsfa, hssfa]
    have hkb32_e := hkb32 env iter1 box hit1_e hbox_e hiter1_lt' hbox
    have hkb64_e := hkb64 env iter1 hit1_e hiter1_lt'
    have haddr : evalInt env M₀
        (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t103)
          (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kb32)) (t104))) =
        some (((msfa.base : ℤ) + ((kbIdx : ℤ) * (ssfa / 4 : ℕ) + mIdx) * 4) % 2 ^ 64) := by
      dsimp only [t103, t104]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hssfa_mod hssfa_lt hmsfa_base
        hm_s32 (by omega) ht97 hkb32_e
    change evalInt env M₀ t110 = some (mIdx : ℤ) at ht110
    have helem_idx : ViewElem.indicesAt { view := 1, indices := [SymTerm.const 0, t110, kb64] } env M₀ =
        some [0, (mIdx : ℤ), (kbIdx : ℤ)] := by
      simp [ViewElem.indicesAt, evalInt_const, ht110, hkb64_e, mIdx, kbIdx]
    have ht_eq := F.ht; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hK hm_lt_pad
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hdG]
    refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨eg, em, ekb, ⟨⟩⟩
    change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((ekb : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heg, hem, hekb⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_8" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmsfa, hssfa, hem, hekb]
    congr 1; ring

private theorem read_b_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {site j : Nat} {k32 k64 : SymTerm}
    (hj : j < 8)
    (hk32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 →
      evalInt env M₀ k32 = some ((iter1 * 1024 + j * 128 + box % 128 : ℕ) : ℤ))
    (hk64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) →
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 →
      evalInt env M₀ k64 = some ((iter1 * 1024 + j * 128 + box % 128 : ℕ) : ℤ)) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3)
          (SymTerm.app2 (Fn2.pbin (PBin.and))
            (SymTerm.app2 (Fn2.pbin (PBin.and))
              (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (k32) (SymTerm.const 0))
              (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (k32) (SymTerm.var (Var.tmapDim 192 0))))
            (t113))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
            (SymTerm.var (Var.tmapBase 192))
            (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (k32)) (SymTerm.const 1)))
          (t115)
        bytes := 1
        loop := some readLoop
        boxElems := some 16384
        lift := .elems ({ view := 2, indices := [t116, k64] }) 1
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLands
  dsimp only
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hpM_t : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨-, -, -, -, -, ht87_t, ht88_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨⟨⟨ht88_t, fun _ _ => trivial⟩, fun _ _ _ => evalVal_of_evalInt (evalInt_const _ _ 1)⟩, ?_⟩
  intro outers houters iter1 hit1 box hbox hgd layout hlay
  dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
  rcases outers with _ | ⟨iter0, outers'⟩
  · exact False.elim houters
  · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
    dsimp only [LoopSummary.InOuters] at hnil; subst hnil
    rw [ht87_t, Option.some.injEq] at hn0; subst hn0
    dsimp only [LoopSummary.InIteration, readLoop] at hit1
    obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
    rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
    have hiter1_lt' : iter1 < 4 := by omega
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 16384) box
    have hpM_e : env (.param 16 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
        readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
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
    obtain ⟨_, _, _, hnBlk_lt, _, _, _, _, _, ht10, ht11, _, _⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter0 * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set nBlk : Nat := (bIdx % 256) / gSize
    set rowIdx : Nat := nBlk * 128 + box / 128
    set kIdx : Nat := iter1 * 1024 + j * 128 + box % 128
    have hrow_lt : rowIdx < 4096 := by dsimp [rowIdx]; omega
    have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
    have ht79 : evalInt env M₀ t79 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t79, t78]
      have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
      rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide), Option.some.injEq]; omega
    have ht112 : evalInt env M₀ t112 = some (rowIdx : ℤ) := by
      dsimp only [t112]
      rw [evalInt_add32 ht11 ht79, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
    have ht116 : evalInt env M₀ t116 = some (rowIdx : ℤ) := by
      dsimp only [t116, t89]
      have hc79 := evalInt_cvt_s32_s64_of_lt ht79 (by omega) (by omega)
      have hc10 := evalInt_cvt_s32_s64_of_lt ht10 (by omega) (by omega)
      have hm10 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t10) (.const 128)) = some ((nBlk * 128 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hc10 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 hc79 hm10, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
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
          (t115)) =
        some (((mb.base : ℤ) + ((rowIdx : ℤ) * (sb / 1 : ℕ) + kIdx) * 1) % 2 ^ 64) := by
      dsimp only [t115]
      exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsb_mod hsb_lt hmb_base
        (by omega) (by omega) hk32_e ht112
    have helem_idx : ViewElem.indicesAt { view := 2, indices := [t116, k64] } env M₀ =
        some [(rowIdx : ℤ), (kIdx : ℤ)] := by
      simp [ViewElem.indicesAt, ht116, hk64_e, kIdx]
    have ht_eq := F.ht; have hN := F.hN; have hK := F.hK
    clear F
    dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
    rcases sz with ⟨t', M', N', K', G'⟩
    dsimp only at ht_eq hN hK
    subst ht_eq
    dsimp only [sm90_fp8_gemm_1d2d_impl_spec] at hlay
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
    have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9__param_6" 0 (.stride 0 1) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmb, hsb, hen, hek]

/-! ### K-Stage Index Evaluators (`kb` for `sfa`, `k` for `a`/`b`) -/

private theorem eval_t74 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 4) :
    evalInt env M₀ t74 = some ((iter1 * 1024 : ℕ) : ℤ) := by
  dsimp only [t74]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  rw [evalInt_mulLo_s32 hit1_e (evalInt_const env M₀ 1024) (by omega) (by omega) (by decide) (by decide) (by omega),
    Option.some.injEq]; push_cast; ring

private theorem eval_t144 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 4) :
    evalInt env M₀ t144 = some ((896 + iter1 * 1024 : ℕ) : ℤ) := by
  dsimp only [t144]
  rw [evalInt_add32 (evalInt_const env M₀ 896) (eval_t74 hit1 hiter1), Option.some.injEq]; push_cast; omega

private theorem eval_t94 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 4) :
    evalInt env M₀ t94 = some ((iter1 * 1024 : ℕ) : ℤ) := by
  dsimp only [t94, t93]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hc := evalInt_cvt_s32_s64_of_lt hit1_e (by omega) (by omega)
  rw [evalInt_mulLo64 hc (evalInt_const env M₀ 1024), Option.some.injEq]; push_cast; omega

private theorem eval_t95 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {box : Nat}
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) (hbox_lt : box < 16384) :
    evalInt env M₀ t95 = some ((box % 128 : ℕ) : ℤ) := by
  dsimp only [t95, t75]
  have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 128)) = some ((box % 128 : ℕ) : ℤ) := by
    rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
  exact evalInt_cvt_s32_s64_of_lt hrem (by omega) (by omega)

private theorem eval_t99 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 4) :
    evalInt env M₀ t99 = some ((iter1 * 8 : ℕ) : ℤ) := by
  dsimp only [t99]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  rw [evalInt_mulLo_s32 hit1_e (evalInt_const env M₀ 8) (by omega) (by omega) (by decide) (by decide) (by omega),
    Option.some.injEq]; push_cast; ring

private theorem eval_t100 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {box : Nat}
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) (hbox_lt : box < 128) :
    evalInt env M₀ t100 = some 0 := by
  dsimp only [t100, t78]
  have hdiv := evalInt_div_u32 hbox (evalInt_const env M₀ 128) (by omega) (by omega) (by decide)
  rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 1) (by omega) (by decide) (by decide), Option.some.injEq]; omega

private theorem eval_t111 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (hiter1 : iter1 < 4) :
    evalInt env M₀ t111 = some ((iter1 * 8 : ℕ) : ℤ) := by
  dsimp only [t111, t93]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hc := evalInt_cvt_s32_s64_of_lt hit1_e (by omega) (by omega)
  rw [evalInt_mulLo64 hc (evalInt_const env M₀ 8), Option.some.injEq]; push_cast; omega

private theorem eval_kb32_add {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 box j : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ)))
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ))
    (h1 : iter1 < 4) (hb : box < 128) (hj : j < 8) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t99 (.const j)) t100) =
      some ((iter1 * 8 + j : ℕ) : ℤ) := by
  have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t99 (.const j)) = some ((iter1 * 8 + j : ℕ) : ℤ) := by
    rw [evalInt_add32 (eval_t99 hit1 h1) (evalInt_const env M₀ j), Option.some.injEq]; push_cast; omega
  rw [evalInt_add32 ha (eval_t100 hbox hb), Option.some.injEq]; push_cast; omega

private theorem eval_kb64_add {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 j : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ))) (h1 : iter1 < 4) (hj : j < 8) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const j) t111) =
      some ((iter1 * 8 + j : ℕ) : ℤ) := by
  rw [evalInt_add64 (evalInt_const env M₀ j) (eval_t111 hit1 h1), Option.some.injEq]; push_cast; omega

private theorem eval_k64_add {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 box j : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ)))
    (hbox : evalInt env M₀ (.var .boxElem) = some (box : ℤ))
    (h1 : iter1 < 4) (hb : box < 16384) (hj : j < 8) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (j * 128)) t94) t95) =
      some ((iter1 * 1024 + j * 128 + box % 128 : ℕ) : ℤ) := by
  have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (j * 128)) t94) =
      some ((j * 128 + iter1 * 1024 : ℕ) : ℤ) := by
    rw [evalInt_add64 (evalInt_const env M₀ (j * 128)) (eval_t94 hit1 h1), Option.some.injEq]; push_cast; omega
  rw [evalInt_add64 ha (eval_t95 hbox hb), Option.some.injEq]; push_cast; omega

theorem read_events_land : summary.NestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ r hr
  have F := extract_pre_facts hL hT hSp hpre
  have hrem_t75 : ∀ (env : Var → Option (Val 𝕜)) (box : Nat),
      evalInt env M₀ (.var .boxElem) = some (box : ℤ) → box < 16384 →
      evalInt env M₀ t75 = some ((box % 128 : ℕ) : ℤ) := by
    intro env box hbox hb; dsimp only [t75]
    rw [evalInt_rem_u32 hbox (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)]; norm_cast
  have hk0_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t76 = some ((iter1 * 1024 + 0 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t76]
    rw [evalInt_add32 (eval_t74 hit1 h1) (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk1_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t117 = some ((iter1 * 1024 + 1 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t117]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t74 (.const 128)) = some ((iter1 * 1024 + 128 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t74 hit1 h1) (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk2_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t126 = some ((iter1 * 1024 + 2 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t126]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t74 (.const 256)) = some ((iter1 * 1024 + 256 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t74 hit1 h1) (evalInt_const env M₀ 256), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk3_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t135 = some ((iter1 * 1024 + 3 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t135]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t74 (.const 384)) = some ((iter1 * 1024 + 384 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t74 hit1 h1) (evalInt_const env M₀ 384), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk4_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t145 = some ((iter1 * 1024 + 4 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t145]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t144 (.const 4294966912)) = some ((iter1 * 1024 + 512 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t144 hit1 h1) (evalInt_const env M₀ 4294966912), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk5_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t154 = some ((iter1 * 1024 + 5 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t154]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t144 (.const 4294967040)) = some ((iter1 * 1024 + 640 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t144 hit1 h1) (evalInt_const env M₀ 4294967040), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk6_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t163 = some ((iter1 * 1024 + 6 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t163]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t144 (.const 4294967168)) = some ((iter1 * 1024 + 768 : ℕ) : ℤ) := by
      rw [evalInt_add32 (eval_t144 hit1 h1) (evalInt_const env M₀ 4294967168), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk7_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t172 = some ((iter1 * 1024 + 7 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t172]
    rw [evalInt_add32 (eval_t144 hit1 h1) (hrem_t75 env box hbox hb), Option.some.injEq]; push_cast; omega
  have hk0_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 16384 → evalInt env M₀ t96 = some ((iter1 * 1024 + 0 * 128 + box % 128 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t96]
    rw [evalInt_add64 (eval_t94 hit1 h1) (eval_t95 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb0_32 : ∀ (env : Var → Option (Val 𝕜)) (iter1 box : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → evalInt env M₀ (.var .boxElem) = some (box : ℤ) →
      iter1 < 4 → box < 128 → evalInt env M₀ t101 = some ((iter1 * 8 + 0 : ℕ) : ℤ) := by
    intro env iter1 box hit1 hbox h1 hb; dsimp only [t101]
    rw [evalInt_add32 (eval_t99 hit1 h1) (eval_t100 hbox hb), Option.some.injEq]; push_cast; omega
  have hkb0_64 : ∀ (env : Var → Option (Val 𝕜)) (iter1 : Nat),
      env (.iter 1) = some (.int (iter1 : ℤ)) → iter1 < 4 → evalInt env M₀ t111 = some ((iter1 * 8 + 0 : ℕ) : ℤ) := by
    intro env iter1 hit1 h1; rw [eval_t111 hit1 h1]; simp
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read_sfb_lands F
  · exact read_sfb_lands F
  · exact read_sfb_lands F
  · exact read_sfb_lands F
  · exact read_a_lands F (j := 0) (by decide) hk0_32 hk0_64
  · exact read_sfa_lands F (j := 0) (by decide) hkb0_32 hkb0_64
  · exact read_b_lands F (j := 0) (by decide) hk0_32 hk0_64
  · exact read_a_lands F (j := 1) (by decide) hk1_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 1) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 1) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 1) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 1) h1 hi (by decide))
  · exact read_b_lands F (j := 1) (by decide) hk1_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 1) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 2) (by decide) hk2_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 2) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 2) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 2) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 2) h1 hi (by decide))
  · exact read_b_lands F (j := 2) (by decide) hk2_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 2) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 3) (by decide) hk3_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 3) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 3) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 3) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 3) h1 hi (by decide))
  · exact read_b_lands F (j := 3) (by decide) hk3_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 3) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 4) (by decide) hk4_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 4) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 4) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 4) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 4) h1 hi (by decide))
  · exact read_b_lands F (j := 4) (by decide) hk4_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 4) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 5) (by decide) hk5_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 5) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 5) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 5) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 5) h1 hi (by decide))
  · exact read_b_lands F (j := 5) (by decide) hk5_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 5) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 6) (by decide) hk6_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 6) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 6) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 6) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 6) h1 hi (by decide))
  · exact read_b_lands F (j := 6) (by decide) hk6_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 6) h1 hb hi hbl (by decide))
  · exact read_a_lands F (j := 7) (by decide) hk7_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 7) h1 hb hi hbl (by decide))
  · exact read_sfa_lands F (j := 7) (by decide)
      (fun env it b h1 hb hi hbl => eval_kb32_add (j := 7) h1 hb hi hbl (by decide))
      (fun env it h1 hi => eval_kb64_add (j := 7) h1 hi (by decide))
  · exact read_b_lands F (j := 7) (by decide) hk7_32 (fun env it b h1 hb hi hbl => eval_k64_add (j := 7) h1 hb hi hbl (by decide))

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

end DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Structural
