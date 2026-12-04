import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d.sm100.sm100_fp8_fp4_gemm_1d1d
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & TMA footprint soundness proof for DeepGEMM
`sm100_fp8_fp4_gemm_1d1d_impl` (`sm100_d72bd7383c`, Batched `fp32` output, `kNumGroups = 4`,
`kWithAccumulation = 1`, `add = true`, 3D `A`, `B`, `D`), connecting the compiled PTX directly
(`stmt_of% ptx` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and
`AsyncOpAllowed` (every TMA store/reduce lands in `OutputCell` and every TMA load lands in `InputCell`).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d
  (sm100_fp8_fp4_gemm_1d1d_impl_spec sfWords sfaGroups sfbGroups)
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types (GemmType)

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `sm100_fp8_fp4_gemm_1d1d_impl` (`sm100_d72bd7383c`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

private def isAllowedOp : SymTmaOp → Bool
  | .store _ _ (.const 576) [_, _, _] true => true
  | .load  _ _ (.const 64)  [_, _, _] false => true
  | .load  _ _ (.const 192) [_, _, _] false => true
  | .load  _ _ (.const 320) [_, _] false => true
  | .load  _ _ (.const 448) [_, _] false => true
  | _ => false

private def checkFp : Option (FpRegs × Bool × List SymTmaOp) → Bool
  | some (_, _, ops) => ops.all isAllowedOp
  | none => false

set_option maxHeartbeats 4000000 in
/-- Kernel-verified single-`rfl` B64 footprint extraction over `body` (`stmt_of% ptx`). -/
private theorem checkFp_eq :
    checkFp (fpExecB64 [] body) = true := by
  rfl

/-! ## 2. Spec Precondition Extraction & Output/Input Cell Bridges -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- An input element of `spec` lowered at launch `L` from memory `M₀` lies at `p`, a `w`-wide cell. -/
def InputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.inputs, ∃ f_layout, view.f_layout = some f_layout ∧
    ∃ (e : view.shape.Index) (target : SrcType),
      eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧ target.ptxWidth = some w

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  ht     : sz.t = .batched
  hacc   : sz.accumulate = true
  hM_pos : 0 < sz.M
  hN     : sz.N = 4096
  hK     : sz.K = 4096
  hG     : sz.G = 4
  hGA    : sz.GA = 128
  hGB    : sz.GB = 128
  hma    : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, sz.M, 4] ∧
             (∃ b0 b1 b2 : Nat, ma.box = [b0, b1, b2]) ∧ ma.wellFormed = true ∧
             ∃ s1 s2 : Nat, ma.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0
  hmb    : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w8 ∧ mb.dims = [4096, 4096, 4] ∧
             (∃ b0 b1 b2 : Nat, mb.box = [b0, b1, b2]) ∧ mb.wellFormed = true ∧
             ∃ s1 s2 : Nat, mb.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0
  hmsfa  : ∃ ms : TensorMap, L.tmaps 320 = some ms ∧ ms.elem = .w32 ∧ ms.dims = [(sz.M + 3) / 4 * 4, 32] ∧
             (∃ b0 b1 : Nat, ms.box = [b0, b1]) ∧ ms.wellFormed = true ∧
             ∃ ss : Nat, ms.strides = [ss] ∧ ss % 16 = 0
  hmsfb  : ∃ ms : TensorMap, L.tmaps 448 = some ms ∧ ms.elem = .w32 ∧ ms.dims = [4096, 32] ∧
             (∃ b0 b1 : Nat, ms.box = [b0, b1]) ∧ ms.wellFormed = true ∧
             ∃ ss : Nat, ms.strides = [ss] ∧ ss % 16 = 0
  hmd    : ∃ md : TensorMap, L.tmaps 576 = some md ∧ md.elem = .w32 ∧ md.dims = [4096, sz.M, 4] ∧
             (∃ b0 b1 b2 : Nat, md.box = [b0, b1, b2]) ∧ md.wellFormed = true ∧
             ∃ s1 s2 : Nat, md.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0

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

private theorem extract_tma_stride_2d {m : TensorMap} {d0 d1 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1]) :
    ∃ s : Nat, m.strides = [s] ∧ s % 16 = 0 := by
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hwf
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s ss =>
    cases ss with
    | nil => exact ⟨s, rfl, (hsf s (by simp [hs])).1⟩
    | cons _ _ => simp [hs] at hslen

private theorem extract_tma_box_2d {m : TensorMap} {d0 d1 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1]) :
    ∃ b0 b1 : Nat, m.box = [b0, b1] := by
  have hbl : m.box.length = 2 := by
    simp only [TensorMap.wellFormed, hdims, List.length_cons, List.length_nil,
      Bool.and_eq_true, beq_iff_eq] at hwf
    exact hwf.1.1.1.1.1.1.2
  cases hb : m.box with
  | nil => simp [hb] at hbl
  | cons b0 bs => cases bs with
    | nil => simp [hb] at hbl
    | cons b1 bs2 => cases bs2 with
      | nil => exact ⟨b0, b1, rfl⟩
      | cons _ _ => simp [hb] at hbl

private theorem extract_tma_stride_3d {m : TensorMap} {d0 d1 d2 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1, d2]) :
    ∃ s1 s2 : Nat, m.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0 := by
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hwf
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s1 ss => cases ss with
    | nil => simp [hs] at hslen
    | cons s2 ss2 => cases ss2 with
      | nil => exact ⟨s1, s2, rfl, (hsf s1 (by simp [hs])).1, (hsf s2 (by simp [hs])).1⟩
      | cons _ _ => simp [hs] at hslen

private theorem extract_tma_box_3d {m : TensorMap} {d0 d1 d2 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1, d2]) :
    ∃ b0 b1 b2 : Nat, m.box = [b0, b1, b2] := by
  have hbl : m.box.length = 3 := by
    simp only [TensorMap.wellFormed, hdims, List.length_cons, List.length_nil,
      Bool.and_eq_true, beq_iff_eq] at hwf
    exact hwf.1.1.1.1.1.1.2
  cases hb : m.box with
  | nil => simp [hb] at hbl
  | cons b0 bs => cases bs with
    | nil => simp [hb] at hbl
    | cons b1 bs2 => cases bs2 with
      | nil => simp [hb] at hbl
      | cons b2 bs3 => cases bs3 with
        | nil => exact ⟨b0, b1, b2, rfl⟩
        | cons _ _ => simp [hb] at hbl

set_option maxHeartbeats 800000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  obtain ⟨_, _, _, _, hps⟩ := hL
  have hp8_spec := hps "shape_m"
    "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_1"
    0 (.int .w32 false) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have hp8_spec : ParamFits L 8 .w32 ∧ 0 ≤ paramInt L 8 .w32 ∧ paramInt L 8 .w32 < 2 ^ Width.w32.bits := by
    rcases hp8_spec with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 8 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 8 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 8 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 8 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf8, _, _⟩ := hp8_spec
  have hint8 : MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32) := by
    cases h : MemRead.intAt? L.param 8 .w32 with
    | none => simp [ParamFits, h] at hpf8
    | some z => simp [paramInt, h]
  have hpre_orig := hpre
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  have hpre_raw := hpre
  cases acc with
  | false =>
    cases t with
    | normal | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | mGroupedContiguous | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
  | true =>
    cases t with
    | mGroupedContiguous | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec] at hpre_raw
    | normal =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_fp8_fp4_gemm_1d1d_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, _, _, hM_in, hN_in, hK_in, hG_in, hGA_in, hGB_in, _, _, _, _, hHolds_in⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hM_in hN_in hK_in hG_in hGA_in hGB_in
      have hN_eq : N = 4096 := by omega
      have hK_eq : K = 4096 := by omega
      have hG_eq : G = 4 := by omega
      have hGA_eq : GA = 128 := by omega
      have hGB_eq : GB = 128 := by omega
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
          | int z =>
            simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0
            subst hH0; rfl
          | pointer _ _ | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
          | real _ => exact False.elim (eval_and_ne_real he)
      obtain ⟨⟨va0, hva0, hva0_ne⟩, _⟩ := eval_and_of_toInt hHolds_toInt (by decide)
      have hM_pos : 0 < M := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hva0
        split_ifs at hva0 with hlt
        · omega
        · cases hva0; exact absurd rfl hva0_ne
      dsimp only [memSpec, MemSpec.of] at hSp
      obtain ⟨_, _, _, _, _, hall⟩ := hSp
      have ⟨_, _, _, htmaps, _, _, _⟩ := hall { t := .batched, M, N, K, G, Ks, GA, GB, KA, accumulate := true } s i hpre_orig
      obtain ⟨ht_in, _⟩ := htmaps _ rfl
      dsimp only [sm100_fp8_fp4_gemm_1d1d_impl_spec] at ht_in
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
      rcases ht_in with ⟨ha_map, hsfa_map, hb_map, hsfb_map, hd_map, _⟩
      have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w8 ∧ ma.dims = [4096, M, 4] ∧
          (∃ b0 b1 b2 : Nat, ma.box = [b0, b1, b2]) ∧ ma.wellFormed = true ∧
          ∃ s1 s2 : Nat, ma.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0 := by
        have hv := ha_map.1 _ rfl ⟨⟨0, by dsimp only [GemmType.dGroups]; omega⟩, ⟨0, hM_pos⟩, ⟨0, by dsimp only; omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .e4m3fn) rfl
          (params[5]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ma, hma_eq, helem, _, _, hext_fn⟩ := hv
        have hext' := hext_fn _ rfl
        have hdims : ma.dims = [4096, M, 4] := by
          cases hd0 : ma.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil => simp [hd0] at hext'
              | cons d2 ds3 => cases ds3 with
                | nil =>
                  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq, hG_eq] at hext'
                  rcases hext' with ⟨rfl, rfl, rfl⟩; rfl
                | cons _ _ => simp [hd0] at hext'
        have hmw := hT 64 ma hma_eq
        have helem' : ma.elem = .w8 := by
          change some Width.w8 = some ma.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ma, hma_eq, helem', hdims, extract_tma_box_3d hmw.1 hdims, hmw.1, extract_tma_stride_3d hmw.1 hdims⟩
      have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w8 ∧ mb.dims = [4096, 4096, 4] ∧
          (∃ b0 b1 b2 : Nat, mb.box = [b0, b1, b2]) ∧ mb.wellFormed = true ∧
          ∃ s1 s2 : Nat, mb.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0 := by
        have hv := hb_map.1 _ rfl ⟨⟨0, by dsimp only; omega⟩, ⟨0, by dsimp only; omega⟩, ⟨0, by dsimp only; omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .e4m3fn) rfl
          (params[6]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨mb, hmb_eq, helem, _, _, hext_fn⟩ := hv
        have hext' := hext_fn _ rfl
        have hdims : mb.dims = [4096, 4096, 4] := by
          cases hd0 : mb.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil => simp [hd0] at hext'
              | cons d2 ds3 => cases ds3 with
                | nil =>
                  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq, hG_eq] at hext'
                  rcases hext' with ⟨rfl, rfl, rfl⟩; rfl
                | cons _ _ => simp [hd0] at hext'
        have hmw := hT 192 mb hmb_eq
        have helem' : mb.elem = .w8 := by
          change some Width.w8 = some mb.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨mb, hmb_eq, helem', hdims, extract_tma_box_3d hmw.1 hdims, hmw.1, extract_tma_stride_3d hmw.1 hdims⟩
      have hmsfa : ∃ ms : TensorMap, L.tmaps 320 = some ms ∧ ms.elem = .w32 ∧ ms.dims = [(M + 3) / 4 * 4, 32] ∧
          (∃ b0 b1 : Nat, ms.box = [b0, b1]) ∧ ms.wellFormed = true ∧ ∃ ss : Nat, ms.strides = [ss] ∧ ss % 16 = 0 := by
        have hv := hsfa_map.1 _ rfl
          ⟨⟨0, by dsimp only [sfaGroups]; omega⟩, ⟨0, by dsimp only; omega⟩, ⟨0, by dsimp only [sfWords]; rw [hK_eq, hGA_eq]; omega⟩, ⟨⟩⟩
          "tensor_map_sfa" rfl _ 0 (.int .w32 false) rfl (params[7]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ms, hms_eq, helem, _, _, hext_fn⟩ := hv
        have hext' := hext_fn _ rfl
        have hdims : ms.dims = [(M + 3) / 4 * 4, 32] := by
          cases hd0 : ms.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq, hG_eq] at hext'
                rcases hext' with ⟨h0, h1⟩
                first | rfl | (simp only [List.cons.injEq, and_true]; exact ⟨by omega, by omega⟩)
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 320 ms hms_eq
        have helem' : ms.elem = .w32 := by
          change some Width.w32 = some ms.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ms, hms_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
      have hmsfb : ∃ ms : TensorMap, L.tmaps 448 = some ms ∧ ms.elem = .w32 ∧ ms.dims = [4096, 32] ∧
          (∃ b0 b1 : Nat, ms.box = [b0, b1]) ∧ ms.wellFormed = true ∧ ∃ ss : Nat, ms.strides = [ss] ∧ ss % 16 = 0 := by
        have hv := hsfb_map.1 _ rfl
          ⟨⟨0, by dsimp only [sfbGroups]; omega⟩, ⟨0, by dsimp only; omega⟩, ⟨0, by dsimp only [sfWords]; rw [hK_eq, hGB_eq]; omega⟩, ⟨⟩⟩
          "tensor_map_sfb" rfl _ 0 (.int .w32 false) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ms, hms_eq, helem, _, _, hext_fn⟩ := hv
        have hext' := hext_fn _ rfl
        have hdims : ms.dims = [4096, 32] := by
          cases hd0 : ms.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq, hG_eq] at hext'
                rcases hext' with ⟨h0, h1⟩
                first | rfl | (simp only [List.cons.injEq, and_true]; exact ⟨by omega, by omega⟩)
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 448 ms hms_eq
        have helem' : ms.elem = .w32 := by
          change some Width.w32 = some ms.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ms, hms_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
      have hmd : ∃ md : TensorMap, L.tmaps 576 = some md ∧ md.elem = .w32 ∧ md.dims = [4096, M, 4] ∧
          (∃ b0 b1 b2 : Nat, md.box = [b0, b1, b2]) ∧ md.wellFormed = true ∧
          ∃ s1 s2 : Nat, md.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0 := by
        have hv := hd_map.1 _ rfl ⟨⟨0, by dsimp only [GemmType.dGroups]; omega⟩, ⟨0, hM_pos⟩, ⟨0, by dsimp only; omega⟩, ⟨⟩⟩ "tensor_map_cd" rfl _ 0 (.float .fp32) rfl
          (params[9]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨md, hmd_eq, helem, _, _, hext_fn⟩ := hv
        have hext' := hext_fn _ rfl
        have hdims : md.dims = [4096, M, 4] := by
          cases hd0 : md.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil => simp [hd0] at hext'
              | cons d2 ds3 => cases ds3 with
                | nil =>
                  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hG_eq] at hext'
                  rcases hext' with ⟨rfl, rfl, rfl⟩; rfl
                | cons _ _ => simp [hd0] at hext'
        have hmw := hT 576 md hmd_eq
        have helem' : md.elem = .w32 := by
          change some Width.w32 = some md.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨md, hmd_eq, helem', hdims, extract_tma_box_3d hmw.1 hdims, hmw.1, extract_tma_stride_3d hmw.1 hdims⟩
      exact ⟨rfl, rfl, hM_pos, hN_eq, hK_eq, hG_eq, hGA_eq, hGB_eq, hma, hmb, hmsfa, hmsfb, hmd⟩

private theorem outputCell_unpack {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {md : TensorMap} {s1 s2 : Nat}
    {b : Addr} {w : Width}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true) (hN : sz.N = 4096) (hG : sz.G = 4)
    (hmd : L.tmaps 576 = some md) (hsd : md.strides = [s1, s2]) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    (hout : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ b w) :
    w = .w32 ∧ ∃ g m n : Nat, g < 4 ∧ m < sz.M ∧ n < 4096 ∧ b = md.base + n * 4 + (m * s1 + g * s2) := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hN hG ⊢; subst ht; subst hacc
  obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hout
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec] at hlay hev
  injection hlay with hlay_eq; subst hlay_eq
  cases hview with
  | tail _ h => cases h
  | head =>
  dsimp only [Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at e hfl hev
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eg, em, en, ⟨⟩⟩
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_cd").add
      ((((Layout.Expr.lit (en.val : ℤ)).add
          ((Layout.Expr.lit (em.val : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)))).add
        ((Layout.Expr.lit (eg.val : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 2)))))) =
    some (.pointer (b : ℤ) target) at hev
  have hstr1 : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
  have hstr2 : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 2)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_9" 0 (.stride 1 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, hstr2, Option.isSome_some, hmd, hsd] at hev
  obtain ⟨hb_eq, htg_eq⟩ := hev; subst htg_eq
  have hw : w = .w32 := by
    dsimp only [SrcType.ptxWidth] at htw; exact (Option.some.inj htw).symm
  refine ⟨hw, eg.val, em.val, en.val, by have := eg.isLt; dsimp only [GemmType.dGroups] at this; omega, em.isLt, by have := en.isLt; omega, ?_⟩
  have hs14 : s1 / 4 * 4 = s1 := by omega
  have hs24 : s2 / 4 * 4 = s2 := by omega
  have hb' : (b : ℤ) = (md.base : ℤ) + (((en.val : ℤ) + (em.val : ℤ) * (s1 / 4 : ℕ)) + (eg.val : ℤ) * (s2 / 4 : ℕ)) * 4 := hb_eq.symm
  have hb_nat : b = md.base + (en.val + em.val * (s1 / 4) + eg.val * (s2 / 4)) * 4 := by exact_mod_cast hb'
  rw [hb_nat, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, hs14, hs24]; ring

private theorem outputCell_of_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {md : TensorMap} {s1 s2 : Nat}
    {g m n : Nat}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true) (hN : sz.N = 4096) (hG : sz.G = 4)
    (hmd : L.tmaps 576 = some md) (hsd : md.strides = [s1, s2]) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    (hg : g < 4) (hm : m < sz.M) (hn : n < 4096) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (md.base + n * 4 + (m * s1 + g * s2)) .w32 := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hN hG hm ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl,
    ⟨⟨g, show g < G by omega⟩, ⟨m, hm⟩, ⟨n, show n < N by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  have hstr1 : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
  have hstr2 : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 2)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_9" 0 (.stride 1 4) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_cd").add
      ((((Layout.Expr.lit (n : ℤ)).add
          ((Layout.Expr.lit (m : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)))).add
        ((Layout.Expr.lit (g : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 2)))))) =
    some (.pointer ((md.base + n * 4 + (m * s1 + g * s2) : Nat) : ℤ) (.float .fp32))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, hstr2, Option.isSome_some, hmd, hsd]
  have hs14 : s1 / 4 * 4 = s1 := by omega
  have hs24 : s2 / 4 * 4 = s2 := by omega
  have hnat : md.base + (n + m * (s1 / 4) + g * (s2 / 4)) * 4 = md.base + n * 4 + (m * s1 + g * s2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, hs14, hs24]; ring
  exact_mod_cast hnat

private theorem inputCell_of_a_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ma : TensorMap} {s1 s2 : Nat}
    {g m k : Nat}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true) (hK : sz.K = 4096) (hG : sz.G = 4)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [s1, s2])
    (hg : g < 4) (hm : m < sz.M) (hk : k < 4096) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (ma.base + k * 1 + (m * s1 + g * s2)) .w8 := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hK hG hm ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl,
    ⟨⟨g, show g < G by omega⟩, ⟨m, hm⟩, ⟨k, show k < K by omega⟩, ⟨⟩⟩, .float .e4m3fn, ?_, rfl⟩
  have hstr1 : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_5" 0 (.stride 0 1) (.int .w64 true)) := rfl
  have hstr2 : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 2)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_5" 0 (.stride 1 1) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_a").add
      (((Layout.Expr.lit (g : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 2))).add
        ((Layout.Expr.var "kMajorA").ite
          ((Layout.Expr.lit (m : ℤ)).add ((Layout.Expr.lit (k : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))))
          (((Layout.Expr.lit (m : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))).add (Layout.Expr.lit (k : ℤ)))))) =
    some (.pointer ((ma.base + k * 1 + (m * s1 + g * s2) : Nat) : ℤ) (.float .e4m3fn))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, hstr2, Option.isSome_some, hma, hsa]
  have hnat : ma.base + (g * (s2 / 1) + (m * (s1 / 1) + k)) = ma.base + k + (m * s1 + g * s2) := by simp only [Nat.div_one]; ring
  exact_mod_cast hnat

private theorem inputCell_of_sfa_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ms : TensorMap} {ss : Nat}
    {m row : Nat}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true)
    (hK : sz.K = 4096) (hG : sz.G = 4) (hGA : sz.GA = 128)
    (hms : L.tmaps 320 = some ms) (hss : ms.strides = [ss]) (hss16 : ss % 16 = 0)
    (hm : m < (sz.M + 3) / 4 * 4) (hrow : row < 32) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (ms.base + m * 4 + row * ss) .w32 := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hK hG hGA hm ⊢; subst ht; subst hacc; subst hK; subst hG; subst hGA
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl,
    ⟨⟨row / 8, by dsimp only [sfaGroups]; omega⟩, ⟨m, hm⟩, ⟨row % 8, by dsimp only [sfWords]; omega⟩, ⟨⟩⟩,
    .int .w32 false, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_7" 0 (.stride 0 4) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_sfa").add
      ((Layout.Expr.lit (m : ℤ)).add
        ((((Layout.Expr.lit ((row / 8 : Nat) : ℤ)).mul
          ((((Layout.Expr.lit (4096 : ℤ)).add ((Layout.Expr.lit 4).mul (Layout.Expr.var "kGranKA"))).sub (Layout.Expr.lit 1)).div
            ((Layout.Expr.lit 4).mul (Layout.Expr.var "kGranKA")))).add (Layout.Expr.lit ((row % 8 : Nat) : ℤ))).mul
          ((Layout.Expr.var "tensor_map_sfa.stride").get (Layout.Expr.lit 1))))) =
    some (.pointer ((ms.base + m * 4 + row * ss : Nat) : ℤ) (.int .w32 false))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hms, hss]
  have hss4 : ss / 4 * 4 = ss := by omega
  rw [show (4607 : ℤ).tdiv 512 = 8 by decide]
  have hrow_eq : row / 8 * 8 + row % 8 = row := by omega
  have hnat : ms.base + (m + (row / 8 * 8 + row % 8) * (ss / 4)) * 4 = ms.base + m * 4 + row * ss := by
    rw [hrow_eq, Nat.add_mul, Nat.mul_assoc, hss4]; ring
  exact_mod_cast hnat

private theorem inputCell_of_b_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {mb : TensorMap} {s1 s2 : Nat}
    {g n k : Nat}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true) (hN : sz.N = 4096) (hK : sz.K = 4096) (hG : sz.G = 4)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [s1, s2])
    (hg : g < 4) (hn : n < 4096) (hk : k < 4096) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (mb.base + k * 1 + (n * s1 + g * s2)) .w8 := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hN hK hG ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl,
    ⟨⟨g, show g < G by omega⟩, ⟨n, show n < N by omega⟩, ⟨k, show k < K by omega⟩, ⟨⟩⟩,
    .float .e4m3fn, ?_, rfl⟩
  have hstr1 : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_6" 0 (.stride 0 1) (.int .w64 true)) := rfl
  have hstr2 : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 2)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_6" 0 (.stride 1 1) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_b").add
      (((Layout.Expr.lit (g : ℤ)).mul ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 2))).add
        ((Layout.Expr.var "kMajorB").ite
          ((Layout.Expr.lit (n : ℤ)).add ((Layout.Expr.lit (k : ℤ)).mul ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))))
          (((Layout.Expr.lit (n : ℤ)).mul ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))).add (Layout.Expr.lit (k : ℤ)))))) =
    some (.pointer ((mb.base + k * 1 + (n * s1 + g * s2) : Nat) : ℤ) (.float .e4m3fn))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, hstr2, Option.isSome_some, hmb, hsb]
  have hnat : mb.base + (g * (s2 / 1) + (n * (s1 / 1) + k)) = mb.base + k + (n * s1 + g * s2) := by simp only [Nat.div_one]; ring
  exact_mod_cast hnat

private theorem inputCell_of_sfb_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ms : TensorMap} {ss : Nat}
    {n row : Nat}
    (ht : sz.t = .batched) (hacc : sz.accumulate = true)
    (hN : sz.N = 4096) (hK : sz.K = 4096) (hG : sz.G = 4) (hGB : sz.GB = 128)
    (hms : L.tmaps 448 = some ms) (hss : ms.strides = [ss]) (hss16 : ss % 16 = 0)
    (hn : n < 4096) (hrow : row < 32) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (ms.base + n * 4 + row * ss) .w32 := by
  rcases sz with ⟨t, M, N, K, G, Ks, GA, GB, KA, acc⟩
  dsimp only at ht hacc hN hK hG hGB ⊢; subst ht; subst hacc; subst hN; subst hK; subst hG; subst hGB
  dsimp only [memSpec, MemSpec.of, sm100_fp8_fp4_gemm_1d1d_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl,
    ⟨⟨row / 8, by dsimp only [sfbGroups]; omega⟩, ⟨n, by dsimp only; omega⟩, ⟨row % 8, by dsimp only [sfWords]; omega⟩, ⟨⟩⟩,
    .int .w32 false, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_sfb.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC__param_8" 0 (.stride 0 4) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_sfb").add
      ((Layout.Expr.lit (n : ℤ)).add
        ((((Layout.Expr.lit ((row / 8 : Nat) : ℤ)).mul
          ((((Layout.Expr.lit (4096 : ℤ)).add ((Layout.Expr.lit 4).mul (Layout.Expr.var "kGranKB"))).sub (Layout.Expr.lit 1)).div
            ((Layout.Expr.lit 4).mul (Layout.Expr.var "kGranKB")))).add (Layout.Expr.lit ((row % 8 : Nat) : ℤ))).mul
          ((Layout.Expr.var "tensor_map_sfb.stride").get (Layout.Expr.lit 1))))) =
    some (.pointer ((ms.base + n * 4 + row * ss : Nat) : ℤ) (.int .w32 false))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hms, hss]
  have hss4 : ss / 4 * 4 = ss := by omega
  rw [show (4607 : ℤ).tdiv 512 = 8 by decide]
  have hrow_eq : row / 8 * 8 + row % 8 = row := by omega
  have hnat : ms.base + (n + (row / 8 * 8 + row % 8) * (ss / 4)) * 4 = ms.base + n * 4 + row * ss := by
    rw [hrow_eq, Nat.add_mul, Nat.mul_assoc, hss4]; ring
  exact_mod_cast hnat

/-! ## 3. Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

private def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

private def InputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

private theorem outputCell_no_split {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    {b : Addr} {w d : Width}
    (haw : OutputCellOf L M₀ b w)
    (hd : w.double? = some d) (hd8 : d.bytes ≤ 8) (hal : b % d.bytes = 0) :
    OutputCellOf L M₀ (b + w.bytes) w := by
  intro sz s i hpre
  have F := extract_concrete_pre hL hT hSp hpre
  obtain ⟨md, hmd, _, _, _, _, s1, s2, hsd, hs1, hs2⟩ := F.hmd
  have hbase16 := hBase16 576 md hmd
  have ⟨hw32, g, m, n, hg, hm, hn, hb_eq⟩ := outputCell_unpack F.ht F.hacc F.hN F.hG hmd hsd hs1 hs2 (haw sz s i hpre)
  subst hw32
  have hd_eq : d = .w64 := by cases hd; rfl
  subst hd_eq
  have hmul1 : (m * s1) % 8 = 0 := by
    rw [Nat.mul_mod, show s1 % 8 = 0 by omega, mul_zero, Nat.zero_mod]
  have hmul2 : (g * s2) % 8 = 0 := by
    rw [Nat.mul_mod, show s2 % 8 = 0 by omega, mul_zero, Nat.zero_mod]
  have hmul : (m * s1 + g * s2) % 8 = 0 := by
    rw [Nat.add_mod, hmul1, hmul2]
  have hbase8 : md.base % 8 = 0 := by
    have h1 : (md.base % 16) % 8 = md.base % 8 := Nat.mod_mod_of_dvd md.base (by decide)
    rw [← h1, hbase16]
  have hn_even : n % 2 = 0 := by
    have hal8 : b % 8 = 0 := hal
    have h8 : (md.base + n * 4 + (m * s1 + g * s2)) % 8 = 0 := by rw [← hb_eq]; exact hal8
    have hmod8 : (md.base + n * 4 + (m * s1 + g * s2)) % 8 = (n * 4) % 8 := by
      rw [Nat.add_mod, Nat.add_mod md.base, hbase8, hmul, zero_add, add_zero, Nat.mod_mod, Nat.mod_mod]
    rw [hmod8] at h8
    have h8' : (n * 4 : Nat) % 8 = 0 := h8
    omega
  have hn1_lt : n + 1 < 4096 := by omega
  have hb4 : b + Width.w32.bytes = md.base + (n + 1) * 4 + (m * s1 + g * s2) := by
    rw [hb_eq]; change md.base + n * 4 + (m * s1 + g * s2) + 4 = md.base + (n + 1) * 4 + (m * s1 + g * s2); ring
  rw [hb4]
  exact outputCell_of_d_coords F.ht F.hacc F.hN F.hG hmd hsd hs1 hs2 hg hm hn1_lt

/-- End-to-end concrete multi-CTA `SGridStep*` frame and TMA footprint soundness theorem for
DeepGEMM `sm100_fp8_fp4_gemm_1d1d_impl` (`sm100_d72bd7383c`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    {g : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hT hSp hpre₀
  cases hfp : fpExecB64 [] body with
  | none =>
    have hchk := checkFp_eq
    rw [hfp] at hchk; simp [checkFp] at hchk
  | some res =>
    rcases res with ⟨rOut, exOut, ops⟩
    have hchk := checkFp_eq
    rw [hfp] at hchk
    simp only [checkFp, List.all_eq_true] at hchk
    have hmain := sgrid_footprint_of_fpExecB64 (body := body) (rOut := rOut) (exOut := exOut) (ops := ops)
      (L := L) (regs := regs) (M₀ := M₀)
      (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
      hfp ?_ hm8 ?_ hsteps
    · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
      change g.global.rd a = M₀.rd a
      have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
        intro b w haw
        have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
        dsimp only [Addr] at *
        rcases h with h | h
        · right; exact_mod_cast h
        · left; exact_mod_cast h
      refine hmain.1 a hfar_aw fun b w d haw hd hd8 hal => ?_
      have haw' := outputCell_no_split hL hT hBase16 hSp haw hd hd8 hal
      have hdisj := hfar_aw (b + w.bytes) w haw'
      have hwpos : 0 < w.bytes := by cases w <;> decide
      dsimp only [Addr] at *
      rcases hdisj with h | h <;> omega
    · intro c tid
      let env : Var → Option ℤ := fun _ => none
      have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by
        have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
        simp [Launch.cta, hcsz]
      have hop_valid : ∀ (env' : Var → Option ℤ) (op : SymTmaOp),
          isAllowedOp op = true →
          op.Valid env' (L.cta c.val) (OutputCellOf L M₀) (InputCellOf L M₀) := by
        intro env' op hop
        cases op with
        | store s pc tm cs add =>
          cases tm <;> simp [isAllowedOp] at hop
          rename_i pval
          cases cs with
          | nil => simp [isAllowedOp] at hop
          | cons c0 cs1 => cases cs1 with
            | nil => simp [isAllowedOp] at hop
            | cons c1 cs2 => cases cs2 with
              | nil => simp [isAllowedOp] at hop
              | cons c2 cs3 => cases cs3 with
                | cons _ _ => simp [isAllowedOp] at hop
                | nil =>
                  cases add with
                  | false => simp [isAllowedOp] at hop
                  | true =>
                    have hpval : pval = 576 := by
                      by_contra hne; simp [isAllowedOp, hne] at hop
                    subst hpval
                    intro _
                    refine ⟨576, rfl, fun xs hlen _ m hm _ _ => ?_⟩
                    rw [hcta_tmaps] at hm
                    change L.tmaps 576 = some m at hm
                    obtain ⟨md, hmd, helem, hdims, ⟨b0, b1, b2, hbox⟩, _, s1, s2, hsd, hs1, hs2⟩ := F₀.hmd
                    rw [hmd] at hm; injection hm with hmeq; subst hmeq
                    cases xs with
                    | nil => simp at hlen
                    | cons x0 xs1 => cases xs1 with
                      | nil => simp at hlen
                      | cons x1 xs2 => cases xs2 with
                        | nil => simp at hlen
                        | cons x2 xs3 => cases xs3 with
                          | cons _ _ => simp at hlen
                          | nil =>
                            refine ⟨by simp [helem, Width.bytes], fun idx _ a hpl => ?_⟩
                            obtain ⟨h0lo, h0hi, h1lo, h1hi, h2lo, h2hi, ha⟩ := TensorMap.place_fst_eq_3d hdims hsd hbox hpl
                            rw [helem] at ha ⊢
                            simp only [Width.bytes] at ha ⊢
                            have hbase16 := hBase16 576 md hmd
                            refine ⟨fun sz' s' i' hpre' => ?_, ?_⟩
                            · have F' := extract_concrete_pre hL hT hSp hpre'
                              obtain ⟨md', hmd', _, hdims', _, _, s1', s2', hsd', _, _⟩ := F'.hmd
                              rw [hmd] at hmd'; injection hmd' with heq'; subst heq'
                              rw [hsd] at hsd'; injection hsd' with h1eq htl; injection htl with h2eq; subst h1eq; subst h2eq
                              have hM_eq : sz'.M = sz₀.M := by
                                rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hm _; exact hm.symm
                              rw [ha]
                              exact outputCell_of_d_coords F'.ht F'.hacc F'.hN F'.hG hmd hsd hs1 hs2 (by omega) (by omega) (by omega)
                            · have hmul1 : ((x1 + (idx / b0 % b1 : Nat)).toNat * s1) % 4 = 0 := by
                                rw [Nat.mul_mod, show s1 % 4 = 0 by omega, mul_zero, Nat.zero_mod]
                              have hmul2 : ((x2 + (idx / b0 / b1 % b2 : Nat)).toNat * s2) % 4 = 0 := by
                                rw [Nat.mul_mod, show s2 % 4 = 0 by omega, mul_zero, Nat.zero_mod]
                              rw [ha]; dsimp only [Addr] at *; omega
        | load s pc tm cs g4 =>
          cases tm <;> simp [isAllowedOp] at hop
          rename_i pval
          cases cs with
          | nil => simp [isAllowedOp] at hop
          | cons c0 cs1 => cases cs1 with
            | nil => simp [isAllowedOp] at hop
            | cons c1 cs2 => cases cs2 with
              | nil =>
                cases g4 with
                | true => simp [isAllowedOp] at hop
                | false =>
                  have hpval : pval = 320 ∨ pval = 448 := by
                    by_cases h320 : pval = 320
                    · exact Or.inl h320
                    · by_cases h448 : pval = 448
                      · exact Or.inr h448
                      · simp [isAllowedOp, h320, h448] at hop
                  rcases hpval with rfl | rfl
                  · intro _
                    refine ⟨320, rfl, fun xs hlen _ m hm _ => ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hcta_tmaps] at hm
                    change L.tmaps 320 = some m at hm
                    obtain ⟨ms, hms, helem, hdims, ⟨b0, b1, hbox⟩, _, ss, hss, hss16⟩ := F₀.hmsfa
                    rw [hms] at hm; injection hm with hmeq; subst hmeq
                    cases xs with
                    | nil => simp at hlen
                    | cons x0 xs1 => cases xs1 with
                      | nil => simp at hlen
                      | cons x1 xs2 => cases xs2 with
                        | cons _ _ => simp at hlen
                        | nil =>
                          intro idx _ a hpl
                          obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hss hbox hpl
                          rw [helem] at ha ⊢
                          simp only [Width.bytes] at ha
                          intro sz' s' i' hpre'
                          have F' := extract_concrete_pre hL hT hSp hpre'
                          obtain ⟨ms', hms', _, hdims', _, _, ss', hss', _⟩ := F'.hmsfa
                          rw [hms] at hms'; injection hms' with heq'; subst heq'
                          rw [hss] at hss'; injection hss' with hseq; subst hseq
                          have hM_eq : (sz'.M + 3) / 4 * 4 = (sz₀.M + 3) / 4 * 4 := by
                            rw [hdims] at hdims'; injection hdims' with hm _; exact hm.symm
                          rw [ha]
                          exact inputCell_of_sfa_coords F'.ht F'.hacc F'.hK F'.hG F'.hGA hms hss hss16 (by omega) (by omega)
                  · intro _
                    refine ⟨448, rfl, fun xs hlen _ m hm _ => ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hcta_tmaps] at hm
                    change L.tmaps 448 = some m at hm
                    obtain ⟨ms, hms, helem, hdims, ⟨b0, b1, hbox⟩, _, ss, hss, hss16⟩ := F₀.hmsfb
                    rw [hms] at hm; injection hm with hmeq; subst hmeq
                    cases xs with
                    | nil => simp at hlen
                    | cons x0 xs1 => cases xs1 with
                      | nil => simp at hlen
                      | cons x1 xs2 => cases xs2 with
                        | cons _ _ => simp at hlen
                        | nil =>
                          intro idx _ a hpl
                          obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hss hbox hpl
                          rw [helem] at ha ⊢
                          simp only [Width.bytes] at ha
                          intro sz' s' i' hpre'
                          have F' := extract_concrete_pre hL hT hSp hpre'
                          obtain ⟨ms', hms', _, _, _, _, ss', hss', _⟩ := F'.hmsfb
                          rw [hms] at hms'; injection hms' with heq'; subst heq'
                          rw [hss] at hss'; injection hss' with hseq; subst hseq
                          rw [ha]
                          exact inputCell_of_sfb_coords F'.ht F'.hacc F'.hN F'.hK F'.hG F'.hGB hms hss hss16 (by omega) (by omega)
              | cons c2 cs3 => cases cs3 with
                | cons _ _ => simp [isAllowedOp] at hop
                | nil =>
                  cases g4 with
                  | true => simp [isAllowedOp] at hop
                  | false =>
                    have hpval : pval = 64 ∨ pval = 192 := by
                      by_cases h64 : pval = 64
                      · exact Or.inl h64
                      · by_cases h192 : pval = 192
                        · exact Or.inr h192
                        · simp [isAllowedOp, h64, h192] at hop
                    rcases hpval with rfl | rfl
                    · intro _
                      refine ⟨64, rfl, fun xs hlen _ m hm _ => ?_⟩
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hcta_tmaps] at hm
                      change L.tmaps 64 = some m at hm
                      obtain ⟨ma, hma, helem, hdims, ⟨b0, b1, b2, hbox⟩, _, s1, s2, hsa, _, _⟩ := F₀.hma
                      rw [hma] at hm; injection hm with hmeq; subst hmeq
                      cases xs with
                      | nil => simp at hlen
                      | cons x0 xs1 => cases xs1 with
                        | nil => simp at hlen
                        | cons x1 xs2 => cases xs2 with
                          | nil => simp at hlen
                          | cons x2 xs3 => cases xs3 with
                            | cons _ _ => simp at hlen
                            | nil =>
                              intro idx _ a hpl
                              obtain ⟨h0lo, h0hi, h1lo, h1hi, h2lo, h2hi, ha⟩ := TensorMap.place_fst_eq_3d hdims hsa hbox hpl
                              rw [helem] at ha ⊢
                              simp only [Width.bytes] at ha
                              intro sz' s' i' hpre'
                              have F' := extract_concrete_pre hL hT hSp hpre'
                              obtain ⟨ma', hma', _, hdims', _, _, s1', s2', hsa', _, _⟩ := F'.hma
                              rw [hma] at hma'; injection hma' with heq'; subst heq'
                              rw [hsa] at hsa'; injection hsa' with h1eq htl; injection htl with h2eq; subst h1eq; subst h2eq
                              have hM_eq : sz'.M = sz₀.M := by
                                rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hm _; exact hm.symm
                              rw [ha]
                              exact inputCell_of_a_coords F'.ht F'.hacc F'.hK F'.hG hma hsa (by omega) (by omega) (by omega)
                    · intro _
                      refine ⟨192, rfl, fun xs hlen _ m hm _ => ?_⟩
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hcta_tmaps] at hm
                      change L.tmaps 192 = some m at hm
                      obtain ⟨mb, hmb, helem, hdims, ⟨b0, b1, b2, hbox⟩, _, s1, s2, hsb, _, _⟩ := F₀.hmb
                      rw [hmb] at hm; injection hm with hmeq; subst hmeq
                      cases xs with
                      | nil => simp at hlen
                      | cons x0 xs1 => cases xs1 with
                        | nil => simp at hlen
                        | cons x1 xs2 => cases xs2 with
                          | nil => simp at hlen
                          | cons x2 xs3 => cases xs3 with
                            | cons _ _ => simp at hlen
                            | nil =>
                              intro idx _ a hpl
                              obtain ⟨h0lo, h0hi, h1lo, h1hi, h2lo, h2hi, ha⟩ := TensorMap.place_fst_eq_3d hdims hsb hbox hpl
                              rw [helem] at ha ⊢
                              simp only [Width.bytes] at ha
                              intro sz' s' i' hpre'
                              have F' := extract_concrete_pre hL hT hSp hpre'
                              obtain ⟨mb', hmb', _, _, _, _, s1', s2', hsb', _, _⟩ := F'.hmb
                              rw [hmb] at hmb'; injection hmb' with heq'; subst heq'
                              rw [hsb] at hsb'; injection hsb' with h1eq htl; injection htl with h2eq; subst h1eq; subst h2eq
                              rw [ha]
                              exact inputCell_of_b_coords F'.ht F'.hacc F'.hN F'.hK F'.hG hmb hsb (by omega) (by omega) (by omega)
        | memStore _ _ _ _ _ => simp [isAllowedOp] at hop
      refine ⟨env, { noInit := fun _ _ => rfl
                     sreg32 := fun _ _ _ _ _ h => nomatch h
                     sreg64 := fun _ _ _ _ _ h => nomatch h
                     param  := fun _ _ _ _ _ h => nomatch h },
        fun op hop => hop_valid env op (hchk op hop)⟩
    · refine ⟨2 ^ 64 + 16, ?_, ?_⟩
      · intro b w haw
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
        left
        have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
        exact Nat.le_trans hle (by decide)
      · intro b w d haw _ _ _
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
        have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
        exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Concrete
