import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm.sm90.sm90_tf32_hc_prenorm_gemm
import Reconstruct.StmtElab
import Reconstruct.StructuralCert
import Reconstruct.FootprintCertExt
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `sm90_tf32_hc_prenorm_gemm_impl` (`8712158c17`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`) concrete operational proof connecting
the compiled PTX (`stmt_of% ptx` → `SGridStep*`) directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame for all
   non-pair-straddling cells outside `OutputCell`), and
2. `AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op` for every
   in-flight TMA/async op across all CTAs.

Uses `Reconstruct.FootprintCertExt` (`SafeStmtExt` + `fpExecStmtExt`) to track both full-mask
(`0xFFFFFFFF`) warp-uniform `shfl.sync.idx` broadcasts (sites 8 and 91, with site 91 occurring
after `bar.sync 0` / mbarrier initialization) and the single TMA producer loop (site 110). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open _ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm
  (sm90_tf32_hc_prenorm_gemm_impl_spec)

namespace DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Concrete

private def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete PTX statement elaborated directly from the compiled PTX binary. -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf"

/-! ## 1. Single-`rfl` Extended Symbolic Footprint Certificate (`fpExecStmtExt`) -/

private def loopHints : List FpLoopHintExt :=
  [{ site := 110, iterVar := 0, invModified := [] }]

private def shflSites : List Nat := [8, 91]

private def shflSrc0 : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5)

private def shflSrc1 : SymTerm :=
  .var (.sreg .ctaidX)

private def rowDefined : SymTerm → Bool
  | .const _ => true
  | .var (.sreg .tidX) | .var (.sreg .ctaidX) | .var (.sreg .laneid) => true
  | .app2 (.ibin .add { basic := .s, width := .w32 }) a b => rowDefined a && rowDefined b
  | .app2 (.shl { basic := .b, width := .w32 }) a (.const _) => rowDefined a
  | .app2 (.shr { basic := .u, width := .w32 }) a (.const _) => rowDefined a
  | _ => false

private def rowDefined32 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) a b => rowDefined a && rowDefined b
  | .app2 (.shl { basic := .b, width := .w32 }) a (.const _) => rowDefined a
  | .app2 (.shr { basic := .u, width := .w32 }) a (.const _) => rowDefined a
  | _ => false

private def rowEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var (.sreg .tidX), .var (.sreg .tidX) => true
  | .var (.sreg .ctaidX), .var (.sreg .ctaidX) => true
  | .var (.sreg .laneid), .var (.sreg .laneid) => true
  | .app2 (.ibin .add { basic := .s, width := .w32 }) a1 b1,
    .app2 (.ibin .add { basic := .s, width := .w32 }) a2 b2 => rowEq a1 a2 && rowEq b1 b2
  | .app2 (.shl { basic := .b, width := .w32 }) a1 (.const c1),
    .app2 (.shl { basic := .b, width := .w32 }) a2 (.const c2) => (c1 == c2) && rowEq a1 a2
  | .app2 (.shr { basic := .u, width := .w32 }) a1 (.const c1),
    .app2 (.shr { basic := .u, width := .w32 }) a2 (.const c2) => (c1 == c2) && rowEq a1 a2
  | _, _ => false

private theorem rowEq_sound : ∀ {a b : SymTerm}, rowEq a b = true → a = b
  | .const _, .const _, h => congrArg SymTerm.const (beq_iff_eq.mp h)
  | .var (.sreg .tidX), .var (.sreg .tidX), _ => rfl
  | .var (.sreg .ctaidX), .var (.sreg .ctaidX), _ => rfl
  | .var (.sreg .laneid), .var (.sreg .laneid), _ => rfl
  | .app2 (.ibin .add { basic := .s, width := .w32 }) _ _,
    .app2 (.ibin .add { basic := .s, width := .w32 }) _ _, h => by
    simp only [rowEq, Bool.and_eq_true] at h
    rw [rowEq_sound h.1, rowEq_sound h.2]
  | .app2 (.shl { basic := .b, width := .w32 }) _ (.const _),
    .app2 (.shl { basic := .b, width := .w32 }) _ (.const _), h => by
    simp only [rowEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, rowEq_sound h.2]
  | .app2 (.shr { basic := .u, width := .w32 }) _ (.const _),
    .app2 (.shr { basic := .u, width := .w32 }) _ (.const _), h => by
    simp only [rowEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, rowEq_sound h.2]
  | a, b, h => by
    unfold rowEq at h
    split at h
    all_goals first
      | rfl
      | cases h
      | exact congrArg SymTerm.const (beq_iff_eq.mp h)
      | (simp only [Bool.and_eq_true] at h; rw [rowEq_sound h.1, rowEq_sound h.2])
      | (simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, rowEq_sound h.2])

private def isAllowedTopOp : SymTmaOp → Bool
  | .store _ _ (.const 320) [_, _] false => true
  | .memStore _
      (.app1 .pnot (.app2 (.setp .ge { basic := .u, width := .w32 }) row (.var (.param 0 .w32))) :: _)
      (.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 448 .w64))
        (.app2 (.mulWide { basic := .u, width := .w32 }) row' (.const 4)))
      .w32 1 => rowEq row row' && rowDefined32 row
  | _ => false

private def isAllowedLoopOp : SymTmaOp → Bool
  | .load _ _ (.const 64) [_, _] false => true
  | .load _ _ (.const 192) [_, _] false => true
  | _ => false

private def checkShfl0 : SymShflVC → Bool
  | { site := 8, phase := 0, pc := [], src := .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5) } => true
  | _ => false

private def checkShfl1 : SymShflVC → Bool
  | { site := 91, phase := 1, pc := [], src := .var (.sreg .ctaidX) } => true
  | _ => false

private def checkLoop : SymLoopVCExt → Bool
  | .mk 110 0 [] _ _ [] _ _ _ ops [] [] => ops.all isAllowedLoopOp
  | _ => false

private def checkOut : Option FpExecOutExt → Bool
  | some o =>
    o.exited &&
    o.roLoads.isEmpty &&
    match o.shfls with
    | [s0, s1] => checkShfl0 s0 && checkShfl1 s1 && o.ops.all isAllowedTopOp && o.loops.all checkLoop
    | _ => false
  | none => false

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private theorem checkOut_eq :
    checkOut (fpExecStmtExt adList loopHints [] [] shflSites .empty [] 0 body) = true := by
  rfl

/-! ## 2. Spec Footprint Predicates & Precondition Extraction -/

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Every output cell allowed by `memSpec` (across all valid sizes/states/inputs). -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

/-- Every input cell of a spec layout (matching `OutputCell` for `layout.inputs`). -/
def InputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.inputs, ∃ f_layout, view.f_layout = some f_layout ∧
    ∃ (e : view.shape.Index) (target : SrcType),
      eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧ target.ptxWidth = some w

/-- Every input cell allowed by `memSpec` (across all valid sizes/states/inputs). -/
def InputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (sz.M : ℤ))
  hload_448 : MemRead.load L.param 448 .w64 = some (.int (paramInt L 448 .w64))
  hint_448  : MemRead.intAt? L.param 448 .w64 = some (paramInt L 448 .w64)
  hptr_lo   : 0 ≤ paramInt L 448 .w64
  hptr_hi   : paramInt L 448 .w64 < 2 ^ 64
  hN        : sz.N = 24
  hK        : sz.K = 4096
  hS        : sz.S = 1
  hgx       : L.nctaid.x = (sz.M + 63) / 64
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hM_lt     : sz.M < 2 ^ 32
  hmd       : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M] ∧
                (∃ b0 b1, md.box = [b0, b1]) ∧ md.wellFormed = true ∧
                ∃ sd0 : Nat, md.strides = [sd0] ∧ sd0 % 16 = 0
  hma       : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
                (∃ b0 b1, ma.box = [b0, b1]) ∧ ma.wellFormed = true ∧
                ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0
  hmb       : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
                (∃ b0 b1, mb.box = [b0, b1]) ∧ mb.wellFormed = true ∧
                ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0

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

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  obtain ⟨_, _, _, _, hps⟩ := hL
  have hp0_spec := hps "shape_m"
    "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_0"
    0 (.int .w32 false) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have hp0_spec : ParamFits L 0 .w32 ∧ 0 ≤ paramInt L 0 .w32 ∧ paramInt L 0 .w32 < 2 ^ Width.w32.bits := by
    rcases hp0_spec with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 0 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 0 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 0 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 0 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf0, hp0_lo, hp0_hi⟩ := hp0_spec
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32) := by
    cases h : MemRead.intAt? L.param 0 .w32 with
    | none => simp [ParamFits, h] at hpf0
    | some z => simp [paramInt, h]
  have hload0 : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32)) := by
    unfold MemRead.intAt? at hint0
    cases hl : MemRead.load L.param 0 .w32 with
    | none => simp [hl] at hint0
    | some v =>
      rw [hl] at hint0
      cases v with
      | int z => simp at hint0; subst hint0; rfl
      | num _ _ | pair _ _ => simp at hint0
  have hp448_spec := hps "sqr_sum"
    "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_4"
    0 (.pointer (.float .fp32)) rfl (params[4]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have hp448_spec : ParamFits L 448 .w64 ∧ 0 ≤ paramInt L 448 .w64 ∧ paramInt L 448 .w64 < 2 ^ Width.w64.bits := by
    rcases hp448_spec with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 448 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 448 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 448 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 448 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf448, hp448_lo, hp448_hi⟩ := hp448_spec
  have hint448 : MemRead.intAt? L.param 448 .w64 = some (paramInt L 448 .w64) := by
    cases h : MemRead.intAt? L.param 448 .w64 with
    | none => simp [ParamFits, h] at hpf448
    | some z => simp [paramInt, h]
  have hload448 : MemRead.load L.param 448 .w64 = some (.int (paramInt L 448 .w64)) := by
    unfold MemRead.intAt? at hint448
    cases hl : MemRead.load L.param 448 .w64 with
    | none => simp [hl] at hint448
    | some v =>
      rw [hl] at hint448
      cases v with
      | int z => simp at hint448; subst hint448; rfl
      | num _ _ | pair _ _ => simp at hint448
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hM_in, hN_in, hK_in, hS_in, hG_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hM_in hN_in hK_in hS_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.M : ℤ) := by omega
  have hN_eq : sz.N = 24 := by omega
  have hK_eq : sz.K = 4096 := by omega
  have hS_eq : sz.S = 1 := by omega
  have hgx_eq : L.nctaid.x = (sz.M + 63) / 64 := by
    have hgx := hG_in.1
    rw [hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hgy_eq : L.nctaid.y = 1 := by have := hG_in.2.1; omega
  have hgz_eq : L.nctaid.z = 1 := by have := hG_in.2.2; omega
  have hM_lt : sz.M < 2 ^ 32 := by simp [Width.bits] at hp0_hi; omega
  have hptr_hi : paramInt L 448 .w64 < 2 ^ 64 := by simpa [Width.bits] using hp448_hi
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [sm90_tf32_hc_prenorm_gemm_impl_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  rcases ht_out with ⟨hd_map, _⟩
  have hmd : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M] ∧
      (∃ b0 b1, md.box = [b0, b1]) ∧ md.wellFormed = true ∧
      ∃ sd0 : Nat, md.strides = [sd0] ∧ sd0 % 16 = 0 := by
    intro hMpos
    have hv := hd_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_d" rfl _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : md.dims = [24, sz.M] := by
      cases hd0 : md.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 24 := by omega
            have hd1_eq : d1 = sz.M := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 320 md hmd_eq
    have helem' : md.elem = .w32 := by
      change some Width.w32 = some md.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨md, hmd_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
  have hma : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
      (∃ b0 b1, ma.box = [b0, b1]) ∧ ma.wellFormed = true ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 := by
    intro hMpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [4096, sz.M] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 4096 := by omega
            have hd1_eq : d1 = sz.M := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
  have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
      (∃ b0 b1, mb.box = [b0, b1]) ∧ mb.wellFormed = true ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 := by
    have hv := hb_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .fp32) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [4096, 24] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 4096 := by omega
            have hd1_eq : d1 = 24 := by omega
            subst hd0_eq hd1_eq; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    have helem' : mb.elem = .w32 := by
      change some Width.w32 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
  exact ⟨hp0_eq ▸ hload0, hload448, hint448, hp448_lo, hptr_hi, hN_eq, hK_eq, hS_eq,
         hgx_eq, hgy_eq, hgz_eq, hM_lt, hmd, hma, hmb⟩

private theorem outputCell_of_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {md : TensorMap} {sd0 n m : Nat}
    (hN : sz.N = 24) (hS : sz.S = 1)
    (hmd : L.tmaps 320 = some md) (hsd : md.strides = [sd0]) (hsd16 : sd0 % 16 = 0)
    (hm : m < sz.M) (hn : n < 24) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (md.base + n * 4 + m * sd0 : ℤ) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl,
    ⟨⟨0, by omega⟩, ⟨m, hm⟩, ⟨n, by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec, Spec.Layout.outputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmd, hsd]
  have hsd_div : ((sd0 / 4 : Nat) : ℤ) * 4 = (sd0 : ℤ) := by omega
  calc (md.base : ℤ) + ((m : ℤ) * ((sd0 / 4 : Nat) : ℤ) + (n : ℤ)) * 4
      = (md.base : ℤ) + (n : ℤ) * 4 + (m : ℤ) * (((sd0 / 4 : Nat) : ℤ) * 4) := by ring
    _ = (md.base : ℤ) + (n : ℤ) * 4 + (m : ℤ) * (sd0 : ℤ) := by rw [hsd_div]

private theorem outputCell_of_sqr_sum {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {m : Nat}
    (hS : sz.S = 1) (hload0 : MemRead.load L.param 0 .w32 = some (.int (sz.M : ℤ)))
    (hint448 : MemRead.intAt? L.param 448 .w64 = some (paramInt L 448 .w64))
    (hm : m < sz.M) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (paramInt L 448 .w64 + (m : ℤ) * 4) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl,
    ⟨⟨0, by omega⟩, ⟨m, hm⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (sz.M : ℤ) := by simp [MemRead.intAt?, hload0]
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec, Spec.Layout.outputs]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint0, hint448]
  ring

private theorem inputCell_of_a_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {ma : TensorMap} {sa k m : Nat}
    (hK : sz.K = 4096)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [sa]) (hsa16 : sa % 16 = 0)
    (hm : m < sz.M) (hk : k < 4096) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (ma.base + k * 2 + m * sa : ℤ) .w16 := by
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl,
    ⟨⟨m, hm⟩, ⟨k, by omega⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hma, hsa]
  have hsa_div : ((sa / 2 : Nat) : ℤ) * 2 = (sa : ℤ) := by omega
  calc (ma.base : ℤ) + ((m : ℤ) * ((sa / 2 : Nat) : ℤ) + (k : ℤ)) * 2
      = (ma.base : ℤ) + (k : ℤ) * 2 + (m : ℤ) * (((sa / 2 : Nat) : ℤ) * 2) := by ring
    _ = (ma.base : ℤ) + (k : ℤ) * 2 + (m : ℤ) * (sa : ℤ) := by rw [hsa_div]

private theorem inputCell_of_b_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mb : TensorMap} {sb k n : Nat}
    (hN : sz.N = 24) (hK : sz.K = 4096)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [sb]) (hsb16 : sb % 16 = 0)
    (hn : n < 24) (hk : k < 4096) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (mb.base + k * 4 + n * sb : ℤ) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl,
    ⟨⟨n, by omega⟩, ⟨k, by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, sm90_tf32_hc_prenorm_gemm_impl_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm30sm90_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_2" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmb, hsb]
  have hsb_div : ((sb / 4 : Nat) : ℤ) * 4 = (sb : ℤ) := by omega
  calc (mb.base : ℤ) + ((n : ℤ) * ((sb / 4 : Nat) : ℤ) + (k : ℤ)) * 4
      = (mb.base : ℤ) + (k : ℤ) * 4 + (n : ℤ) * (((sb / 4 : Nat) : ℤ) * 4) := by ring
    _ = (mb.base : ℤ) + (k : ℤ) * 4 + (n : ℤ) * (sb : ℤ) := by rw [hsb_div]

/-! ## 3. End-to-End Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- End-to-end concrete multi-CTA `SGridStep*` global frame and footprint soundness theorem for
DeepGEMM `sm90_tf32_hc_prenorm_gemm_impl` (`8712158c17`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨hntid, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hT hSp hpre₀
  cases hfp : fpExecStmtExt adList loopHints [] [] shflSites .empty [] 0 body with
  | none =>
    have hchk := checkOut_eq; rw [hfp] at hchk; simp [checkOut] at hchk
  | some out =>
    have hchk := checkOut_eq; rw [hfp] at hchk
    dsimp only [checkOut] at hchk
    cases hshl : out.shfls with
    | nil => rw [hshl] at hchk; simp at hchk
    | cons sh0 rest => cases rest with
      | nil => rw [hshl] at hchk; simp at hchk
      | cons sh1 rest2 => cases rest2 with
        | cons _ _ => rw [hshl] at hchk; simp at hchk
        | nil =>
          rw [hshl] at hchk
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
          obtain ⟨⟨hexOut, hroNil⟩, ⟨⟨⟨hsh0_ok, hsh1_ok⟩, hops_ok⟩, hloops_ok⟩⟩ := hchk
          -- Warp-uniform `shfl.sync.idx` invariant: phase 0 broadcasts `w = tid / 32`, phase 1 broadcasts `ctaid.x`.
          let sp : Fin L.nctaid.size → Nat → Nat → Val 𝕜 → Prop := fun c w φ v =>
            if φ = 0 then v.bits? .w32 = some (w : ℤ) ∧ v.Fits .w32
            else v.bits? .w32 = some ((c.val % L.nctaid.x : Nat) : ℤ) ∧ v.Fits .w32
          have hmain := sgrid_footprint_of_fpExecExt_noPairStraddle (body := body)
            (hints := loopHints) (assumes := []) (roHints := []) (shflSites := shflSites)
            (sp := sp) (out := out) (L := L) (regs := regs) (M₀ := M₀)
            (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
            hfp (fun hf => by rw [hexOut] at hf; cases hf) ?_ hm8 hsteps
          · refine ⟨fun a hfar_mem => ?_, hmain.2.2⟩
            change g.global.rd a = M₀.rd a
            have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
              intro b w haw
              have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
              dsimp only [Addr] at *
              rcases h with h | h
              · right; exact_mod_cast h
              · left; exact_mod_cast h
            exact hmain.2.1 a hfar_aw (fun base d lo hi => hNoStraddle a base d lo hi)
          · intro c tid
            have hMpos₀ : sz₀.M > 0 := by
              have hlt := c.isLt
              simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz] at hlt
              omega
            have hcx_lt : c.val < L.nctaid.x := by
              have hlt := c.isLt
              simp only [Dim3.size, F₀.hgy, F₀.hgz, Nat.mul_one] at hlt
              exact hlt
            have hcx_mod : c.val % L.nctaid.x = c.val := Nat.mod_eq_of_lt hcx_lt
            have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by
              have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
              simp [Launch.cta, hcsz]
            have hcta_param : (L.cta c.val).param = L.param := by
              have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
              simp [Launch.cta, hcsz]
            have hcta_sreg_tidX : (L.cta c.val).sreg tid.val .tidX = some tid.val := by
              have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
              simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster, Dim3.size, hntid, Nat.mod_eq_of_lt tid.isLt]
            have hcta_sreg_ctaidX : (L.cta c.val).sreg tid.val .ctaidX = some (c.val % L.nctaid.x) := by
              have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
              simp [Launch.cta, hcsz, Launch.sreg, Launch.rankOf, Launch.clustered, hcluster, Dim3.size, Dim3.pos, hntid, F₀.hgy, F₀.hgz, Nat.mod_eq_of_lt hcx_lt]
            have hcta_sreg_laneid : (L.cta c.val).sreg tid.val .laneid = some (tid.val % 32) := by
              have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
              simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster, Dim3.size, hntid]
            let env : Var → Option ℤ := fun v =>
              match v with
              | .sreg .tidX => some (tid.val : ℤ)
              | .sreg .ctaidX => some ((c.val % L.nctaid.x : Nat) : ℤ)
              | .sreg .laneid => some ((tid.val % 32 : Nat) : ℤ)
              | .param 0 .w32 => some (sz₀.M : ℤ)
              | .param 448 .w64 => some (paramInt L 448 .w64)
              | _ => none
            have henv_ok : FpEnvOk (L.cta c.val) tid.val env := {
              noInit := fun _ _ => rfl
              sreg32 := fun sr _ v hv z hz => by
                cases sr <;> simp [env] at hz
                · subst hz; rw [hcta_sreg_tidX, Option.some.injEq] at hv; subst hv
                  exact ⟨rfl, by have := tid.isLt; omega⟩
                · subst hz; rw [hcta_sreg_ctaidX, Option.some.injEq] at hv; subst hv
                  have hcx_lt32 : c.val % L.nctaid.x < 2 ^ 32 := by have := F₀.hM_lt; rw [hcx_mod]; rw [F₀.hgx] at hcx_lt; omega
                  exact ⟨rfl, hcx_lt32⟩
                · subst hz; rw [hcta_sreg_laneid, Option.some.injEq] at hv; subst hv
                  exact ⟨rfl, by omega⟩
              sreg64 := fun sr hw _ _ _ hz => by
                cases sr <;> simp [env] at hz <;> cases hw
              param := fun off w v hv z hz => by
                rw [hcta_param] at hv
                by_cases h0 : off = 0 ∧ w = .w32
                · obtain ⟨rfl, rfl⟩ := h0
                  simp only [env, Option.some.injEq] at hz; subst hz
                  change MemRead.load L.param 0 .w32 = some v at hv
                  rw [F₀.hload_0, Option.some.injEq] at hv; subst hv
                  exact ⟨rfl, by simp [Val.Fits, Width.bits]; have := F₀.hM_lt; omega⟩
                · by_cases h448 : off = 448 ∧ w = .w64
                  · obtain ⟨rfl, rfl⟩ := h448
                    simp only [env, Option.some.injEq] at hz; subst hz
                    change MemRead.load L.param 448 .w64 = some v at hv
                    rw [F₀.hload_448, Option.some.injEq] at hv; subst hv
                    exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact ⟨F₀.hptr_lo, F₀.hptr_hi⟩⟩
                  · exfalso
                    dsimp only [env] at hz
                    split at hz <;> simp_all }
            -- Helper for TMA load ops (loop 110)
            have hloop_op_valid : ∀ (env' : Var → Option ℤ) (op : SymTmaOp),
                isAllowedLoopOp op = true →
                op.Valid env' (L.cta c.val) (OutputCellOf L M₀) (InputCellOf L M₀) := by
              intro env' op hop
              cases op with
              | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedLoopOp] at hop
              | load _ _ tm cs g4 =>
                cases tm <;> simp [isAllowedLoopOp] at hop
                rename_i pval
                cases cs with
                | nil => simp [isAllowedLoopOp] at hop
                | cons c0 cs1 => cases cs1 with
                  | nil => simp [isAllowedLoopOp] at hop
                  | cons c1 cs2 => cases cs2 with
                    | cons _ _ => simp [isAllowedLoopOp] at hop
                    | nil =>
                      cases g4 with
                      | true => simp [isAllowedLoopOp] at hop
                      | false =>
                        have hpval : pval = 64 ∨ pval = 192 := by
                          by_cases h64 : pval = 64
                          · exact Or.inl h64
                          · by_cases h192 : pval = 192
                            · exact Or.inr h192
                            · simp [isAllowedLoopOp, h64, h192] at hop
                        rcases hpval with rfl | rfl
                        · intro _
                          refine ⟨64, rfl, fun xs hlen _ m hm _ => ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hcta_tmaps] at hm
                          change L.tmaps 64 = some m at hm
                          obtain ⟨ma, hma, helem, hdims, ⟨b0, b1, hbox⟩, _, sa, hsa, hsa16⟩ := F₀.hma hMpos₀
                          rw [hma] at hm; injection hm with hmeq; subst hmeq
                          cases xs with
                          | nil => simp at hlen
                          | cons x0 xs1 => cases xs1 with
                            | nil => simp at hlen
                            | cons x1 xs2 => cases xs2 with
                              | cons _ _ => simp at hlen
                              | nil =>
                                intro idx _ a hpl
                                obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hsa hbox hpl
                                rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                                intro sz' s' i' hpre'
                                have F' := extract_concrete_pre hL hT hSp hpre'
                                have hMpos' : sz'.M > 0 := by
                                  have hlt := c.isLt; simp only [Dim3.size, F'.hgx, F'.hgy, F'.hgz] at hlt; omega
                                obtain ⟨ma', hma', _, hdims', _, _, sa', hsa', _⟩ := F'.hma hMpos'
                                rw [hma] at hma'; injection hma' with heq'; subst heq'
                                rw [hsa] at hsa'; injection hsa' with hseq; subst hseq
                                have hM_eq : sz'.M = sz₀.M := by
                                  rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hm; exact hm.symm
                                rw [ha]
                                exact inputCell_of_a_coords F'.hK hma hsa hsa16 (by omega) (by omega)
                        · intro _
                          refine ⟨192, rfl, fun xs hlen _ m hm _ => ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hcta_tmaps] at hm
                          change L.tmaps 192 = some m at hm
                          obtain ⟨mb, hmb, helem, hdims, ⟨b0, b1, hbox⟩, _, sb, hsb, hsb16⟩ := F₀.hmb
                          rw [hmb] at hm; injection hm with hmeq; subst hmeq
                          cases xs with
                          | nil => simp at hlen
                          | cons x0 xs1 => cases xs1 with
                            | nil => simp at hlen
                            | cons x1 xs2 => cases xs2 with
                              | cons _ _ => simp at hlen
                              | nil =>
                                intro idx _ a hpl
                                obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hsb hbox hpl
                                rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                                intro sz' s' i' hpre'
                                have F' := extract_concrete_pre hL hT hSp hpre'
                                obtain ⟨mb', hmb', _, _, _, _, sb', hsb', _⟩ := F'.hmb
                                rw [hmb] at hmb'; injection hmb' with heq'; subst heq'
                                rw [hsb] at hsb'; injection hsb' with hseq; subst hseq
                                rw [ha]
                                exact inputCell_of_b_coords F'.hN F'.hK hmb hsb hsb16 (by omega) (by omega)
            refine ⟨env, henv_ok, (fun _ h => nomatch h), ?_, ?_, ?_, ?_⟩
            · -- Top-level ops (`tmaStore` to `D` and `st.global` to `sqr_sum`)
              intro op hop_mem
              have hop := hops_ok op hop_mem
              cases op with
              | load _ _ _ _ _ => simp [isAllowedTopOp] at hop
              | store _ _ tm cs add =>
                cases tm <;> simp [isAllowedTopOp] at hop
                rename_i pval
                cases cs with
                | nil => simp [isAllowedTopOp] at hop
                | cons c0 cs1 => cases cs1 with
                  | nil => simp [isAllowedTopOp] at hop
                  | cons c1 cs2 => cases cs2 with
                    | cons _ _ => simp [isAllowedTopOp] at hop
                    | nil =>
                      cases add with
                      | true => simp [isAllowedTopOp] at hop
                      | false =>
                        have hpval : pval = 320 := by by_contra hne; simp [isAllowedTopOp, hne] at hop
                        subst hpval
                        intro _
                        refine ⟨320, rfl, fun xs hlen _ m hm _ _ => ?_⟩
                        rw [hcta_tmaps] at hm
                        change L.tmaps 320 = some m at hm
                        obtain ⟨md, hmd, helem, hdims, ⟨b0, b1, hbox⟩, _, sd, hsd, hsd16⟩ := F₀.hmd hMpos₀
                        rw [hmd] at hm; injection hm with hmeq; subst hmeq
                        cases xs with
                        | nil => simp at hlen
                        | cons x0 xs1 => cases xs1 with
                          | nil => simp at hlen
                          | cons x1 xs2 => cases xs2 with
                            | cons _ _ => simp at hlen
                            | nil =>
                              refine ⟨by simp [helem, Width.bytes], fun idx _ a hpl => ?_⟩
                              obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hsd hbox hpl
                              rw [helem] at ha ⊢; simp only [Width.bytes] at ha ⊢
                              have hbase16 := hBase16 320 md hmd
                              refine ⟨fun sz' s' i' hpre' => ?_, ?_⟩
                              · have F' := extract_concrete_pre hL hT hSp hpre'
                                have hMpos' : sz'.M > 0 := by
                                  have hlt := c.isLt; simp only [Dim3.size, F'.hgx, F'.hgy, F'.hgz] at hlt; omega
                                obtain ⟨md', hmd', _, hdims', _, _, sd', hsd', _⟩ := F'.hmd hMpos'
                                rw [hmd] at hmd'; injection hmd' with heq'; subst heq'
                                rw [hsd] at hsd'; injection hsd' with hseq; subst hseq
                                have hM_eq : sz'.M = sz₀.M := by
                                  rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hm; exact hm.symm
                                rw [ha]
                                exact outputCell_of_d_coords F'.hN F'.hS hmd hsd hsd16 (by omega) (by omega)
                              · have hmul4 : ((x1 + (idx / b0 % b1 : Nat)).toNat * sd) % 4 = 0 := by
                                  rw [Nat.mul_mod, show sd % 4 = 0 by omega, mul_zero, Nat.zero_mod]
                                rw [ha]; dsimp only [Addr] at *; omega
              | memStore site pc addr w cnt =>
                dsimp only [isAllowedTopOp] at hop
                split at hop
                · rename_i _ _ _ _ heq; cases heq
                · next _ row _ row' heq =>
                  cases heq
                  simp only [Bool.and_eq_true] at hop
                  have hrow_eq : row = row' := rowEq_sound hop.1
                  have hdef := hop.2
                  subst hrow_eq
                  intro hpc
                  have hgd_ne := hpc _ List.mem_cons_self
                  have hrow_some : ∀ t : SymTerm, rowDefined t = true → ∃ z, t.eval env = some z := by
                    intro t
                    induction t with
                    | const z => intro _; exact ⟨z, rfl⟩
                    | unknown => intro h; simp [rowDefined] at h
                    | var v =>
                      intro h; cases v with
                      | sreg sr => cases sr <;> simp [rowDefined] at h <;> exact ⟨_, rfl⟩
                      | _ => simp [rowDefined] at h
                    | app1 _ _ _ => intro h; simp [rowDefined] at h
                    | app3 _ _ _ _ _ _ _ => intro h; simp [rowDefined] at h
                    | app2 f a b iha ihb =>
                      intro h
                      cases f with
                      | ibin op ty =>
                        cases op with
                        | add =>
                          cases ty with | mk bs wd =>
                            cases bs <;> cases wd <;> simp [rowDefined] at h
                            obtain ⟨za, hza⟩ := iha h.1
                            obtain ⟨zb, hzb⟩ := ihb h.2
                            simp [SymTerm.eval, hza, hzb, Fn2.eval, IBin.eval]
                        | _ => simp [rowDefined] at h
                      | shl ty =>
                        cases ty with | mk bs wd =>
                          cases bs <;> cases wd <;> cases b <;> simp [rowDefined] at h
                          obtain ⟨za, hza⟩ := iha h
                          simp [SymTerm.eval, hza, Fn2.eval]
                      | shr ty =>
                        cases ty with | mk bs wd =>
                          cases bs <;> cases wd <;> cases b <;> simp [rowDefined] at h
                          obtain ⟨za, hza⟩ := iha h
                          simp [SymTerm.eval, hza, Fn2.eval]
                      | _ => simp [rowDefined] at h
                  have hrow_some32 : ∃ z, row.eval env = some z ∧ 0 ≤ z ∧ z < 2 ^ 32 := by
                    unfold rowDefined32 at hdef
                    split at hdef
                    · next a b =>
                      simp only [Bool.and_eq_true] at hdef
                      obtain ⟨za, hza⟩ := hrow_some a hdef.1
                      obtain ⟨zb, hzb⟩ := hrow_some b hdef.2
                      refine ⟨(toSigned .w32 za + toSigned .w32 zb) % 2 ^ 32,
                        by simp [SymTerm.eval, hza, hzb, Fn2.eval, IBin.eval, ITy.read, Width.bits],
                        Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
                    · next a s =>
                      obtain ⟨za, hza⟩ := hrow_some a hdef
                      refine ⟨(za * 2 ^ min s.toNat 32) % 2 ^ 32,
                        by simp [SymTerm.eval, hza, Fn2.eval, ITy.read, Width.bits],
                        Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
                    · next a s =>
                      obtain ⟨za, hza⟩ := hrow_some a hdef
                      refine ⟨za / 2 ^ min s.toNat 32 % 2 ^ 32,
                        by simp [SymTerm.eval, hza, Fn2.eval, ITy.read, Width.bits],
                        Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
                    · cases hdef
                  obtain ⟨rZ, hrZ, hr_nn, hr_lt32⟩ := hrow_some32
                  have hr_lt : rZ < (sz₀.M : ℤ) := by
                    by_contra hge
                    have hge' : (sz₀.M : ℤ) ≤ rZ := by omega
                    have hsetp : (SymTerm.app2 (.setp .ge { basic := .u, width := .w32 }) row (.var (.param 0 .w32))).eval env = some 1 := by
                      change (SymTerm.eval env row).bind (fun a => (SymTerm.eval env (.var (.param 0 .w32))).bind (Fn2.eval (.setp .ge { basic := .u, width := .w32 }) a)) = some 1
                      rw [hrZ]
                      simp [SymTerm.eval, env, Fn2.eval, Cmp.eval, hge']
                    apply hgd_ne
                    change (SymTerm.eval env _).bind (Fn1.evalIn env .pnot) = some 0
                    rw [hsetp]; rfl
                  set mIdx : Nat := rZ.toNat
                  have hmIdx_eq : (mIdx : ℤ) = rZ := Int.toNat_of_nonneg hr_nn
                  have hmIdx_lt : mIdx < sz₀.M := by omega
                  -- Bound `paramInt L 448 .w64 + mIdx * 4 < 2^64` via `ViewsInMemory` of `sqr_sum`!
                  have hcell₀ := outputCell_of_sqr_sum (M₀ := M₀) F₀.hS F₀.hload_0 F₀.hint_448 hmIdx_lt
                  obtain ⟨wLay, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                  have hvm₀ := (hall sz₀ s₀ i₀ hpre₀).1 wLay hlay
                  have hbounds := hvm₀.2 view hview fl hfl e _ target .w32 hev htw
                  have haddr_lt64 : paramInt L 448 .w64 + (mIdx : ℤ) * 4 < 2 ^ 64 := by
                    simp [Width.bytes] at hbounds; omega
                  have haddr_nn : 0 ≤ paramInt L 448 .w64 + (mIdx : ℤ) * 4 := by have := F₀.hptr_lo; omega
                  have hmul_val : ((SymTerm.app2 (.mulWide { basic := .u, width := .w32 }) row (.const 4)).eval env) =
                      some ((mIdx : ℤ) * 4) := by
                    simp [SymTerm.eval, hrZ, Fn2.eval, ITy.read, Width.bits, Width.dbl, ← hmIdx_eq]
                    exact Int.emod_eq_of_lt (by omega) (by have := F₀.hM_lt; omega)
                  have haddr_eval :
                      (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 448 .w64))
                        (.app2 (.mulWide { basic := .u, width := .w32 }) row (.const 4))).eval env =
                      some (paramInt L 448 .w64 + (mIdx : ℤ) * 4) := by
                    change (SymTerm.eval env (.var (.param 448 .w64))).bind
                      (fun a => (SymTerm.eval env _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
                    rw [hmul_val]
                    simp [SymTerm.eval, env, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
                    have := F₀.hM_lt
                    split_ifs <;> omega
                  refine ⟨by decide, paramInt L 448 .w64 + (mIdx : ℤ) * 4, haddr_eval, fun j hj => ?_⟩
                  have hj0 : j = 0 := by omega
                  subst hj0
                  simp only [Nat.zero_mul, Nat.add_zero]
                  intro sz' s' i' hpre'
                  have F' := extract_concrete_pre hL hT hSp hpre'
                  have hM_eq : sz'.M = sz₀.M := by
                    have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                    injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                  have hnat_eq : ((paramInt L 448 .w64 + (mIdx : ℤ) * 4).toNat : ℤ) = paramInt L 448 .w64 + (mIdx : ℤ) * 4 :=
                    Int.toNat_of_nonneg haddr_nn
                  rw [hnat_eq]
                  exact outputCell_of_sqr_sum F'.hS F'.hload_0 F'.hint_448 (hM_eq ▸ hmIdx_lt)
                · cases hop
            · -- `roLoads = []`
              rw [hroNil]; intro _ h; cases h
            · -- `shfls = [sh0, sh1]`
              rw [hshl]
              intro sh hmem
              rcases List.mem_cons.mp hmem with rfl | hmem1
              · unfold checkShfl0 at hsh0_ok
                split at hsh0_ok
                · exact SymShflVC.valid_of_eval_eq (z := (tid.val / 32 : Nat))
                    (fun _ => by
                      simp [SymTerm.eval, env, Fn2.eval, ITy.read, Width.bits]
                      have := tid.isLt; omega)
                    (fun v => by simp [sp])
                · cases hsh0_ok
              · rcases List.mem_cons.mp hmem1 with rfl | hnil
                · unfold checkShfl1 at hsh1_ok
                  split at hsh1_ok
                  · exact SymShflVC.valid_of_eval_eq (z := (c.val % L.nctaid.x : Nat))
                      (fun _ => by simp [SymTerm.eval, env])
                      (fun v => by simp [sp])
                  · cases hsh1_ok
                · cases hnil
            · -- `loops` (single TMA producer loop 110 with `invModified = []`)
              intro vc hvc_mem
              have hvc_ok := hloops_ok vc hvc_mem
              unfold checkLoop at hvc_ok
              split at hvc_ok
              · simp only [List.all_eq_true] at hvc_ok
                unfold SymLoopVCExt.Valid
                intro _
                refine ⟨fun _ => True, trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk, fun k _ => ?_⟩
                refine ⟨updEnv env (.iter 0) (some (k : ℤ)),
                  fun v hv => by simp [updEnv, hv 0 List.mem_cons_self],
                  by simp [updEnv],
                  fun op hop => hloop_op_valid _ op (hvc_ok op hop),
                  (fun _ h => nomatch h),
                  (fun _ h => nomatch h),
                  fun _ _ => ⟨trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk⟩⟩
              · cases hvc_ok

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Concrete
