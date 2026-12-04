import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn.sm100.sm100_bmk_bnk_mn
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & TMA footprint soundness proof for DeepGEMM
`sm100_bmn_bnk_mn_gemm_impl` (`sm100_8d39e869b6`), connecting the compiled PTX directly
(`stmt_of% ptx` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and
`AsyncOpAllowed` (every TMA store lands in `OutputCell` and every TMA load lands in `InputCell`).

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
open _ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn
  (sm100_bmn_bnk_mn_gemm_impl_spec)

namespace DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

/-- Concrete compiled PTX `Stmt` of `sm100_bmn_bnk_mn_gemm_impl` (`sm100_8d39e869b6`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1_"

private def isAllowedOp : SymTmaOp → Bool
  | .store _ _ (.const 320) [_, _] _ => true
  | .load  _ _ (.const 64)  [_, _] false => true
  | .load  _ _ (.const 192) [_, _] false => true
  | _ => false

private def checkFp : Option (FpRegs × Bool × List SymTmaOp) → Bool
  | some (_, _, ops) => ops.all isAllowedOp
  | none => false

set_option maxHeartbeats 4000000 in
/-- Kernel-verified single-`rfl` B64 footprint extraction over `body` (`stmt_of% ptx`):
every TMA op across all loops targets tensor maps `64` (`A`), `192` (`B`), or `320` (`D`)
with 2D coordinates and zero non-TMA global writes. -/
private theorem checkFp_eq :
    checkFp (fpExecB64 [] body) = true := by
  rfl

/-! ## 2. Concrete Spec Predicates (`OutputCell`, `InputCell`) & Launch/Pre Extraction -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- An input element of `spec` lowered at launch `L` from memory `M₀` lies at `p`, a `w`-wide cell. -/
def InputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.inputs, ∃ f_layout, view.f_layout = some f_layout ∧
    ∃ (e : view.shape.Index) (target : SrcType),
      eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧ target.ptxWidth = some w

/-- Output-cell footprint predicate for `sm100_bmn_bnk_mn_gemm_impl` at `(L, M₀)`:
a global cell `(b, w)` belongs to `OutputCell` for every valid lowered `(sz, s, i)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) s i,
    (LoweredSpec.of (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L).pre s i M₀ →
    OutputCell (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L M₀ (b : ℤ) w

/-- Input-cell footprint predicate for `sm100_bmn_bnk_mn_gemm_impl` at `(L, M₀)`:
a global cell `(b, w)` belongs to `InputCell` for every valid lowered `(sz, s, i)`. -/
def InputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) s i,
    (LoweredSpec.of (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L).pre s i M₀ →
    InputCell (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L M₀ (b : ℤ) w

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload0  : MemRead.load L.param 0 .w32 = some (.int (sz.S : ℤ))
  hS_lt   : sz.S < 2 ^ 32
  hM      : sz.M = 512
  hN      : sz.N = 512
  hK      : sz.K = 512
  hgx     : L.nctaid.x = 16 * sz.S
  hgy     : L.nctaid.y = 1
  hgz     : L.nctaid.z = 1
  hmd     : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [512, 512] ∧
              md.box = [32, 128] ∧ md.wellFormed = true ∧
              ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0
  hma     : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
              ma.box = [64, 128] ∧ ma.wellFormed = true ∧
              ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0
  hmb     : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
              mb.box = [64, 128] ∧ mb.wellFormed = true ∧
              ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  obtain ⟨_, hcx_lt, _, _, hps⟩ := hL
  have hp0_spec := hps "shape_s"
    "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_0"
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
  have hload0 : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32)) :=
    load_of_intAt? hint0
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, sm100_bmn_bnk_mn_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hS_in, hM_in, hN_in, hK_in, hG_in, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hS_in hM_in hN_in hK_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.S : ℤ) := by omega
  have hS_lt : sz.S < 2 ^ 32 := by simp [Width.bits] at hp0_hi; omega
  have hM_eq : sz.M = 512 := by omega
  have hN_eq : sz.N = 512 := by omega
  have hK_eq : sz.K = 512 := by omega
  have hgx_eq : L.nctaid.x = 16 * sz.S := by
    have hgx := hG_in.1
    rw [show Int.tdiv 639 128 = 4 by decide, show Int.tdiv 512 64 = 8 by decide,
        hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hgy_eq : L.nctaid.y = 1 := by omega
  have hgz_eq : L.nctaid.z = 1 := by omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, hDescs, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [sm100_bmn_bnk_mn_gemm_impl_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  have hd_map := ht_out
  have hmd : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [512, 512] ∧
      md.box = [32, 128] ∧ md.wellFormed = true ∧ ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 := by
    have hv := hd_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_d" rfl _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
    have hd_desc := hDescs (tensorDescs[2]'(by decide)) (List.getElem_mem _) _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md', hmd'_eq, _, hbox_d, _⟩ := hd_desc
    rw [hmd_eq] at hmd'_eq; injection hmd'_eq with hEq; subst hEq
    have hext' := hext _ rfl
    have hdims : md.dims = [512, 512] := by
      cases hd0 : md.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hM_eq, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            rw [show d0 = 512 by omega, show d1 = 512 by omega]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 320 md hmd_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 := by
      cases hs : md.strides with
      | nil => simp [hs] at hslen
      | cons sd ss =>
        cases ss with
        | nil => exact ⟨sd, rfl, (hsf sd (by simp [hs])).1⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : md.elem = .w32 := by
      change some Width.w32 = some md.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨md, hmd_eq, helem', hdims, hbox_d, hmw.1, hsd⟩
  have hma : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
      ma.box = [64, 128] ∧ ma.wellFormed = true ∧ ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 := by
    intro hSpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have ha_desc := hDescs (tensorDescs[0]'(by decide)) (List.getElem_mem _) _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma', hma'_eq, _, hbox_a, _⟩ := ha_desc
    rw [hma_eq] at hma'_eq; injection hma'_eq with hEq; subst hEq
    have hext' := hext _ rfl
    have hdims : ma.dims = [512, sz.S * 512] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hM_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 := by
      cases hs : ma.strides with
      | nil => simp [hs] at hslen
      | cons sa ss =>
        cases ss with
        | nil => exact ⟨sa, rfl, (hsf sa (by simp [hs])).1⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, hbox_a, hmw.1, hsa⟩
  have hmb : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
      mb.box = [64, 128] ∧ mb.wellFormed = true ∧ ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 := by
    intro hSpos
    have hv := hb_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hb_desc := hDescs (tensorDescs[1]'(by decide)) (List.getElem_mem _) _ 0 (.float .bf16) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb', hmb'_eq, _, hbox_b, _⟩ := hb_desc
    rw [hmb_eq] at hmb'_eq; injection hmb'_eq with hEq; subst hEq
    have hext' := hext _ rfl
    have hdims : mb.dims = [512, sz.S * 512] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hN_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 := by
      cases hs : mb.strides with
      | nil => simp [hs] at hslen
      | cons sb ss =>
        cases ss with
        | nil => exact ⟨sb, rfl, (hsf sb (by simp [hs])).1⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : mb.elem = .w16 := by
      change some Width.w16 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, hbox_b, hmw.1, hsb⟩
  rw [hp0_eq] at hload0
  exact ⟨hload0, hS_lt, hM_eq, hN_eq, hK_eq, hgx_eq, hgy_eq, hgz_eq, hmd, hma, hmb⟩

/-- Any element placed by `tensor_map_d` at `(m, n)` is an `OutputCell`. -/
private theorem outputCell_of_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {md : TensorMap} {sd m n : Nat}
    (hM : sz.M = 512) (hN : sz.N = 512)
    (hmd : L.tmaps 320 = some md) (hsd : md.strides = [sd]) (hsd16 : sd % 16 = 0)
    (hm : m < 512) (hn : n < 512) :
    OutputCell (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L M₀
      ((md.base + n * 4 + m * sd : Nat) : ℤ) .w32 := by
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨m, by omega⟩, ⟨n, by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
  have haddr : (md.base : ℤ) + ((m : ℤ) * ((sd / 4 : ℕ) : ℤ) + (n : ℤ)) * 4 = ((md.base + n * 4 + m * sd : Nat) : ℤ) := by
    have hsd4 : sd / 4 * 4 = sd := by omega
    have hnat : md.base + (m * (sd / 4) + n) * 4 = md.base + n * 4 + m * sd := by
      calc md.base + (m * (sd / 4) + n) * 4
          = md.base + n * 4 + m * (sd / 4 * 4) := by ring
        _ = md.base + n * 4 + m * sd := by rw [hsd4]
    exact_mod_cast hnat
  rw [← haddr]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
    Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmd, hsd]

/-- Any element placed by `tensor_map_a` at `(k, sm)` is an `InputCell`. -/
private theorem inputCell_of_a_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {ma : TensorMap} {sa k sm : Nat}
    (hM : sz.M = 512) (hK : sz.K = 512)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [sa]) (hsa16 : sa % 16 = 0)
    (hk : k < 512) (hsm : sm < sz.S * 512) :
    InputCell (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L M₀
      ((ma.base + k * 2 + sm * sa : Nat) : ℤ) .w16 := by
  have hs_lt : sm / 512 < sz.S := Nat.div_lt_of_lt_mul (by linarith)
  have hm_lt : sm % 512 < 512 := Nat.mod_lt sm (by decide)
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨sm / 512, hs_lt⟩, ⟨sm % 512, by omega⟩, ⟨k, by omega⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
  have haddr : (ma.base : ℤ) + ((((sm / 512 : Nat) : ℤ) * 512 + ((sm % 512 : Nat) : ℤ)) * ((sa / 2 : ℕ) : ℤ) + (k : ℤ)) * 2 =
      ((ma.base + k * 2 + sm * sa : Nat) : ℤ) := by
    have hsm_eq : sm / 512 * 512 + sm % 512 = sm := by omega
    have hsa2 : sa / 2 * 2 = sa := by omega
    have hnat : ma.base + ((sm / 512 * 512 + sm % 512) * (sa / 2) + k) * 2 = ma.base + k * 2 + sm * sa := by
      rw [hsm_eq]
      calc ma.base + (sm * (sa / 2) + k) * 2
          = ma.base + k * 2 + sm * (sa / 2 * 2) := by ring
        _ = ma.base + k * 2 + sm * sa := by rw [hsa2]
    exact_mod_cast hnat
  rw [← haddr]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hma, hsa]

/-- Any element placed by `tensor_map_b` at `(k, sn)` is an `InputCell`. -/
private theorem inputCell_of_b_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mb : TensorMap} {sb k sn : Nat}
    (hN : sz.N = 512) (hK : sz.K = 512)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [sb]) (hsb16 : sb % 16 = 0)
    (hk : k < 512) (hsn : sn < sz.S * 512) :
    InputCell (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) sz.S sz.M sz.N sz.K) params binding L M₀
      ((mb.base + k * 2 + sn * sb : Nat) : ℤ) .w16 := by
  have hs_lt : sn / 512 < sz.S := Nat.div_lt_of_lt_mul (by linarith)
  have hn_lt : sn % 512 < 512 := Nat.mod_lt sn (by decide)
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨sn / 512, hs_lt⟩, ⟨sn % 512, by omega⟩, ⟨k, by omega⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_2" 0 (.stride 0 2) (.int .w64 true)) := rfl
  have haddr : (mb.base : ℤ) + ((((sn / 512 : Nat) : ℤ) * 512 + ((sn % 512 : Nat) : ℤ)) * ((sb / 2 : ℕ) : ℤ) + (k : ℤ)) * 2 =
      ((mb.base + k * 2 + sn * sb : Nat) : ℤ) := by
    have hsn_eq : sn / 512 * 512 + sn % 512 = sn := by omega
    have hsb2 : sb / 2 * 2 = sb := by omega
    have hnat : mb.base + ((sn / 512 * 512 + sn % 512) * (sb / 2) + k) * 2 = mb.base + k * 2 + sn * sb := by
      rw [hsn_eq]
      calc mb.base + (sn * (sb / 2) + k) * 2
          = mb.base + k * 2 + sn * (sb / 2 * 2) := by ring
        _ = mb.base + k * 2 + sn * sb := by rw [hsb2]
    exact_mod_cast hnat
  rw [← haddr]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmb, hsb]

/-- Any `OutputCell` of `sm100_bmn_bnk_mn_gemm_impl` at `(b, w)` has `w = .w32` and sits at `(m, n)`
of `tensor_map_d`; hence when `md.base % 16 = 0` and `b % 8 = 0`, `b + 4` is also an `OutputCell`. -/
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
  obtain ⟨md, hmd, _, _, _, _, sd, hsd, hsd16⟩ := F.hmd
  have hbase16 := hBase16 320 md hmd
  have hoc := haw sz s i hpre
  obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hoc
  dsimp only [sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  simp only [List.mem_singleton] at hview; subst hview
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
    Spec.TensorLayout.of] at hfl hev
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨em, en, ⟨⟩⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
    Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmd, hsd] at hev
  obtain ⟨hb_eq, rfl⟩ := hev
  change some Width.w32 = some w at htw
  injection htw with hw_eq; subst hw_eq
  simp only [Width.double?, Option.some.injEq] at hd; subst hd
  have hsd4 : sd / 4 * 4 = sd := by omega
  have hb_nat : b = md.base + en.val * 4 + em.val * sd := by
    have hsd_z : ((sd / 4 : ℕ) : ℤ) * 4 = (sd : ℤ) := by exact_mod_cast hsd4
    have : (b : ℤ) = (md.base : ℤ) + (en.val : ℤ) * 4 + (em.val : ℤ) * (sd : ℤ) := by nlinarith
    exact_mod_cast this
  have hn_even : en.val % 2 = 0 := by
    have hmul8 : (em.val * sd) % 8 = 0 := by
      rw [Nat.mul_mod, show sd % 8 = 0 by omega, mul_zero, Nat.zero_mod]
    have hbase8 : md.base % 8 = 0 := by
      have h1 : (md.base % 16) % 8 = md.base % 8 := Nat.mod_mod_of_dvd md.base (by decide)
      rw [← h1, hbase16]
    have hal8 : b % 8 = 0 := hal
    rw [hb_nat] at hal8
    have hmod8 : (md.base + en.val * 4 + em.val * sd) % 8 = (en.val * 4) % 8 := by
      rw [Nat.add_mod, hmul8, add_zero, Nat.mod_mod, Nat.add_mod, hbase8, zero_add, Nat.mod_mod]
    rw [hmod8] at hal8
    have hal8' : (en.val * 4 : Nat) % 8 = 0 := hal8
    omega
  have hn_lt : en.val + 1 < 512 := by have := en.isLt; have := F.hN; omega
  have hm_lt : em.val < 512 := by have := em.isLt; have := F.hM; omega
  have hb4 : b + Width.w32.bytes = md.base + (en.val + 1) * 4 + em.val * sd := by
    rw [hb_nat]; change md.base + en.val * 4 + em.val * sd + 4 = md.base + (en.val + 1) * 4 + em.val * sd
    ring
  rw [hb4]
  exact outputCell_of_d_coords F.hM F.hN hmd hsd hsd16 hm_lt hn_lt

set_option maxHeartbeats 1000000 in
/-- Main concrete PTX global frame & TMA footprint soundness theorem for DeepGEMM
`sm100_bmn_bnk_mn_gemm_impl` (`sm100_8d39e869b6`).

For EVERY reachable multi-CTA `SGridStep*` state `g` from `SGridConfig.init body L regs M₀`:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` — no global cell outside `memSpec`'s
   output cells is ever modified, AND
2. Every in-flight `AsyncOp` in every CTA satisfies `AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body)` —
   every concrete TMA store targets an aligned `OutputCell` and every concrete TMA load targets an `InputCell`. -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    {g : SGridConfig 𝕜 L.nctaid.size 128}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op) := by
  -- Extract the witness `(sz₀, s₀, i₀)` from `memSpec.pre`
  have hSp_raw := hSp
  dsimp only [memSpec, MemSpec.of] at hSp_raw
  obtain ⟨hntid, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp_raw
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
      have hS_pos : 0 < sz₀.S := by
        have hc_lt := c.isLt
        simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz, mul_one] at hc_lt
        omega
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
              | cons _ _ => simp [isAllowedOp] at hop
              | nil =>
                have hpval : pval = 320 := by
                  by_contra hne; simp [isAllowedOp, hne] at hop
                subst hpval
                intro _
                refine ⟨320, rfl, fun xs hlen _ m hm _ _ => ?_⟩
                rw [hcta_tmaps] at hm
                change L.tmaps 320 = some m at hm
                obtain ⟨md, hmd, helem, hdims, hbox, _, sd, hsd, hsd16⟩ := F₀.hmd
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
                      rw [helem] at ha ⊢
                      simp only [Width.bytes] at ha ⊢
                      have hbase16 := hBase16 320 md hmd
                      refine ⟨fun sz' s' i' hpre' => ?_, ?_⟩
                      · have F' := extract_concrete_pre hL hT hSp hpre'
                        obtain ⟨md', hmd', _, _, _, _, sd', hsd', _⟩ := F'.hmd
                        rw [hmd] at hmd'; injection hmd' with heq'; subst heq'
                        rw [hsd] at hsd'; injection hsd' with hseq; subst hseq
                        rw [ha]
                        exact outputCell_of_d_coords F'.hM F'.hN hmd hsd hsd16 (by omega) (by omega)
                      · have hmul4 : ((x1 + (idx / 32 % 128 : Nat)).toNat * sd) % 4 = 0 := by
                          rw [Nat.mul_mod, show sd % 4 = 0 by omega, mul_zero, Nat.zero_mod]
                        rw [ha]; dsimp only [Addr] at *; omega
        | load s pc tm cs g4 =>
          cases tm <;> simp [isAllowedOp] at hop
          rename_i pval
          cases cs with
          | nil => simp [isAllowedOp] at hop
          | cons c0 cs1 => cases cs1 with
            | nil => simp [isAllowedOp] at hop
            | cons c1 cs2 => cases cs2 with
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
                    obtain ⟨ma, hma, helem, hdims, hbox, _, sa, hsa, hsa16⟩ := F₀.hma hS_pos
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
                          rw [helem] at ha ⊢
                          simp only [Width.bytes] at ha
                          intro sz' s' i' hpre'
                          have F' := extract_concrete_pre hL hT hSp hpre'
                          have hS_eq : sz'.S = sz₀.S := by
                            have h1 : some (Val.int (sz'.S : ℤ)) = some (Val.int (sz₀.S : ℤ)) :=
                              F'.hload0.symm.trans F₀.hload0
                            injection h1 with h2; injection h2 with h3; exact_mod_cast h3
                          obtain ⟨ma', hma', _, _, _, _, sa', hsa', _⟩ := F'.hma (by omega)
                          rw [hma] at hma'; injection hma' with heq'; subst heq'
                          rw [hsa] at hsa'; injection hsa' with hseq; subst hseq
                          rw [ha]
                          exact inputCell_of_a_coords F'.hM F'.hK hma hsa hsa16 (by omega) (by omega)
                  · intro _
                    refine ⟨192, rfl, fun xs hlen _ m hm _ => ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hcta_tmaps] at hm
                    change L.tmaps 192 = some m at hm
                    obtain ⟨mb, hmb, helem, hdims, hbox, _, sb, hsb, hsb16⟩ := F₀.hmb hS_pos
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
                          rw [helem] at ha ⊢
                          simp only [Width.bytes] at ha
                          intro sz' s' i' hpre'
                          have F' := extract_concrete_pre hL hT hSp hpre'
                          have hS_eq : sz'.S = sz₀.S := by
                            have h1 : some (Val.int (sz'.S : ℤ)) = some (Val.int (sz₀.S : ℤ)) :=
                              F'.hload0.symm.trans F₀.hload0
                            injection h1 with h2; injection h2 with h3; exact_mod_cast h3
                          obtain ⟨mb', hmb', _, _, _, _, sb', hsb', _⟩ := F'.hmb (by omega)
                          rw [hmb] at hmb'; injection hmb' with heq'; subst heq'
                          rw [hsb] at hsb'; injection hsb' with hseq; subst hseq
                          rw [ha]
                          exact inputCell_of_b_coords F'.hN F'.hK hmb hsb hsb16 (by omega) (by omega)
        | memStore _ _ _ _ _ => simp [isAllowedOp] at hop
      refine ⟨env, { noInit := fun _ _ => rfl
                     sreg32 := fun _ _ _ _ _ h => nomatch h
                     sreg64 := fun _ _ _ _ _ h => nomatch h
                     param  := fun _ _ _ _ _ h => nomatch h },
        fun op hop => hop_valid env op (hchk op hop)⟩
    · -- Witness address `a₀ = 2 ^ 64 + 16` far from all `OutputCellOf` cells
      refine ⟨2 ^ 64 + 16, ?_, ?_⟩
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

end DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Concrete
