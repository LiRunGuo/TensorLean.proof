import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn.sm90.sm90_bmk_bnk_mn
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for DeepGEMM
`sm90_bmn_bnk_mn_gemm_impl` (`26e661537e`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecPrefix` + `fpExecStmt` → `sgrid_footprint_of_fpExec_shfl_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed` (all 16 TMA loads land
in `InputCell`s of `A`/`B`, and all 32 `st.global.v2.f32` global stores write consecutive `fp32`
`OutputCell`s of `d[row, col..col+1]`).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open _ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn
  (sm90_bmn_bnk_mn_gemm_impl_spec)

namespace DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `sm90_bmn_bnk_mn_gemm_impl` (`26e661537e`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf"

/-! ## 1. Single-`rfl` Concrete PTX Prefix & Footprint Certificate -/

private def shflT0 : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def warpGuard : SymTerm :=
  .app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) shflT0 (.const 7))

private def tRowBase : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) shflT0 (.const 4))
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 12))
        (.const 5)))
    (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .laneid)) (.const 2))

private def rowGuard (hi : Bool) : SymTerm :=
  let r := if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowBase (.const 8) else tRowBase
  .app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) r (.const 511))

private def tRowShl : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) tRowBase (.const 9)

private def tColBase : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 1))
      (.const 6))
    (.app2 (.shl ⟨.b, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 3))
      (.const 7))

private def dBase (hi : Bool) : SymTerm :=
  let rShl := if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowShl (.const 4096) else tRowShl
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 320 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app1 (.cvt false .w32 false .w64 .w64)
        (.app2 (.ibin .or ⟨.b, .w32⟩) rShl tColBase))
      (.const 2))

private def dAddr (hi : Bool) (k : ℕ) : SymTerm :=
  if k = 0 then dBase hi
  else .app2 (.ibin .add ⟨.s, .w64⟩) (dBase hi) (.const ((32 * k : ℕ) : ℤ))

private def checkShfl : List SymTerm → Bool
  | [t] => symTermEq t shflT0
  | _ => false

private def isAllowedOp : SymTmaOp → Bool
  | .load _ _ (.const 64) [_, _] false => true
  | .load _ _ (.const 192) [_, _] false => true
  | .memStore _ [gRow, gWarp] addr .w32 2 =>
    symTermEq gWarp warpGuard &&
    ((symTermEq gRow (rowGuard false) && (List.range 16).any (fun k => symTermEq addr (dAddr false k))) ||
     (symTermEq gRow (rowGuard true)  && (List.range 16).any (fun k => symTermEq addr (dAddr true k))))
  | _ => false

private def checkFp : List SymTerm × Bool × Option FpExecOut → Bool
  | (ts, true, some out) => checkShfl ts && out.loops.isEmpty && out.ops.all isAllowedOp
  | _ => false

private def fpRes : List SymTerm × Bool × Option FpExecOut :=
  let ad := stmtAsyncDsts body
  let (rPre, ts, stop, rest) := fpExecPrefix ad [] [] body
  (ts, stop, fpExecStmt ad [] rPre [] rest)

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` prefix + footprint extraction over `body` (`stmt_of% ptx`):
1 warp-uniform prefix `shfl.sync.idx` term (`[tidX >> 5]`), 0 loops, 16 TMA loads (`64`/`192`),
and 32 `st.global.v2.f32` global stores into `d`. -/
private theorem checkFp_eq : checkFp fpRes = true := by
  rfl

private theorem eq_of_checkShfl {ts : List SymTerm} (h : checkShfl ts = true) :
    ts = [shflT0] := by
  cases ts with
  | nil => simp [checkShfl] at h
  | cons t0 rest =>
    cases rest with
    | cons _ _ => simp [checkShfl] at h
    | nil =>
      simp only [checkShfl] at h
      rw [(symTermEq_iff t0 shflT0).mp h]

/-! ## 2. Pure-Integer `evalInt` ↔ `SymTerm.eval` & Bitwise Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 _ _ _ _ => false

private theorem nat_and_3 (x : Nat) : x &&& 3 = x % 4 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 2
  simpa using this

private theorem nat_and_12 (x : Nat) : x &&& 12 = (x / 4 % 4) * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h12 : (12 : Nat).testBit i = (decide (i = 2) || decide (i = 3)) := by
    rcases i with _ | _ | _ | _ | i
    · decide
    · decide
    · decide
    · decide
    · have hlt : (12 : Nat) < 2 ^ (i + 4) :=
        lt_of_lt_of_le (by decide : (12 : Nat) < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  have hR : ((x / 4 % 4) * 4).testBit i = if i < 2 then false else (x / 4 % 4).testBit (i - 2) := by
    have : (x / 4 % 4) * 4 = 2 ^ 2 * (x / 4 % 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [h12, hR]
  rcases i with _ | _ | _ | _ | i
  · simp
  · simp
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show 2 ^ 0 = 1 from rfl,
      Nat.div_one, Bool.true_and, Nat.and_one_is_mod, show ¬ (0 + 1 + 1 < 2) by decide, ↓reduceIte,
      show 0 + 1 + 1 - 2 = 0 from rfl]
    have : x / 4 % 4 % 2 = x / 4 % 2 := by omega
    simp [this]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, show 2 ^ 1 = 2 from rfl,
      Bool.true_and, Nat.and_one_is_mod, show ¬ (0 + 1 + 1 + 1 < 2) by decide, ↓reduceIte,
      show 0 + 1 + 1 + 1 - 2 = 1 from rfl]
    have : x / 4 % 4 / 2 % 2 = x / 8 % 2 := by omega
    simp [this]
  · have hlt : (x / 4 % 4) < 2 ^ (i + 2) :=
      lt_of_lt_of_le (by omega : x / 4 % 4 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem nat_mul2_and_6 (x : Nat) : (x * 2) &&& 6 = (x % 4) * 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h6 : (6 : Nat).testBit i = (decide (i = 1) || decide (i = 2)) := by
    rcases i with _ | _ | _ | i
    · decide
    · decide
    · decide
    · have hlt : (6 : Nat) < 2 ^ (i + 3) :=
        lt_of_lt_of_le (by decide : (6 : Nat) < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  have hL : (x * 2).testBit i = if i < 1 then false else x.testBit (i - 1) := by
    have : x * 2 = 2 ^ 1 * x + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  have hR : ((x % 4) * 2).testBit i = if i < 1 then false else (x % 4).testBit (i - 1) := by
    have : (x % 4) * 2 = 2 ^ 1 * (x % 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [h6, hL, hR]
  rcases i with _ | _ | _ | i
  · simp
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 0 = 1 from rfl, Nat.div_one,
      Nat.and_one_is_mod, show ¬ (0 + 1 < 1) by decide, ↓reduceIte, show 0 + 1 - 1 = 0 from rfl,
      Bool.true_or, Bool.and_true]
    have : x % 4 % 2 = x % 2 := by omega
    simp [this]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl,
      Nat.and_one_is_mod, show ¬ (0 + 1 + 1 < 1) by decide, ↓reduceIte, show 0 + 1 + 1 - 1 = 1 from rfl,
      Bool.or_true, Bool.and_true]
    have : x % 4 / 2 % 2 = x / 2 % 2 := by omega
    simp [this]
  · have hlt : x % 4 < 2 ^ (i + 2) :=
      lt_of_lt_of_le (by omega : x % 4 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem nat_or_disjoint (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hR : (b * 2 ^ k + a).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
    have : b * 2 ^ k + a = 2 ^ k * b + a := by ring
    rw [this, Nat.testBit_two_pow_mul_add _ ha]
  have hB : (b * 2 ^ k).testBit i = if i < k then false else b.testBit (i - k) := by
    have : b * 2 ^ k = 2 ^ k * b + 0 := by ring
    rw [this, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos k)]
    split_ifs <;> simp
  rw [hR, hB]
  by_cases hik : i < k
  · simp [hik]
  · simp only [hik, ↓reduceIte]
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ i)))
    simp [ha0]

private theorem nat_or_disjoint_symm (a b k : Nat) (ha : a < 2 ^ k) :
    (b * 2 ^ k) ||| a = b * 2 ^ k + a := by
  rw [Nat.or_comm]; exact nat_or_disjoint a b k ha

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalVal_eq_map_int_eval {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureInt t = true →
      t.evalVal (fun v => (env v).map .int) M₀ = (t.eval env).map .int
  | .const c, _ => rfl
  | .var v, _ => rfl
  | .unknown, h => by simp [isPureInt] at h
  | .app1 f a, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData env (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    have hcut : ∀ s w, f ≠ .cutValue s w := by
      intro s w heq; subst heq; cases h.1.1.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      cases hb : b.eval env with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int h.1.1.1 hcut _ M₀ za zb
  | .app3 _ _ _ _, h => by simp [isPureInt] at h

private theorem eval_of_evalInt_pure {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map .int) M₀ t = some z) :
    t.eval env = some z := by
  unfold evalInt at he
  rw [evalVal_eq_map_int_eval hp] at he
  cases h : t.eval env with
  | none => simp [h] at he
  | some w => simp [h] at he; subst he; rfl

/-- An input element of `spec` lowered at launch `L` from memory `M₀` lies at `p`, a `w`-wide cell. -/
def InputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.inputs, ∃ f_layout, view.f_layout = some f_layout ∧
    ∃ (e : view.shape.Index) (target : SrcType),
      eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧ target.ptxWidth = some w

/-! ## 3. Spec Precondition Extraction & Output/Input Cell Bridges -/

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨384, 1, 1⟩
  hload_320 : MemRead.load L.param 320 .w64 = some (.int (paramInt L 320 .w64))
  hint_320  : MemRead.intAt? L.param 320 .w64 = some (paramInt L 320 .w64)
  h320_0    : 0 ≤ paramInt L 320 .w64
  h320_64   : paramInt L 320 .w64 < 2 ^ 64
  hS_pos    : 0 < sz.S
  hM        : sz.M = 512
  hN        : sz.N = 512
  hK        : sz.K = 512
  hgx       : L.nctaid.x = 16 * sz.S
  hcx_lt32  : L.nctaid.x < 2 ^ 32
  hma       : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
                (∃ b0 b1 : Nat, ma.box = [b0, b1]) ∧ ma.wellFormed = true ∧
                ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0
  hmb       : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
                (∃ b0 b1 : Nat, mb.box = [b0, b1]) ∧ mb.wellFormed = true ∧
                ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0

private theorem extract_tma_stride_2d {m : TensorMap} {d0 d1 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1]) :
    ∃ s : Nat, m.strides = [s] ∧ s % 16 = 0 := by
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hwf
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s ss => cases ss with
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

set_option maxHeartbeats 800000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  obtain ⟨hntid, hgx32, _, _, hps⟩ := hL
  have hp0_spec := hps "shape_s"
    "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_0"
    0 (.int .w32 false) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have hp0_spec : ParamFits L 0 .w32 ∧ 0 ≤ paramInt L 0 .w32 ∧ paramInt L 0 .w32 < 2 ^ Width.w32.bits := by
    rcases hp0_spec with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 0 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 0 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 0 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 0 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf0, _, _⟩ := hp0_spec
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32) := by
    cases h : MemRead.intAt? L.param 0 .w32 with
    | none => simp [ParamFits, h] at hpf0
    | some z => simp [paramInt, h]
  have hp320_spec := hps "d"
    "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_3"
    0 (.pointer (.float .fp32)) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have hp320_spec : ParamFits L 320 .w64 ∧ 0 ≤ paramInt L 320 .w64 ∧ paramInt L 320 .w64 < 2 ^ Width.w64.bits := by
    rcases hp320_spec with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 320 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 320 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 320 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 320 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf320, h320_0, h320_64⟩ := hp320_spec
  have hint320 : MemRead.intAt? L.param 320 .w64 = some (paramInt L 320 .w64) := by
    cases h : MemRead.intAt? L.param 320 .w64 with
    | none => simp [ParamFits, h] at hpf320
    | some z => simp [paramInt, h]
  have hload320 : MemRead.load L.param 320 .w64 = some (.int (paramInt L 320 .w64)) := by
    cases hl : MemRead.load L.param 320 .w64 with
    | none => simp [MemRead.intAt?, hl] at hint320
    | some v =>
      cases v with
      | int z =>
        simp [MemRead.intAt?, hl] at hint320
        subst hint320; rfl
      | num _ _ | pair _ _ => simp [MemRead.intAt?, hl] at hint320
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨hSpecPre, hLow⟩
  have hS_pos : 0 < sz.S := hSpecPre.1
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hS_in, hM_in, hN_in, hK_in, hG_in, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hS_in hM_in hN_in hK_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.S : ℤ) := by omega
  have hM_eq : sz.M = 512 := by omega
  have hN_eq : sz.N = 512 := by omega
  have hK_eq : sz.K = 512 := by omega
  have hgx_eq : L.nctaid.x = 16 * sz.S := by
    have hgx := hG_in.1
    rw [show Int.tdiv 639 128 = 4 by decide, show Int.tdiv 512 64 = 8 by decide,
        hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_bmn_bnk_mn_gemm_impl_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
      (∃ b0 b1 : Nat, ma.box = [b0, b1]) ∧ ma.wellFormed = true ∧ ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 := by
    have hv := ha_map.1 _ rfl ⟨⟨0, hS_pos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [512, sz.S * 512] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hM_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem; exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
  have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
      (∃ b0 b1 : Nat, mb.box = [b0, b1]) ∧ mb.wellFormed = true ∧ ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 := by
    have hv := hb_map.1 _ rfl ⟨⟨0, hS_pos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [512, sz.S * 512] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hN_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    have helem' : mb.elem = .w16 := by
      change some Width.w16 = some mb.elem at helem; exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, extract_tma_box_2d hmw.1 hdims, hmw.1, extract_tma_stride_2d hmw.1 hdims⟩
  exact ⟨hntid, hload320, hint320, h320_0, by simpa [Width.bits] using h320_64,
    hS_pos, hM_eq, hN_eq, hK_eq, hgx_eq, lt_trans hgx32 (by decide), hma, hmb⟩

private theorem outputCell_of_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) {r c : Nat} (hr : r < 512) (hc : c < 512) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (paramInt L 320 .w64 + ((r * 512 + c : ℕ) : ℤ) * 4) .w32 := by
  rcases sz with ⟨S, M, N, K⟩
  have hM := F.hM; have hN := F.hN; have hint320 := F.hint_320
  dsimp only at hM hN; subst hM; subst hN
  dsimp only [memSpec, MemSpec.of, sm90_bmn_bnk_mn_gemm_impl_spec]
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl, ⟨⟨r, hr⟩, ⟨c, hc⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  change eval binding params L M₀
    ((Layout.Expr.var "d").add
      (((Layout.Expr.lit (r : ℤ)).mul (Layout.Expr.var "SHAPE_N")).add (Layout.Expr.lit (c : ℤ)))) =
    some (.pointer (paramInt L 320 .w64 + ((r * 512 + c : ℕ) : ℤ) * 4) (.float .fp32))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint320]
  push_cast; ring

private theorem inputCell_of_a_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ma : TensorMap} {sa : Nat}
    (hM : sz.M = 512) (hK : sz.K = 512)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [sa]) (hsa16 : sa % 16 = 0)
    {sm k : Nat} (hsm : sm < sz.S * 512) (hk : k < 512) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (ma.base + k * 2 + sm * sa) .w16 := by
  rcases sz with ⟨S, M, N, K⟩
  dsimp only at hM hK hsm ⊢; subst hM; subst hK
  dsimp only [memSpec, MemSpec.of, sm90_bmn_bnk_mn_gemm_impl_spec]
  have hs_lt : sm / 512 < S := by omega
  have hm_lt : sm % 512 < 512 := Nat.mod_lt sm (by decide)
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl, ⟨⟨sm / 512, hs_lt⟩, ⟨sm % 512, hm_lt⟩, ⟨k, hk⟩, ⟨⟩⟩,
    .float .bf16, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_a").add
      (((((Layout.Expr.lit ((sm / 512 : ℕ) : ℤ)).mul (Layout.Expr.var "SHAPE_M")).add
        (Layout.Expr.lit ((sm % 512 : ℕ) : ℤ))).mul
        ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))).add
        (Layout.Expr.lit (k : ℤ)))) =
    some (.pointer ((ma.base + k * 2 + sm * sa : Nat) : ℤ) (.float .bf16))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hma, hsa]
  have hsa2 : sa / 2 * 2 = sa := by omega
  have hdiv : sm / 512 * 512 + sm % 512 = sm := by omega
  have hnat : ma.base + ((sm / 512 * 512 + sm % 512) * (sa / 2) + k) * 2 = ma.base + k * 2 + sm * sa := by
    rw [hdiv, Nat.add_mul, Nat.mul_assoc, hsa2]; ring
  exact_mod_cast hnat

private theorem inputCell_of_b_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {mb : TensorMap} {sb : Nat}
    (hN : sz.N = 512) (hK : sz.K = 512)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [sb]) (hsb16 : sb % 16 = 0)
    {sn k : Nat} (hsn : sn < sz.S * 512) (hk : k < 512) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀
      (mb.base + k * 2 + sn * sb) .w16 := by
  rcases sz with ⟨S, M, N, K⟩
  dsimp only at hN hK hsn ⊢; subst hN; subst hK
  dsimp only [memSpec, MemSpec.of, sm90_bmn_bnk_mn_gemm_impl_spec]
  have hs_lt : sn / 512 < S := by omega
  have hn_lt : sn % 512 < 512 := Nat.mod_lt sn (by decide)
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl,
    ⟨⟨sn / 512, hs_lt⟩, ⟨sn % 512, hn_lt⟩, ⟨k, hk⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_2" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_b").add
      (((((Layout.Expr.lit ((sn / 512 : ℕ) : ℤ)).mul (Layout.Expr.var "SHAPE_N")).add
        (Layout.Expr.lit ((sn % 512 : ℕ) : ℤ))).mul
        ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))).add
        (Layout.Expr.lit (k : ℤ)))) =
    some (.pointer ((mb.base + k * 2 + sn * sb : Nat) : ℤ) (.float .bf16))
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hmb, hsb]
  have hsb2 : sb / 2 * 2 = sb := by omega
  have hdiv : sn / 512 * 512 + sn % 512 = sn := by omega
  have hnat : mb.base + ((sn / 512 * 512 + sn % 512) * (sb / 2) + k) * 2 = mb.base + k * 2 + sn * sb := by
    rw [hdiv, Nat.add_mul, Nat.mul_assoc, hsb2]; ring
  exact_mod_cast hnat

/-! ## 4. Evaluation of the 32 `st.global.v2.f32` Guards & Addresses -/

private theorem eval_bmk_memstore {M₀ : Mem 𝕜} {env : Var → Option ℤ}
    {cx tx : ℕ} {baseD : ℤ} {hi : Bool} {k : ℕ}
    (htx_lt : tx < 384) (hcx_lt32 : cx < 2 ^ 32)
    (hbase_lo : 0 ≤ baseD) (hbase_hi : baseD < 2 ^ 64)
    (hcx : env (.sreg .ctaidX) = some (cx : ℤ))
    (htx : env (.sreg .tidX) = some (tx : ℤ))
    (hln : env (.sreg .laneid) = some ((tx % 32 : ℕ) : ℤ))
    (hp320 : env (.param 320 .w64) = some baseD)
    (hk : k < 16) :
    let w : ℕ := tx / 32
    let row0 : ℕ := w * 16 + (cx / 4 % 4) * 128 + (tx % 32) / 4
    let row : ℕ := if hi then row0 + 8 else row0
    let col : ℕ := (cx % 4) * 128 + (tx % 32 % 4) * 2 + 8 * k
    warpGuard.eval env = some (if w ≤ 7 then 1 else 0) ∧
    (w ≤ 7 → (dAddr hi k).eval env = some ((baseD + ((row * 512 + col : ℕ) : ℤ) * 4) % 2 ^ 64)) := by
  intro w row0 row col
  let envV : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hcxV : evalInt envV M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, hcx]
  have htxV : evalInt envV M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, htx]
  have hlnV : evalInt envV M₀ (.var (.sreg .laneid)) = some ((tx % 32 : ℕ) : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, hln]
  have hp320V : evalInt envV M₀ (.var (.param 320 .w64)) = some baseD := by simp [evalInt, SymTerm.evalVal, envV, hp320]
  have hwV : evalInt envV M₀ shflT0 = some (w : ℤ) := by
    unfold shflT0
    change evalInt envV M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : ℕ) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) htxV]
    congr 1; simp [w]; omega
  have hwgt : evalInt envV M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) shflT0 (.const 7)) =
      some (if w ≤ 7 then 0 else 1) := by
    rw [evalInt_setp_u (c := .gt) (w := .w32) hwV (evalInt_const envV M₀ 7)]
    simp [Cmp.eval, Width.bits, Int.emod_eq_of_lt (by omega : 0 ≤ (w : ℤ)) (by omega : (w : ℤ) < 2 ^ 32)]
    split_ifs <;> omega
  have hwgV : evalInt envV M₀ warpGuard = some (if w ≤ 7 then 1 else 0) := by
    unfold warpGuard
    rw [evalInt_pnot hwgt]
    split_ifs <;> rfl
  refine ⟨eval_of_evalInt_pure (M₀ := M₀) (by rfl) hwgV, fun hw_le => ?_⟩
  have hshl4 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) shflT0 (.const 4)) = some ((w * 16 : ℕ) : ℤ) := by
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) shflT0 (.const ((4 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (k := 4) (by decide) hwV]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hcx12 : evalInt envV M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 12)) =
      some (((cx / 4 % 4) * 4 : ℕ) : ℤ) := by
    rw [evalInt_and32_b hcxV (by omega) (by omega) (by decide) (by decide)]
    simp only [Int.toNat_natCast, show (12 : ℤ).toNat = 12 from rfl, nat_and_12]
  have hcx12_shl5 : evalInt envV M₀
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 12)) (.const 5)) =
      some (((cx / 4 % 4) * 128 : ℕ) : ℤ) := by
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const ((5 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (k := 5) (by decide) hcx12]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hln_shr2 : evalInt envV M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .laneid)) (.const 2)) =
      some (((tx % 32) / 4 : ℕ) : ℤ) := by
    change evalInt envV M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .laneid)) (.const ((2 : ℕ) : ℤ))) = _
    rw [evalInt_shr32_u (k := 2) (by decide) hlnV]
    congr 1; omega
  have hrow_add1 : evalInt envV M₀
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.shl ⟨.b, .w32⟩) shflT0 (.const 4))
        (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 12)) (.const 5))) =
      some ((w * 16 + (cx / 4 % 4) * 128 : ℕ) : ℤ) := by
    rw [evalInt_add32 hshl4 hcx12_shl5]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hrow0V : evalInt envV M₀ tRowBase = some (row0 : ℤ) := by
    unfold tRowBase
    rw [evalInt_add32 hrow_add1 hln_shr2]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
  have hrow0_le : row0 ≤ 503 := by dsimp only [row0]; omega
  have hrow_le : row ≤ 511 := by cases hi <;> dsimp only [row] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hrowShlV : evalInt envV M₀ tRowShl = some ((row0 * 512 : ℕ) : ℤ) := by
    unfold tRowShl
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) tRowBase (.const ((9 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (k := 9) (by decide) hrow0V]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hrShlV : evalInt envV M₀ (if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowShl (.const 4096) else tRowShl) =
      some ((row * 512 : ℕ) : ℤ) := by
    cases hi with
    | false => exact hrowShlV
    | true =>
      dsimp only [row]
      simp only [↓reduceIte]
      rw [evalInt_add32 hrowShlV (evalInt_const envV M₀ 4096)]
      congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hln_shl1 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 1)) =
      some (((tx % 32) * 2 : ℕ) : ℤ) := by
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const ((1 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (k := 1) (by decide) hlnV]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hln_and6 : evalInt envV M₀
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 1)) (.const 6)) =
      some (((tx % 32 % 4) * 2 : ℕ) : ℤ) := by
    rw [evalInt_and32_b hln_shl1 (by omega) (by omega) (by decide) (by decide)]
    simp only [Int.toNat_natCast, show (6 : ℤ).toNat = 6 from rfl, nat_mul2_and_6]
  have hcx3 : evalInt envV M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 3)) =
      some ((cx % 4 : ℕ) : ℤ) := by
    rw [evalInt_and32_b hcxV (by omega) (by omega) (by decide) (by decide)]
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 from rfl, nat_and_3]
  have hcx3_shl7 : evalInt envV M₀
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 3)) (.const 7)) =
      some (((cx % 4) * 128 : ℕ) : ℤ) := by
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const ((7 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (k := 7) (by decide) hcx3]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hcol0V : evalInt envV M₀ tColBase = some (((cx % 4) * 128 + (tx % 32 % 4) * 2 : ℕ) : ℤ) := by
    unfold tColBase
    rw [evalInt_or32_b hln_and6 hcx3_shl7 (by omega) (by omega) (by omega) (by omega)]
    simp only [Int.toNat_natCast]
    have hdisj : ((tx % 32 % 4) * 2) ||| ((cx % 4) * 128) = (cx % 4) * 128 + (tx % 32 % 4) * 2 := by
      simpa using nat_or_disjoint ((tx % 32 % 4) * 2) (cx % 4) 7 (by omega)
    rw [hdisj]
  have hlin0V : evalInt envV M₀
      (.app2 (.ibin .or ⟨.b, .w32⟩)
        (if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowShl (.const 4096) else tRowShl) tColBase) =
      some ((row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2) : ℕ) : ℤ) := by
    rw [evalInt_or32_b hrShlV hcol0V (by omega) (by omega) (by omega) (by omega)]
    simp only [Int.toNat_natCast]
    have hdisj : (row * 512) ||| ((cx % 4) * 128 + (tx % 32 % 4) * 2) =
        row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2) := by
      simpa using nat_or_disjoint_symm ((cx % 4) * 128 + (tx % 32 % 4) * 2) row 9 (by omega)
    rw [hdisj]
  have hlin0_lt : row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2) < 2 ^ 31 := by omega
  have hcvtV : evalInt envV M₀
      (.app1 (.cvt false .w32 false .w64 .w64)
        (.app2 (.ibin .or ⟨.b, .w32⟩)
          (if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowShl (.const 4096) else tRowShl) tColBase)) =
      some ((row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2) : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 hlin0V (by omega) (by omega)
  have hbytes0V : evalInt envV M₀
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64)
          (.app2 (.ibin .or ⟨.b, .w32⟩)
            (if hi then .app2 (.ibin .add ⟨.s, .w32⟩) tRowShl (.const 4096) else tRowShl) tColBase))
        (.const 2)) =
      some ((((row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2)) * 4 : ℕ) : ℤ)) := by
    change evalInt envV M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const ((2 : ℕ) : ℤ))) = _
    rw [evalInt_shl64 (k := 2) (by decide) hcvtV]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hdBaseV : evalInt envV M₀ (dBase hi) =
      some ((baseD + (((row * 512 + ((cx % 4) * 128 + (tx % 32 % 4) * 2)) * 4 : ℕ) : ℤ)) % 2 ^ 64) := by
    unfold dBase
    rw [evalInt_add64 hp320V hbytes0V]
  have hdAddrV : evalInt envV M₀ (dAddr hi k) =
      some ((baseD + ((row * 512 + col : ℕ) : ℤ) * 4) % 2 ^ 64) := by
    unfold dAddr
    split_ifs with hk0
    · subst hk0
      simpa [col] using hdBaseV
    · rw [evalInt_add64 hdBaseV (evalInt_const envV M₀ ((32 * k : ℕ) : ℤ))]
      congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; dsimp only [col]; push_cast; ring
  have hpure : isPureInt (dAddr hi k) = true := by
    unfold dAddr
    split_ifs <;> cases hi <;> rfl
  exact eval_of_evalInt_pure (M₀ := M₀) hpure hdAddrV

/-! ## 5. Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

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

/-- End-to-end concrete multi-CTA `SGridStep*` frame and footprint soundness theorem for
DeepGEMM `sm90_bmn_bnk_mn_gemm_impl` (`26e661537e`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 384 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i,
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
          (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
        ∀ p w,
          (OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
            (memSpec (𝕜 := 𝕜)).binding L M₀ p w ∨
           OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
            (memSpec (𝕜 := 𝕜)).binding L p w) →
          (a : ℤ) + 8 ≤ p ∨ p + (w.bytes : ℤ) ≤ (a : ℤ)) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 384}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hT hSp hpre₀
  have hchk := checkFp_eq
  unfold fpRes at hchk
  dsimp only at hchk
  cases hpre_eq : fpExecPrefix (stmtAsyncDsts body) [] [] body with
  | mk rPre rest3 =>
    rcases rest3 with ⟨ts, stop, rest⟩
    rw [hpre_eq] at hchk
    cases stop with
    | false => simp [checkFp] at hchk
    | true =>
      cases hfp : fpExecStmt (stmtAsyncDsts body) [] rPre [] rest with
      | none => rw [hfp] at hchk; simp [checkFp] at hchk
      | some out =>
        rw [hfp] at hchk
        simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
        obtain ⟨⟨hshfl_chk, hloops_nil⟩, hops_chk⟩ := hchk
        have hst : ts = [shflT0] := eq_of_checkShfl hshfl_chk
        let envFn : Fin L.nctaid.size → Fin 384 → Var → Option ℤ := fun c tid v =>
          match v with
          | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
          | .sreg .tidX => some (tid.val : ℤ)
          | .sreg .laneid => some ((tid.val % 32 : ℕ) : ℤ)
          | .param 320 .w64 => some (paramInt L 320 .w64)
          | _ => none
        have hmain := sgrid_footprint_of_fpExec_shfl_noPairStraddle
          (body := body) (hints := []) (rPre := rPre) (ts := [shflT0]) (stop := true)
          (rest := rest) (out := out) (L := L) (regs := regs) (M₀ := M₀)
          (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
          (hst ▸ hpre_eq) hfp envFn ?_ ?_ hm8 ?_ hsteps
        · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
          change g.global.rd a = M₀.rd a
          have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w hcell
            have hc := hcell sz₀ s₀ i₀ hpre₀
            have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl hc)
            dsimp only [Addr] at *
            omega
          exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
        · intro c tid
          let cx : ℕ := (L.nctaid.pos c.val).x
          let tx : ℕ := tid.val
          have ⟨hcx_lt, _, _⟩ := dim3_pos_lt c.isLt
          have htx_lt : tx < 384 := tid.isLt
          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
          have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by
            have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
            simp [Launch.cta, hcsz]
          have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
          have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcx_lt32 : cx < 2 ^ 32 := lt_trans hcx_lt F₀.hcx_lt32
          have hEnvOk : FpEnvOk (L.cta c.val) tid.val (envFn c tid) := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [envFn] at hz
              · subst hz
                simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                  Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htx_lt] at hv
                subst hv; exact ⟨rfl, by omega⟩
              · subst hz
                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                subst hv; exact ⟨rfl, by omega⟩
              · subst hz
                simp [Launch.sreg, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                subst hv; exact ⟨rfl, by omega⟩
            sreg64 := fun sr hw _ _ _ hz => by
              cases sr <;> simp [envFn, SReg.width] at hw hz
            param := fun off w v hv z hz => by
              rw [hcta_param] at hv
              change MemRead.load L.param off w = some v at hv
              cases w <;> simp [envFn] at hz
              by_cases h320 : off = 320
              · subst h320; simp at hz; subst hz
                rw [F₀.hload_320] at hv; injection hv with hv; subst hv
                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h320_0 F₀.h320_64],
                  by simp [Val.Fits, Width.bits]; exact ⟨F₀.h320_0, F₀.h320_64⟩⟩
              · simp [h320] at hz
          }
          refine ⟨hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
          intro op hop
          have hallow := hops_chk op hop
          cases op with
          | store _ _ _ _ _ => simp [isAllowedOp] at hallow
          | load s pc tm cs g4 =>
            cases tm <;> simp [isAllowedOp] at hallow
            rename_i pval
            cases cs with
            | nil => simp [isAllowedOp] at hallow
            | cons c0 cs1 => cases cs1 with
              | nil => simp [isAllowedOp] at hallow
              | cons c1 cs2 => cases cs2 with
                | cons _ _ => simp [isAllowedOp] at hallow
                | nil =>
                  cases g4 with
                  | true => simp [isAllowedOp] at hallow
                  | false =>
                    have hpval : pval = 64 ∨ pval = 192 := by
                      by_cases h64 : pval = 64
                      · exact Or.inl h64
                      · by_cases h192 : pval = 192
                        · exact Or.inr h192
                        · simp [isAllowedOp, h64, h192] at hallow
                    rcases hpval with rfl | rfl
                    · intro _
                      refine ⟨64, rfl, fun xs hlen _ m hm _ => ?_⟩
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hcta_tmaps] at hm
                      change L.tmaps 64 = some m at hm
                      obtain ⟨ma, hma, helem, hdims, ⟨b0, b1, hbox⟩, _, sa, hsa, hsa16⟩ := F₀.hma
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
                            obtain ⟨ma', hma', _, hdims', _, _, sa', hsa', _⟩ := F'.hma
                            rw [hma] at hma'; injection hma' with heq'; subst heq'
                            rw [hsa] at hsa'; injection hsa' with hseq; subst hseq
                            have hS_eq : sz'.S * 512 = sz₀.S * 512 := by
                              rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hs; exact hs.symm
                            rw [ha]
                            exact inputCell_of_a_coords F'.hM F'.hK hma hsa hsa16 (by omega) (by omega)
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
                            rw [helem] at ha ⊢
                            simp only [Width.bytes] at ha
                            intro sz' s' i' hpre'
                            have F' := extract_concrete_pre hL hT hSp hpre'
                            obtain ⟨mb', hmb', _, hdims', _, _, sb', hsb', _⟩ := F'.hmb
                            rw [hmb] at hmb'; injection hmb' with heq'; subst heq'
                            rw [hsb] at hsb'; injection hsb' with hseq; subst hseq
                            have hS_eq : sz'.S * 512 = sz₀.S * 512 := by
                              rw [hdims] at hdims'; injection hdims' with _ htl; injection htl with hs; exact hs.symm
                            rw [ha]
                            exact inputCell_of_b_coords F'.hN F'.hK hmb hsb hsb16 (by omega) (by omega)
          | memStore site pc addr w cnt =>
            cases pc with
            | nil => simp [isAllowedOp] at hallow
            | cons gRow pc1 => cases pc1 with
              | nil => simp [isAllowedOp] at hallow
              | cons gWarp pc2 => cases pc2 with
                | cons _ _ => simp [isAllowedOp] at hallow
                | nil =>
                  cases w <;> try simp [isAllowedOp] at hallow
                  by_cases hc2 : cnt = 2
                  · subst hc2
                    simp only [isAllowedOp, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
                      List.mem_range] at hallow
                    obtain ⟨hgw, hcases⟩ := hallow
                    have hgw_eq := (symTermEq_iff gWarp warpGuard).mp hgw
                    subst hgw_eq
                    have ⟨hi, hgr_eq, k, hk_lt, haddr_eq⟩ :
                        ∃ hi : Bool, gRow = rowGuard hi ∧ ∃ k < 16, addr = dAddr hi k := by
                      rcases hcases with ⟨hgr, ⟨k, hk, ha⟩⟩ | ⟨hgr, ⟨k, hk, ha⟩⟩
                      · exact ⟨false, (symTermEq_iff gRow _).mp hgr, k, hk, (symTermEq_iff addr _).mp ha⟩
                      · exact ⟨true, (symTermEq_iff gRow _).mp hgr, k, hk, (symTermEq_iff addr _).mp ha⟩
                    subst hgr_eq; subst haddr_eq
                    intro hpc
                    have ⟨hwg_ev, haddr_ev_fn⟩ :=
                      eval_bmk_memstore (M₀ := M₀) (env := envFn c tid) (hi := hi) (k := k)
                        htx_lt hcx_lt32 F₀.h320_0 F₀.h320_64 rfl rfl rfl rfl hk_lt
                    have hw_le : tx / 32 ≤ 7 := by
                      have h1 := hpc warpGuard (List.Mem.tail _ (List.Mem.head _))
                      rw [hwg_ev] at h1
                      by_contra hgt; simp [hgt] at h1
                    set row0 : ℕ := (tx / 32) * 16 + (cx / 4 % 4) * 128 + (tx % 32) / 4
                    set row : ℕ := if hi then row0 + 8 else row0
                    set col : ℕ := (cx % 4) * 128 + (tx % 32 % 4) * 2 + 8 * k
                    have hrow_lt : row < 512 := by
                      cases hi <;> dsimp only [row, row0] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
                    have hcol0_lt : col < 512 := by dsimp only [col]; omega
                    have hcol1_lt : col + 1 < 512 := by dsimp only [col]; omega
                    have hcell0 := outputCell_of_d_coords F₀ hrow_lt hcol0_lt
                    obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell0
                    have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                    have hbounds := hvm.2 view hview fl hfl e
                      (paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4) target .w32 hev htw
                    have hbase_lo : 0 ≤ paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4 := hbounds.1
                    have hbase_hi : paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4 < 2 ^ 64 := by
                      have := hbounds.2; simp only [Width.bytes] at this; omega
                    have haddr_ev := haddr_ev_fn hw_le
                    rw [Int.emod_eq_of_lt hbase_lo hbase_hi] at haddr_ev
                    refine ⟨by decide, paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4, haddr_ev, ?_⟩
                    intro j hj sz' s' i' hpre'
                    have F' := extract_concrete_pre hL hT hSp hpre'
                    have htoNat : ((paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4).toNat : ℤ) =
                        paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4 := Int.toNat_of_nonneg hbase_lo
                    have hptr_eq :
                        ((((paramInt L 320 .w64 + ((row * 512 + col : ℕ) : ℤ) * 4).toNat + j * Width.w32.bytes : ℕ) : ℤ)) =
                        paramInt L 320 .w64 + ((row * 512 + (col + j) : ℕ) : ℤ) * 4 := by
                      simp only [Width.bytes]
                      rw [Nat.cast_add, htoNat]; push_cast; ring
                    rw [hptr_eq]
                    exact outputCell_of_d_coords F' hrow_lt (by omega)
                  · exfalso; split at hallow <;> simp_all
        · -- Prefix `shfl.sync.idx` warp-uniformity: `ts = [tidX >> 5]`
          intro c i j hwarp t ht
          simp only [List.mem_singleton] at ht
          subst ht
          have hi_ev : shflT0.eval (envFn c i) = some ((i.val / 32 : ℕ) : ℤ) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            have hi0 : evalInt (fun v => (envFn c i v).map .int) M₀ (.var (.sreg .tidX)) = some (i.val : ℤ) := by
              simp [evalInt, SymTerm.evalVal, envFn]
            unfold shflT0
            change evalInt (fun v => (envFn c i v).map .int) M₀
              (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
            rw [evalInt_shr32_u (k := 5) (by decide) hi0]
            congr 1; omega
          have hj_ev : shflT0.eval (envFn c j) = some ((j.val / 32 : ℕ) : ℤ) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            have hj0 : evalInt (fun v => (envFn c j v).map .int) M₀ (.var (.sreg .tidX)) = some (j.val : ℤ) := by
              simp [evalInt, SymTerm.evalVal, envFn]
            unfold shflT0
            change evalInt (fun v => (envFn c j v).map .int) M₀
              (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
            rw [evalInt_shr32_u (k := 5) (by decide) hj0]
            congr 1; omega
          rw [hi_ev, hj_ev, hwarp]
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

end DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Concrete
