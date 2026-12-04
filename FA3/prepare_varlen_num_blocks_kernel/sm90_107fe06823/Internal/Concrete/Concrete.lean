import Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-3
`prepare_varlen_num_blocks_kernel` (`107fe06823`, `NumWarps=32`, `Sort=true`), connecting the
compiled PTX directly (`stmt_of% ptx` → `fpExecStmt` → `sgrid_footprint_of_fpExec_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`.

All 5 global `st.global.b32` stores land inside `OutputCell`s of `tile_count_semaphore` (`[]`),
`num_nheads_in_l2_ptr` (`[idx]`), `num_m_blocks_ptr` (`[idx]`), `num_splits_dynamic_ptr` (`[idx]`),
and `varlen_batch_idx_ptr` (`[idx]`).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open _ZN5flash32prepare_varlen_num_blocks_kernelILi32ELb1EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi
open CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
  (prepare_varlen_num_blocks_kernel_spec PrepareVarlen_In PrepareVarlen_State)

namespace FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `prepare_varlen_num_blocks_kernel` (`107fe06823`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN5flash32prepare_varlen_num_blocks_kernelILi32ELb1EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

private def idxTerm : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992))
    (.var (.sreg .tidX))

private def semGuard : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or)
    (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 0))
    (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 112 .w64)) (.const 0)))

private def vecGuard : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or)
    (.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 991))
    (.app2 (.setp .ge ⟨.s, .w32⟩) idxTerm (.var (.param 64 .w32))))

private def l2Guard : SymTerm :=
  .app1 .pnot (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 144 .w64)) (.const 0))

private def vecAddr (off : Nat) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param off .w64))
    (.app2 (.mulWide ⟨.s, .w32⟩) idxTerm (.const 4))

private def matchOp0 : SymTmaOp → Bool
  | .memStore _ [g] addr .w32 1 =>
    symTermEq g semGuard && symTermEq addr (.var (.param 112 .w64))
  | _ => false

private def matchOp1 : SymTmaOp → Bool
  | .memStore _ [g1, g2] addr .w32 1 =>
    symTermEq g1 l2Guard && symTermEq g2 vecGuard && symTermEq addr (vecAddr 144)
  | _ => false

private def matchVecOp (off : Nat) : SymTmaOp → Bool
  | .memStore _ [g] addr .w32 1 =>
    symTermEq g vecGuard && symTermEq addr (vecAddr off)
  | _ => false

private def checkOps : List SymTmaOp → Bool
  | [o0, o1, o2, o3, o4] =>
    matchOp0 o0 && matchOp1 o1 && matchVecOp 120 o2 && matchVecOp 128 o3 && matchVecOp 136 o4
  | _ => false

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps out.ops
  | none => false

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
zero loops and 5 `st.global.b32` stores (`tile_count_semaphore`, `num_nheads_in_l2_ptr`,
`num_m_blocks_ptr`, `num_splits_dynamic_ptr`, `varlen_batch_idx_ptr`). -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

private theorem eq_of_matchOp0 {op : SymTmaOp} (h : matchOp0 op = true) :
    ∃ site, op = .memStore site [semGuard] (.var (.param 112 .w64)) .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ => simp [matchOp0] at h
  | memStore site pc addr w cnt =>
    cases pc with
    | nil => simp [matchOp0] at h
    | cons g pc1 => cases pc1 with
      | cons _ _ => simp [matchOp0] at h
      | nil =>
        cases w <;> try simp [matchOp0] at h
        by_cases hc1 : cnt = 1
        · subst hc1
          simp only [matchOp0, Bool.and_eq_true] at h
          rw [(symTermEq_iff g semGuard).mp h.1, (symTermEq_iff addr (.var (.param 112 .w64))).mp h.2]
          exact ⟨site, rfl⟩
        · exfalso; split at h <;> simp_all

private theorem eq_of_matchOp1 {op : SymTmaOp} (h : matchOp1 op = true) :
    ∃ site, op = .memStore site [l2Guard, vecGuard] (vecAddr 144) .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ => simp [matchOp1] at h
  | memStore site pc addr w cnt =>
    cases pc with
    | nil => simp [matchOp1] at h
    | cons g1 pc1 => cases pc1 with
      | nil => simp [matchOp1] at h
      | cons g2 pc2 => cases pc2 with
        | cons _ _ => simp [matchOp1] at h
        | nil =>
          cases w <;> try simp [matchOp1] at h
          by_cases hc1 : cnt = 1
          · subst hc1
            simp only [matchOp1, Bool.and_eq_true] at h
            rw [(symTermEq_iff g1 l2Guard).mp h.1.1, (symTermEq_iff g2 vecGuard).mp h.1.2,
                (symTermEq_iff addr (vecAddr 144)).mp h.2]
            exact ⟨site, rfl⟩
          · exfalso; split at h <;> simp_all

private theorem eq_of_matchVecOp {off : Nat} {op : SymTmaOp} (h : matchVecOp off op = true) :
    ∃ site, op = .memStore site [vecGuard] (vecAddr off) .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ => simp [matchVecOp] at h
  | memStore site pc addr w cnt =>
    cases pc with
    | nil => simp [matchVecOp] at h
    | cons g pc1 => cases pc1 with
      | cons _ _ => simp [matchVecOp] at h
      | nil =>
        cases w <;> try simp [matchVecOp] at h
        by_cases hc1 : cnt = 1
        · subst hc1
          simp only [matchVecOp, Bool.and_eq_true] at h
          rw [(symTermEq_iff g vecGuard).mp h.1, (symTermEq_iff addr (vecAddr off)).mp h.2]
          exact ⟨site, rfl⟩
        · exfalso; split at h <;> simp_all

private theorem mem_of_checkOps {ops : List SymTmaOp} (h : checkOps ops = true) :
    ∀ op ∈ ops,
      (∃ site, op = .memStore site [semGuard] (.var (.param 112 .w64)) .w32 1) ∨
      (∃ site, op = .memStore site [l2Guard, vecGuard] (vecAddr 144) .w32 1) ∨
      (∃ site off, (off = 120 ∨ off = 128 ∨ off = 136) ∧ op = .memStore site [vecGuard] (vecAddr off) .w32 1) := by
  cases ops with
  | nil => simp [checkOps] at h
  | cons o0 r0 => cases r0 with
    | nil => simp [checkOps] at h
    | cons o1 r1 => cases r1 with
      | nil => simp [checkOps] at h
      | cons o2 r2 => cases r2 with
        | nil => simp [checkOps] at h
        | cons o3 r3 => cases r3 with
          | nil => simp [checkOps] at h
          | cons o4 r4 => cases r4 with
            | cons _ _ => simp [checkOps] at h
            | nil =>
              simp only [checkOps, Bool.and_eq_true] at h
              intro op hop
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
              rcases hop with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl (eq_of_matchOp0 h.1.1.1.1)
              · exact Or.inr (Or.inl (eq_of_matchOp1 h.1.1.1.2))
              · obtain ⟨s, hs⟩ := eq_of_matchVecOp h.1.1.2
                exact Or.inr (Or.inr ⟨s, 120, Or.inl rfl, hs⟩)
              · obtain ⟨s, hs⟩ := eq_of_matchVecOp h.1.2
                exact Or.inr (Or.inr ⟨s, 128, Or.inr (Or.inl rfl), hs⟩)
              · obtain ⟨s, hs⟩ := eq_of_matchVecOp h.2
                exact Or.inr (Or.inr ⟨s, 136, Or.inr (Or.inr rfl), hs⟩)

/-! ## 2. Pure-Integer `evalInt` ↔ `SymTerm.eval` Bridge -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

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
  | .app3 f a b c, h => by
    simp only [isPureInt, Bool.and_eq_true] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihc := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    cases f with
    | madLo _ | madWide _ | bfe _ | prmt =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        cases hb : b.eval env with
        | none => rfl
        | some zb =>
          cases hc : c.eval env with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int (𝕜 := 𝕜) rfl za zb zc
    | _ => cases h.1.1.1

private theorem eval_of_evalInt_pure {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true) (h : evalInt (fun v => (env v).map .int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt h
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he : t.eval env with
  | none => rw [he] at hv; cases hv
  | some z' => rw [he] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

/-! ## 3. Spec Precondition Extraction & `OutputCell` Bridges -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨1024, 1, 1⟩
  hload_64  : MemRead.load L.param 64  .w32 = some (.int (paramInt L 64  .w32))
  hint_64   : MemRead.intAt? L.param 64  .w32 = some (paramInt L 64  .w32)
  h64_eq    : paramInt L 64 .w32 = (sz.B : ℤ)
  hB_lt31   : sz.B < 2 ^ 31
  hovf      : (((sz.B + 991) / 992 : ℕ) : ℤ) * 992 - 992 + 1024 ≤ 2 ^ 31
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  h112_0    : 0 ≤ paramInt L 112 .w64
  h112_64   : paramInt L 112 .w64 < 2 ^ 64
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  h120_0    : 0 ≤ paramInt L 120 .w64
  h120_64   : paramInt L 120 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_0    : 0 ≤ paramInt L 128 .w64
  h128_64   : paramInt L 128 .w64 < 2 ^ 64
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  h136_0    : 0 ≤ paramInt L 136 .w64
  h136_64   : paramInt L 136 .w64 < 2 ^ 64
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  h144_0    : 0 ≤ paramInt L 144 .w64
  h144_64   : paramInt L 144 .w64 < 2 ^ 64
  hgx       : L.nctaid.x = (sz.B + 991) / 992

private theorem signed32_eq_nat {x : ℤ} {n : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ Width.w32.bits) (heq : signedBits .w32 x = (n : ℤ)) :
    x = (n : ℤ) ∧ n < 2 ^ 31 := by
  unfold signedBits at heq
  simp only [Width.bits] at hx1 heq
  split_ifs at heq <;> omega

private theorem param_load_of_fits {L : Launch 𝕜} {off : Nat} {w : Width}
    (hpf : ParamFits L off w) (h0 : 0 ≤ paramInt L off w) (hhi : paramInt L off w < 2 ^ w.bits) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hint : MemRead.intAt? L.param off w = some (paramInt L off w) := by
    cases h : MemRead.intAt? L.param off w with
    | none => simp [ParamFits, h] at hpf
    | some z => simp [paramInt, h]
  have hload : MemRead.load L.param off w = some (.int (paramInt L off w)) := by
    cases hl : MemRead.load L.param off w with
    | none => simp [MemRead.intAt?, hl] at hint
    | some v =>
      cases v with
      | int z => simp [MemRead.intAt?, hl] at hint; subst hint; rfl
      | num _ _ | pair _ _ => simp [MemRead.intAt?, hl] at hint
  exact ⟨hload, hint, h0, hhi⟩

set_option maxHeartbeats 1600000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  obtain ⟨hntid, _, _, _, hps⟩ := hL
  have h64s := hps "num_batch" _ 0 (.int .w32 true) rfl (params[9]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have h64s : ParamFits L 64 .w32 ∧ 0 ≤ paramInt L 64 .w32 ∧ paramInt L 64 .w32 < 2 ^ Width.w32.bits := by
    rcases h64s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 64 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 64 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 64 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 64 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f64 := param_load_of_fits h64s.1 h64s.2.1 h64s.2.2
  have h112s := hps "tile_count_semaphore" _ 0 (.pointer (.int .w32 true)) rfl (params[16]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have h112s : ParamFits L 112 .w64 ∧ 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ Width.w64.bits := by
    rcases h112s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 112 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 112 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 112 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 112 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f112 := param_load_of_fits h112s.1 h112s.2.1 h112s.2.2
  have h120s := hps "num_m_blocks_ptr" _ 0 (.pointer (.int .w32 true)) rfl (params[17]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have h120s : ParamFits L 120 .w64 ∧ 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ Width.w64.bits := by
    rcases h120s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 120 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 120 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 120 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 120 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f120 := param_load_of_fits h120s.1 h120s.2.1 h120s.2.2
  have h128s := hps "num_splits_dynamic_ptr" _ 0 (.pointer (.int .w32 true)) rfl (params[18]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have h128s : ParamFits L 128 .w64 ∧ 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ Width.w64.bits := by
    rcases h128s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 128 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 128 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 128 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 128 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f128 := param_load_of_fits h128s.1 h128s.2.1 h128s.2.2
  have h136s := hps "varlen_batch_idx_ptr" _ 0 (.pointer (.int .w32 true)) rfl (params[19]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have h136s : ParamFits L 136 .w64 ∧ 0 ≤ paramInt L 136 .w64 ∧ paramInt L 136 .w64 < 2 ^ Width.w64.bits := by
    rcases h136s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 136 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 136 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 136 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 136 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f136 := param_load_of_fits h136s.1 h136s.2.1 h136s.2.2
  have h144s := hps "num_nheads_in_l2_ptr" _ 0 (.pointer (.int .w32 true)) rfl (params[20]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have h144s : ParamFits L 144 .w64 ∧ 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ Width.w64.bits := by
    rcases h144s with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 144 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 144 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 144 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 144 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have f144 := param_load_of_fits h144s.1 h144s.2.1 h144s.2.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, prepare_varlen_num_blocks_kernel_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h_B, _, _, _, _, _, h_ovf, h_grid, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, f64.2.1] at h_B h_ovf h_grid
  have hB_s := signed32_eq_nat f64.2.2.1 f64.2.2.2 h_B
  rw [h_B] at h_ovf h_grid
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h_ovf h_grid
  exact {
    hntid := hntid
    hload_64 := f64.1, hint_64 := f64.2.1, h64_eq := hB_s.1, hB_lt31 := hB_s.2
    hovf := by omega
    hload_112 := f112.1, hint_112 := f112.2.1, h112_0 := f112.2.2.1, h112_64 := by simpa [Width.bits] using f112.2.2.2
    hload_120 := f120.1, hint_120 := f120.2.1, h120_0 := f120.2.2.1, h120_64 := by simpa [Width.bits] using f120.2.2.2
    hload_128 := f128.1, hint_128 := f128.2.1, h128_0 := f128.2.2.1, h128_64 := by simpa [Width.bits] using f128.2.2.2
    hload_136 := f136.1, hint_136 := f136.2.1, h136_0 := f136.2.2.1, h136_64 := by simpa [Width.bits] using f136.2.2.2
    hload_144 := f144.1, hint_144 := f144.2.1, h144_0 := f144.2.2.1, h144_64 := by simpa [Width.bits] using f144.2.2.2
    hgx := by omega
  }

private theorem sem_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (paramInt L 112 .w64) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    _, rfl, ⟨⟩, .int .w32 true, ?_, rfl⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_112]

private theorem vec_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {off : Nat} (hoff : off = 128 ∨ off = 120 ∨ off = 136 ∨ off = 144) {idx : ℕ} (hidx : idx < sz.B) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L off .w64 + (idx : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec]
  rcases hoff with rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_128]
  · refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_120]
  · refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
      _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_136]
  · refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
      _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_144]

/-! ## 4. Concrete Term Evaluation -/

private theorem dim3_pos_lt {d : Dim3} {k : ℕ} (hk : k < d.size) :
    (d.pos k).x < d.x ∧ (d.pos k).y < d.y ∧ (d.pos k).z < d.z := by
  have hx : 0 < d.x := by
    by_contra h; have : d.x = 0 := by omega
    simp [Dim3.size, this] at hk
  have hy : 0 < d.y := by
    by_contra h; have : d.y = 0 := by omega
    simp [Dim3.size, this] at hk
  have hxy : 0 < d.x * d.y := Nat.mul_pos hx hy
  refine ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩
  simp only [Dim3.pos, Dim3.size] at hk ⊢
  exact (Nat.div_lt_iff_lt_mul hxy).mpr (by rw [Nat.mul_comm]; exact hk)

private theorem eval_vec_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {cx tx : ℕ} (hcx_lt : cx < L.nctaid.x) (htx_lt : tx < 1024)
    {off : Nat} (env : Var → Option ℤ)
    (hcx : env (.sreg .ctaidX) = some (cx : ℤ))
    (htx : env (.sreg .tidX) = some (tx : ℤ))
    (hp64 : env (.param 64 .w32) = some (paramInt L 64 .w32))
    (hpoff : env (.param off .w64) = some (paramInt L off .w64)) :
    let idx : ℕ := cx * 992 + tx
    vecGuard.eval env = some (if tx ≤ 991 ∧ idx < sz.B then 1 else 0) ∧
    (vecAddr off).eval env = some ((paramInt L off .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
  intro idx
  have hcx_bnd : cx * 992 + 1024 ≤ 2 ^ 31 := by
    have := F.hgx; have := F.hovf; omega
  have hidx_lt31 : idx < 2 ^ 31 := by
    dsimp only [idx]; omega
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcx]
  have htx_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hp64_ev : evalInt venv M₀ (.var (.param 64 .w32)) = some (sz.B : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp64, F.h64_eq]
  have hpoff_ev : evalInt venv M₀ (.var (.param off .w64)) = some (paramInt L off .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hpoff]
  have hmul : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992)) =
      some ((cx * 992 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 (bas := .s) hcx_ev (evalInt_const venv M₀ 992)]
    congr 1; omega
  have hidx_ev : evalInt venv M₀ idxTerm = some (idx : ℤ) := by
    unfold idxTerm
    rw [evalInt_add32 (bas := .s) hmul htx_ev]
    congr 1; dsimp only [idx]; omega
  have hgt991 : evalInt venv M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 991)) =
      some (if 991 < tx then 1 else 0) := by
    rw [evalInt_setp_u htx_ev (evalInt_const venv M₀ 991)]
    simp [Cmp.eval]
  have hgeB : evalInt venv M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) idxTerm (.var (.param 64 .w32))) =
      some (if sz.B ≤ idx then 1 else 0) := by
    rw [evalInt_setp_s hidx_ev hp64_ev]
    rw [toSigned_eq_self (z := (idx : ℤ)) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (z := (sz.B : ℤ)) (by omega) (by simp [Width.bits]; have := F.hB_lt31; omega)]
    simp [Cmp.eval]
  have horp : evalInt venv M₀ (.app2 (.pbin .or)
      (.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 991))
      (.app2 (.setp .ge ⟨.s, .w32⟩) idxTerm (.var (.param 64 .w32)))) =
      some (if 991 < tx ∨ sz.B ≤ idx then 1 else 0) := by
    rw [evalInt_pbin_or hgt991 hgeB]
    congr 1; by_cases h1 : 991 < tx <;> by_cases h2 : sz.B ≤ idx <;> simp_all
  have hgd_ev : evalInt venv M₀ vecGuard = some (if tx ≤ 991 ∧ idx < sz.B then 1 else 0) := by
    unfold vecGuard
    rw [evalInt_pnot horp]
    congr 1; by_cases h1 : 991 < tx <;> by_cases h2 : sz.B ≤ idx <;> simp_all
  have hmulw : evalInt venv M₀ (.app2 (.mulWide ⟨.s, .w32⟩) idxTerm (.const 4)) = some ((idx : ℤ) * 4) := by
    rw [evalInt, SymTerm.evalVal]
    rw [evalVal_of_evalInt hidx_ev]
    simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
      fn2_evalVal_mulWide, Fn2.eval, ITy.read, Width.dbl, Width.bits, reduceCtorEq, ↓reduceIte,
      Option.map_some, Option.some.injEq]
    rw [toSigned_eq_self (z := (idx : ℤ)) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (z := 4) (by decide) (by simp [Width.bits])]
    omega
  have haddr_ev : evalInt venv M₀ (vecAddr off) = some ((paramInt L off .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
    unfold vecAddr
    exact evalInt_add64 hpoff_ev hmulw
  exact ⟨eval_of_evalInt_pure (M₀ := M₀) (by rfl) hgd_ev,
         eval_of_evalInt_pure (M₀ := M₀) (by rfl) haddr_ev⟩

/-! ## 5. Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

private def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

/-- End-to-end concrete multi-CTA `SGridStep*` frame and footprint soundness theorem for
FlashAttention-3 `prepare_varlen_num_blocks_kernel` (`107fe06823`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 1024 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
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
    {g : SGridConfig 𝕜 L.nctaid.size 1024}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hpre₀
  cases hfp : fpExecStmt (stmtAsyncDsts body) [] [] [] body with
  | none =>
    have hchk := checkFp_eq
    rw [hfp] at hchk; simp [checkFp] at hchk
  | some out =>
    have hchk := checkFp_eq
    rw [hfp] at hchk
    simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hloops_nil, hops_chk⟩ := hchk
    let envFn : Fin L.nctaid.size → Fin 1024 → Var → Option ℤ := fun c tid v =>
      match v with
      | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
      | .sreg .tidX => some (tid.val : ℤ)
      | .param 64 .w32 => some (paramInt L 64 .w32)
      | .param 112 .w64 => some (paramInt L 112 .w64)
      | .param 120 .w64 => some (paramInt L 120 .w64)
      | .param 128 .w64 => some (paramInt L 128 .w64)
      | .param 136 .w64 => some (paramInt L 136 .w64)
      | .param 144 .w64 => some (paramInt L 144 .w64)
      | _ => none
    have hmain := sgrid_footprint_of_fpExec_noPairStraddle
      (body := body) (hints := []) (out := out) (L := L) (regs := regs) (M₀ := M₀)
      (AW := OutputCellOf L M₀) (AR := fun _ _ => True)
      hfp ?_ hm8 ?_ hsteps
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
      let idx : ℕ := cx * 992 + tx
      have ⟨hcx_lt, _, _⟩ := dim3_pos_lt c.isLt
      have htx_lt : tx < 1024 := tid.isLt
      have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
      have hcta_ntid : (L.cta c.val).ntid = some ⟨1024, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
      have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hcx_lt32 : cx < 2 ^ 32 := by have := F₀.hgx; have := F₀.hovf; omega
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
        sreg64 := fun sr hw _ _ _ hz => by
          cases sr <;> simp [envFn, SReg.width] at hw hz
        param := fun off w v hv z hz => by
          rw [hcta_param] at hv
          change MemRead.load L.param off w = some v at hv
          cases w <;> simp [envFn] at hz
          · by_cases h64 : off = 64
            · subst h64; simp at hz; subst hz
              rw [F₀.hload_64] at hv; injection hv with hv; subst hv
              have h64e := F₀.h64_eq; have hBlt := F₀.hB_lt31
              have hmod : (sz₀.B : ℤ) % (2 ^ 32 : ℤ) = (sz₀.B : ℤ) :=
                Int.emod_eq_of_lt (by omega) (by omega)
              refine ⟨by simp [Val.bits?, Width.bits, h64e, hmod],
                by simp [Val.Fits, Width.bits]; omega⟩
            · simp [h64] at hz
          · by_cases h112 : off = 112
            · subst h112; simp at hz; subst hz
              rw [F₀.hload_112] at hv; injection hv with hv; subst hv
              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h112_0 F₀.h112_64],
                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h112_0, F₀.h112_64⟩⟩
            · by_cases h120 : off = 120
              · subst h120; simp at hz; subst hz
                rw [F₀.hload_120] at hv; injection hv with hv; subst hv
                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h120_0 F₀.h120_64],
                  by simp [Val.Fits, Width.bits]; exact ⟨F₀.h120_0, F₀.h120_64⟩⟩
              · by_cases h128 : off = 128
                · subst h128; simp at hz; subst hz
                  rw [F₀.hload_128] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h128_0 F₀.h128_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h128_0, F₀.h128_64⟩⟩
                · by_cases h136 : off = 136
                  · subst h136; simp at hz; subst hz
                    rw [F₀.hload_136] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h136_0 F₀.h136_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h136_0, F₀.h136_64⟩⟩
                  · by_cases h144 : off = 144
                    · subst h144; simp at hz; subst hz
                      rw [F₀.hload_144] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h144_0 F₀.h144_64],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.h144_0, F₀.h144_64⟩⟩
                    · simp [h112, h120, h128, h136, h144] at hz
      }
      refine ⟨envFn c tid, hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
      intro op hop
      rcases mem_of_checkOps hops_chk op hop with ⟨site, rfl⟩ | ⟨site, rfl⟩ | ⟨site, off, hoff, rfl⟩
      · -- Op 0: `tile_count_semaphore` at `param 112 .w64`
        intro _
        refine ⟨by decide, paramInt L 112 .w64, rfl, ?_⟩
        intro j hj sz' s' i' hpre'
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, add_zero]
        have F' := extract_concrete_pre hL hpre'
        rw [Int.toNat_of_nonneg F₀.h112_0]
        exact sem_outputCell F'
      · -- Op 1: `num_nheads_in_l2_ptr` at `param 144 .w64 + idx * 4`
        intro hpc
        have ⟨hgd_ev, haddr_ev⟩ :=
          eval_vec_terms (M₀ := M₀) (off := 144) F₀ hcx_lt htx_lt (envFn c tid) rfl rfl rfl rfl
        have hidx_ltB : idx < sz₀.B := by
          have h1 := hpc vecGuard (List.Mem.tail _ (List.Mem.head _))
          rw [hgd_ev] at h1
          by_contra hge; simp [idx, cx, hge] at h1
        have hcell₀ := vec_outputCell (M₀ := M₀) F₀ (Or.inr (Or.inr (Or.inr rfl))) hidx_ltB
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hbounds := hvm.2 view hview fl hfl e (paramInt L 144 .w64 + (idx : ℤ) * 4) target .w32 hev htw
        have hbase_lo : 0 ≤ paramInt L 144 .w64 + (idx : ℤ) * 4 := hbounds.1
        have hbase_hi : paramInt L 144 .w64 + (idx : ℤ) * 4 < 2 ^ 64 := by
          have := hbounds.2; simp only [Width.bytes] at this; omega
        rw [Int.emod_eq_of_lt hbase_lo hbase_hi] at haddr_ev
        refine ⟨by decide, paramInt L 144 .w64 + (idx : ℤ) * 4, haddr_ev, ?_⟩
        intro j hj sz' s' i' hpre'
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, add_zero]
        have F' := extract_concrete_pre hL hpre'
        have hBeq : sz'.B = sz₀.B := Int.ofNat.inj (F'.h64_eq.symm.trans F₀.h64_eq)
        rw [Int.toNat_of_nonneg hbase_lo]
        exact vec_outputCell F' (Or.inr (Or.inr (Or.inr rfl))) (hBeq ▸ hidx_ltB)
      · -- Ops 2–4: `num_m_blocks_ptr` (120), `num_splits_dynamic_ptr` (128), `varlen_batch_idx_ptr` (136)
        intro hpc
        have hpoff : envFn c tid (.param off .w64) = some (paramInt L off .w64) := by
          rcases hoff with rfl | rfl | rfl <;> rfl
        have ⟨hgd_ev, haddr_ev⟩ :=
          eval_vec_terms (M₀ := M₀) F₀ hcx_lt htx_lt (envFn c tid) rfl rfl rfl hpoff
        have hidx_ltB : idx < sz₀.B := by
          have h1 := hpc vecGuard (List.Mem.head _)
          rw [hgd_ev] at h1
          by_contra hge; simp [idx, cx, hge] at h1
        have hoff4 : off = 128 ∨ off = 120 ∨ off = 136 ∨ off = 144 := by
          rcases hoff with rfl | rfl | rfl <;> simp
        have hcell₀ := vec_outputCell (M₀ := M₀) F₀ hoff4 hidx_ltB
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hbounds := hvm.2 view hview fl hfl e (paramInt L off .w64 + (idx : ℤ) * 4) target .w32 hev htw
        have hbase_lo : 0 ≤ paramInt L off .w64 + (idx : ℤ) * 4 := hbounds.1
        have hbase_hi : paramInt L off .w64 + (idx : ℤ) * 4 < 2 ^ 64 := by
          have := hbounds.2; simp only [Width.bytes] at this; omega
        rw [Int.emod_eq_of_lt hbase_lo hbase_hi] at haddr_ev
        refine ⟨by decide, paramInt L off .w64 + (idx : ℤ) * 4, haddr_ev, ?_⟩
        intro j hj sz' s' i' hpre'
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, add_zero]
        have F' := extract_concrete_pre hL hpre'
        have hBeq : sz'.B = sz₀.B := Int.ofNat.inj (F'.h64_eq.symm.trans F₀.h64_eq)
        rw [Int.toNat_of_nonneg hbase_lo]
        exact vec_outputCell F' hoff4 (hBeq ▸ hidx_ltB)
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

end FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Concrete
