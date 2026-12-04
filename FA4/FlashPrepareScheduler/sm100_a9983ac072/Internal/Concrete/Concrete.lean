import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler.FlashPrepareScheduler.sm100.FlashPrepareScheduler
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashPrepareScheduler` (`sm100`, `sm100_a9983ac072`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecPrefix` + `fpExecStmt` → `sgrid_footprint_of_fpExec_shfl_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed` under the tight
no-`batch_idx`-overflow precondition `sz.B ≤ 2147483584` (`2164802 * 992 = 2^31 - 64`).

All 4 global `st.global.b32` stores land inside `OutputCell`s of `tile_count_semaphore` (`[]`),
`num_m_blocks_ptr` (`[idx]`), `num_splits_dynamic_ptr` (`[idx]`), and `num_nheads_in_l2_ptr` (`[idx]`).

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
open kernel_cutlass_kernel_flash_attncuteprepare_schedulerFlashPrepareScheduler_object_at_____tensorptri32_gmem_o_1_tensorptri32_gmem_o_1_None_None_None_None__70__FastDivmodDivisorV2divisor128_0
open CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler
  (FlashPrepareScheduler_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashPrepareScheduler` (`sm100`, `sm100_a9983ac072`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteprepare_schedulerFlashPrepareScheduler_object_at_____tensorptri32_gmem_o_1_tensorptri32_gmem_o_1_None_None_None_None__70__FastDivmodDivisorV2divisor128_0"

/-! ## 1. Single-`rfl` Concrete PTX Prefix & Footprint Certificate -/

private def shflT1 : SymTerm :=
  SymTerm.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def tidGuard : SymTerm :=
  SymTerm.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 0))

private def idxTerm : SymTerm :=
  SymTerm.app3 (.madLo ⟨.s, .w32⟩) shflT1 (.const 31)
    (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992))
      (.var (.sreg .laneid)))

private def vecGuard : SymTerm :=
  SymTerm.app1 .pnot (.app1 .pnot
    (.app2 (.pbin .and)
      (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 31))
      (.app2 (.setp .lt ⟨.s, .w32⟩) idxTerm (.var (.param 48 .w32)))))

private def vecOff : SymTerm :=
  SymTerm.app2 (.mulWide ⟨.s, .w32⟩) idxTerm (.const 4)

private def vecAddr (off : Nat) : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param off .w64)) vecOff

private def checkShfl : List SymTerm → Bool
  | [.unknown, t] => symTermEq t shflT1
  | _ => false

private def matchOp0 : SymTmaOp → Bool
  | .memStore _ [g] addr .w32 1 =>
    symTermEq g tidGuard && symTermEq addr (.var (.param 96 .w64))
  | _ => false

private def matchVecOp (off : Nat) : SymTmaOp → Bool
  | .memStore _ [g] addr .w32 1 =>
    symTermEq g vecGuard && symTermEq addr (vecAddr off)
  | _ => false

private def checkOps : List SymTmaOp → Bool
  | [o0, o1, o2, o3] =>
    matchOp0 o0 && matchVecOp 112 o1 && matchVecOp 128 o2 && matchVecOp 144 o3
  | _ => false

private def checkFp : List SymTerm × Bool × Option FpExecOut → Bool
  | (ts, true, some out) => checkShfl ts && out.loops.isEmpty && checkOps out.ops
  | _ => false

private def fpRes : List SymTerm × Bool × Option FpExecOut :=
  let ad := stmtAsyncDsts body
  let (rPre, ts, stop, rest) := fpExecPrefix ad [] [] body
  (ts, stop, fpExecStmt ad [] rPre [] rest)

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` prefix + footprint extraction over `body` (`stmt_of% ptx`):
2 warp-uniform prefix `shfl.sync.idx` terms (`[.unknown, tidX >> 5]`), 0 loops, and 4 `st.global.b32`
stores (`tile_count_semaphore`, `num_m_blocks_ptr`, `num_splits_dynamic_ptr`, `num_nheads_in_l2_ptr`). -/
private theorem checkFp_eq : checkFp fpRes = true := by
  rfl

private theorem eq_of_checkShfl {ts : List SymTerm} (h : checkShfl ts = true) :
    ts = [.unknown, shflT1] := by
  cases ts with
  | nil => simp [checkShfl] at h
  | cons t0 rest =>
    cases t0 <;> try simp [checkShfl] at h
    cases rest with
    | nil => simp [checkShfl] at h
    | cons t1 rest2 =>
      cases rest2 with
      | cons _ _ => simp [checkShfl] at h
      | nil =>
        simp only [checkShfl] at h
        rw [(symTermEq_iff t1 shflT1).mp h]

private theorem eq_of_matchOp0 {op : SymTmaOp} (h : matchOp0 op = true) :
    ∃ site, op = .memStore site [tidGuard] (.var (.param 96 .w64)) .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ => simp [matchOp0] at h
  | memStore site pc addr w cnt =>
    cases pc with
    | nil => simp [matchOp0] at h
    | cons g pc1 =>
      cases pc1 with
      | cons _ _ => simp [matchOp0] at h
      | nil =>
        cases w <;> try simp [matchOp0] at h
        by_cases hc1 : cnt = 1
        · subst hc1
          simp only [matchOp0, Bool.and_eq_true] at h
          rw [(symTermEq_iff g tidGuard).mp h.1, (symTermEq_iff addr (.var (.param 96 .w64))).mp h.2]
          exact ⟨site, rfl⟩
        · exfalso; split at h <;> simp_all

private theorem eq_of_matchVecOp {off : Nat} {op : SymTmaOp} (h : matchVecOp off op = true) :
    ∃ site, op = .memStore site [vecGuard] (vecAddr off) .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ => simp [matchVecOp] at h
  | memStore site pc addr w cnt =>
    cases pc with
    | nil => simp [matchVecOp] at h
    | cons g pc1 =>
      cases pc1 with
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
      (∃ site, op = .memStore site [tidGuard] (.var (.param 96 .w64)) .w32 1) ∨
      (∃ site off, (off = 112 ∨ off = 128 ∨ off = 144) ∧
        op = .memStore site [vecGuard] (vecAddr off) .w32 1) := by
  match ops with
  | [o0, o1, o2, o3] =>
    simp only [checkOps, Bool.and_eq_true] at h
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · exact Or.inl (eq_of_matchOp0 h.1.1.1)
    · obtain ⟨s, rfl⟩ := eq_of_matchVecOp h.1.1.2
      exact Or.inr ⟨s, 112, Or.inl rfl, rfl⟩
    · obtain ⟨s, rfl⟩ := eq_of_matchVecOp h.1.2
      exact Or.inr ⟨s, 128, Or.inr (Or.inl rfl), rfl⟩
    · obtain ⟨s, rfl⟩ := eq_of_matchVecOp h.2
      exact Or.inr ⟨s, 144, Or.inr (Or.inr rfl), rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [checkOps] at h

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

/-! ## 3. Spec Precondition Extraction & `OutputCellOf` Bridge -/

/-- Exact safe upper bound on `sz.B` preventing 32-bit signed `batch_idx` overflow
(`2164802 * 992 = 2^31 - 64`, matching `SafeFromPrepareSchedulerBugs`). -/
def SafeBatchBound (sz : Sizes) : Prop :=
  sz.B ≤ 2147483584

/-- Every 4-byte `w32` `OutputCell` across all valid spec states for `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) w

private theorem h_nmb_st0_str :
    ((Layout.Expr.var "num_m_blocks_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_m_blocks_ptr.stride[0]" := rfl
private theorem h_nmb_st0_val : binding "num_m_blocks_ptr.stride[0]" = some (.compileTime 1) := rfl
private theorem h_nsd_st0_str :
    ((Layout.Expr.var "num_splits_dynamic_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_splits_dynamic_ptr.stride[0]" := rfl
private theorem h_nsd_st0_val : binding "num_splits_dynamic_ptr.stride[0]" = some (.compileTime 1) := rfl
private theorem h_nhl_st0_str :
    ((Layout.Expr.var "num_nheads_in_l2_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_nheads_in_l2_ptr.stride[0]" := rfl
private theorem h_nhl_st0_val : binding "num_nheads_in_l2_ptr.stride[0]" = some (.compileTime 1) := rfl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    {srcName ptxName : String} {fieldOff : Nat} {ty : SrcType} {fp : Param} {w : Width}
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hw : ty.ptxWidth = some w)
    (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (fp.offset + fieldOff) w = some (.int (paramInt L (fp.offset + fieldOff) w)) ∧
      MemRead.intAt? L.param (fp.offset + fieldOff) w = some (paramInt L (fp.offset + fieldOff) w) ∧
      0 ≤ paramInt L (fp.offset + fieldOff) w ∧ paramInt L (fp.offset + fieldOff) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨1024, 1, 1⟩
  hload_48  : MemRead.load L.param 48 .w32 = some (.int (paramInt L 48 .w32))
  hint_48   : MemRead.intAt? L.param 48 .w32 = some (paramInt L 48 .w32)
  h48_eq    : paramInt L 48 .w32 = (sz.B : ℤ)
  hB_lt     : sz.B < 2 ^ 31
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  h96_0     : 0 ≤ paramInt L 96 .w64
  h96_64    : paramInt L 96 .w64 < 2 ^ 64
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  h112_0    : 0 ≤ paramInt L 112 .w64
  h112_64   : paramInt L 112 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_0    : 0 ≤ paramInt L 128 .w64
  h128_64   : paramInt L 128 .w64 < 2 ^ 64
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  h144_0    : 0 ≤ paramInt L 144 .w64
  h144_64   : paramInt L 144 .w64 < 2 ^ 64
  hgx       : L.nctaid.x = (sz.B + 991) / 992
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have f48 := cuda_param_facts hC (srcName := "num_batch") (fp := params[5]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f96 := cuda_param_facts hC (srcName := "tile_count_semaphore") (fp := params[12]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f112 := cuda_param_facts hC (srcName := "num_m_blocks_ptr") (fp := params[13]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f128 := cuda_param_facts hC (srcName := "num_splits_dynamic_ptr") (fp := params[14]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f144 := cuda_param_facts hC (srcName := "num_nheads_in_l2_ptr") (fp := params[15]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  simp only [params, List.getElem_cons_zero, List.getElem_cons_succ, Width.bits,
    Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f48 f96 f112 f128 f144
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashPrepareScheduler_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB_in, _, _, _, _, _, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, f48.2.1] at hB_in hG_in
  have hB_raw : signedBits .w32 (paramInt L 48 .w32) = (sz.B : ℤ) := by omega
  have h48_eq : paramInt L 48 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 :=
    signed32_eq_nat f48.2.2.1 f48.2.2.2 hB_raw
  rw [hB_raw] at hG_in
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hG_in
  exact {
    hntid := hC.1
    hload_48 := f48.1, hint_48 := f48.2.1, h48_eq := h48_eq.1, hB_lt := h48_eq.2
    hload_96 := f96.1, hint_96 := f96.2.1, h96_0 := f96.2.2.1, h96_64 := f96.2.2.2
    hload_112 := f112.1, hint_112 := f112.2.1, h112_0 := f112.2.2.1, h112_64 := f112.2.2.2
    hload_128 := f128.1, hint_128 := f128.2.1, h128_0 := f128.2.2.1, h128_64 := f128.2.2.2
    hload_144 := f144.1, hint_144 := f144.2.1, h144_0 := f144.2.2.1, h144_64 := f144.2.2.2
    hgx := by omega, hgy := by omega, hgz := by omega
  }

private theorem sem_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (paramInt L 96 .w64) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashPrepareScheduler_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
    _, rfl, ⟨⟩, .int .w32 true, ?_, rfl⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, F.hint_96]

private theorem vec_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {off : Nat} (hoff : off = 112 ∨ off = 128 ∨ off = 144) {idx : ℕ} (hidx : idx < sz.B) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L off .w64 + (idx : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashPrepareScheduler_spec]
  rcases hoff with rfl | rfl | rfl
  · refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
      h_nmb_st0_str, h_nmb_st0_val, F.hint_112]
    rfl
  · refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
      h_nsd_st0_str, h_nsd_st0_val, F.hint_128]
    rfl
  · refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl, ⟨⟨idx, hidx⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
      h_nhl_st0_str, h_nhl_st0_val, F.hint_144]
    rfl

/-! ## 4. Bitwise OR & Concrete Term Evaluation -/

private theorem or_mul32 {q r : ℕ} (hr : r < 32) : (q * 32) ||| r = q * 32 + r := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
  rcases lt_or_ge k 5 with hk | hk
  · obtain ⟨m, hm⟩ : (2 ^ (k + 1) : ℕ) ∣ 32 := ⟨2 ^ (4 - k), by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add]; congr 1; omega⟩
    have hq0 : (q * 32).testBit k = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, bne_eq_false_iff_eq]
      have hdiv : q * 32 / 2 ^ k = q * 2 * m := by
        rw [hm, show q * (2 ^ (k + 1) * m) = (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.mul_mod_left]
    have hsum : (q * 32 + r).testBit k = r.testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (q * 32 + r) / 2 ^ k = q * 2 * m + r / 2 ^ k := by
        rw [hm, show q * (2 ^ (k + 1) * m) + r = r + (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hq0, Bool.false_or, hsum]
  · obtain ⟨m, hm⟩ : (32 : ℕ) ∣ 2 ^ k := ⟨2 ^ (k - 5), by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    have hlt_pow : r < 2 ^ k := lt_of_lt_of_le hr (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_right (by decide) hk)
    have hr0 : r.testBit k = false := Nat.testBit_lt_two_pow hlt_pow
    have hdiv : (q * 32 + r) / 2 ^ k = (q * 32) / 2 ^ k := by
      rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h3 : (q * 32 + r) / 32 = q := by omega
      have h4 : (q * 32) / 32 = q := by omega
      rw [h3, h4]
    have hsum : (q * 32 + r).testBit k = (q * 32).testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hr0, Bool.or_false, hsum]

private theorem dim3_pos_lt {d : Dim3} {k : ℕ} (hk : k < d.size) :
    (d.pos k).x < d.x ∧ (d.pos k).y < d.y ∧ (d.pos k).z < d.z := by
  have hx : 0 < d.x := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h
    simp [Dim3.size, h] at hk
  have hy : 0 < d.y := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h
    simp [Dim3.size, h] at hk
  have hxy : 0 < d.x * d.y := Nat.mul_pos hx hy
  refine ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩
  simp only [Dim3.pos, Dim3.size] at hk ⊢
  exact (Nat.div_lt_iff_lt_mul hxy).mpr (by rw [Nat.mul_comm]; exact hk)

private theorem eval_vec_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) (hSafe : SafeBatchBound sz)
    {cx tx : ℕ} (hcx_lt : cx < L.nctaid.x) (htx_lt : tx < 1024)
    {off : Nat} (env : Var → Option ℤ)
    (hcx : env (.sreg .ctaidX) = some (cx : ℤ))
    (htx : env (.sreg .tidX) = some (tx : ℤ))
    (hlane : env (.sreg .laneid) = some ((tx % 32 : ℕ) : ℤ))
    (hp48 : env (.param 48 .w32) = some (paramInt L 48 .w32))
    (hpoff : env (.param off .w64) = some (paramInt L off .w64)) :
    let idx : ℕ := cx * 992 + (tx / 32) * 31 + tx % 32
    vecGuard.eval env = some (if tx % 32 ≠ 31 ∧ idx < sz.B then 1 else 0) ∧
    (vecAddr off).eval env = some ((paramInt L off .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
  intro idx
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hcx_lt' : cx < (sz.B + 991) / 992 := F.hgx ▸ hcx_lt
  have hB_le : sz.B ≤ 2147483584 := hSafe
  have hidx_lt31 : idx < 2 ^ 31 := by dsimp only [idx]; omega
  have hcx992 : cx * 992 < 2 ^ 32 := by omega
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcx]
  have htx_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hlane_ev : evalInt venv M₀ (.var (.sreg .laneid)) = some ((tx % 32 : ℕ) : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hlane]
  have hp48_ev : evalInt venv M₀ (.var (.param 48 .w32)) = some (sz.B : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp48, F.h48_eq]
  have hpoff_ev : evalInt venv M₀ (.var (.param off .w64)) = some (paramInt L off .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hpoff]
  have hshfl : evalInt venv M₀ shflT1 = some ((tx / 32 : ℕ) : ℤ) := by
    unfold shflT1
    change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) htx_ev]
    congr 1; omega
  have hmul992 : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992)) =
      some ((cx * 992 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 (bas := .s) hcx_ev (evalInt_const venv M₀ 992)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
  have hor : evalInt venv M₀ (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992))
      (.var (.sreg .laneid))) = some ((cx * 992 + tx % 32 : ℕ) : ℤ) := by
    rw [evalInt_or32_b hmul992 hlane_ev (by omega) (by omega) (by omega) (by omega)]
    congr 1; norm_cast
    have h1 : cx * 992 = (cx * 31) * 32 := by omega
    rw [h1]; simp only [Int.toNat_natCast]; exact or_mul32 (by omega)
  have hidx_ev : evalInt venv M₀ idxTerm = some (idx : ℤ) := by
    unfold idxTerm
    rw [evalInt_madLo32 (bas := .s) hshfl (evalInt_const venv M₀ 31) hor]
    have hmod : (((tx / 32 : ℕ) : ℤ) * 31 + ((cx * 992 + tx % 32 : ℕ) : ℤ)) % 2 ^ 32 = (idx : ℤ) := by
      have hEq : ((tx / 32 : ℕ) : ℤ) * 31 + ((cx * 992 + tx % 32 : ℕ) : ℤ) = (idx : ℤ) := by
        dsimp only [idx]; push_cast; omega
      rw [hEq, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
  have hne31 : evalInt venv M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 31)) =
      some (if tx % 32 ≠ 31 then 1 else 0) := by
    rw [evalInt_setp_b hlane_ev (evalInt_const venv M₀ 31)]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have hltB : evalInt venv M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) idxTerm (.var (.param 48 .w32))) =
      some (if idx < sz.B then 1 else 0) := by
    rw [evalInt_setp_s hidx_ev hp48_ev]
    rw [toSigned_eq_self (z := (idx : ℤ)) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (z := (sz.B : ℤ)) (by omega) (by simp [Width.bits]; have := F.hB_lt; omega)]
    simp [Cmp.eval]
  have hand : evalInt venv M₀ (.app2 (.pbin .and)
      (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .laneid)) (.const 31))
      (.app2 (.setp .lt ⟨.s, .w32⟩) idxTerm (.var (.param 48 .w32)))) =
      some (if tx % 32 ≠ 31 ∧ idx < sz.B then 1 else 0) := by
    rw [evalInt_pbin_and hne31 hltB]
    congr 1; by_cases h1 : tx % 32 ≠ 31 <;> by_cases h2 : idx < sz.B <;> simp_all
  have hgd_ev : evalInt venv M₀ vecGuard = some (if tx % 32 ≠ 31 ∧ idx < sz.B then 1 else 0) := by
    unfold vecGuard
    rw [evalInt_pnot (evalInt_pnot hand)]
    congr 1; split_ifs <;> decide
  have hoff_ev : evalInt venv M₀ vecOff = some (((idx : ℤ) * 4) % 2 ^ 64) := by
    unfold vecOff
    rw [evalInt_mulWide_s32 hidx_ev (evalInt_const venv M₀ 4)]
    rw [toSigned_eq_self (z := (idx : ℤ)) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (z := 4) (by decide) (by decide)]
  have haddr_ev : evalInt venv M₀ (vecAddr off) =
      some ((paramInt L off .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
    unfold vecAddr
    rw [evalInt_add64 (bas := .s) hpoff_ev hoff_ev]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  exact ⟨eval_of_evalInt_pure (by rfl) hgd_ev, eval_of_evalInt_pure (by rfl) haddr_ev⟩

/-! ## 5. End-to-End Concrete `SGridStep*` Global Frame & Footprint Soundness -/

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `FlashPrepareScheduler` (`sm100`, `sm100_a9983ac072`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 1024 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hSafe : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafeBatchBound sz)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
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
  have hSafe₀ : SafeBatchBound sz₀ := hSafe sz₀ s₀ i₀ hpre₀
  have hchk := checkFp_eq
  unfold fpRes at hchk
  dsimp only at hchk
  cases hpre_eq : fpExecPrefix (stmtAsyncDsts body) [] [] body with
  | mk rPre rest1 =>
    rcases rest1 with ⟨ts, stop, rest⟩
    rw [hpre_eq] at hchk
    dsimp only at hchk
    cases hst : stop with
    | false => rw [hst] at hchk; simp [checkFp] at hchk
    | true =>
      rw [hst] at hchk
      cases hfp : fpExecStmt (stmtAsyncDsts body) [] rPre [] rest with
      | none => rw [hfp] at hchk; simp [checkFp] at hchk
      | some out =>
        rw [hfp] at hchk
        simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
        obtain ⟨⟨hshfl_chk, hloops_nil⟩, hops_chk⟩ := hchk
        have hts_eq := eq_of_checkShfl hshfl_chk
        subst hts_eq
        let envFn : Fin L.nctaid.size → Fin 1024 → Var → Option ℤ := fun c tid => fun
          | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
          | .sreg .tidX => some (tid.val : ℤ)
          | .sreg .laneid => some ((tid.val % 32 : ℕ) : ℤ)
          | .param 48 .w32 => some (paramInt L 48 .w32)
          | .param 96 .w64 => some (paramInt L 96 .w64)
          | .param 112 .w64 => some (paramInt L 112 .w64)
          | .param 128 .w64 => some (paramInt L 128 .w64)
          | .param 144 .w64 => some (paramInt L 144 .w64)
          | _ => none
        have hmain := sgrid_footprint_of_fpExec_shfl_noPairStraddle
          (body := body) (hints := []) (rPre := rPre) (ts := [.unknown, shflT1]) (stop := true)
          (rest := rest) (out := out) (L := L) (regs := regs) (M₀ := M₀)
          (AW := OutputCellOf L M₀) (AR := fun _ _ => True)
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
          have htx_lt : tx < 1024 := tid.isLt
          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
          have hcta_ntid : (L.cta c.val).ntid = some ⟨1024, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
          have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcx_lt32 : cx < 2 ^ 32 := by
            have := F₀.hgx; have := F₀.hB_lt; omega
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
              · by_cases h48 : off = 48
                · subst h48; simp at hz; subst hz
                  rw [F₀.hload_48] at hv; injection hv with hv; subst hv
                  have h48e := F₀.h48_eq; have hBlt := F₀.hB_lt
                  have hmod : (sz₀.B : ℤ) % (2 ^ 32 : ℤ) = (sz₀.B : ℤ) :=
                    Int.emod_eq_of_lt (by omega) (by omega)
                  refine ⟨by simp [Val.bits?, Width.bits, h48e, hmod],
                    by simp [Val.Fits, Width.bits]; omega⟩
                · simp [h48] at hz
              · by_cases h96 : off = 96
                · subst h96; simp at hz; subst hz
                  rw [F₀.hload_96] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h96_0 F₀.h96_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h96_0, F₀.h96_64⟩⟩
                · by_cases h112 : off = 112
                  · subst h112; simp at hz; subst hz
                    rw [F₀.hload_112] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h112_0 F₀.h112_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h112_0, F₀.h112_64⟩⟩
                  · by_cases h128 : off = 128
                    · subst h128; simp at hz; subst hz
                      rw [F₀.hload_128] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h128_0 F₀.h128_64],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.h128_0, F₀.h128_64⟩⟩
                    · by_cases h144 : off = 144
                      · subst h144; simp at hz; subst hz
                        rw [F₀.hload_144] at hv; injection hv with hv; subst hv
                        refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h144_0 F₀.h144_64],
                          by simp [Val.Fits, Width.bits]; exact ⟨F₀.h144_0, F₀.h144_64⟩⟩
                      · simp [h96, h112, h128, h144] at hz
          }
          refine ⟨hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
          intro op hop
          rcases mem_of_checkOps hops_chk op hop with ⟨site, rfl⟩ | ⟨site, off, hoff, rfl⟩
          · -- Op 0: `tile_count_semaphore` at `param 96 .w64`
            intro _
            refine ⟨by decide, paramInt L 96 .w64, rfl, ?_⟩
            intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.zero_mul, add_zero]
            intro sz' s' i' hpre'
            have F' := extract_concrete_pre hL hpre'
            have htoNat : ((paramInt L 96 .w64).toNat : ℤ) = paramInt L 96 .w64 :=
              Int.toNat_of_nonneg F₀.h96_0
            rw [htoNat]
            exact sem_outputCell F'
          · -- Ops 1–3: `num_m_blocks_ptr` (112), `num_splits_dynamic_ptr` (128), `num_nheads_in_l2_ptr` (144)
            intro hpc
            have hpoff : envFn c tid (.param off .w64) = some (paramInt L off .w64) := by
              rcases hoff with rfl | rfl | rfl <;> rfl
            have ⟨hgd_ev, haddr_ev⟩ :=
              eval_vec_terms (M₀ := M₀) F₀ hSafe₀ hcx_lt htx_lt (envFn c tid)
                rfl rfl rfl rfl hpoff
            set idx : ℕ := cx * 992 + (tx / 32) * 31 + tx % 32
            have hidx_lt : idx < sz₀.B := by
              have h1 := hpc vecGuard (List.Mem.head _)
              rw [hgd_ev] at h1
              by_contra hge
              simp [hge] at h1
            have hcell₀ := vec_outputCell (M₀ := M₀) F₀ hoff hidx_lt
            obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
            have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
            have hbounds := hvm.2 view hview fl hfl e (paramInt L off .w64 + (idx : ℤ) * 4) target .w32 hev htw
            have hbase_lo : 0 ≤ paramInt L off .w64 + (idx : ℤ) * 4 := hbounds.1
            have hbase_hi : paramInt L off .w64 + (idx : ℤ) * 4 < 2 ^ 64 := by
              have := hbounds.2; simp only [Width.bytes] at this; omega
            rw [Int.emod_eq_of_lt hbase_lo hbase_hi] at haddr_ev
            refine ⟨by decide, paramInt L off .w64 + (idx : ℤ) * 4, haddr_ev, ?_⟩
            intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.zero_mul, add_zero]
            intro sz' s' i' hpre'
            have F' := extract_concrete_pre hL hpre'
            have hBeq : sz'.B = sz₀.B := Int.ofNat.inj (F'.h48_eq.symm.trans F₀.h48_eq)
            have htoNat : ((paramInt L off .w64 + (idx : ℤ) * 4).toNat : ℤ) =
                paramInt L off .w64 + (idx : ℤ) * 4 := Int.toNat_of_nonneg hbase_lo
            rw [htoNat]
            exact vec_outputCell F' hoff (hBeq ▸ hidx_lt)
        · -- Prefix `shfl.sync.idx` warp-uniformity: `ts = [.unknown, tidX >> 5]`
          intro c i j hwarp t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · rfl
          · have hi_ev : shflT1.eval (envFn c i) = some ((i.val / 32 : ℕ) : ℤ) := by
              apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
              have hi0 : evalInt (fun v => (envFn c i v).map .int) M₀ (.var (.sreg .tidX)) = some (i.val : ℤ) := by
                simp [evalInt, SymTerm.evalVal, envFn]
              unfold shflT1
              change evalInt (fun v => (envFn c i v).map .int) M₀
                (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
              rw [evalInt_shr32_u (k := 5) (by decide) hi0]
              congr 1; omega
            have hj_ev : shflT1.eval (envFn c j) = some ((j.val / 32 : ℕ) : ℤ) := by
              apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
              have hj0 : evalInt (fun v => (envFn c j v).map .int) M₀ (.var (.sreg .tidX)) = some (j.val : ℤ) := by
                simp [evalInt, SymTerm.evalVal, envFn]
              unfold shflT1
              change evalInt (fun v => (envFn c j v).map .int) M₀
                (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
              rw [evalInt_shr32_u (k := 5) (by decide) hj0]
              congr 1; omega
            rw [hi_ev, hj_ev, hwarp]
        · -- Witness address `2^64 + 16` outside all 64-bit output cells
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

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Concrete
