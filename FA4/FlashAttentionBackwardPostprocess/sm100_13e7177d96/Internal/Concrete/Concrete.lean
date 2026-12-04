import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.FlashAttentionBackwardPostprocess.sm100.FlashAttentionBackwardPostprocess
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashAttentionBackwardPostprocess` (`sm100`, `sm100_13e7177d96`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecStmt` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)`
and `AsyncOpAllowed` (all 16 `st.global.v4.b32` vector stores write 8 consecutive `bf16` `OutputCell`s
inside `mdQ[b, row, h, col..col+7]`).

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
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess
  (FlashAttentionBackwardPostprocess_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttentionBackwardPostprocess` (`sm100`, `sm100_13e7177d96`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate (All 16 Vector Stores) -/

private def t0 : SymTerm :=
  SymTerm.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 4)
private def t1 : SymTerm :=
  SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 52 .w32))
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7))
private def t2 : SymTerm :=
  SymTerm.app2 (.ibin .and ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) (.const 120)
private def colGuard : SymTerm :=
  SymTerm.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) t2 (.var (.param 60 .w32)))
private def rowGuard (r : ℕ) : SymTerm :=
  let rTerm := if r = 0 then t0 else SymTerm.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.const (r : ℤ))
  SymTerm.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) rTerm t1)
private def t5 : SymTerm :=
  SymTerm.app2 (.ibin .or ⟨.b, .w64⟩)
    (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 128))
    (.app1 (.cvt false .w32 false .w64 .w64) t0)
private def t6 : SymTerm :=
  SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
private def t7 : SymTerm :=
  SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))
private def t8 : SymTerm :=
  SymTerm.app1 (.cvt false .w32 false .w64 .w64) t2
private def t9 : SymTerm :=
  SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 64 .w64)) t6
    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) t7 t8)
private def rowAddr (r : ℕ) : SymTerm :=
  let rTerm := if r = 0 then t5 else SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) t5 (.const (r : ℤ))
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 40 .w64))
    (.app2 (.shl ⟨.b, .w64⟩) (.app3 (.madLo ⟨.s, .w64⟩) rTerm (.var (.param 72 .w64)) t9) (.const 1))

private def matchRowOp (k : ℕ) : SymTmaOp → Bool
  | .memStore _ [g1, g2] addr .w32 4 =>
    symTermEq g1 colGuard && symTermEq g2 (rowGuard (k * 8)) && symTermEq addr (rowAddr (k * 8))
  | _ => false

private def checkRowOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 16)
  | k, op :: rest => decide (k < 16) && matchRowOp k op && checkRowOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkRowOps 0 out.ops
  | none => false

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
zero loops, and all 16 global stores (`k = 0..15`, `r = 8*k`) are `st.global.v4.b32` at
`rowAddr (k * 8)` guarded by `[colGuard, rowGuard (k * 8)]`. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

private theorem mem_of_checkRowOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkRowOps k ops = true →
      ∀ op ∈ ops, ∃ j, j < 16 ∧ ∃ site, op = .memStore site [colGuard, rowGuard (j * 8)] (rowAddr (j * 8)) .w32 4 := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkRowOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hk, hm⟩, hrest_chk⟩ := hchk
    rcases List.mem_cons.mp hop' with rfl | hrest
    · cases op' with
      | store _ _ _ _ _ | load _ _ _ _ => simp [matchRowOp] at hm
      | memStore site pc addr w cnt =>
        cases pc with
        | nil => simp [matchRowOp] at hm
        | cons g1 pc1 =>
          cases pc1 with
          | nil => simp [matchRowOp] at hm
          | cons g2 pc2 =>
            cases pc2 with
            | cons _ _ => simp [matchRowOp] at hm
            | nil =>
              cases w <;> try simp [matchRowOp] at hm
              by_cases hc4 : cnt = 4
              · subst hc4
                simp only [matchRowOp, Bool.and_eq_true] at hm
                have hg1 := (symTermEq_iff g1 colGuard).mp hm.1.1
                have hg2 := (symTermEq_iff g2 (rowGuard (k * 8))).mp hm.1.2
                have ha  := (symTermEq_iff addr (rowAddr (k * 8))).mp hm.2
                subst hg1; subst hg2; subst ha
                exact ⟨k, hk, site, rfl⟩
              · exfalso
                split at hm <;> simp_all
    · exact ih hrest_chk op' hrest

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

/-! ## 3. Spec Precondition Extraction & 4-Byte Packed `bf16` `OutputSpanOf` Bridge -/

/-- Every 4-byte `w32` span covered by two consecutive `bf16` (`w16`) `OutputCell`s of `mdQ`. -/
def OutputSpanOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  (∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w16 ∧
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 : ℕ) : ℤ) .w16)

private abbrev p0Name : String :=
  "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0_param_0"
private abbrev p1Name : String :=
  "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0_param_1"

private theorem h_mdQ_sh0_str : ((Layout.Expr.var "mdQ.shape").get (.lit 0)).toString = "mdQ.shape[0]" := rfl
private theorem h_mdQ_sh1_str : ((Layout.Expr.var "mdQ.shape").get (.lit 1)).toString = "mdQ.shape[1]" := rfl
private theorem h_mdQ_sh2_str : ((Layout.Expr.var "mdQ.shape").get (.lit 2)).toString = "mdQ.shape[2]" := rfl
private theorem h_mdQ_sh3_str : ((Layout.Expr.var "mdQ.shape").get (.lit 3)).toString = "mdQ.shape[3]" := rfl
private theorem h_mdQ_st0_str : ((Layout.Expr.var "mdQ.stride").get (.lit 0)).toString = "mdQ.stride[0]" := rfl
private theorem h_mdQ_st1_str : ((Layout.Expr.var "mdQ.stride").get (.lit 1)).toString = "mdQ.stride[1]" := rfl
private theorem h_mdQ_st2_str : ((Layout.Expr.var "mdQ.stride").get (.lit 2)).toString = "mdQ.stride[2]" := rfl
private theorem h_mdQ_st3_str : ((Layout.Expr.var "mdQ.stride").get (.lit 3)).toString = "mdQ.stride[3]" := rfl
private theorem h_mdQ_sh0_val : binding "mdQ.shape[0]" = some (.param p1Name 8 (.int .w32 true)) := rfl
private theorem h_mdQ_sh1_val : binding "mdQ.shape[1]" = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mdQ_sh2_val : binding "mdQ.shape[2]" = some (.param p1Name 16 (.int .w32 true)) := rfl
private theorem h_mdQ_sh3_val : binding "mdQ.shape[3]" = some (.param p1Name 20 (.int .w32 true)) := rfl
private theorem h_mdQ_st0_val : binding "mdQ.stride[0]" = some (.param p1Name 24 (.int .w64 true)) := rfl
private theorem h_mdQ_st1_val : binding "mdQ.stride[1]" = some (.param p1Name 32 (.int .w64 true)) := rfl
private theorem h_mdQ_st2_val : binding "mdQ.stride[2]" = some (.param p1Name 40 (.int .w64 true)) := rfl
private theorem h_mdQ_st3_val : binding "mdQ.stride[3]" = some (.compileTime 1) := rfl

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
  hntid     : L.ntid = some ⟨128, 1, 1⟩
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  h40_0     : 0 ≤ paramInt L 40 .w64
  h40_64    : paramInt L 40 .w64 < 2 ^ 64
  hload_52  : MemRead.load L.param 52 .w32 = some (.int (paramInt L 52 .w32))
  h52_0     : 0 ≤ paramInt L 52 .w32
  h52_32    : paramInt L 52 .w32 < 2 ^ 32
  hload_60  : MemRead.load L.param 60 .w32 = some (.int ((sz.D : ℕ) : ℤ))
  h60_eq    : paramInt L 60 .w32 = (sz.D : ℤ)
  hload_64  : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64   : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  h64_0     : 0 ≤ paramInt L 64 .w64
  h64_64    : paramInt L 64 .w64 < 2 ^ 64
  hload_72  : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  h72_0     : 0 ≤ paramInt L 72 .w64
  h72_64    : paramInt L 72 .w64 < 2 ^ 64
  hload_80  : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80   : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  h80_0     : 0 ≤ paramInt L 80 .w64
  h80_64    : paramInt L 80 .w64 < 2 ^ 64
  hB_lt     : sz.B < 2 ^ 31
  hH_lt     : sz.H < 2 ^ 31
  hD_mod8   : sz.D % 8 = 0
  hD_le     : sz.D ≤ 128
  h_seq     : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = signedBits .w32 (paramInt L 52 .w32)
  h_gx      : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 52 .w32) + 128 - 1).tdiv 128
  h_gy      : L.nctaid.y = sz.H
  h_gz      : L.nctaid.z = sz.B

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  let fp1 : Param := params[1]'(by decide)
  have hfp1 : fp1 ∈ params := List.Mem.tail _ (List.Mem.head _)
  have f40 := cuda_param_facts hC (srcName := "mdQ") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f48 := cuda_param_facts hC (srcName := "mdQ.shape[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f52 := cuda_param_facts hC (srcName := "mdQ.shape[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f56 := cuda_param_facts hC (srcName := "mdQ.shape[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f60 := cuda_param_facts hC (srcName := "mdQ.shape[3]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f64 := cuda_param_facts hC (srcName := "mdQ.stride[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f72 := cuda_param_facts hC (srcName := "mdQ.stride[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f80 := cuda_param_facts hC (srcName := "mdQ.stride[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  simp only [fp1, params, List.getElem_cons_zero, List.getElem_cons_succ, Width.bits,
    Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f40 f48 f52 f56 f60 f64 f72 f80
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, hD8, hDle, _, _, _, hSeq, _, _, _, hB, hH, hD, _, hGrid⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p1Name,
    h_mdQ_sh0_str, h_mdQ_sh1_str, h_mdQ_sh2_str, h_mdQ_sh3_str,
    h_mdQ_sh0_val, h_mdQ_sh1_val, h_mdQ_sh2_val, h_mdQ_sh3_val,
    f48.2.1, f52.2.1, f56.2.1, f60.2.1] at hD8 hDle hSeq hB hH hD hGrid
  simp only [Option.isSome_some, ↓reduceIte] at hD8 hDle hSeq hB hH hD hGrid
  have hD_eq : paramInt L 60 .w32 = (sz.D : ℤ) := (signed32_eq_nat f60.2.2.1 f60.2.2.2 hD.2).1
  have hB_eq : paramInt L 48 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 := signed32_eq_nat f48.2.2.1 f48.2.2.2 hB.2
  have hH_eq : paramInt L 56 .w32 = (sz.H : ℤ) ∧ sz.H < 2 ^ 31 := signed32_eq_nat f56.2.2.1 f56.2.2.2 hH.2
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  have hgy : L.nctaid.y = sz.H := by
    have h1 := (signed32_eq_nat f56.2.2.1 f56.2.2.2 hGy.symm).1
    exact Int.ofNat.inj (h1.symm.trans hH_eq.1)
  have hgz : L.nctaid.z = sz.B := by
    have h1 := (signed32_eq_nat f48.2.2.1 f48.2.2.2 hGz.symm).1
    exact Int.ofNat.inj (h1.symm.trans hB_eq.1)
  have hload_60 := f60.1; rw [hD_eq] at hload_60
  exact ⟨hC.1, f40.1, f40.2.1, f40.2.2.1, f40.2.2.2,
    f52.1, f52.2.2.1, f52.2.2.2, hload_60, hD_eq,
    f64.1, f64.2.1, f64.2.2.1, f64.2.2.2,
    f72.1, f72.2.1, f72.2.2.1, f72.2.2.2,
    f80.1, f80.2.1, f80.2.2.1, f80.2.2.2,
    hB_eq.2, hH_eq.2, by omega, by omega,
    fun b => (hSeq b).2.symm, hGx, hgy, hgz⟩

private theorem pre_seq_facts {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) (b : Fin sz.B) :
    paramInt L 52 .w32 = (sz.seqlen_q b : ℤ) ∧ sz.seqlen_q b < 2 ^ 31 ∧
      L.nctaid.x = (sz.seqlen_q b + 127) / 128 := by
  have hs := F.h_seq b
  have h52_0 := F.h52_0; have h52_32 := F.h52_32
  have hgx := F.h_gx
  rw [← hs] at hgx
  have htdiv : (((sz.seqlen_q b : ℕ) : ℤ) + 128 - 1).tdiv 128 = (((sz.seqlen_q b : ℕ) : ℤ) + 127) / 128 := by
    have : (((sz.seqlen_q b : ℕ) : ℤ) + 128 - 1) = (((sz.seqlen_q b : ℕ) : ℤ) + 127) := by omega
    rw [this, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rw [htdiv] at hgx
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hs
  split_ifs at hs <;> omega

private theorem mdQ_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {eb : ℕ} (heb : eb < sz.B)
    {ei : ℕ} (hei : ei < sz.seqlen_q ⟨eb, heb⟩)
    {eh : ℕ} (heh : eh < sz.H)
    {ed : ℕ} (hed : ed < sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 40 .w64 + ((eb : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (ei : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (eh : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (ed : ℤ)) * 2) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionBackwardPostprocess_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨eb, heb⟩, ⟨ei, hei⟩, ⟨eh, heh⟩, ⟨ed, hed⟩, ()⟩, .float .bf16, ?_, rfl⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p1Name,
    h_mdQ_st0_str, h_mdQ_st1_str, h_mdQ_st2_str, h_mdQ_st3_str,
    h_mdQ_st0_val, h_mdQ_st1_val, h_mdQ_st2_val, h_mdQ_st3_val,
    F.hint_40, F.hint_64, F.hint_72, F.hint_80]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]

private theorem eval_core_and_op {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {cx cy cz tx k : ℕ}
    (hcx : cx < L.nctaid.x) (hcy : cy < L.nctaid.y) (hcz : cz < L.nctaid.z)
    (htx : tx < 128) (hk : k < 16)
    (env : Var → Option ℤ)
    (hEnvTx : env (.sreg .tidX) = some (tx : ℤ))
    (hEnvCx : env (.sreg .ctaidX) = some (cx : ℤ))
    (hEnvCy : env (.sreg .ctaidY) = some (cy : ℤ))
    (hEnvCz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (hEnv40 : env (.param 40 .w64) = some (paramInt L 40 .w64))
    (hEnv52 : env (.param 52 .w32) = some (paramInt L 52 .w32))
    (hEnv60 : env (.param 60 .w32) = some (paramInt L 60 .w32))
    (hEnv64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hEnv72 : env (.param 72 .w64) = some (paramInt L 72 .w64))
    (hEnv80 : env (.param 80 .w64) = some (paramInt L 80 .w64)) :
    have hBpos : cz < sz.B := F.h_gz ▸ hcz
    let S := sz.seqlen_q ⟨cz, hBpos⟩
    let row := cx * 128 + tx / 16 + k * 8
    let col0 := (tx % 16) * 8
    colGuard.eval env = some (if col0 < sz.D then 1 else 0) ∧
    (rowGuard (k * 8)).eval env = some (if row < S then 1 else 0) ∧
    (rowAddr (k * 8)).eval env =
      some ((paramInt L 40 .w64 + ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col0 : ℤ)) * 2) % 2 ^ 64) := by
  intro hBpos S row col0
  let envV : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have ⟨h52_eq, hS_lt, hgx_eq⟩ := pre_seq_facts F ⟨cz, hBpos⟩
  have hcx_lt : cx < (S + 127) / 128 := hgx_eq ▸ hcx
  have hcy_lt : cy < sz.H := F.h_gy ▸ hcy
  have hcx_128_lt : cx * 128 < S := by omega
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hD_le := F.hD_le
  have htid : evalInt envV M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnvTx]
  have hcxE : evalInt envV M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnvCx]
  have hcyE : evalInt envV M₀ (.var (.sreg .ctaidY)) = some (cy : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnvCy]
  have hczE : evalInt envV M₀ (.var (.sreg .ctaidZ)) = some (cz : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnvCz]
  have hp40 : evalInt envV M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv40]
  have hp52 : evalInt envV M₀ (.var (.param 52 .w32)) = some (S : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv52, h52_eq, S]
  have hp60 : evalInt envV M₀ (.var (.param 60 .w32)) = some (sz.D : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv60, F.h60_eq]
  have hp64 : evalInt envV M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv64]
  have hp72 : evalInt envV M₀ (.var (.param 72 .w64)) = some (paramInt L 72 .w64) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv72]
  have hp80 : evalInt envV M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
    simp [evalInt, SymTerm.evalVal, envV, hEnv80]
  have ht0 : evalInt envV M₀ t0 = some ((tx / 16 : ℕ) : ℤ) :=
    (evalInt_shr32_u (k := 4) (by decide) htid).trans (by rw [Option.some.injEq]; omega)
  have hshl7 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) =
      some ((cx * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hcxE
    simp only [Nat.cast_ofNat] at h
    exact h.trans (by rw [Option.some.injEq]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)])
  have ht1 : evalInt envV M₀ t1 = some ((S - cx * 128 : ℕ) : ℤ) := by
    rw [t1, evalInt_sub32 hp52 hshl7, Option.some.injEq]
    have : (S : ℤ) - ((cx * 128 : ℕ) : ℤ) = ((S - cx * 128 : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hshl3 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) = some ((tx * 8 : ℕ) : ℤ) :=
    (evalInt_shl32 (k := 3) (by decide) htid).trans (by rw [Option.some.injEq]; omega)
  have ht2 : evalInt envV M₀ t2 = some ((col0 : ℕ) : ℤ) := by
    rw [t2, evalInt_and32_b hshl3 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    have hand : ∀ n < 128, (n * 8) &&& 120 = (n % 16) * 8 := by decide
    exact_mod_cast hand tx htx
  have hcg : evalInt envV M₀ colGuard = some (if col0 < sz.D then 1 else 0) := by
    rw [colGuard, evalInt_pnot (evalInt_setp_s ht2 hp60),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  have hr_eval : evalInt envV M₀
      (if k * 8 = 0 then t0 else SymTerm.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.const ((k * 8 : ℕ) : ℤ))) =
      some ((tx / 16 + k * 8 : ℕ) : ℤ) := by
    split_ifs with h0
    · rw [h0]; simpa using ht0
    · rw [evalInt_or32_b ht0 (evalInt_const _ _ _) (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      have hor := or_eq_add_of_dvd (a := k * 8) (b := tx / 16) 3 ⟨k, by ring⟩ (by omega)
      rw [Nat.or_comm] at hor
      exact_mod_cast (by omega : (tx / 16 ||| k * 8) = tx / 16 + k * 8)
  have hrg : evalInt envV M₀ (rowGuard (k * 8)) = some (if row < S then 1 else 0) := by
    rw [rowGuard, evalInt_pnot (evalInt_setp_s hr_eval ht1),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  have hmw : evalInt envV M₀ (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 128)) =
      some ((cx * 128 : ℕ) : ℤ) := by
    rw [evalInt_mulWide_u32 hcxE (evalInt_const _ _ 128) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    push_cast; rfl
  have hcvt0 : evalInt envV M₀ (.app1 (.cvt false .w32 false .w64 .w64) t0) = some ((tx / 16 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  have ht5 : evalInt envV M₀ t5 = some ((cx * 128 + tx / 16 : ℕ) : ℤ) := by
    rw [t5, evalInt_or64_b hmw hcvt0 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    have hor := or_eq_add_of_dvd (a := cx * 128) (b := tx / 16) 3 ⟨cx * 16, by ring⟩ (by omega)
    exact_mod_cast hor
  have ht6 : evalInt envV M₀ t6 = some (cz : ℤ) := evalInt_cvt_u32_u64 hczE (by omega) (by omega)
  have ht7 : evalInt envV M₀ t7 = some (cy : ℤ) := evalInt_cvt_u32_u64 hcyE (by omega) (by omega)
  have ht8 : evalInt envV M₀ t8 = some ((col0 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
  have hmad1 := evalInt_madLo64 (bas := .s) hp80 ht7 ht8
  have ht9 : evalInt envV M₀ t9 = some ((paramInt L 64 .w64 * (cz : ℤ) +
      paramInt L 80 .w64 * (cy : ℤ) + (col0 : ℤ)) % 2 ^ 64) := by
    rw [t9, evalInt_madLo64 (bas := .s) hp64 ht6 hmad1, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
  have hrow_a : evalInt envV M₀
      (if k * 8 = 0 then t5 else SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) t5 (.const ((k * 8 : ℕ) : ℤ))) =
      some (row : ℤ) := by
    split_ifs with h0
    · simpa [row, h0] using ht5
    · rw [evalInt_add64 ht5 (evalInt_const _ _ _), Option.some.injEq]
      have : ((cx * 128 + tx / 16 : ℕ) : ℤ) + ((k * 8 : ℕ) : ℤ) = (row : ℤ) := (Nat.cast_add _ _).symm
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmad := evalInt_madLo64 (bas := .s) hrow_a hp72 ht9
  have hshl := evalInt_shl64 (bas := .b) (k := 1) (by decide) hmad
  simp only [Nat.cast_one, Int.pow_one] at hshl
  have hbase : evalInt envV M₀ (rowAddr (k * 8)) =
      some ((paramInt L 40 .w64 + ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col0 : ℤ)) * 2) % 2 ^ 64) := by
    rw [rowAddr, evalInt_add64 hp40 hshl, Option.some.injEq]
    have h1 : (((row : ℤ) * paramInt L 72 .w64 + (paramInt L 64 .w64 * (cz : ℤ) +
        paramInt L 80 .w64 * (cy : ℤ) + (col0 : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64 =
        (((cz : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
        (cy : ℤ) * paramInt L 80 .w64 + (col0 : ℤ)) * 2) % 2 ^ 64 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [Int.mul_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
      congr 1; ring
    have hmod_s : ∀ z : ℤ, signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := fun z => by
      rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z
    have hm : ∀ a b : ℤ, (a * signedBits .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := fun a b => by
      rw [Int.mul_emod, hmod_s, ← Int.mul_emod]
    have hsum : ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col0 : ℤ)) % 2 ^ 64 =
        ((cz : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
        (cy : ℤ) * paramInt L 80 .w64 + (col0 : ℤ)) % 2 ^ 64 := by
      conv_lhs =>
        rw [Int.add_emod (_ + _ + _) (col0 : ℤ),
            Int.add_emod (_ + _) ((cy : ℤ) * _),
            Int.add_emod ((cz : ℤ) * _) ((row : ℤ) * _),
            hm, hm, hm,
            ← Int.add_emod ((cz : ℤ) * _) ((row : ℤ) * _),
            ← Int.add_emod (_ + _) ((cy : ℤ) * _),
            ← Int.add_emod (_ + _ + _) (col0 : ℤ)]
    rw [Int.add_emod, h1, Int.emod_emod, ← Int.add_emod]
    rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]
  have hp_cg : isPureInt colGuard = true := rfl
  have hp_rg : isPureInt (rowGuard (k * 8)) = true := by
    unfold rowGuard; split_ifs <;> rfl
  have hp_ra : isPureInt (rowAddr (k * 8)) = true := by
    unfold rowAddr; split_ifs <;> rfl
  exact ⟨eval_of_evalInt_pure hp_cg hcg, eval_of_evalInt_pure hp_rg hrg, eval_of_evalInt_pure hp_ra hbase⟩

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `FlashAttentionBackwardPostprocess` (`sm100`, `sm100_13e7177d96`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 128}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputSpanOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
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
    have hmain := sgrid_footprint_of_fpExec_noPairStraddle
      (body := body) (hints := []) (out := out)
      (L := L) (regs := regs) (M₀ := M₀)
      (AW := OutputSpanOf L M₀) (AR := fun _ _ => True)
      hfp ?_ hm8 ?_ hsteps
    · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
      change g.global.rd a = M₀.rd a
      have hfar_aw : ∀ b w, OutputSpanOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
        intro b w ⟨hw32, hcells⟩
        subst hw32
        obtain ⟨hc0, hc2⟩ := hcells sz₀ s₀ i₀ hpre₀
        have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl hc0)
        have h2 := hfar_mem sz₀ s₀ i₀ hpre₀ ((b + 2 : ℕ) : ℤ) .w16 (Or.inl hc2)
        simp only [Width.bytes] at h0 h2 ⊢
        dsimp only [Addr] at *
        omega
      exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
    · intro c tid
      let cx : ℕ := (L.nctaid.pos c.val).x
      let cy : ℕ := (L.nctaid.pos c.val).y
      let cz : ℕ := (L.nctaid.pos c.val).z
      let tx : ℕ := tid.val
      have ⟨hcx_lt, hcy_lt, hcz_lt⟩ := dim3_pos_lt c.isLt
      have htx_lt : tx < 128 := tid.isLt
      have hBpos : cz < sz₀.B := F₀.h_gz ▸ hcz_lt
      have ⟨_, hS_lt, hgx_eq⟩ := pre_seq_facts F₀ ⟨cz, hBpos⟩
      let env : Var → Option ℤ := fun
        | .sreg .ctaidX => some (cx : ℤ)
        | .sreg .ctaidY => some (cy : ℤ)
        | .sreg .ctaidZ => some (cz : ℤ)
        | .sreg .tidX => some (tx : ℤ)
        | .param 40 .w64 => some (paramInt L 40 .w64)
        | .param 52 .w32 => some (paramInt L 52 .w32)
        | .param 60 .w32 => some (paramInt L 60 .w32)
        | .param 64 .w64 => some (paramInt L 64 .w64)
        | .param 72 .w64 => some (paramInt L 72 .w64)
        | .param 80 .w64 => some (paramInt L 80 .w64)
        | _ => none
      have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
      have hcta_ntid : (L.cta c.val).ntid = some ⟨128, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
      have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hEnvOk : FpEnvOk (L.cta c.val) tid.val env := {
        noInit := fun _ _ => rfl
        sreg32 := fun sr _ v hv z hz => by
          have hB_lt := F₀.hB_lt; have hH_lt := F₀.hH_lt
          have hgy := F₀.h_gy; have hgz := F₀.h_gz
          cases sr <;> simp [env] at hz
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
            simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
              Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
            subst hv; exact ⟨rfl, by omega⟩
          · subst hz
            simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
              Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
            subst hv; exact ⟨rfl, by omega⟩
        sreg64 := fun sr hw _ _ _ hz => by
          cases sr <;> simp [env, SReg.width] at hw hz
        param := fun off w v hv z hz => by
          rw [hcta_param] at hv
          change MemRead.load L.param off w = some v at hv
          cases w <;> simp [env] at hz
          · by_cases h52 : off = 52
            · subst h52; simp at hz; subst hz
              rw [F₀.hload_52] at hv; injection hv with hv; subst hv
              have h0 := F₀.h52_0; have hlt := F₀.h52_32
              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt h0 hlt],
                by simp [Val.Fits, Width.bits]; exact ⟨h0, hlt⟩⟩
            · by_cases h60 : off = 60
              · subst h60; simp at hz; subst hz
                rw [F₀.hload_60] at hv; injection hv with hv; subst hv
                have hD := F₀.hD_le; have h60e := F₀.h60_eq
                have hmod : ((sz₀.D : ℕ) : ℤ) % (2 ^ 32 : ℤ) = ((sz₀.D : ℕ) : ℤ) :=
                  Int.emod_eq_of_lt (by omega) (by omega)
                refine ⟨by simp [Val.bits?, Width.bits, h60e, hmod],
                  by simp [Val.Fits, Width.bits]; omega⟩
              · simp [h52, h60] at hz
          · by_cases h40 : off = 40
            · subst h40; simp at hz; subst hz
              rw [F₀.hload_40] at hv; injection hv with hv; subst hv
              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h40_0 F₀.h40_64],
                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h40_0, F₀.h40_64⟩⟩
            · by_cases h64 : off = 64
              · subst h64; simp at hz; subst hz
                rw [F₀.hload_64] at hv; injection hv with hv; subst hv
                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h64_0 F₀.h64_64],
                  by simp [Val.Fits, Width.bits]; exact ⟨F₀.h64_0, F₀.h64_64⟩⟩
              · by_cases h72 : off = 72
                · subst h72; simp at hz; subst hz
                  rw [F₀.hload_72] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h72_0 F₀.h72_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h72_0, F₀.h72_64⟩⟩
                · by_cases h80 : off = 80
                  · subst h80; simp at hz; subst hz
                    rw [F₀.hload_80] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h80_0 F₀.h80_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h80_0, F₀.h80_64⟩⟩
                  · simp [h40, h64, h72, h80] at hz
      }
      refine ⟨env, hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
      intro op hop
      obtain ⟨k, hk, site, rfl⟩ := mem_of_checkRowOps hops_chk op hop
      intro hpc
      have ⟨hcg_ev, hrg_ev, hra_ev⟩ :=
        eval_core_and_op (M₀ := M₀) F₀ hcx_lt hcy_lt hcz_lt htx_lt hk env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hcol_lt : (tx % 16) * 8 < sz₀.D := by
        have h1 := hpc colGuard (List.Mem.head _)
        rw [hcg_ev] at h1; by_contra hge; simp [hge] at h1
      have hrow_lt : cx * 128 + tx / 16 + k * 8 < sz₀.seqlen_q ⟨cz, hBpos⟩ := by
        have h2 := hpc (rowGuard (k * 8)) (List.Mem.tail _ (List.Mem.head _))
        rw [hrg_ev] at h2; by_contra hge; simp at h2; exact hge h2
      let row := cx * 128 + tx / 16 + k * 8
      let col0 := (tx % 16) * 8
      let baseAddr : ℤ := paramInt L 40 .w64 + ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col0 : ℤ)) * 2
      have hcell0 := mdQ_outputCell (M₀ := M₀) F₀ hBpos hrow_lt (F₀.h_gy ▸ hcy_lt) hcol_lt
      obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell0
      have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
      have hbounds := hvm.2 view hview fl hfl e baseAddr target .w16 hev htw
      have hbase_lo : 0 ≤ baseAddr := hbounds.1
      have hbase_hi : baseAddr < 2 ^ 64 := by have := hbounds.2; simp only [Width.bytes] at this; omega
      have hbase_mod : baseAddr % 2 ^ 64 = baseAddr := Int.emod_eq_of_lt hbase_lo hbase_hi
      rw [hbase_mod] at hra_ev
      refine ⟨by decide, baseAddr, hra_ev, ?_⟩
      intro j hj
      refine ⟨rfl, fun sz' s' i' hpre' => ?_⟩
      have F' := extract_concrete_pre hL hpre'
      have hBeq : sz'.B = sz₀.B := F'.h_gz.symm.trans F₀.h_gz
      have hHeq : sz'.H = sz₀.H := F'.h_gy.symm.trans F₀.h_gy
      have hDeq : sz'.D = sz₀.D := Int.ofNat.inj (F'.h60_eq.symm.trans F₀.h60_eq)
      have hBpos' : cz < sz'.B := hBeq ▸ hBpos
      have hSeqEq : sz'.seqlen_q ⟨cz, hBpos'⟩ = sz₀.seqlen_q ⟨cz, hBpos⟩ := by
        have h1 := (pre_seq_facts F' ⟨cz, hBpos'⟩).1
        have h2 := (pre_seq_facts F₀ ⟨cz, hBpos⟩).1
        exact Int.ofNat.inj (h1.symm.trans h2)
      have hD8 := F₀.hD_mod8
      have hcol_j0 : col0 + 2 * j < sz'.D := by omega
      have hcol_j1 : col0 + 2 * j + 1 < sz'.D := by omega
      have htoNat : (baseAddr.toNat : ℤ) = baseAddr := Int.toNat_of_nonneg hbase_lo
      have haddr_j0 : ((baseAddr.toNat + j * Width.w32.bytes : ℕ) : ℤ) =
          paramInt L 40 .w64 + ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
            (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
            (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + ((col0 + 2 * j : ℕ) : ℤ)) * 2 := by
        simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [baseAddr]; ring
      have haddr_j1 : ((baseAddr.toNat + j * Width.w32.bytes + 2 : ℕ) : ℤ) =
          paramInt L 40 .w64 + ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
            (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
            (cy : ℤ) * signedBits .w64 (paramInt L 80 .w64) + ((col0 + 2 * j + 1 : ℕ) : ℤ)) * 2 := by
        simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [baseAddr]; ring
      rw [haddr_j0, haddr_j1]
      exact ⟨mdQ_outputCell F' hBpos' (hSeqEq ▸ hrow_lt) (hHeq ▸ F₀.h_gy ▸ hcy_lt) hcol_j0,
             mdQ_outputCell F' hBpos' (hSeqEq ▸ hrow_lt) (hHeq ▸ F₀.h_gy ▸ hcy_lt) hcol_j1⟩
    · refine ⟨2 ^ 64 + 16, ?_, ?_⟩
      · intro b w ⟨hw32, hcells⟩
        subst hw32
        obtain ⟨_, hc2⟩ := hcells sz₀ s₀ i₀ hpre₀
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc2
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hlt := hvm.2 view hview fl hfl e ((b + 2 : ℕ) : ℤ) target .w16 hev htw
        left
        have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
          have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
        exact Nat.le_trans hle (by decide)
      · intro b w d ⟨hw32, hcells⟩ _ _ _
        subst hw32
        obtain ⟨_, hc2⟩ := hcells sz₀ s₀ i₀ hpre₀
        obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc2
        have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
        have hlt := hvm.2 view hview fl hfl e ((b + 2 : ℕ) : ℤ) target .w16 hev htw
        have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
          have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
        exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Concrete
