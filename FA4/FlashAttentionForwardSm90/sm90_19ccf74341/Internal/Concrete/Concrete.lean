import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90.FlashAttentionForwardSm90.sm90.FlashAttentionForwardSm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashAttentionForwardSm90` (`sm90`, `19ccf74341`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecPrefix` + `fpExecStmt` → `sgrid_footprint_of_fpExec_shfl_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`.

Covers:
- 3 warp-uniform prefix `shfl.sync.idx` terms (`[.unknown, tidX >> 5, tidX >> 5]`);
- 2 global `st.global.f32` writes to `mLSE` (sites 1701, 1704);
- 2 4D TMA stores to `mO` (sites 1714, 1716, tensor map offset 512);
- 6 top-level TMA loads + 4 TMA loads inside the KV producer loop (site 149).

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
open kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90
  (FlashAttentionForwardSm90_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttentionForwardSm90` (`sm90`, `19ccf74341`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0"

/-! ## 1. Single-`rfl` Concrete PTX Prefix & Footprint Certificate -/

private def shflT1 : SymTerm :=
  SymTerm.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def warpGt3 : SymTerm :=
  SymTerm.app2 (.setp .gt ⟨.s, .w32⟩) shflT1 (.const 3)

private def t0 : SymTerm := SymTerm.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)
private def t1 : SymTerm := SymTerm.app1 (.cvt false .w32 false .w64 .w64) t0
private def t2 : SymTerm := SymTerm.app1 (.cvt false .w64 false .w32 .w32) t1
private def t3 : SymTerm := SymTerm.app1 (.cvt false .w32 false .w16 .w16) (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 4294967168))
private def t4 : SymTerm := SymTerm.app2 (.ibin .add ⟨.s, .w16⟩) t3 (SymTerm.app2 (.shr ⟨.u, .w16⟩) (SymTerm.app2 (.shr ⟨.s, .w16⟩) t3 (.const 15)) (.const 9))
private def t5 : SymTerm := SymTerm.app2 (.ibin .sub ⟨.s, .w16⟩) t3 (SymTerm.app2 (.ibin .and ⟨.b, .w16⟩) t4 (.const 65408))
private def t6 : SymTerm := SymTerm.app2 (.ibin .and ⟨.b, .w16⟩) (SymTerm.app2 (.shr ⟨.u, .w16⟩) (SymTerm.app1 (.cvt true .w8 true .w16 .w16) t5) (.const 7)) (.const 255)
private def t7 : SymTerm := SymTerm.app2 (.ibin .add ⟨.s, .w16⟩) t5 (SymTerm.app2 (.shr ⟨.u, .w16⟩) t6 (.const 6))
private def t8 : SymTerm := SymTerm.app2 (.shr ⟨.s, .w16⟩) (SymTerm.app1 (.cvt true .w8 true .w16 .w16) t7) (.const 2)
private def t9 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
    (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
      (SymTerm.app2 (.shl ⟨.b, .w32⟩) (SymTerm.app1 (.cvt true .w16 true .w32 .w32) (SymTerm.app2 (.shr ⟨.s, .w16⟩) t4 (.const 7))) (.const 6))
      (SymTerm.app1 (.cvt true .w16 true .w32 .w32) (SymTerm.app2 (.ibin .sub ⟨.s, .w16⟩) t8
        (SymTerm.app2 (.ibin .and ⟨.b, .w16⟩) (SymTerm.app2 (.ibin .add ⟨.s, .w16⟩) t8
          (SymTerm.app2 (.ibin .and ⟨.b, .w16⟩) (SymTerm.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) (.const 7))) (.const 65528)))))
    (SymTerm.app2 (.mulWide ⟨.s, .w16⟩)
      (SymTerm.app2 (.shr ⟨.s, .w16⟩) (SymTerm.app1 (.cvt true .w8 true .w16 .w16)
        (SymTerm.app2 (.ibin .add ⟨.s, .w16⟩) t5 (SymTerm.app2 (.shr ⟨.u, .w16⟩) t6 (.const 3)))) (.const 5))
      (.const 16))
private def t10 : SymTerm := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 0 .w32)) (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t2 t9)
private def t11 : SymTerm := SymTerm.app1 .pnot (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) t10 (.const 1))
private def t36 : SymTerm := SymTerm.app1 .pnot (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) t10 (.const 9))
private def t22 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 64 .w64))
    (SymTerm.app2 (.shl ⟨.b, .w64⟩)
      (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
        (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ)))
          (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))) t1))
        (SymTerm.app1 (.cvt true .w32 true .w64 .w64) t9))
      (.const 2))
private def t37 : SymTerm := SymTerm.app2 (.ibin .add ⟨.b, .w64⟩) t22 (.const 32)

private def hints : List FpLoopHint :=
  [{ site := 149, iterVar := 0, invModified := [] }]

private def checkShfl : List SymTerm → Bool
  | [.unknown, a, b] => symTermEq a shflT1 && symTermEq b shflT1
  | _ => false

private def matchLse1 : SymTmaOp → Bool
  | .memStore _ [g0, _, g2] addr .w32 1 =>
    symTermEq g0 t11 && symTermEq g2 warpGt3 && symTermEq addr t22
  | _ => false

private def matchLse2 : SymTmaOp → Bool
  | .memStore _ [g0, _, g2] addr .w32 1 =>
    symTermEq g0 t36 && symTermEq g2 warpGt3 && symTermEq addr t37
  | _ => false

private def matchStore512 : SymTmaOp → Bool
  | .store _ _ (.const 512) _ _ => true
  | _ => false

private def matchLoad : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkOps : List SymTmaOp → Bool
  | [o0, o1, o2, o3, l0, l1, l2, l3, l4, l5] =>
    matchLse1 o0 && matchLse2 o1 && matchStore512 o2 && matchStore512 o3 &&
    matchLoad l0 && matchLoad l1 && matchLoad l2 && matchLoad l3 && matchLoad l4 && matchLoad l5
  | _ => false

private def checkLoop : SymLoopVC → Bool
  | .mk _ _ _ _ [] _ _ _ bodyOps [] => bodyOps.all matchLoad
  | _ => false

private def checkLoops : List SymLoopVC → Bool
  | [lp] => checkLoop lp
  | _ => false

private def checkFp : List SymTerm × Bool × Option FpExecOut → Bool
  | (ts, true, some out) => checkShfl ts && checkOps out.ops && checkLoops out.loops
  | _ => false

private def fpRes : List SymTerm × Bool × Option FpExecOut :=
  let ad := (stmtAsyncDsts body).eraseDups
  let (rPre, ts, stop, rest) := fpExecPrefix ad [] [] body
  (ts, stop, fpExecStmt ad hints rPre [] rest)

set_option maxHeartbeats 16000000 in
/-- Kernel-verified single-`rfl` prefix + footprint extraction over `body` (`stmt_of% ptx`). -/
private theorem checkFp_eq : checkFp fpRes = true := by
  rfl

private theorem eq_of_checkShfl {ts : List SymTerm} (h : checkShfl ts = true) :
    ts = [.unknown, shflT1, shflT1] := by
  match ts with
  | [.unknown, a, b] =>
    simp only [checkShfl, Bool.and_eq_true] at h
    rw [(symTermEq_iff a shflT1).mp h.1, (symTermEq_iff b shflT1).mp h.2]
  | [] | [_] | [_, _] | [.const _, _, _] | [.var _, _, _] | [.app1 _ _, _, _]
  | [.app2 _ _ _, _, _] | [.app3 _ _ _ _, _, _] | _ :: _ :: _ :: _ :: _ =>
    simp [checkShfl] at h

private theorem eq_of_matchLse1 {op : SymTmaOp} (h : matchLse1 op = true) :
    ∃ site g1, op = .memStore site [t11, g1, warpGt3] t22 .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchLse1] at h
  | memStore site pc addr w cnt =>
    match pc with
    | [g0, g1, g2] =>
      cases w <;> try simp [matchLse1] at h
      by_cases hc1 : cnt = 1
      · subst hc1
        simp only [matchLse1, Bool.and_eq_true] at h
        rw [(symTermEq_iff g0 t11).mp h.1.1, (symTermEq_iff g2 warpGt3).mp h.1.2,
            (symTermEq_iff addr t22).mp h.2]
        exact ⟨site, g1, rfl⟩
      · exfalso; split at h <;> simp_all
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [matchLse1] at h

private theorem eq_of_matchLse2 {op : SymTmaOp} (h : matchLse2 op = true) :
    ∃ site g1, op = .memStore site [t36, g1, warpGt3] t37 .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchLse2] at h
  | memStore site pc addr w cnt =>
    match pc with
    | [g0, g1, g2] =>
      cases w <;> try simp [matchLse2] at h
      by_cases hc1 : cnt = 1
      · subst hc1
        simp only [matchLse2, Bool.and_eq_true] at h
        rw [(symTermEq_iff g0 t36).mp h.1.1, (symTermEq_iff g2 warpGt3).mp h.1.2,
            (symTermEq_iff addr t37).mp h.2]
        exact ⟨site, g1, rfl⟩
      · exfalso; split at h <;> simp_all
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [matchLse2] at h

private theorem eq_of_matchStore512 {op : SymTmaOp} (h : matchStore512 op = true) :
    ∃ site pc cs add, op = .store site pc (.const 512) cs add := by
  cases op with
  | load _ _ _ _ _ | memStore _ _ _ _ _ => simp [matchStore512] at h
  | store site pc tm cs add =>
    cases tm with
    | const c =>
      by_cases hc : c = 512
      · subst hc; exact ⟨site, pc, cs, add, rfl⟩
      · simp [matchStore512, hc] at h
    | _ => simp [matchStore512] at h

private theorem eq_of_matchLoad {op : SymTmaOp} (h : matchLoad op = true) :
    ∃ site pc c cs g4, op = .load site pc (.const c) cs g4 := by
  cases op with
  | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [matchLoad] at h
  | load site pc tm cs g4 =>
    cases tm with
    | const c => exact ⟨site, pc, c, cs, g4, rfl⟩
    | _ => simp [matchLoad] at h

private theorem mem_of_checkOps {ops : List SymTmaOp} (h : checkOps ops = true) :
    ∀ op ∈ ops,
      (∃ site g1, op = .memStore site [t11, g1, warpGt3] t22 .w32 1) ∨
      (∃ site g1, op = .memStore site [t36, g1, warpGt3] t37 .w32 1) ∨
      (∃ site pc cs add, op = .store site pc (.const 512) cs add) ∨
      (∃ site pc c cs g4, op = .load site pc (.const c) cs g4) := by
  match ops with
  | [o0, o1, o2, o3, l0, l1, l2, l3, l4, l5] =>
    simp only [checkOps, Bool.and_eq_true] at h
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (eq_of_matchLse1 h.1.1.1.1.1.1.1.1.1)
    · exact Or.inr (Or.inl (eq_of_matchLse2 h.1.1.1.1.1.1.1.1.2))
    · exact Or.inr (Or.inr (Or.inl (eq_of_matchStore512 h.1.1.1.1.1.1.1.2)))
    · exact Or.inr (Or.inr (Or.inl (eq_of_matchStore512 h.1.1.1.1.1.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.1.1.1.1.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.1.1.1.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.1.1.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.1.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.1.2)))
    · exact Or.inr (Or.inr (Or.inr (eq_of_matchLoad h.2)))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [checkOps] at h

/-! ## 2. Pure-Integer `evalInt` ↔ `SymTerm.eval` Bridge & Bitwise Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

private theorem nat_and_65408 (x : Nat) (hx : x < 65536) : x &&& 65408 = x / 128 * 128 := by
  have h := nat_and_mask_eq x 65408 16 7 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 7 : Nat) = 128 by decide, show (2 ^ (16 - 7) : Nat) = 512 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem nat_and_65528 (x : Nat) (hx : x < 65536) : x &&& 65528 = x / 8 * 8 := by
  have h := nat_and_mask_eq x 65528 16 3 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 3 : Nat) = 8 by decide, show (2 ^ (16 - 3) : Nat) = 8192 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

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

private theorem evalInt_cvt_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss sd : Bool} {st dt : Width} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x)
    (hst : x < 2 ^ (st.bits - 1)) (hdt : x < 2 ^ dt.bits) :
    evalInt env M (.app1 (.cvt ss st sd dt dt) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hst2 : x < 2 ^ st.bits := by
    cases st <;> simp only [Width.bits, Nat.reduceSub] at hst ⊢ <;> omega
  rw [Int.emod_eq_of_lt hx0 hst2]
  cases ss <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Int.emod_eq_of_lt hx0 hdt, Int.emod_eq_of_lt hx0 hdt]
  · rw [toSigned_eq_self hx0 hst, Int.emod_eq_of_lt hx0 hdt, Int.emod_eq_of_lt hx0 hdt]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some (x % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq, Int.emod_emod]
  have hd : ((2 : ℤ) ^ 16) ∣ (2 ^ 32) := ⟨2 ^ 16, by decide⟩
  exact Int.emod_emod_of_dvd x hd

private theorem evalInt_add16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w16⟩) a b) = some ((x + y) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  exact toSigned_add_toSigned_emod .w16 x y

private theorem evalInt_sub16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w16⟩) a b) = some ((x - y) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  exact toSigned_sub_toSigned_emod .w16 x y

private theorem evalInt_and16_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x m : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hm0 : 0 ≤ m) (hml : m < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w16⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hm0 hml]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_shr16_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 16) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.u, .w16⟩) a (.const k)) = some ((x / 2 ^ k) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some]

private theorem evalInt_shr16_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 16) (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) :
    evalInt env M (.app2 (.shr ⟨.s, .w16⟩) a (.const k)) = some (x / 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  rw [toSigned_eq_self hx0 (by simp [Width.bits]; omega)]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hql : x / (2 ^ k : ℤ) < 2 ^ 16 := lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_mulWide_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 15) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      toSigned_eq_self hy0 (by simp [Width.bits]; omega)]
  have h0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hlt : x * y < 2 ^ 32 := by nlinarith
  exact Int.emod_eq_of_lt h0 hlt

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    {P : Prop} [Decidable P] (ha : evalInt env M a = some (if P then 1 else 0)) :
    evalInt env M (.app1 .pnot a) = some (if P then 0 else 1) := by
  rw [evalInt_pnot ha]; congr 1; split_ifs <;> decide

private theorem toSigned_w32_emod_eq_self {z : ℤ} (hlo : -2 ^ 31 ≤ z) (hhi : z < 2 ^ 31) :
    toSigned .w32 (z % 2 ^ 32) = z := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  by_cases h : 0 ≤ z
  · have hm : z % 4294967296 = z := Int.emod_eq_of_lt h (by omega)
    simp only [hm]; split_ifs <;> omega
  · have hm : z % 4294967296 = z + 4294967296 := by
      have := Int.emod_add_mul_ediv z 4294967296
      have hdiv : z / 4294967296 = -1 := by omega
      omega
    simp only [hm]; split_ifs <;> omega

private theorem mod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_mid (a b c m : ℤ) : (a % m + b + c) % m = (a + b + c) % m := by
  rw [Int.add_assoc, mod_add_l, ← Int.add_assoc]

private theorem mod_add_mid_r (a b c m : ℤ) : (a + b % m + c) % m = (a + b + c) % m := by
  rw [Int.add_comm a (b % m), mod_add_mid, Int.add_comm b a]

/-! ## 3. Spec Precondition Extraction & `OutputCellOf` Bridge -/

/-- Every `OutputCell` (`mO` `.w16` or `mLSE` `.w32`) across all valid spec states for `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) w

private theorem h_mQ_s0_str : ((Layout.Expr.var "mQ.shape").get (.lit 0)).toString = "mQ.shape[0]" := rfl
private theorem h_mQ_s1_str : ((Layout.Expr.var "mQ.shape").get (.lit 1)).toString = "mQ.shape[1]" := rfl
private theorem h_mQ_s2_str : ((Layout.Expr.var "mQ.shape").get (.lit 2)).toString = "mQ.shape[2]" := rfl
private theorem h_mQ_s3_str : ((Layout.Expr.var "mQ.shape").get (.lit 3)).toString = "mQ.shape[3]" := rfl
private theorem h_mK_s0_str : ((Layout.Expr.var "mK.shape").get (.lit 0)).toString = "mK.shape[0]" := rfl
private theorem h_mK_s2_str : ((Layout.Expr.var "mK.shape").get (.lit 2)).toString = "mK.shape[2]" := rfl
private theorem h_mV_s0_str : ((Layout.Expr.var "mV.shape").get (.lit 0)).toString = "mV.shape[0]" := rfl
private theorem h_mV_s1_str : ((Layout.Expr.var "mV.shape").get (.lit 1)).toString = "mV.shape[1]" := rfl
private theorem h_mO_s0_str : ((Layout.Expr.var "mO.shape").get (.lit 0)).toString = "mO.shape[0]" := rfl
private theorem h_mO_s1_str : ((Layout.Expr.var "mO.shape").get (.lit 1)).toString = "mO.shape[1]" := rfl
private theorem h_mO_s2_str : ((Layout.Expr.var "mO.shape").get (.lit 2)).toString = "mO.shape[2]" := rfl
private theorem h_mO_s3_str : ((Layout.Expr.var "mO.shape").get (.lit 3)).toString = "mO.shape[3]" := rfl
private theorem h_mO_e0_str : ((Layout.Expr.var "mO.extent").get (.lit 0)).toString = "mO.extent[0]" := rfl
private theorem h_mO_e1_str : ((Layout.Expr.var "mO.extent").get (.lit 1)).toString = "mO.extent[1]" := rfl
private theorem h_mO_e2_str : ((Layout.Expr.var "mO.extent").get (.lit 2)).toString = "mO.extent[2]" := rfl
private theorem h_mO_e3_str : ((Layout.Expr.var "mO.extent").get (.lit 3)).toString = "mO.extent[3]" := rfl
private theorem h_mO_st0_str : ((Layout.Expr.var "mO.stride").get (.lit 0)).toString = "mO.stride[0]" := rfl
private theorem h_mO_st1_str : ((Layout.Expr.var "mO.stride").get (.lit 1)).toString = "mO.stride[1]" := rfl
private theorem h_mO_st2_str : ((Layout.Expr.var "mO.stride").get (.lit 2)).toString = "mO.stride[2]" := rfl
private theorem h_mO_st3_str : ((Layout.Expr.var "mO.stride").get (.lit 3)).toString = "mO.stride[3]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_mQ_s0_val : binding "mQ.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 0 (.int .w32 true)) := rfl
private theorem h_mQ_s1_val : binding "mQ.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 4 (.int .w32 true)) := rfl
private theorem h_mQ_s2_val : binding "mQ.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_mQ_s3_val : binding "mQ.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 12 (.int .w32 true)) := rfl
private theorem h_mK_s0_val : binding "mK.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 0 (.int .w32 true)) := rfl
private theorem h_mK_s2_val : binding "mK.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_mV_s0_val : binding "mV.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 0 (.int .w32 true)) := rfl
private theorem h_mV_s1_val : binding "mV.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 4 (.int .w32 true)) := rfl
private theorem h_mO_s0_val : binding "mO.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 0 (.int .w32 true)) := rfl
private theorem h_mO_s1_val : binding "mO.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 4 (.int .w32 true)) := rfl
private theorem h_mO_s2_val : binding "mO.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 8 (.int .w32 true)) := rfl
private theorem h_mO_s3_val : binding "mO.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 12 (.int .w32 true)) := rfl
private theorem h_mO_e0_val : binding "mO.extent[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 4 (.int .w32 true)) := rfl
private theorem h_mO_e1_val : binding "mO.extent[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 0 (.int .w32 true)) := rfl
private theorem h_mO_e2_val : binding "mO.extent[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 8 (.int .w32 true)) := rfl
private theorem h_mO_e3_val : binding "mO.extent[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 12 (.int .w32 true)) := rfl
private theorem h_mO_st0_val : binding "mO.stride[0]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mO_st1_val : binding "mO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mO_st2_val : binding "mO.stride[2]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mO_st3_val : binding "mO.stride[3]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mLSE_st0_val : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE_st1_val : binding "mLSE.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 24 (.int .w64 true)) := rfl
private theorem h_mLSE_st2_val : binding "mLSE.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 32 (.int .w64 true)) := rfl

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

private def TMap4Facts (L : Launch 𝕜) (off d0 d1 d2 d3 : Nat) : Prop :=
  ∃ (m : TensorMap) (s0 s1 s2 : Nat),
    L.tmaps off = some m ∧ m.elem = .w16 ∧ m.dims = [d0, d1, d2, d3] ∧
    m.base < 2 ^ 64 ∧ m.strides = [s0, s1, s2] ∧
    s0 % 16 = 0 ∧ s1 % 16 = 0 ∧ s2 % 16 = 0

private def LqOf (L : Launch 𝕜) : Nat := (paramInt L 0 .w32).toNat

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid    : L.ntid = some ⟨384, 1, 1⟩
  hLq_pos  : 0 < LqOf L
  hLq_le   : LqOf L ≤ 1048576
  hseq_q   : ∀ b, sz.seqlen_q b = LqOf L
  hB_pos   : 0 < sz.B
  hB_lt    : sz.B < 2 ^ 16
  hHk_pos  : 0 < sz.Hk
  hHk_lt   : sz.Hk < 2 ^ 16
  hG       : sz.G = 1
  hDv      : sz.Dv = 128
  hgx      : L.nctaid.x = (LqOf L + 127) / 128
  hgy      : L.nctaid.y = sz.Hk
  hgz      : L.nctaid.z = sz.B
  hload_0  : MemRead.load L.param 0 .w32 = some (.int (LqOf L : ℤ))
  h0_eq    : paramInt L 0 .w32 = (LqOf L : ℤ)
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hp64_0   : 0 ≤ paramInt L 64 .w64
  hp64_lt  : paramInt L 64 .w64 < 2 ^ 64
  hload_88 : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88  : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hp88_0   : 0 ≤ paramInt L 88 .w64
  hp88_lt  : paramInt L 88 .w64 < 2 ^ 64
  hload_96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96  : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hp96_0   : 0 ≤ paramInt L 96 .w64
  hp96_lt  : paramInt L 96 .w64 < 2 ^ 64
  tmO      : TMap4Facts L 512 128 (LqOf L) sz.Hk sz.B

private theorem extract_tmap4 {L : Launch 𝕜} (hT : TmaMapsFit L) {off d0 d1 d2 d3 : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (helem : some Width.w16 = some m.elem)
    (hext : ([some (d0 : ℤ), some (d1 : ℤ), some (d2 : ℤ), some (d3 : ℤ)] : List (Option ℤ)) =
      m.dims.map (fun x => some (x : ℤ))) :
    TMap4Facts L off d0 d1 d2 d3 := by
  have helem' : m.elem = .w16 := (Option.some.inj helem).symm
  have hdims : m.dims = [d0, d1, d2, d3] := by
    cases hd0 : m.dims with
    | nil => simp [hd0] at hext
    | cons a0 l1 =>
      cases l1 with
      | nil => simp [hd0] at hext
      | cons a1 l2 =>
        cases l2 with
        | nil => simp [hd0] at hext
        | cons a2 l3 =>
          cases l3 with
          | nil => simp [hd0] at hext
          | cons a3 l4 =>
            cases l4 with
            | cons _ _ => simp [hd0] at hext
            | nil =>
              simp only [hd0, List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq,
                Int.ofNat_inj, and_true] at hext
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hext; rfl
  obtain ⟨hwf, hbase, _⟩ := hT off m hm
  obtain ⟨hslen, hsall⟩ := tma_wellFormed_stride_facts hwf
  rw [hdims] at hslen
  cases hms : m.strides with
  | nil => simp [hms] at hslen
  | cons s0 ls1 =>
    cases ls1 with
    | nil => simp [hms] at hslen
    | cons s1 ls2 =>
      cases ls2 with
      | nil => simp [hms] at hslen
      | cons s2 ls3 =>
        cases ls3 with
        | cons _ _ => simp [hms] at hslen
        | nil =>
          have h0 := (hsall s0 (by simp [hms])).1
          have h1 := (hsall s1 (by simp [hms])).1
          have h2 := (hsall s2 (by simp [hms])).1
          exact ⟨m, s0, s1, s2, hm, helem', hdims, hbase, hms, h0, h1, h2⟩

private theorem intAt_of_map_signed {L : Launch 𝕜} {off : Nat} {n : Nat} {c : ExtReal 𝕜}
    (h : Option.map (fun bits => SrcValue.int (𝕜 := 𝕜) (signedBits .w32 bits))
           (MemRead.intAt? L.param off .w32) = some (.int (n : ℤ)) ∨
         ∃ r, Option.map (fun bits => SrcValue.int (𝕜 := 𝕜) (signedBits .w32 bits))
           (MemRead.intAt? L.param off .w32) = some (.real r) ∧ r = c) :
    ∃ a, MemRead.intAt? L.param off .w32 = some a ∧ signedBits .w32 a = (n : ℤ) := by
  cases ha : MemRead.intAt? L.param off .w32 with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.map_some, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and,
      exists_false, or_false] at h
    exact ⟨a, rfl, h⟩

private theorem eval_and_nonzero {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    {v : SrcValue 𝕜} {z : ℤ}
    (h : eval binding params L M (.and a b) = some v) (hv : v.toInt = some z) (hz : z ≠ 0) :
    (∃ va za, eval binding params L M a = some va ∧ va.toInt = some za ∧ za ≠ 0) ∧
    (∃ vb zb, eval binding params L M b = some vb ∧ vb.toInt = some zb ∧ zb ≠ 0) := by
  rw [eval] at h
  cases ha : eval binding params L M a with
  | none => simp [ha] at h
  | some va =>
    cases hza : va.toInt with
    | none => simp [ha, hza] at h
    | some za =>
      by_cases hza0 : za = 0
      · subst hza0
        simp [ha, hza] at h; subst h; simp [SrcValue.toInt] at hv; exact absurd hv.symm hz
      · simp only [ha, hza, Option.bind_eq_bind, Option.bind_some, hza0, ↓reduceIte] at h
        cases hb : eval binding params L M b with
        | none => simp [hb] at h
        | some vb =>
          cases hzb : vb.toInt with
          | none => simp [hb, hzb] at h
          | some zb =>
            simp only [hb, hzb, Option.bind_some, pure, Option.pure_def, Option.some.injEq] at h
            subst h; simp only [SrcValue.toInt, Option.some.injEq] at hv
            by_cases hzb0 : zb = 0
            · subst hzb0; simp at hv; exact absurd hv.symm hz
            · exact ⟨⟨va, za, rfl, hza, hza0⟩, ⟨vb, zb, rfl, hzb, hzb0⟩⟩

private theorem eval_and_same_one {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    (h : SrcValue.Same (eval binding params L M (.and a b)) (some (.int 1))) :
    (∃ va za, eval binding params L M a = some va ∧ va.toInt = some za ∧ za ≠ 0) ∧
    (∃ vb zb, eval binding params L M b = some vb ∧ vb.toInt = some zb ∧ zb ≠ 0) := by
  cases he : eval binding params L M (.and a b) with
  | none => rw [he] at h; cases h
  | some v =>
    rw [he] at h
    cases v with
    | int z =>
      have hz1 : z = 1 := by simpa [SrcValue.Same] using h
      exact eval_and_nonzero he rfl (by omega)
    | pointer _ _ | str _ => cases h
    | real _ =>
      exfalso
      rw [eval] at he
      cases ha : eval binding params L M a with
      | none => simp [ha] at he
      | some va =>
        cases hza : va.toInt with
        | none => simp [ha, hza] at he
        | some za =>
          by_cases h0 : za = 0
          · simp [ha, hza, h0] at he
          · simp only [ha, hza, h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at he
            cases hb : eval binding params L M b with
            | none => simp [hb] at he
            | some vb =>
              cases hzb : vb.toInt <;> simp [hb, hzb] at he

private theorem eval_eq_nonzero {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    {v : SrcValue 𝕜} {z : ℤ}
    (h : eval binding params L M (.eq a b) = some v) (hv : v.toInt = some z) (hz : z ≠ 0) :
    ∃ x, (eval binding params L M a).bind SrcValue.toInt = some x ∧
         (eval binding params L M b).bind SrcValue.toInt = some x := by
  rw [eval, intOp] at h
  cases ha : eval binding params L M a with
  | none => simp [ha] at h
  | some va =>
    cases hza : va.toInt with
    | none => simp [ha, hza] at h
    | some za =>
      cases hb : eval binding params L M b with
      | none => simp [ha, hza, hb] at h
      | some vb =>
        cases hzb : vb.toInt with
        | none => simp [ha, hza, hb, hzb] at h
        | some zb =>
          simp only [ha, hza, hb, hzb, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
            Option.some.injEq] at h
          subst h; simp only [SrcValue.toInt, Option.some.injEq] at hv
          by_cases heq : za = zb
          · exact ⟨za, by simp [ha, hza], by simp [hb, hzb, heq]⟩
          · simp [heq] at hv; exact absurd hv.symm hz

private theorem of_ite_one_zero {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.real x) ∧ x = c) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_bool_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, one_ne_zero] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_not_zero_one {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.real x) ∧ x = c) :
    P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte, not_true_eq_false] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem signedBits_w32_of_lt {n : Nat} (hn : n < 2 ^ 31) :
    signedBits .w32 (n : ℤ) = (n : ℤ) := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have f0  := cuda_param_facts hC (srcName := "mQ.shape[0]") (fp := params[0]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f64 := cuda_param_facts hC (srcName := "mLSE") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f88 := cuda_param_facts hC (srcName := "mLSE.stride[1]") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f96 := cuda_param_facts hC (srcName := "mLSE.stride[2]") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  simp only [params, List.getElem_cons_zero, List.getElem_cons_succ, Width.bits,
    Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f0 f64 f88 f96
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardSm90_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨hSpecPre, hLow⟩
  rcases hSpecPre with ⟨_, _, _, _, _, _, _, hSq_bnd, _⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hLq_in, _, _, _, _, _, _, _, _, _, _,
    hB_in, hHk_in, hG_in, hD_in, hDv_in, _, hQH_in, _, hPos_in, hDim_in, hO_in, hGrid_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s0_str, h_mQ_s1_str, h_mQ_s2_str, h_mQ_s3_str,
    h_mK_s0_str, h_mK_s2_str, h_mV_s1_str,
    h_mQ_s0_val, h_mQ_s1_val, h_mQ_s2_val, h_mQ_s3_val,
    h_mK_s0_val, h_mK_s2_val, h_mV_s1_val, f0.2.1] at hLq_in hB_in hHk_in hD_in hDv_in hDim_in
  obtain ⟨a12, ha12, hB_s⟩ := intAt_of_map_signed hB_in
  obtain ⟨a24, ha24, hHk_s⟩ := intAt_of_map_signed hHk_in
  obtain ⟨a4,  ha4,  hD_s⟩ := intAt_of_map_signed hD_in
  obtain ⟨a36, ha36, hDv_s⟩ := intAt_of_map_signed hDv_in
  have hD_eq : sz.D = 128 := by omega
  have hDv_eq : sz.Dv = 128 := by omega
  have h8_ex : ∃ a8, MemRead.intAt? L.param 8 .w32 = some a8 ∧ signedBits .w32 a8 = sz.Hk := by
    cases ha8 : MemRead.intAt? L.param 8 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24] at hQH_in
    | some a8 =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24, hHk_s] at hQH_in
      exact ⟨a8, rfl, hQH_in⟩
  obtain ⟨a8, ha8, hQ2_s⟩ := h8_ex
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24, hQ2_s, hHk_s] at hG_in
  have hHk_pos : 0 < sz.Hk := by
    by_contra h0; have hHk0 : sz.Hk = 0 := by omega
    rw [hHk0] at hG_in; simp at hG_in
  have hG_eq : sz.G = 1 := by
    have hne : (sz.Hk : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Int.tdiv_self hne, Option.some.injEq, SrcValue.int.injEq,
      reduceCtorEq, false_and, exists_false, or_false] at hG_in
    omega
  have h32_ex : ∃ a32, MemRead.intAt? L.param 32 .w32 = some a32 ∧ 0 < signedBits .w32 a32 ∧
      0 < signedBits .w32 (paramInt L 0 .w32) ∧ 0 < sz.B := by
    cases ha32 : MemRead.intAt? L.param 32 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s0_str, h_mQ_s3_str, h_mV_s0_str, h_mQ_s0_val, h_mQ_s3_val, h_mV_s0_val,
        f0.2.1, ha12, ha32, hB_s] at hPos_in
    | some a32 =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s0_str, h_mQ_s3_str, h_mV_s0_str, h_mQ_s0_val, h_mQ_s3_val, h_mV_s0_val,
        f0.2.1, ha12, ha32, hB_s] at hPos_in
      exact ⟨a32, rfl, by omega, by omega, by omega⟩
  obtain ⟨_, _, _, hQ0_pos, hB_pos⟩ := h32_ex
  let b0 : Fin sz.B := ⟨0, hB_pos⟩
  have hLq0 := hLq_in b0
  have hp0_0 := f0.2.2.1; have hp0_lt := f0.2.2.2
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hLq0 hQ0_pos
  have hp0_eq : paramInt L 0 .w32 = (sz.seqlen_q b0 : ℤ) := by split_ifs at hLq0 <;> omega
  have hLq_eq : LqOf L = sz.seqlen_q b0 := by dsimp [LqOf]; omega
  have hp0_nat : paramInt L 0 .w32 = (LqOf L : ℤ) := by omega
  have hLq_le : LqOf L ≤ 1048576 := by rw [hLq_eq]; exact (hSq_bnd b0).2
  have hLq_pos : 0 < LqOf L := by split_ifs at hQ0_pos <;> omega
  have hseq_q : ∀ b, sz.seqlen_q b = LqOf L := by
    intro b; have hb := hLq_in b
    simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow, hp0_nat] at hb
    split_ifs at hb <;> omega
  have hs0 : signedBits .w32 (paramInt L 0 .w32) = (LqOf L : ℤ) := by
    rw [hp0_nat, signedBits_w32_of_lt (by omega)]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s0_str, h_mQ_s2_str, h_mQ_s3_str, h_mQ_s0_val, h_mQ_s2_val, h_mQ_s3_val,
    f0.2.1, hs0, ha8, hQ2_s, ha12, hB_s] at hGrid_in
  have hgx : L.nctaid.x = (LqOf L + 127) / 128 := by
    have hg1 := hGrid_in.1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hg1; omega
  have hgy : L.nctaid.y = sz.Hk := by have := hGrid_in.2.1; omega
  have hgz : L.nctaid.z = sz.B := by have := hGrid_in.2.2; omega
  have hB_lt : sz.B < 2 ^ 16 := by have := hC.2.2.2.1; omega
  have hHk_lt : sz.Hk < 2 ^ 16 := by have := hC.2.2.1; omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨_, ht_out⟩ := htmaps _ rfl
  dsimp only [FlashAttentionForwardSm90_spec] at ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_out
  rcases ht_out with ⟨hO_map, _⟩
  have hO_hv := hO_map.1 _ rfl
    ⟨b0, ⟨0, by decide⟩, ⟨0, by rw [hseq_q]; exact hLq_pos⟩, ⟨0, by rw [hG_eq]; omega⟩, ⟨0, by omega⟩, ⟨⟩⟩
    "mO" rfl _ 0 (.float .bf16) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
  obtain ⟨mo, hmo_eq, hmo_elem, _, _, hmo_ext⟩ := hO_hv
  have hmo_ext' := hmo_ext _ rfl
  have hO_ex : (∃ a48, MemRead.intAt? L.param 48 .w32 = some a48 ∧ signedBits .w32 a48 = (LqOf L : ℤ)) ∧
      (∃ a52, MemRead.intAt? L.param 52 .w32 = some a52 ∧ signedBits .w32 a52 = 128) ∧
      (∃ a56, MemRead.intAt? L.param 56 .w32 = some a56 ∧ signedBits .w32 a56 = sz.Hk) ∧
      (∃ a60, MemRead.intAt? L.param 60 .w32 = some a60 ∧ signedBits .w32 a60 = sz.B) := by
    have hO_same := hO_in ()
    have habs : Spec.Lowering.absent (𝕜 := 𝕜) true = false := by
      simp [Spec.Lowering.absent, HasSpecEntryType.specEntryType]
    have hsv : (⌞true⌟ : Option (SrcValue 𝕜)) = some (.int 1) := by
      simp [Spec.Lowering.srcValue, HasSpecEntryType.specEntryType, SpecEntryType.type, SpecEntryType.lower]; rfl
    dsimp only [Tolerance.Holds] at hO_same
    change SrcValue.Same (if Spec.Lowering.absent (𝕜 := 𝕜) true = true then none else eval binding params L M₀ _) (⌞true⌟) at hO_same
    rw [habs, hsv] at hO_same
    simp only [Bool.false_eq_true, ↓reduceIte] at hO_same
    obtain ⟨⟨v1, z1, h1, hv1, hz1⟩, ⟨v2, z2, h2, hv2, hz2⟩⟩ := eval_and_same_one hO_same
    obtain ⟨⟨v3, z3, h3, hv3, hz3⟩, ⟨v4, z4, h4, hv4, hz4⟩⟩ := eval_and_nonzero h2 hv2 hz2
    obtain ⟨⟨v5, z5, h5, hv5, hz5⟩, ⟨v6, z6, h6, hv6, hz6⟩⟩ := eval_and_nonzero h4 hv4 hz4
    obtain ⟨_, ⟨v7, z7, h7, hv7, hz7⟩⟩ := eval_and_nonzero h6 hv6 hz6
    obtain ⟨_, ⟨v8, z8, h8, hv8, hz8⟩⟩ := eval_and_nonzero h7 hv7 hz7
    obtain ⟨⟨v9, z9, h9, hv9, hz9⟩, _⟩ := eval_and_nonzero h8 hv8 hz8
    have h9' : eval binding params L M₀
        (Layout.Expr.and (Layout.Expr.eq ((Layout.Expr.var "mO.shape").get (.lit 3))
          ((Layout.Expr.var "mQ.shape").get (.lit 3)))
          (Layout.Expr.ne ((Layout.Expr.var "mO.stride").get (.lit 3)) (.lit 0))) = some v9 := by
      rw [eval] at h9
      have hcu : eval (𝕜 := 𝕜) binding params L M₀ (Layout.Expr.var "mCuSeqlensQ") = some (.int 0) := rfl
      rw [hcu] at h9
      simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ↓reduceIte] at h9
      exact h9
    obtain ⟨⟨v10, z10, h10, hv10, hz10⟩, _⟩ := eval_and_nonzero h9' hv9 hz9
    obtain ⟨x1, hx1a, hx1b⟩ := eval_eq_nonzero h1 hv1 hz1
    obtain ⟨x2, hx2a, hx2b⟩ := eval_eq_nonzero h3 hv3 hz3
    obtain ⟨x3, hx3a, hx3b⟩ := eval_eq_nonzero h5 hv5 hz5
    obtain ⟨x4, hx4a, hx4b⟩ := eval_eq_nonzero h10 hv10 hz10
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s0_str, h_mO_s0_val, h_mQ_s0_str, h_mQ_s0_val, f0.2.1, hs0] at hx1a hx1b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s1_str, h_mO_s1_val, h_mV_s1_str, h_mV_s1_val, ha36, hDv_s, hDv_eq] at hx2a hx2b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s2_str, h_mO_s2_val, h_mQ_s2_str, h_mQ_s2_val, ha8, hQ2_s] at hx3a hx3b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s3_str, h_mO_s3_val, h_mQ_s3_str, h_mQ_s3_val, ha12, hB_s] at hx4a hx4b
    cases ha48 : MemRead.intAt? L.param 48 .w32 <;> simp [ha48, SrcValue.toInt] at hx1a
    cases ha52 : MemRead.intAt? L.param 52 .w32 <;> simp [ha52, SrcValue.toInt] at hx2a
    cases ha56 : MemRead.intAt? L.param 56 .w32 <;> simp [ha56, SrcValue.toInt] at hx3a
    cases ha60 : MemRead.intAt? L.param 60 .w32 <;> simp [ha60, SrcValue.toInt] at hx4a
    exact ⟨⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩⟩
  obtain ⟨⟨a48, ha48, hO0_s⟩, ⟨a52, ha52, hO1_s⟩, ⟨a56, ha56, hO2_s⟩, ⟨a60, ha60, hO3_s⟩⟩ := hO_ex
  have tmO : TMap4Facts L 512 128 (LqOf L) sz.Hk sz.B := by
    lowered_simp [List.map, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_e0_str, h_mO_e1_str, h_mO_e2_str, h_mO_e3_str,
      h_mO_e0_val, h_mO_e1_val, h_mO_e2_val, h_mO_e3_val,
      ha52, hO1_s, ha48, hO0_s, ha56, hO2_s, ha60, hO3_s] at hmo_ext'
    exact extract_tmap4 hT hmo_eq hmo_elem hmo_ext'
  have hload0 := f0.1; rw [hp0_nat] at hload0
  exact ⟨hC.1, hLq_pos, hLq_le, hseq_q, hB_pos, hB_lt, hHk_pos, hHk_lt, hG_eq, hDv_eq,
    hgx, hgy, hgz, hload0, hp0_nat,
    f64.1, f64.2.1, f64.2.2.1, f64.2.2.2,
    f88.1, f88.2.1, f88.2.2.1, f88.2.2.2,
    f96.1, f96.2.1, f96.2.2.1, f96.2.2.2, tmO⟩

private theorem mLSE_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h row : ℕ}
    (hb : b < sz.B) (hh : h < sz.Hk) (hrow : row < LqOf L) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 64 .w64 + ((row : ℤ) * 1 + (h : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionForwardSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨0, by decide⟩, ⟨h, by rw [F.hG]; omega⟩, ⟨row, by rw [F.hseq_q]; exact hrow⟩, ⟨⟩⟩,
    .float .fp32, ?_, rfl⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
    Spec.TensorLayout.of, Spec.Shape.at,
    h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_mLSE_st0_val, h_mLSE_st1_val, h_mLSE_st2_val,
    F.hint_64, F.hint_88, F.hint_96]

private theorem mO_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 512 = some m) (hstr : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {b row h col : ℕ} (hb : b < sz.B) (hrow : row < LqOf L) (hh : h < sz.Hk) (hcol : col < 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base + col * 2 + (row * s0 + h * s1 + b * s2) : ℕ) : ℤ) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionForwardSm90_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨0, by decide⟩, ⟨row, by rw [F.hseq_q]; exact hrow⟩, ⟨h, by rw [F.hG]; omega⟩,
     ⟨col, by rw [F.hDv]; exact hcol⟩, ⟨⟩⟩,
    .float .bf16, ?_, rfl⟩
  have hAddrEq : (m.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) * 1 +
      (h : ℤ) * (s1 / 2 : ℕ) + (b : ℤ) * (s2 / 2 : ℕ)) * 2 =
      ((m.base + col * 2 + (row * s0 + h * s1 + b * s2) : ℕ) : ℤ) := by
    have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
    have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
    have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
    push_cast
    calc (m.base : ℤ) + ((row : ℤ) * ↑(s0 / 2) + (col : ℤ) * 1 + (h : ℤ) * ↑(s1 / 2) + (b : ℤ) * ↑(s2 / 2)) * 2
        = (m.base : ℤ) + (col : ℤ) * 2 + ((row : ℤ) * (↑(s0 / 2) * 2) + (h : ℤ) * (↑(s1 / 2) * 2) + (b : ℤ) * (↑(s2 / 2) * 2)) := by ring
      _ = (m.base : ℤ) + (col : ℤ) * 2 + ((row : ℤ) * (s0 : ℤ) + (h : ℤ) * (s1 : ℤ) + (b : ℤ) * (s2 : ℤ)) := by rw [e0, e1, e2]
  rw [← hAddrEq]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
    Spec.TensorLayout.of, Spec.Shape.at,
    h_mO_st0_str, h_mO_st1_str, h_mO_st2_str, h_mO_st3_str,
    h_mO_st0_val, h_mO_st1_val, h_mO_st2_val, h_mO_st3_val, hm, hstr]

/-! ## 4. Concrete `mLSE` Term Evaluation (`t11`, `t36`, `t22`, `t37`, `warpGt3`) -/

private def lseRow (t : Nat) : Nat :=
  let u := t - 128
  (u / 128) * 64 + ((u % 128) / 32) * 16 + (u % 32) / 4

private theorem lse_addr_mod_eq (p64 row h s88 b s96 : ℤ) :
    (p64 + (row + h * s88 + b * s96) * 4) % 2 ^ 64 =
    (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4) % 2 ^ 64 := by
  have h1 : signedBits .w64 s88 % 2 ^ 64 = s88 % 2 ^ 64 := by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 s88
  have h2 : signedBits .w64 s96 % 2 ^ 64 = s96 % 2 ^ 64 := by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 s96
  have hsub : (2 ^ 64 : ℤ) ∣
      ((p64 + (row + h * s88 + b * s96) * 4) -
       (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4)) := by
    obtain ⟨k1, hk1⟩ : (2 ^ 64 : ℤ) ∣ s88 - signedBits .w64 s88 :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self]; simp)
    obtain ⟨k2, hk2⟩ : (2 ^ 64 : ℤ) ∣ s96 - signedBits .w64 s96 :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self]; simp)
    refine ⟨(h * k1 + b * k2) * 4, ?_⟩
    calc (p64 + (row + h * s88 + b * s96) * 4) -
          (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4)
        = (h * (s88 - signedBits .w64 s88) + b * (s96 - signedBits .w64 s96)) * 4 := by ring
      _ = 2 ^ 64 * ((h * k1 + b * k2) * 4) := by rw [hk1, hk2]; ring
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)

private theorem eval_warpGt3 {M₀ : Mem 𝕜} {tx : ℕ} (htx_lt : tx < 384)
    {env : Var → Option ℤ} (htx : env (.sreg .tidX) = some (tx : ℤ)) :
    warpGt3.eval env = some (if 128 ≤ tx then 1 else 0) := by
  apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have htid : evalInt venv M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hsh : evalInt venv M₀ shflT1 = some ((tx / 32 : ℕ) : ℤ) := by
    unfold shflT1
    change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) htid]; congr 1; omega
  unfold warpGt3
  rw [evalInt_setp_s hsh (evalInt_const venv M₀ 3)]
  rw [toSigned_eq_self (z := ((tx / 32 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (z := 3) (by decide) (by decide)]
  simp only [Cmp.eval, decide_eq_true_eq]
  congr 1; by_cases h : 128 ≤ tx <;> simp [h] <;> omega

private theorem eval_lse_concrete {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {cx cy cz tx : ℕ}
    (hcx_lt : cx < L.nctaid.x) (hcy_lt : cy < L.nctaid.y) (hcz_lt : cz < L.nctaid.z)
    (htx_lt : tx < 384) (htx128 : 128 ≤ tx)
    (env : Var → Option ℤ)
    (hcx : env (.sreg .ctaidX) = some (cx : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cy : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (htx : env (.sreg .tidX) = some (tx : ℤ))
    (hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64))
    (hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64)) :
    let r := lseRow tx
    t11.eval env = some (if cx * 128 + r < LqOf L then 1 else 0) ∧
    t36.eval env = some (if cx * 128 + r + 8 < LqOf L then 1 else 0) ∧
    t22.eval env = some ((paramInt L 64 .w64 + (((cx * 128 + r : ℕ) : ℤ) * 1 +
      (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) % 2 ^ 64) ∧
    t37.eval env = some ((paramInt L 64 .w64 + (((cx * 128 + r + 8 : ℕ) : ℤ) * 1 +
      (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) % 2 ^ 64) := by
  intro r
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hcx_lt' : cx < (LqOf L + 127) / 128 := F.hgx ▸ hcx_lt
  have hcy_lt' : cy < sz.Hk := F.hgy ▸ hcy_lt
  have hcz_lt' : cz < sz.B := F.hgz ▸ hcz_lt
  have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
  set u : ℕ := tx - 128
  have hu_lt : u < 256 := by omega
  have hr_eq : r = (u / 128) * 64 + ((u % 128) / 32) * 16 + (u % 32) / 4 := rfl
  have hr_lt : r < 128 := by omega
  have htid_e : evalInt venv M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_e : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_e : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cy : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_e : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cz : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcz]
  have hp0_e : evalInt venv M₀ (.var (.param 0 .w32)) = some (LqOf L : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp0, F.h0_eq]
  have hp64_e : evalInt venv M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp64]
  have hp88_e : evalInt venv M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp88]
  have hp96_e : evalInt venv M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp96]
  have ht0 : evalInt venv M₀ t0 = some ((cx * 128 : ℕ) : ℤ) := by
    dsimp only [t0]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e]
    congr 1; push_cast; omega
  have ht1 : evalInt venv M₀ t1 = some ((cx * 128 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  have ht2 : evalInt venv M₀ t2 = some ((cx * 128 : ℕ) : ℤ) :=
    evalInt_cvt_nonneg ht1 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht3 : evalInt venv M₀ t3 = some (u : ℤ) := by
    dsimp only [t3]
    have hadd : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 4294967168)) = some (u : ℤ) := by
      rw [evalInt_add32 htid_e (evalInt_const _ _ 4294967168)]
      apply congrArg some
      rw [show (tx : ℤ) + 4294967168 = (u : ℤ) + 2 ^ 32 by omega, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalInt_cvt_u32_u16 hadd]; exact congrArg some (Int.emod_eq_of_lt (by omega) (by omega))
  have ht4 : evalInt venv M₀ t4 = some (u : ℤ) := by
    dsimp only [t4]
    have hs1 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w16⟩) t3 (.const 15)) = some 0 := by
      rw [show (15 : ℤ) = (15 : ℕ) from rfl, evalInt_shr16_s (by decide) ht3 (by omega) (by omega)]; congr 1; omega
    have hs2 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t3 (.const 15)) (.const 9)) = some 0 := by
      rw [show (9 : ℤ) = (9 : ℕ) from rfl, evalInt_shr16_u (by decide) hs1]; rfl
    rw [evalInt_add16 ht3 hs2]; congr 1; omega
  have ht5 : evalInt venv M₀ t5 = some ((u % 128 : ℕ) : ℤ) := by
    dsimp only [t5]
    have ha : evalInt venv M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t4 (.const 65408)) = some ((u / 128 * 128 : ℕ) : ℤ) := by
      rw [evalInt_and16_b ht4 (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (65408 : ℤ).toNat = 65408 by decide, nat_and_65408 u (by omega)]
    rw [evalInt_sub16 ht3 ha]; congr 1; omega
  have ht6 : evalInt venv M₀ t6 = some 0 := by
    dsimp only [t6]
    have hc : evalInt venv M₀ (.app1 (.cvt true .w8 true .w16 .w16) t5) = some ((u % 128 : ℕ) : ℤ) :=
      evalInt_cvt_nonneg ht5 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs : evalInt venv M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app1 (.cvt true .w8 true .w16 .w16) t5) (.const 7)) = some 0 := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr16_u (by decide) hc]; congr 1; omega
    rw [evalInt_and16_b hs (by omega) (by omega) (by omega) (by omega)]; rfl
  have ht7 : evalInt venv M₀ t7 = some ((u % 128 : ℕ) : ℤ) := by
    dsimp only [t7]
    have hs : evalInt venv M₀ (.app2 (.shr ⟨.u, .w16⟩) t6 (.const 6)) = some 0 := by
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr16_u (by decide) ht6]; rfl
    rw [evalInt_add16 ht5 hs]; congr 1; omega
  have ht8 : evalInt venv M₀ t8 = some (((u % 128) / 4 : ℕ) : ℤ) := by
    dsimp only [t8]
    have hc : evalInt venv M₀ (.app1 (.cvt true .w8 true .w16 .w16) t7) = some ((u % 128 : ℕ) : ℤ) :=
      evalInt_cvt_nonneg ht7 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr16_s (by decide) hc (by omega) (by omega)]; norm_cast
  have ht9 : evalInt venv M₀ t9 = some (r : ℤ) := by
    dsimp only [t9]
    have hpA : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app1 (.cvt true .w16 true .w32 .w32)
        (.app2 (.shr ⟨.s, .w16⟩) t4 (.const 7))) (.const 6)) = some (((u / 128) * 64 : ℕ) : ℤ) := by
      have hs : evalInt venv M₀ (.app2 (.shr ⟨.s, .w16⟩) t4 (.const 7)) = some ((u / 128 : ℕ) : ℤ) := by
        rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr16_s (by decide) ht4 (by omega) (by omega)]; norm_cast
      have hc := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hs
        (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hc]; apply congrArg some; push_cast; omega
    have hm8 : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) t8
        (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) t8
          (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) (.const 7))) (.const 65528))) =
        some (((u % 32) / 4 : ℕ) : ℤ) := by
      have hs : evalInt venv M₀ (.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) = some 0 := by
        rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr16_u (by decide) ht8]; congr 1; omega
      have ha1 : evalInt venv M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) (.const 7)) = some 0 := by
        rw [evalInt_and16_b hs (by omega) (by omega) (by omega) (by omega)]; rfl
      have hadd : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) t8
          (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) (.const 7))) =
          some (((u % 128) / 4 : ℕ) : ℤ) := by
        rw [evalInt_add16 ht8 ha1]; apply congrArg some; omega
      have ha2 : evalInt venv M₀ (.app2 (.ibin .and ⟨.b, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) t8
            (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) t8 (.const 5)) (.const 7))) (.const 65528)) =
          some (((u % 128) / 4 / 8 * 8 : ℕ) : ℤ) := by
        rw [evalInt_and16_b hadd (by omega) (by omega) (by omega) (by omega)]
        simp only [Int.toNat_natCast, show (65528 : ℤ).toNat = 65528 by decide, nat_and_65528 ((u % 128) / 4) (by omega)]
      rw [evalInt_sub16 ht8 ha2]; congr 1; omega
    have hpB := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hm8
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hAB := evalInt_add32 (bas := .s) hpA hpB
    rw [show (((u / 128 * 64 : ℕ) : ℤ) + ((u % 32 / 4 : ℕ) : ℤ)) % 2 ^ 32 =
        (((u / 128) * 64 + (u % 32) / 4 : ℕ) : ℤ) by omega] at hAB
    have hs0 := evalInt_shr16_u (k := 3) (by decide) ht6
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl] at hs0
    have ha := evalInt_add16 (bas := .s) ht5 hs0
    rw [show (((u % 128 : ℕ) : ℤ) + (0 / 2 ^ 3) % 2 ^ 16) % 2 ^ 16 = ((u % 128 : ℕ) : ℤ) by omega] at ha
    have hcC := evalInt_cvt_nonneg (ss := true) (st := .w8) (sd := true) (dt := .w16) ha
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs5 := evalInt_shr16_s (k := 5) (by decide) hcC (by omega) (by omega)
    rw [show ((5 : ℕ) : ℤ) = 5 from rfl, show ((u % 128 : ℕ) : ℤ) / 2 ^ 5 = (((u % 128) / 32 : ℕ) : ℤ) by omega] at hs5
    have hpC := evalInt_mulWide_s16 hs5 (evalInt_const _ _ 16) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_add32 hAB hpC]; apply congrArg some; push_cast; omega
  have ht10 : evalInt venv M₀ t10 = some (((LqOf L : ℤ) - ((cx * 128 + r : ℕ) : ℤ)) % 2 ^ 32) := by
    dsimp only [t10]
    have ha : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t2 t9) = some ((cx * 128 + r : ℕ) : ℤ) := by
      rw [evalInt_add32 ht2 ht9]; congr 1; omega
    rw [evalInt_sub32 hp0_e ha]
  have ht10_s : toSigned .w32 (((LqOf L : ℤ) - ((cx * 128 + r : ℕ) : ℤ)) % 2 ^ 32) =
      (LqOf L : ℤ) - ((cx * 128 + r : ℕ) : ℤ) :=
    toSigned_w32_emod_eq_self (by omega) (by omega)
  have ht11 : evalInt venv M₀ t11 = some (if cx * 128 + r < LqOf L then 1 else 0) := by
    dsimp only [t11]
    have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht10 (evalInt_const _ _ 1)
    rw [ht10_s, toSigned_eq_self (z := 1) (by decide) (by decide)] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt
    rw [evalInt_pnot_ite hlt]; congr 1
    by_cases h : cx * 128 + r < LqOf L <;> simp [h] <;> omega
  have ht36 : evalInt venv M₀ t36 = some (if cx * 128 + r + 8 < LqOf L then 1 else 0) := by
    dsimp only [t36]
    have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht10 (evalInt_const _ _ 9)
    rw [ht10_s, toSigned_eq_self (z := 9) (by decide) (by decide)] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt
    rw [evalInt_pnot_ite hlt]; congr 1
    by_cases h : cx * 128 + r + 8 < LqOf L <;> simp [h] <;> omega
  have ht22 : evalInt venv M₀ t22 = some ((paramInt L 64 .w64 + (((cx * 128 + r : ℕ) : ℤ) * 1 +
      (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) % 2 ^ 64) := by
    dsimp only [t22]
    have hcy64 := evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)
    have hcz64 := evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)
    have hm1 := evalInt_madLo64 (bas := .s) hp88_e hcy64 ht1
    have hm2 := evalInt_madLo64 (bas := .s) hp96_e hcz64 hm1
    have ht9_64 := evalInt_cvt_s32_s64_signed ht9 (by omega) (by omega)
    have hsum := evalInt_add64 (bas := .s) hm2 ht9_64
    have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hsum
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hsh
    rw [evalInt_add64 hp64_e hsh]; apply congrArg some
    have hinner : ((paramInt L 96 .w64 * (cz : ℤ) + (paramInt L 88 .w64 * (cy : ℤ) + ((cx * 128 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 + (r : ℤ)) % 2 ^ 64 =
        (((cx * 128 + r : ℕ) : ℤ) + (cy : ℤ) * paramInt L 88 .w64 + (cz : ℤ) * paramInt L 96 .w64) % 2 ^ 64 := by
      simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]; congr 1; push_cast; ring
    rw [hinner, mul_emod_left, mod_add_r, show (2 : ℤ) ^ 2 = 4 from rfl]
    exact lse_addr_mod_eq _ _ _ _ _ _
  have ht37 : evalInt venv M₀ t37 = some ((paramInt L 64 .w64 + (((cx * 128 + r + 8 : ℕ) : ℤ) * 1 +
      (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) % 2 ^ 64) := by
    dsimp only [t37]
    rw [evalInt_add64 ht22 (evalInt_const _ _ 32)]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  exact ⟨eval_of_evalInt_pure (by rfl) ht11, eval_of_evalInt_pure (by rfl) ht36,
         eval_of_evalInt_pure (by rfl) ht22, eval_of_evalInt_pure (by rfl) ht37⟩

/-! ## 5. End-to-End Concrete `SGridStep*` Global Frame & Footprint Soundness -/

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

private theorem load_valid_trivial {env : Var → Option ℤ} {L : Launch 𝕜}
    {AW : Addr → Width → Prop} {site : ℕ} {pc : List SymTerm} {c : ℤ} {cs : List SymTerm} {g4 : Bool} :
    (SymTmaOp.load site pc (.const c) cs g4).Valid env L AW (fun _ _ => True) := by
  intro _
  refine ⟨c, rfl, fun _ _ _ _ _ _ => ?_⟩
  split_ifs <;> intro _ _ _ _ <;> trivial

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `FlashAttentionForwardSm90` (`sm90`, `19ccf74341`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 384 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 384}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hT hSp hpre₀
  have hchk := checkFp_eq
  unfold fpRes at hchk
  dsimp only at hchk
  cases hpre_eq : fpExecPrefix (stmtAsyncDsts body).eraseDups [] [] body with
  | mk rPre rest1 =>
    rcases rest1 with ⟨ts, stop, rest⟩
    rw [hpre_eq] at hchk
    dsimp only at hchk
    cases hst : stop with
    | false => rw [hst] at hchk; simp [checkFp] at hchk
    | true =>
      rw [hst] at hchk
      cases hfp : fpExecStmt (stmtAsyncDsts body).eraseDups hints rPre [] rest with
      | none => rw [hfp] at hchk; simp [checkFp] at hchk
      | some out =>
        rw [hfp] at hchk
        simp only [checkFp, Bool.and_eq_true] at hchk
        obtain ⟨⟨hshfl_chk, hops_chk⟩, hloops_chk⟩ := hchk
        have hts_eq := eq_of_checkShfl hshfl_chk
        subst hts_eq
        let envFn : Fin L.nctaid.size → Fin 384 → Var → Option ℤ := fun c tid => fun
          | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
          | .sreg .ctaidY => some ((L.nctaid.pos c.val).y : ℤ)
          | .sreg .ctaidZ => some ((L.nctaid.pos c.val).z : ℤ)
          | .sreg .tidX => some (tid.val : ℤ)
          | .param 0 .w32 => some (paramInt L 0 .w32)
          | .param 64 .w64 => some (paramInt L 64 .w64)
          | .param 88 .w64 => some (paramInt L 88 .w64)
          | .param 96 .w64 => some (paramInt L 96 .w64)
          | _ => none
        have hmain := sgrid_footprint_of_fpExec_shfl_noPairStraddle_dedup
          (body := body) (hints := hints) (rPre := rPre) (ts := [.unknown, shflT1, shflT1]) (stop := true)
          (rest := rest) (out := out) (L := L) (regs := regs) (M₀ := M₀)
          (AW := OutputCellOf L M₀) (AR := fun _ _ => True)
          (hst ▸ hpre_eq) hfp envFn ?_ ?_ hm8 ?_ hsteps
        · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
          change g.global.rd a = M₀.rd a
          have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w hcell
            have hc := hcell sz₀ s₀ i₀ hpre₀
            have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl hc)
            dsimp only [Addr] at *; omega
          exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
        · intro c tid
          let cx : ℕ := (L.nctaid.pos c.val).x
          let cy : ℕ := (L.nctaid.pos c.val).y
          let cz : ℕ := (L.nctaid.pos c.val).z
          let tx : ℕ := tid.val
          have ⟨hcx_lt, hcy_lt, hcz_lt⟩ := dim3_pos_lt c.isLt
          have htx_lt : tx < 384 := tid.isLt
          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
          have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
          have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcx_lt32 : cx < 2 ^ 32 := by have := F₀.hgx; have := F₀.hLq_le; omega
          have hcy_lt32 : cy < 2 ^ 32 := by have := F₀.hgy; have := F₀.hHk_lt; omega
          have hcz_lt32 : cz < 2 ^ 32 := by have := F₀.hgz; have := F₀.hB_lt; omega
          have hEnvOk : FpEnvOk (L.cta c.val) tid.val (envFn c tid) := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [envFn] at hz
              · subst hz
                simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                  Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htx_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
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
              cases sr <;> simp [envFn, SReg.width] at hw hz
            param := fun off w v hv z hz => by
              rw [hcta_param] at hv
              change MemRead.load L.param off w = some v at hv
              cases w <;> simp [envFn] at hz
              · by_cases h0 : off = 0
                · subst h0; simp at hz; subst hz
                  rw [F₀.hload_0] at hv; injection hv with hv; subst hv
                  have h0e := F₀.h0_eq; have hLq := F₀.hLq_le
                  have hmod : (LqOf L : ℤ) % (2 ^ 32 : ℤ) = (LqOf L : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                  refine ⟨by simp [Val.bits?, Width.bits, h0e, hmod], by simp [Val.Fits, Width.bits]; omega⟩
                · simp [h0] at hz
              · by_cases h64 : off = 64
                · subst h64; simp at hz; subst hz
                  rw [F₀.hload_64] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.hp64_0 F₀.hp64_lt],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.hp64_0, F₀.hp64_lt⟩⟩
                · by_cases h88 : off = 88
                  · subst h88; simp at hz; subst hz
                    rw [F₀.hload_88] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.hp88_0 F₀.hp88_lt],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.hp88_0, F₀.hp88_lt⟩⟩
                  · by_cases h96 : off = 96
                    · subst h96; simp at hz; subst hz
                      rw [F₀.hload_96] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.hp96_0 F₀.hp96_lt],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.hp96_0, F₀.hp96_lt⟩⟩
                    · simp [h64, h88, h96] at hz
          }
          refine ⟨hEnvOk, ?_, ?_⟩
          · -- Top-level ops: 2 `mLSE` memStores, 2 `mO` TMA stores (512), 6 TMA loads
            intro op hop
            rcases mem_of_checkOps hops_chk op hop with
              ⟨site, g1, rfl⟩ | ⟨site, g1, rfl⟩ | ⟨site, pc, cs, add, rfl⟩ | ⟨site, pc, kc, cs, g4, rfl⟩
            · -- `mLSE` row 0 (`t11`, `t22`)
              intro hpc
              have htx128 : 128 ≤ tx := by
                have h2 := hpc warpGt3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                rw [eval_warpGt3 (M₀ := M₀) htx_lt rfl] at h2
                by_contra hlt; simp [hlt] at h2
              have ⟨ht11_ev, _, ht22_ev, _⟩ :=
                eval_lse_concrete (M₀ := M₀) F₀ hcx_lt hcy_lt hcz_lt htx_lt htx128
                  (envFn c tid) rfl rfl rfl rfl rfl rfl rfl rfl
              set row : ℕ := cx * 128 + lseRow tx
              have hrow_lt : row < LqOf L := by
                have h0 := hpc t11 (List.Mem.head _)
                rw [ht11_ev] at h0; by_contra hge; simp [hge] at h0
              let lseAddr : ℤ := paramInt L 64 .w64 + ((row : ℤ) * 1 +
                (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
                (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4
              have hcell₀ := mLSE_outputCell (M₀ := M₀) F₀ (F₀.hgz ▸ hcz_lt) (F₀.hgy ▸ hcy_lt) hrow_lt
              obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hbounds := hvm.2 view hview fl hfl e lseAddr target .w32 hev htw
              have hlo : 0 ≤ lseAddr := hbounds.1
              have hhi : lseAddr < 2 ^ 64 := by have := hbounds.2; simp only [Width.bytes] at this; omega
              rw [Int.emod_eq_of_lt hlo hhi] at ht22_ev
              refine ⟨by decide, lseAddr, ht22_ev, ?_⟩
              intro j hj; obtain rfl : j = 0 := by omega
              simp only [Nat.zero_mul, Nat.add_zero]
              intro sz' s' i' hpre'
              have F' := extract_concrete_pre hL hT hSp hpre'
              rw [Int.toNat_of_nonneg hlo]
              exact mLSE_outputCell F' (F'.hgz ▸ hcz_lt) (F'.hgy ▸ hcy_lt) hrow_lt
            · -- `mLSE` row + 8 (`t36`, `t37`)
              intro hpc
              have htx128 : 128 ≤ tx := by
                have h2 := hpc warpGt3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                rw [eval_warpGt3 (M₀ := M₀) htx_lt rfl] at h2
                by_contra hlt; simp [hlt] at h2
              have ⟨_, ht36_ev, _, ht37_ev⟩ :=
                eval_lse_concrete (M₀ := M₀) F₀ hcx_lt hcy_lt hcz_lt htx_lt htx128
                  (envFn c tid) rfl rfl rfl rfl rfl rfl rfl rfl
              set row : ℕ := cx * 128 + lseRow tx + 8
              have hrow_lt : row < LqOf L := by
                have h0 := hpc t36 (List.Mem.head _)
                rw [ht36_ev] at h0; by_contra hge; simp [hge] at h0
              let lseAddr : ℤ := paramInt L 64 .w64 + ((row : ℤ) * 1 +
                (cy : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
                (cz : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4
              have hcell₀ := mLSE_outputCell (M₀ := M₀) F₀ (F₀.hgz ▸ hcz_lt) (F₀.hgy ▸ hcy_lt) hrow_lt
              obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hbounds := hvm.2 view hview fl hfl e lseAddr target .w32 hev htw
              have hlo : 0 ≤ lseAddr := hbounds.1
              have hhi : lseAddr < 2 ^ 64 := by have := hbounds.2; simp only [Width.bytes] at this; omega
              rw [Int.emod_eq_of_lt hlo hhi] at ht37_ev
              refine ⟨by decide, lseAddr, ht37_ev, ?_⟩
              intro j hj; obtain rfl : j = 0 := by omega
              simp only [Nat.zero_mul, Nat.add_zero]
              intro sz' s' i' hpre'
              have F' := extract_concrete_pre hL hT hSp hpre'
              rw [Int.toNat_of_nonneg hlo]
              exact mLSE_outputCell F' (F'.hgz ▸ hcz_lt) (F'.hgy ▸ hcy_lt) hrow_lt
            · -- `mO` 4D TMA store (`tm = .const 512`)
              intro _
              refine ⟨512, rfl, fun xs _ _ m hm hwf hlen => ?_⟩
              have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
              rw [hcta_tmaps] at hm
              obtain ⟨mo, s0, s1, s2, hmo, helem, hdims, _, hstr, hs0, hs1, hs2⟩ := F₀.tmO
              have hmeq : m = mo := Option.some.inj (hm.symm.trans hmo)
              subst hmeq
              have hboxlen : m.box.length = 4 := by
                unfold TensorMap.wellFormed at hwf
                simp only [Bool.and_eq_true, beq_iff_eq, hdims, List.length_cons, List.length_nil] at hwf
                exact hwf.1.1.1.1.1.1.2
              match hbox : m.box with
              | [b0, b1, b2, b3] =>
                rw [hdims] at hlen
                match xs with
                | [x0, x1, x2, x3] =>
                  refine ⟨by simp [helem, Width.bytes], fun idx _ a hpl => ?_⟩
                  obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha⟩ :=
                    TensorMap.place_fst_eq_4d hdims hstr hbox hpl
                  rw [helem] at ha ⊢
                  simp only [Width.bytes] at ha ⊢
                  have hbase16 := hBase16 512 m hmo
                  refine ⟨fun sz' s' i' hpre' => ?_, ?_⟩
                  · have F' := extract_concrete_pre hL hT hSp hpre'
                    obtain ⟨m', s0', s1', s2', hm', _, hdims', _, hstr', hs0', hs1', hs2'⟩ := F'.tmO
                    have hm_eq : m = m' := Option.some.inj (hmo.symm.trans hm')
                    subst hm_eq
                    have hHk_eq : sz'.Hk = sz₀.Hk := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.1
                    have hB_eq : sz'.B = sz₀.B := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.2.1
                    have hs_eq : s0' = s0 ∧ s1' = s1 ∧ s2' = s2 := by
                      have := hstr'.symm.trans hstr
                      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
                    have ha' : (a : ℤ) = ((m.base +
                        (x0 + (idx % b0 : ℕ)).toNat * 2 +
                        ((x1 + (idx / b0 % b1 : ℕ)).toNat * s0' +
                         (x2 + (idx / b0 / b1 % b2 : ℕ)).toNat * s1' +
                         (x3 + (idx / b0 / b1 / b2 % b3 : ℕ)).toNat * s2') : ℕ) : ℤ) := by
                      rw [ha, hs_eq.1, hs_eq.2.1, hs_eq.2.2]
                    rw [ha']
                    exact mO_outputCell F' hm' hstr' hs0' hs1' hs2'
                      (by rw [hB_eq]; omega) (by omega) (by rw [hHk_eq]; omega) (by omega)
                  · have hm2 : m.base % 2 = 0 :=
                      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 16) (Nat.dvd_of_mod_eq_zero hbase16))
                    have hs0_2 : s0 % 2 = 0 := by omega
                    have hs1_2 : s1 % 2 = 0 := by omega
                    have hs2_2 : s2 % 2 = 0 := by omega
                    rw [ha]; simp [Nat.add_mod, Nat.mul_mod, hm2, hs0_2, hs1_2, hs2_2]
                | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
              | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hbox] at hboxlen
            · -- Top-level TMA loads: trivial under `AR := fun _ _ => True`
              exact load_valid_trivial
          · -- Loop 149: `invModified = []`, `subLoops = []`, all 4 `bodyOps` are TMA loads
            intro vc hvc
            match hls : out.loops with
            | [lp] =>
              rw [hls] at hloops_chk hvc
              simp only [List.mem_singleton] at hvc; subst hvc
              cases vc with
              | mk site iv entryPc entryRegs invMods bodyRegs condTerm bodyExited bodyOps subLoops =>
                cases invMods with
                | cons _ _ => simp [checkLoops, checkLoop] at hloops_chk
                | nil =>
                  cases subLoops with
                  | cons _ _ => simp [checkLoops, checkLoop] at hloops_chk
                  | nil =>
                    simp only [checkLoops, checkLoop, List.all_eq_true] at hloops_chk
                    unfold SymLoopVC.Valid; intro _
                    refine ⟨fun _ => True, trivial, fun _ _ _ h => by simp at h, fun k _ =>
                      ⟨fun op hop => ?_, fun _ h => False.elim (List.not_mem_nil h),
                       fun _ _ => ⟨trivial, fun _ _ _ h => by simp at h⟩⟩⟩
                    obtain ⟨s', pc', c', cs', g4', rfl⟩ := eq_of_matchLoad (hloops_chk op hop)
                    exact load_valid_trivial
            | [] | _ :: _ :: _ => rw [hls] at hloops_chk; simp [checkLoops] at hloops_chk
        · -- Prefix `shfl.sync.idx` warp-uniformity: `ts = [.unknown, tidX >> 5, tidX >> 5]`
          intro c i j hwarp t ht
          have hshfl_eq : shflT1.eval (envFn c i) = shflT1.eval (envFn c j) := by
            have hi_ev : shflT1.eval (envFn c i) = some ((i.val / 32 : ℕ) : ℤ) := by
              apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
              have hi0 : evalInt (fun v => (envFn c i v).map .int) M₀ (.var (.sreg .tidX)) = some (i.val : ℤ) := by
                simp [evalInt, SymTerm.evalVal, envFn]
              unfold shflT1
              change evalInt (fun v => (envFn c i v).map .int) M₀
                (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
              rw [evalInt_shr32_u (k := 5) (by decide) hi0]; congr 1; omega
            have hj_ev : shflT1.eval (envFn c j) = some ((j.val / 32 : ℕ) : ℤ) := by
              apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
              have hj0 : evalInt (fun v => (envFn c j v).map .int) M₀ (.var (.sreg .tidX)) = some (j.val : ℤ) := by
                simp [evalInt, SymTerm.evalVal, envFn]
              unfold shflT1
              change evalInt (fun v => (envFn c j v).map .int) M₀
                (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : Nat) : ℤ))) = _
              rw [evalInt_shr32_u (k := 5) (by decide) hj0]; congr 1; omega
            rw [hi_ev, hj_ev, hwarp]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · rfl
          · exact hshfl_eq
          · exact hshfl_eq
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

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».Concrete
