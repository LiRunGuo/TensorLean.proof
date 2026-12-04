import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm90.flash_bwd_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_bwd_dot_do_o_kernel` (`0fe11858d3`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `flash::flash_bwd_dot_do_o_kernel<Clear_dQaccum=false>` (`kHeadDim=128, kBlockM=64, bf16, sm90`)
directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for fixed-length (non-varlen) launches (`params.cu_seqlens_q = 0`) where the 32-bit `dsoftmax_sum`
element index does not wrap (`B * H * seqlen_q_rounded < 2^31`). Uses `fpExecStmtA` to prune the
unreachable varlen `ld.global` branches cleanly.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN5flash25flash_bwd_dot_do_o_kernelILb0E23Flash_bwd_kernel_traitsILi128ELi64ELi64ELi8ELi4ELi2ELi2ELb1ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi64ELi8ES3_EEEEvNS_16Flash_bwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_dot_do_o_kernel_spec flash_bwd_dot_do_o_kernel_In)

namespace FA_2.flash_bwd_dot_do_o_kernel.«0fe11858d3».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtA` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash25flash_bwd_dot_do_o_kernelILb0E23Flash_bwd_kernel_traitsILi128ELi64ELi64ELi8ELi4ELi2ELi2ELb1ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi64ELi8ES3_EEEEvNS_16Flash_bwd_paramsE"

private def tCuEq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)

private def tUnpadEq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩)
    (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8)))
    (.const 0)

private def tTrueBranch : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩)
    (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 96 .w32)) (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ)))
    (.var (.param 196 .w32))

private def tFalseBranch : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7))
      (.var (.param 212 .w32)))
    (.var (.sreg .ctaidZ))
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY)))
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 7)))

private def tRowBase : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app3 .selp tUnpadEq0 tTrueBranch tFalseBranch)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6))

private def addr0 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 624 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64)
          (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 3)))
        (.app1 (.cvt true .w32 true .w64 .w64) tRowBase))
      (.const 2))

private def addr1 : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) addr0 (.const 128)

private def fixedAssumes : List (SymTerm × Bool) :=
  [(tCuEq0, true)]

private def checkFp : Option FpExecOut → Bool
  | some out =>
    out.loops.isEmpty &&
    match out.ops with
    | [.memStore _ _ a0 .w32 1, .memStore _ _ a1 .w32 1] =>
      symTermEq a0 addr0 && symTermEq a1 addr1
    | _ => false
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body) = true := by rfl

private theorem fpExec_spec :
    ∃ out, fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops, ∃ s < 2, ∃ site pc,
        op = .memStore site pc (if s = 0 then addr0 else addr1) .w32 1 := by
  have h := checkFp_eq
  cases hf : fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body with
  | none => rw [hf] at h; cases h
  | some out =>
    rw [hf] at h
    simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨out, rfl, h.1, ?_⟩
    rcases hops : out.ops with _ | ⟨op0, _ | ⟨op1, _ | ⟨op2, rest⟩⟩⟩
    · rw [hops] at h; simp at h
    · rw [hops] at h; simp at h
    · rw [hops] at h
      cases op0 with
      | memStore s0 pc0 a0 w0 c0 =>
        cases w0 <;> try simp at h
        cases c0 with
        | zero => simp at h
        | succ c0' =>
          cases c0' with
          | succ _ => simp at h
          | zero =>
            cases op1 with
            | memStore s1 pc1 a1 w1 c1 =>
              cases w1 <;> try simp at h
              cases c1 with
              | zero => simp at h
              | succ c1' =>
                cases c1' with
                | succ _ => simp at h
                | zero =>
                  simp only [Bool.and_eq_true] at h
                  have ha0 := (symTermEq_iff a0 addr0).mp h.2.1
                  have ha1 := (symTermEq_iff a1 addr1).mp h.2.2
                  subst ha0 ha1
                  intro op hop
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                  rcases hop with rfl | rfl
                  · exact ⟨0, by decide, s0, pc0, rfl⟩
                  · exact ⟨1, by decide, s1, pc1, rfl⟩
            | load _ _ _ _ _ | store _ _ _ _ _ => simp at h
      | load _ _ _ _ _ | store _ _ _ _ _ => simp at h
    · rw [hops] at h; simp at h

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 2. Pure `SymTerm` Evaluation Helpers -/

private theorem evalVal_eq_map_int_eval {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureInt t = true →
      t.evalVal (fun v => (env v).map .int) M₀ = (t.eval env).map .int
  | .const _, _ => rfl
  | .var _, _ => rfl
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
    | selp =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq]
        split_ifs <;> rfl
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

private theorem eval_of_evalInt {env : Var → Option ℤ} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map .int) M t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases ht : t.eval env with
  | none => rw [ht] at hv; cases hv
  | some w => rw [ht] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

private theorem evalInt_var {env : Var → Option ℤ} {M : Mem 𝕜} {v : Var} {z : ℤ}
    (h : env v = some z) :
    evalInt (fun x => (env x).map .int) M (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem evalInt_add32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some (x + y) := by
  rw [evalInt_add32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_mulLo32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (hhi : x * y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt_mulLo32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_madLo32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (hhi : x * y + z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some (x * y + z) := by
  have hva := evalVal_of_evalInt ha
  have hvb := evalVal_of_evalInt hb
  have hvc := evalVal_of_evalInt hc
  have hfv : Fn3.evalVal (𝕜 := 𝕜) (.madLo ⟨.s, .w32⟩) (.int x) (.int y) (.int z) =
      some (.int ((x * y + z) % 2 ^ 32)) := rfl
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, hva, hvb, hvc, Option.bind_some, hfv]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_shl32_ex {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M a = some x) (hk : k < 32) (h0 : 0 ≤ x) (hhi : x * 2 ^ k < 2 ^ 31) :
    evalInt env M (.app2 (.shl ⟨.b, .w32⟩) a (.const (k : ℤ))) = some (x * 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]
  exact Int.emod_eq_of_lt (mul_nonneg h0 (by positivity)) (by omega)

private theorem evalInt_shr_u32_3 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {t : ℕ}
    (ha : evalInt env M a = some (t : ℤ)) (ht : t < 256) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const 3)) = some ((t / 8 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]
  change (t : ℤ) / 8 % 2 ^ 32 = ((t / 8 : ℕ) : ℤ)
  omega

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hhi : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  have hx64 : x < 2 ^ 64 := lt_trans hhi (by decide)
  rw [Int.emod_eq_of_lt h0 hhi, Int.emod_eq_of_lt h0 hx64, Int.emod_eq_of_lt h0 hx64]

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hhi : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    ne_eq, not_true_eq_false, and_false, Width.bits, Option.map_some, Option.some.injEq]
  have hx32 : x < 2 ^ 32 := by omega
  have hx64 : x < 2 ^ 64 := lt_trans hx32 (by decide)
  have hts : toSigned .w32 (x % 2 ^ 32) = x := by
    rw [Int.emod_eq_of_lt h0 hx32]
    dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [hts, Int.emod_eq_of_lt h0 hx64, Int.emod_eq_of_lt h0 hx64]

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  cases bas with
  | s =>
    have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
      intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
    show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
    rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]
  | u | b | f => rfl

private theorem evalInt_shl64_2 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hhi : x * 4 < 2 ^ 64) :
    evalInt env M (.app2 (.shl ⟨.b, .w64⟩) a (.const 2)) = some (x * 4) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  change (x * 4) % 2 ^ 64 = x * 4
  exact Int.emod_eq_of_lt (by omega) hhi

private theorem evalInt_setp_s64_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_unpad_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) a) (.const 0)) =
      some 1 := by
  have hcvt : evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some 0 := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      false_and, Width.bits, Option.map_some, Option.some.injEq]
    decide
  have hvc := evalVal_of_evalInt hcvt
  have hfv : Fn2.evalVal (𝕜 := 𝕜) env M (.setp .eq ⟨.s, .w16⟩) (.int 0) (.int 0) = some (.int 1) := by
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, toSigned, Width.bits]
  change (match (SymTerm.evalVal env M (.app1 (.cvt false .w8 false .w16 .w16) a)).bind
      (fun x => Fn2.evalVal env M (.setp .eq ⟨.s, .w16⟩) x (.int 0)) with
    | some (.int z) => some z | _ => none) = some 1
  rw [hvc]; simp only [Option.bind_some, hfv]

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {x : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some x) :
    evalInt env M (.app3 .selp c a b) = some x := by
  have hvc := evalVal_of_evalInt hc
  have hva := evalVal_of_evalInt ha
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, hvc, Option.bind_some, ↓reduceIte, hva]

/-! ## 3. Launch Precondition Extraction & `OutputBufferCell` Bridge -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hclear_f : sz.clear = false
  hgx      : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hgy      : L.nctaid.y = sz.B
  hgz      : L.nctaid.z = sz.H
  hB_eq    : paramInt L 176 .w32 = (sz.B : ℤ)
  hH_eq    : paramInt L 96 .w32 = (sz.H : ℤ)
  hB_lt    : (sz.B : ℤ) < 2 ^ 31
  hH_lt    : (sz.H : ℤ) < 2 ^ 31
  hlq_pos  : 0 ≤ paramInt L 180 .w32
  hlq_lt   : paramInt L 180 .w32 < 2 ^ 31
  hrnd_eq  : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128
  hrnd_lt  : paramInt L 196 .w32 < 2 ^ 31
  hunpad_0 : paramInt L 464 .w8 = 0
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hload_224 : MemRead.load L.param 224 .w64 = some (.int 0)
  hload_464 : MemRead.load L.param 464 .w8 = some (.int 0)
  hload_624 : MemRead.load L.param 624 .w64 = some (.int (paramInt L 624 .w64))

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hbind (params[0]'(by decide)) (List.Mem.head _) rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hpw
    have hoff : (params[0]'(by decide)).offset + off = off := Nat.zero_add off
    rw [hoff] at hc
    have hld : MemRead.load L.param off w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by
      simp [MemRead.intAt?, hld]
    have hz : paramInt L off w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hz]
    exact ⟨hld, hint, h0, hlt⟩

set_option maxHeartbeats 2000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hxpos : 0 < L.nctaid.x)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp96  := cuda_param_facts hC "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp196 := cuda_param_facts hC "params.seqlen_q_rounded" 196 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp212 := cuda_param_facts hC "params.total_q" 212 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp464 := cuda_param_facts hC "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have hp624 := cuda_param_facts hC "params.dsoftmax_sum" 624 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, hcu0]
  have hclear_f : sz.clear = false := by
    cases hcl : sz.clear
    · rfl
    · dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
        Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
      rw [hcl] at hpre
      rcases hpre with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, h_clr, _⟩
      have := h_clr ()
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at this
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rw [hclear_f] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, h_B, h_H, _, _, _, h_rnd, h_unpad, _, _, _, _, _, _, _, h_grid, _⟩
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := h_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp176.2.1] at this
    omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    have := h_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp96.2.1] at this
    omega
  have hB_eq : paramInt L 176 .w32 = (sz.B : ℤ) := by
    have h1 := hp176.2.2.1; have h2 := hp176.2.2.2
    dsimp [signedBits, Width.bits] at hB_sb h2; split_ifs at hB_sb <;> omega
  have hH_eq : paramInt L 96 .w32 = (sz.H : ℤ) := by
    have h1 := hp96.2.2.1; have h2 := hp96.2.2.2
    dsimp [signedBits, Width.bits] at hH_sb h2; split_ifs at hH_sb <;> omega
  have hgrid_raw : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ∧
      L.nctaid.y = sz.B ∧ L.nctaid.z = sz.H := by
    have h0 := h_grid ⟨⟨0, by decide⟩, ()⟩
    have h1 := h_grid ⟨⟨1, by decide⟩, ()⟩
    have h2 := h_grid ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp180.2.1, hp176.2.1, hp96.2.1, hB_sb, hH_sb] at h0 h1 h2
    exact ⟨h0, by omega, by omega⟩
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by
    have := hp176.2.2.2; dsimp [signedBits, Width.bits] at hB_sb this; split_ifs at hB_sb <;> omega
  have hH_lt : (sz.H : ℤ) < 2 ^ 31 := by
    have := hp96.2.2.2; dsimp [signedBits, Width.bits] at hH_sb this; split_ifs at hH_sb <;> omega
  have hlq_sb_pos : 0 < signedBits .w32 (paramInt L 180 .w32) := by
    by_contra hle
    have h1 : (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ≤ 0 := by
      cases hx : signedBits .w32 (paramInt L 180 .w32) + 64 - 1 with
      | ofNat n =>
        have hn : n < 64 := by rw [Int.ofNat_eq_natCast] at hx; omega
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
      | negSucc n =>
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
    omega
  have hlq_bounds : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := by
    have h1 := hp180.2.2.1; have h2 := hp180.2.2.2
    dsimp [signedBits, Width.bits] at hlq_sb_pos h2; split_ifs at hlq_sb_pos <;> omega
  have hlq_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hgx : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64 := by
    have h1 := hgrid_raw.1
    rw [hlq_sb] at h1
    have hnn : 0 ≤ paramInt L 180 .w32 + 64 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at h1
    omega
  have hrnd_sb : signedBits .w32 (paramInt L 196 .w32) = (paramInt L 180 .w32 + 127) / 128 * 128 := by
    have := h_rnd ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp196.2.1, hp180.2.1, hlq_sb] at this
    have hnn : 0 ≤ paramInt L 180 .w32 + 127 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at this
    exact this
  have hrnd_eq : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128 := by
    have h1 := hp196.2.2.1; have h2 := hp196.2.2.2
    dsimp [signedBits, Width.bits] at hrnd_sb h2; split_ifs at hrnd_sb <;> omega
  have hrnd_lt : paramInt L 196 .w32 < 2 ^ 31 := by
    have h2 := hp196.2.2.2
    dsimp [signedBits, Width.bits] at hrnd_sb h2; split_ifs at hrnd_sb <;> omega
  have hunpad_0 : paramInt L 464 .w8 = 0 := by
    have := h_unpad ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint224, hp464.2.1] at this
    exact this
  have hload_464 : MemRead.load L.param 464 .w8 = some (.int 0) := by
    rw [← hunpad_0]; exact hp464.1
  exact {
    hclear_f := hclear_f
    hgx := hgx
    hgy := hgrid_raw.2.1
    hgz := hgrid_raw.2.2
    hB_eq := hB_eq
    hH_eq := hH_eq
    hB_lt := hB_lt
    hH_lt := hH_lt
    hlq_pos := hlq_bounds.1
    hlq_lt := hlq_bounds.2
    hrnd_eq := hrnd_eq
    hrnd_lt := hrnd_lt
    hunpad_0 := hunpad_0
    hload_96 := hp96.1
    hload_176 := hp176.1
    hload_180 := hp180.1
    hload_196 := hp196.1
    hload_212 := hp212.1
    hload_224 := hcu0
    hload_464 := hload_464
    hload_624 := hp624.1
  }

set_option maxHeartbeats 2000000 in
private theorem outputBufferCell_dsoftmax {L : Launch 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (idx : ℤ) (hidx0 : 0 ≤ idx) (hidx_lt : idx < (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 624 .w64 + idx * 4) .w32 := by
  have hint96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32) := by simp [MemRead.intAt?, F.hload_96]
  have hint176 : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32) := by simp [MemRead.intAt?, F.hload_176]
  have hint196 : MemRead.intAt? L.param 196 .w32 = some (paramInt L 196 .w32) := by simp [MemRead.intAt?, F.hload_196]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  have hint624 : MemRead.intAt? L.param 624 .w64 = some (paramInt L 624 .w64) := by simp [MemRead.intAt?, F.hload_624]
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [F.hB_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hB_lt <;> omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    rw [F.hH_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hH_lt <;> omega
  have hrnd_sb : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := by
    have h0 : 0 ≤ paramInt L 196 .w32 := by rw [F.hrnd_eq]; have := F.hlq_pos; omega
    dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hrnd_lt <;> omega
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec]
  rw [F.hclear_f]
  refine ⟨_, rfl, _, List.Mem.head _, Or.inr ?_⟩
  refine ⟨paramInt L 624 .w64, .float .fp32, (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32, ?_, rfl,
    idx, hidx0, hidx_lt, rfl⟩
  dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    hint96, hint176, hint196, hint224, hint624, hB_sb, hH_sb, hrnd_sb]

private theorem outputBufferCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hobp : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {p : ℤ} {w : Width}
    (hbc : OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hbc with ⟨layout, hlay, view, hv, hcell⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ((hobp layout hlay k layout.outputs[k] (List.getElem?_eq_getElem hk_lt)).1 p w hcell).1

private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (b : ℤ) .w32

/-! ## 4. Exact Per-Op Evaluation -/

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (hidx32 : (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 < 2 ^ 31)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y)
    (hcz_lt : cid.z < L.nctaid.z) (ht : t < 256)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp96  : env (.param 96 .w32) = some (paramInt L 96 .w32))
    (hp176 : env (.param 176 .w32) = some (paramInt L 176 .w32))
    (hp196 : env (.param 196 .w32) = some (paramInt L 196 .w32))
    (hp212 : env (.param 212 .w32) = some (paramInt L 212 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp464 : env (.param 464 .w8) = some 0)
    (hp624 : env (.param 624 .w64) = some (paramInt L 624 .w64)) :
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    (∀ s < 2,
      let idx : ℤ := ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
        ((cid.x * 64 + t / 8 + 32 * s : ℕ) : ℤ)
      0 ≤ idx ∧ idx < (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 ∧
      (if s = 0 then addr0 else addr1).eval env = some ((paramInt L 624 .w64 + idx * 4) % 2 ^ 64)) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have htx_e  : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := evalInt_var htx
  have hcx_e  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hcx
  have hcy_e  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hcy
  have hcz_e  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hcz
  have hp96_e  : evalInt venv M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
    rw [← F.hH_eq]; exact evalInt_var hp96
  have hp176_e : evalInt venv M₀ (.var (.param 176 .w32)) = some (paramInt L 176 .w32) := evalInt_var hp176
  have hp196_e : evalInt venv M₀ (.var (.param 196 .w32)) = some (paramInt L 196 .w32) := evalInt_var hp196
  have hp212_e : evalInt venv M₀ (.var (.param 212 .w32)) = some (paramInt L 212 .w32) := evalInt_var hp212
  have hp224_e : evalInt venv M₀ (.var (.param 224 .w64)) = some 0 := evalInt_var hp224
  have hp464_e : evalInt venv M₀ (.var (.param 464 .w8)) = some 0 := evalInt_var hp464
  have hp624_e : evalInt venv M₀ (.var (.param 624 .w64)) = some (paramInt L 624 .w64) := evalInt_var hp624
  have hcy_b : cid.y < sz.B := F.hgy ▸ hcy_lt
  have hcz_b : cid.z < sz.H := F.hgz ▸ hcz_lt
  have hcx_row_lt : (cid.x : ℤ) * 64 + 64 ≤ paramInt L 196 .w32 := by
    have h1 := F.hgx; have h2 := F.hrnd_eq; have h3 := F.hlq_pos; omega
  have hrnd_pos : 0 < paramInt L 196 .w32 := by omega
  have hbh_lt : (cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.H : ℤ) := by
    have h1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hcy_b
    have h2 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast hcz_b
    nlinarith
  have hmad_lt : (sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by
    have hnn : 0 ≤ (cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ) := by positivity
    have h1 : ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * 1 ≤
        ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 := by
      nlinarith
    have h2 : ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 <
        (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 := by
      nlinarith
    linarith
  have htrue_lt : ((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 < 2 ^ 31 := by
    nlinarith
  have hbase_lt : ((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64 < 2 ^ 31 := by
    nlinarith
  have hass : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0) := by
    intro p hp
    simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact eval_of_evalInt (M := M₀) (by decide) (evalInt_setp_s64_zero hp224_e)
  refine ⟨hass, ?_⟩
  have h_unp := evalInt_unpad_zero hp464_e
  have h_mad := evalInt_madLo32_ex hp96_e hcy_e hcz_e (by positivity) hmad_lt
  have h_true := evalInt_mulLo32_ex h_mad hp196_e (by positivity) htrue_lt
  have h_selp := evalInt_selp_true (b := tFalseBranch) h_unp h_true
  have h_shcx := evalInt_shl32_ex hcx_e (k := 6) (by decide) (by positivity) (by have := F.hrnd_lt; omega)
  have h_rowBase : evalInt venv M₀ tRowBase =
      some (((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64) :=
    evalInt_add32_ex h_selp h_shcx (by positivity) hbase_lt
  have h_rowBase64 := evalInt_cvt_s32_s64 h_rowBase (by positivity) hbase_lt
  have h_tid3 := evalInt_shr_u32_3 htx_e ht
  have h_tid64 := evalInt_cvt_u32_u64 h_tid3 (by positivity) (by omega)
  have h_idx0_lt : ((t / 8 : ℕ) : ℤ) +
      (((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64) < 2 ^ 31 := by
    have : ((t / 8 : ℕ) : ℤ) < 32 := by omega
    nlinarith
  have h_idx0_ev : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 3)))
      (.app1 (.cvt true .w32 true .w64 .w64) tRowBase)) =
      some (((t / 8 : ℕ) : ℤ) +
        (((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64)) := by
    rw [evalInt_add64 h_tid64 h_rowBase64]
    congr 1; exact Int.emod_eq_of_lt (by positivity) (by omega)
  have h_sh64 := evalInt_shl64_2 h_idx0_ev (by positivity) (by omega)
  have h_a0_ev : evalInt venv M₀ addr0 =
      some ((paramInt L 624 .w64 +
        (((t / 8 : ℕ) : ℤ) +
          (((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64)) * 4) % 2 ^ 64) :=
    evalInt_add64 hp624_e h_sh64
  have h_a1_ev : evalInt venv M₀ addr1 =
      some (((paramInt L 624 .w64 +
        (((t / 8 : ℕ) : ℤ) +
          (((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + (cid.x : ℤ) * 64)) * 4) % 2 ^ 64 + 128) % 2 ^ 64) :=
    evalInt_add64 h_a0_ev (by simp [evalInt, SymTerm.evalVal])
  intro s hs
  have hidx_0 : 0 ≤ ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
      ((cid.x * 64 + t / 8 + 32 * s : ℕ) : ℤ) := by positivity
  have hidx_b : ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
      ((cid.x * 64 + t / 8 + 32 * s : ℕ) : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 := by
    have hrow : ((cid.x * 64 + t / 8 + 32 * s : ℕ) : ℤ) < paramInt L 196 .w32 := by
      push_cast; omega
    nlinarith
  refine ⟨hidx_0, hidx_b, ?_⟩
  rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
  · simp only [↓reduceIte]
    rw [eval_of_evalInt (M := M₀) (by decide) h_a0_ev]
    congr 1; congr 1; push_cast; ring
  · simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [eval_of_evalInt (M := M₀) (by decide) h_a1_ev]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; congr 1; push_cast; ring

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_bwd_dot_do_o_kernel` (`0fe11858d3`, `Clear_dQaccum=false`):
For ANY fixed-length launch `L` (`params.cu_seqlens_q = 0`) satisfying `CudaLaunchFits memSpec L`,
where the 32-bit `dsoftmax_sum` element count does not overflow `int32`
(`B * H * seqlen_q_rounded < 2^31`), any initial global memory `M₀` with `M₀.CellsLe8` and no
`.pair` cell strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable
state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ ∧
      (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 < 2 ^ 31)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have hcta_bounds : ∀ c : Fin m,
      (L.cta c.val).ctaid.x < L.nctaid.x ∧
      (L.cta c.val).ctaid.y < L.nctaid.y ∧
      (L.cta c.val).ctaid.z < L.nctaid.z := by
    intro c
    have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
    have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
    have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hypos : 0 < L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
      unfold Launch.cta; simp [hcluster, Dim3.size]
    rw [hctaid]; dsimp only [Dim3.pos]
    refine ⟨Nat.mod_lt _ hxpos, Nat.mod_lt _ hypos, ?_⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hxpos hypos)).mpr (by simpa [Nat.mul_comm] using hcm)
  have hmain :=
    sgrid_footprint_of_fpExecA_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
      (assumes := fixedAssumes)
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have F₀ := extract_pre_facts hC hcu0 (Nat.zero_lt_of_lt hcx_lt) hpre₀
        have ⟨hobp₀, hidx32₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
        let cid := (L.cta c.val).ctaid
        let env : Var → Option ℤ := fun
          | .sreg .tidX   => some (tid.val : ℤ)
          | .sreg .ctaidX => some (cid.x : ℤ)
          | .sreg .ctaidY => some (cid.y : ℤ)
          | .sreg .ctaidZ => some (cid.z : ℤ)
          | .param off w  =>
            match MemRead.load L.param off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        have htid_lt : tid.val < 256 := hn ▸ tid.isLt
        have hntid_eq : L.ntid = some ⟨256, 1, 1⟩ := by
          have := hC.1; dsimp only [memSpec, MemSpec.of] at this; exact this
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgx; have := F₀.hlq_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgy; have := F₀.hB_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by
          dsimp only [cid]; have := F₀.hgz; have := F₀.hH_lt; omega
        have hok : FpEnvOk (L.cta c.val) tid.val env := {
          noInit := fun _ _ => rfl
          sreg32 := fun sr _ v hv z hz => by
            cases sr <;> simp [env] at hz
            · subst hz
              simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                Dim3.size] at hv
              rw [Nat.mod_eq_of_lt htid_lt] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
          sreg64 := fun sr hw _ _ _ hz => by
            cases sr <;> simp [env, SReg.width] at hw hz
          param := fun off w v hv z hz => by
            rw [hcta_param] at hv
            have hv' : MemRead.load L.param off w = some v := hv
            simp only [env] at hz
            rw [hv'] at hz
            cases v with
            | int z' =>
              simp only at hz
              split_ifs at hz with hfit
              injection hz with hz; subst hz
              refine ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2],
                by simp [Val.Fits, hfit.1, hfit.2]⟩
            | num _ _ | pair _ _ => cases hz
        }
        have mk_p : ∀ nm off ty w,
            binding nm = some (.param (params[0]'(by decide)).name off ty) →
            ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
            env (.param off w) = some (paramInt L off w) := by
          intro nm off ty w hb hw hnf
          have hf := cuda_param_facts hC nm off ty w hb hw hnf
          dsimp only [env]; rw [hf.1]; simp [hf.2.2.1, hf.2.2.2]
        have hp96  := mk_p "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp176 := mk_p "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp196 := mk_p "params.seqlen_q_rounded" 196 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp212 := mk_p "params.total_q" 212 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 : env (.param 224 .w64) = some 0 := by
          dsimp only [env]; rw [hcu0]; simp [Width.bits]
        have hp464 : env (.param 464 .w8) = some 0 := by
          dsimp only [env]; rw [F₀.hload_464]; simp [Width.bits]
        have hp624 := mk_p "params.dsoftmax_sum" 624 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hidx32₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp176 hp196 hp212 hp224 hp464 hp624
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        obtain ⟨s_idx, hs_lt, site, pc, rfl⟩ := hops_mem op hop
        intro _hpc
        obtain ⟨hidx0₀, hidx_lt₀, haddr₀⟩ := hev₀.2 s_idx hs_lt
        refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, Nat.add_zero]
        refine ⟨rfl, fun sz s i hpre => ?_⟩
        have F := extract_pre_facts hC hcu0 (Nat.zero_lt_of_lt hcx_lt) hpre
        have ⟨hobp, hidx32⟩ := hpre_all sz s i hpre
        have hev := eval_all_ops (M₀ := M₀) F hidx32 cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp176 hp196 hp212 hp224 hp464 hp624
        obtain ⟨hidx0, hidx_lt, haddr⟩ := hev.2 s_idx hs_lt
        have hbc := outputBufferCell_dsoftmax F _ hidx0 hidx_lt
        have hmem := outputBufferCell_inMem hobp hbc
        have heq := Option.some.inj (haddr₀.symm.trans haddr)
        have hmod : (paramInt L 624 .w64 +
            (((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
              ((cid.x * 64 + tid.val / 8 + 32 * s_idx : ℕ) : ℤ)) * 4) % 2 ^ 64 =
            paramInt L 624 .w64 +
            (((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
              ((cid.x * 64 + tid.val / 8 + 32 * s_idx : ℕ) : ℤ)) * 4 := by
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hmem
          exact Int.emod_eq_of_lt hmem.1 (by omega)
        have hpZ_eq : ((((paramInt L 624 .w64 +
            (((cid.y : ℤ) * (sz₀.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
              ((cid.x * 64 + tid.val / 8 + 32 * s_idx : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat) : ℤ) =
            paramInt L 624 .w64 +
            (((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 +
              ((cid.x * 64 + tid.val / 8 + 32 * s_idx : ℕ) : ℤ)) * 4 := by
          rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
        rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have ⟨hobp₀, _⟩ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hbc⟩
          have hm := outputBufferCell_inMem hobp₀ (hbc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have ⟨hobp₀, _⟩ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hbc⟩
          have hm := outputBufferCell_inMem hobp₀ (hbc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hbc⟩
    have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (hbc sz₀ s₀ i₀ hpre₀))
    have hw : Width.w32.bytes = 4 := rfl
    rw [hw] at hdisj ⊢
    rcases hdisj with h1 | h2
    · right; exact_mod_cast h1
    · left; exact_mod_cast h2
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_bwd_dot_do_o_kernel.«0fe11858d3».Concrete
