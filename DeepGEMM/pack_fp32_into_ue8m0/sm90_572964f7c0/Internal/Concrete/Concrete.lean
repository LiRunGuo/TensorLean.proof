import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm90.pack_fp32_into_ue8m0
import Reconstruct.StmtElab
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `pack_fp32_into_ue8m0` (`572964f7c0`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `deep_gemm::pack_fp32_into_ue8m0<1, 512, 128, 16, true, false>` (`sm90`) directly to:
1. Packed-output global memory frame: every address `a` disjoint from all `PackedOutputCell`
   32-bit cells (`cellsRead` of `layout.outputs`) retains `M₀.rd a` in every multi-CTA
   `SGridStep*` reachable state `g`;
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`,
   where `AllowedWrite L M₀ b w` asserts `w = .w32` and `(b, .w32)` is a `PackedOutputCell`.

The `sm90` PTX wraps the `st.global.v4.u32` (site 184) inside a `doWhile` loop (site 59) whose
back-edge condition `setp.lt.u32 (laneid + 32) (min(mn - ctaidX * 128, 128) >> 2)` is provably
false (`laneid + 32 ≥ 32 ≥ min(..., 128) / 4`), discharged cleanly via `FpLoopHint` with
invariant `Inv k := k = 0`.

Note on `MemSpec.frameOf`: in `smxx_layout.lean`, `pack_fp32_into_ue8m0_spec` declares its sole
output view as a packed expression (`var := 2 ^ (out[k / 4 * mn + m] / 256 ^ (k % 4) % 256 - 127)`)
with `f_layout = none`, `buffer = none`, `allocated = none`. Because `MemSpec.frameOf` currently
only exempts `OutputCell` (`f_layout = some _`) and `OutputBufferCell` (`buffer`/`allocated`),
we state the faithful packed-output frame over `PackedOutputCell` (`cellsRead` of `view.expr e`),
matching `CellsReadInMemory` in `memSpec.pre` and `writes_land_packed` in `Structural.lean`,
unconditionally under `CudaLaunchFits memSpec L` with zero extra assumptions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN9deep_gemm20pack_fp32_into_ue8m0ILj1ELj512ELj128ELj16ELb1ELb0EEEvPfPjS2_jjjjj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (pack_fp32_into_ue8m0_spec pack_fp32_into_ue8m0_In pack_fp32_into_ue8m0_Out)

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` with `FpLoopHint` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm20pack_fp32_into_ue8m0ILj1ELj512ELj128ELj16ELb1ELb0EEEvPfPjS2_jjjjj"

private def tCx128 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)
private def tCy16  : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 4)
private def tWarp  : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)
private def tMinMN : SymTerm :=
  .app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) tCx128) (.const 128)
private def tLaneBound : SymTerm := .app2 (.shr ⟨.u, .w32⟩) tMinMN (.const 2)
private def tWarpBound : SymTerm :=
  .app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) tCy16) (.const 16)

private def gLane : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (.var (.sreg .laneid)) tLaneBound)
private def gWarp : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) tWarp tWarpBound)

private def tRd38 : SymTerm := .app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .laneid)) (.const 16)
private def tR136 : SymTerm := .var (.sreg .laneid)

private def loopHint : FpLoopHint := {
  site := 59
  iterVar := 0
  invModified := [
    ((tyCode (.bits .w64), 38), tRd38),
    ((tyCode (.bits .w32), 136), tR136)
  ]
}

private def tCond : SymTerm :=
  .app2 (.setp .lt ⟨.u, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .laneid)) (.const 32))
    tLaneBound

private def wAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.var (.param 8 .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidY)) (.const 16))
              (.app1 (.cvt false .w32 false .w64 .w64) tWarp))
            (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 24 .w32))))
          (.app1 (.cvt false .w32 false .w64 .w64) tCx128))
        (.const 2)))
    tRd38

private def matchOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ [g1, g2] addr .w32 4 =>
    symTermEq g1 gLane && symTermEq g2 gWarp && symTermEq addr wAddr
  | _ => false

private def checkLoop : SymLoopVCT → Bool
  | .mk _ 0 [g1, g2] entryRegs [(k1, v1), (k2, v2)] _ condTerm false [op] [] =>
    symTermEq g1 gLane && symTermEq g2 gWarp &&
    symTermEq (entryRegs.get (.bits .w64) 38) tRd38 &&
    symTermEq (entryRegs.get (.bits .w32) 136) tR136 &&
    decide (k1 = (tyCode (.bits .w64), 38)) && symTermEq v1 tRd38 &&
    decide (k2 = (tyCode (.bits .w32), 136)) && symTermEq v2 tR136 &&
    symTermEq condTerm tCond &&
    matchOp op
  | _ => false

private def checkFp : Option FpExecOutT → Bool
  | some out =>
    out.ops.isEmpty &&
    match out.loops with
    | [vc] => checkLoop vc
    | _ => false
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmtT (stmtAsyncDsts body) [loopHint] [] .empty [] body) = true := by rfl

private theorem fpExec_spec :
    ∃ out : FpExecOutT,
      fpExecStmtT (stmtAsyncDsts body) [loopHint] [] .empty [] body = some out ∧
      out.ops = [] ∧
      ∃ site entryRegs bodyRegs opSite,
        out.loops = [.mk site 0 [gLane, gWarp] entryRegs
          [((tyCode (.bits .w64), 38), tRd38), ((tyCode (.bits .w32), 136), tR136)]
          bodyRegs tCond false [.memStore opSite [gLane, gWarp] wAddr .w32 4] []] ∧
        entryRegs.get (.bits .w64) 38 = tRd38 ∧
        entryRegs.get (.bits .w32) 136 = tR136 := by
  have hc := checkFp_eq
  cases h : fpExecStmtT (stmtAsyncDsts body) [loopHint] [] .empty [] body with
  | none => simp [h, checkFp] at hc
  | some out =>
    simp only [h, checkFp, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨hops, hloops⟩ := hc
    cases hl : out.loops with
    | nil => simp [hl] at hloops
    | cons vc rest =>
      cases rest with
      | cons _ _ => simp [hl] at hloops
      | nil =>
        rw [hl] at hloops
        cases vc with
        | mk site iterVar entryPc entryRegs invMod bodyRegs condTerm bodyExited bodyOps subLoops =>
          cases iterVar with
          | succ _ => simp [checkLoop] at hloops
          | zero =>
            cases entryPc with
            | nil => simp [checkLoop] at hloops
            | cons g1 r1 =>
              cases r1 with
              | nil => simp [checkLoop] at hloops
              | cons g2 r2 =>
                cases r2 with
                | cons _ _ => simp [checkLoop] at hloops
                | nil =>
                  cases invMod with
                  | nil => simp [checkLoop] at hloops
                  | cons kv1 im1 =>
                    cases im1 with
                    | nil => simp [checkLoop] at hloops
                    | cons kv2 im2 =>
                      cases im2 with
                      | cons _ _ => simp [checkLoop] at hloops
                      | nil =>
                        cases bodyExited with
                        | true => simp [checkLoop] at hloops
                        | false =>
                          cases bodyOps with
                          | nil => simp [checkLoop] at hloops
                          | cons op boRest =>
                            cases boRest with
                            | cons _ _ => simp [checkLoop] at hloops
                            | nil =>
                              cases subLoops with
                              | cons _ _ => simp [checkLoop] at hloops
                              | nil =>
                                rcases kv1 with ⟨k1, v1⟩
                                rcases kv2 with ⟨k2, v2⟩
                                simp only [checkLoop, Bool.and_eq_true, decide_eq_true_eq] at hloops
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg1, hg2⟩, hr38⟩, hr136⟩, hk1⟩, hv1⟩, hk2⟩, hv2⟩, hcond⟩, hop⟩ := hloops
                                rw [(symTermEq_iff _ _).mp hg1, (symTermEq_iff _ _).mp hg2,
                                    hk1, (symTermEq_iff _ _).mp hv1,
                                    hk2, (symTermEq_iff _ _).mp hv2,
                                    (symTermEq_iff _ _).mp hcond] at hl
                                have hop_eq : ∃ opSite, op = .memStore opSite [gLane, gWarp] wAddr .w32 4 := by
                                  cases op with
                                  | load _ _ _ _ _ | store _ _ _ _ _ => simp [matchOp] at hop
                                  | memStore opSite pc addr w cnt =>
                                    cases pc with
                                    | nil => simp [matchOp] at hop
                                    | cons a1 ar1 =>
                                      cases ar1 with
                                      | nil => simp [matchOp] at hop
                                      | cons a2 ar2 =>
                                        cases ar2 with
                                        | cons _ _ => simp [matchOp] at hop
                                        | nil =>
                                          cases w <;> simp [matchOp] at hop
                                          by_cases hc4 : cnt = 4
                                          · subst hc4
                                            simp only [matchOp, Bool.and_eq_true] at hop
                                            exact ⟨opSite, by
                                              rw [(symTermEq_iff _ _).mp hop.1.1, (symTermEq_iff _ _).mp hop.1.2,
                                                  (symTermEq_iff _ _).mp hop.2]⟩
                                          · exfalso; split at hop <;> simp_all
                                obtain ⟨opSite, rfl⟩ := hop_eq
                                exact ⟨out, rfl, hops, site, entryRegs, bodyRegs, opSite, hl,
                                  (symTermEq_iff _ _).mp hr38, (symTermEq_iff _ _).mp hr136⟩

/-! ## 2. Pure Integer Evaluation Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

private theorem isPureInt_tRd38 : isPureInt tRd38 = true := by decide
private theorem isPureInt_tR136 : isPureInt tR136 = true := by decide
private theorem isPureInt_gLane : isPureInt gLane = true := by decide
private theorem isPureInt_gWarp : isPureInt gWarp = true := by decide
private theorem isPureInt_tCond : isPureInt tCond = true := by decide
private theorem isPureInt_wAddr : isPureInt wAddr = true := by decide

private theorem eval_updEnv_of_not_hasVar {env : Var → Option ℤ} {v : Var} {z : Option ℤ} :
    ∀ {t : SymTerm}, isPureInt t = true → symTermHasVar v t = false → t.eval (updEnv env v z) = t.eval env
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var w, _, h => by
    simp only [symTermHasVar, beq_eq_false_iff_ne] at h
    simp [SymTerm.eval, updEnv, h]
  | .app1 f a, hp, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [symTermHasVar] at h
    have iha := eval_updEnv_of_not_hasVar hp.2 h (env := env) (z := z)
    cases f <;> simp [Fn1.isData] at hp
    all_goals simp [SymTerm.eval, iha]
  | .app2 f a b, hp, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    have iha := eval_updEnv_of_not_hasVar hp.1.2 h.1 (env := env) (z := z)
    have ihb := eval_updEnv_of_not_hasVar hp.2 h.2 (env := env) (z := z)
    cases f <;> simp [Fn2.isData] at hp
    all_goals simp [SymTerm.eval, iha, ihb]
  | .app3 f a b c, hp, h => by
    simp only [isPureInt, Bool.and_eq_true] at hp
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    have iha := eval_updEnv_of_not_hasVar hp.1.1.2 h.1.1 (env := env) (z := z)
    have ihb := eval_updEnv_of_not_hasVar hp.1.2 h.1.2 (env := env) (z := z)
    have ihc := eval_updEnv_of_not_hasVar hp.2 h.2 (env := env) (z := z)
    cases f <;> simp at hp
    all_goals simp [SymTerm.eval, iha, ihb, ihc]

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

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
    have hcut : ∀ s w, f ≠ .cutValue s w := by intro s w heq; subst heq; cases h.1.1.2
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
    | _ => simp at h

private theorem eval_of_evalInt {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map .int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; injection hv with hv; injection hv with hv; subst hv; rfl

private theorem evalInt_var {env : Var → Option ℤ} {M₀ : Mem 𝕜} {v : Var} {z : ℤ}
    (h : env v = some z) :
    evalInt (fun u => (env u).map .int) M₀ (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem evalInt_shl32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M₀ a = some x) (hk : k < 32) (h0 : 0 ≤ x) (hhi : x * 2 ^ k < 2 ^ 31) :
    evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) a (.const (k : ℤ))) = some (x * 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]
  exact Int.emod_eq_of_lt (mul_nonneg h0 (by positivity)) (by omega)

private theorem evalInt_shl64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M₀ a = some x) (hk : k < 64) :
    evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) a (.const (k : ℤ))) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_shr_u32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : ℕ) (hk : k ≤ 32) {a : SymTerm} {n : ℕ}
    (ha : evalInt env M₀ a = some (n : ℤ)) (hn : n < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((n / 2 ^ k : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, Width.bits, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hdiv : ((n : ℤ) / (2 ^ k : ℤ)) = ((n / 2 ^ k : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv n (2 ^ k)).symm
  rw [hdiv]
  have hle : n / 2 ^ k ≤ n := Nat.div_le_self n (2 ^ k)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_sub32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (h0 : 0 ≤ x - y) (hhi : x - y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) a b) = some (x - y) := by
  rw [evalInt_sub32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_add32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (h0 : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some (x + y) := by
  rw [evalInt_add32 ha hb]
  congr 1; exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_min_u32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x c : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) a (.const (c : ℤ))) = some ((min x c : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  have hm : min (x : ℤ) (c : ℤ) = ((min x c : ℕ) : ℤ) := by
    by_cases hle : x ≤ c
    · rw [Nat.min_eq_left hle, min_eq_left (by exact_mod_cast hle)]
    · rw [Nat.min_eq_right (by omega), min_eq_right (by omega)]
  rw [hm]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_mulWide_u32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) (c : ℕ) (hc : c < 2 ^ 32) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a (.const (c : ℤ))) = some (x * (c : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 (Int.natCast_nonneg c)) (by nlinarith)

private theorem evalInt_mulLo64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

private theorem evalInt_add64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_pnot_ge_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    evalInt env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) a b)) = some (if x < y then 1 else 0) := by
  have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
      fn2_evalVal_setp, Fn2.eval, Cmp.eval, ITy.read, reduceCtorEq, ↓reduceIte,
      Width.bits, Option.map_some, Option.some.injEq]
    by_cases h : y ≤ x
    · have h' : (y : ℤ) ≤ (x : ℤ) := by omega
      simp [h, h']
    · have h' : ¬ ((y : ℤ) ≤ (x : ℤ)) := by omega
      simp [h, h']
  rw [evalInt_pnot hge]
  congr 1; by_cases h : x < y <;> simp [h, show y ≤ x ↔ ¬ x < y by omega]

private theorem evalInt_setp_lt_u32_false {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hge : y ≤ x) :
    evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) a b) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, Cmp.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  have hnot : ¬ ((x : ℤ) < (y : ℤ)) := by omega
  simp [hnot]

private theorem emod_add_l (a b n : ℤ) : (a % n + b) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b n : ℤ) : (a + b % n) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_mul_l (a b n : ℤ) : (a % n * b) % n = (a * b) % n := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-! ## 3. Precondition Extraction & `PackedOutputCell` -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid_eq   : L.ntid = some ⟨512, 1, 1⟩
  hgx_eq     : L.nctaid.x = (sz.MN + 127) / 128
  hgy_eq     : L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16
  hgz_eq     : L.nctaid.z = 1
  hmn_eq     : paramInt L 24 .w32 = (sz.MN : ℤ)
  hsfk_eq    : paramInt L 28 .w32 = (sz.SFK : ℤ)
  hpsk_eq    : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ)
  hmn_mod4   : sz.MN % 4 = 0
  hmn_lt     : sz.MN < 2 ^ 31
  hsfk_lt    : sz.SFK < 2 ^ 31
  hout_0     : 0 ≤ paramInt L 8 .w64
  hout_lt    : paramInt L 8 .w64 < 2 ^ 64
  hload_out  : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hload_mn   : L.param.load 24 .w32 = some (.int (paramInt L 24 .w32))
  hload_sfk  : L.param.load 28 .w32 = some (.int (paramInt L 28 .w32))
  hload_psk  : L.param.load 32 .w32 = some (.int (paramInt L 32 .w32))

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (p : Param) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param p.name off ty))
    (hpmem : p ∈ params)
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (p.offset + off) w = some (.int (paramInt L (p.offset + off) w)) ∧
    MemRead.intAt? L.param (p.offset + off) w = some (paramInt L (p.offset + off) w) ∧
    0 ≤ paramInt L (p.offset + off) w ∧ paramInt L (p.offset + off) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm p.name off ty hbind p hpmem rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hpw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp0 := cuda_param_facts hC "sf" (params[0]'(by decide)) 0 (.pointer (.float .fp32)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp8 := cuda_param_facts hC "out" (params[1]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp24 := cuda_param_facts hC "mn" (params[3]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp28 := cuda_param_facts hC "sf_k" (params[4]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp32 := cuda_param_facts hC "packed_sf_k" (params[5]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  rw [show (params[0]'(by decide)).offset + 0 = 0 from rfl] at hp0
  rw [show (params[1]'(by decide)).offset + 0 = 8 from rfl] at hp8
  rw [show (params[3]'(by decide)).offset + 0 = 24 from rfl] at hp24
  rw [show (params[4]'(by decide)).offset + 0 = 28 from rfl] at hp28
  rw [show (params[5]'(by decide)).offset + 0 = 32 from rfl] at hp32
  have hint_sf  := hp0.2.1
  have hint_out := hp8.2.1
  have hint_mn  := hp24.2.1
  have hint_sfk := hp28.2.1
  have hint_psk := hp32.2.1
  have hmn_mod4 : sz.MN % 4 = 0 := hpre.1.1
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hsfk_item, hmn_item, hpsk_item, hbounds, hgrid_item, _⟩ := hitems
  have hsfk_eq : paramInt L 28 .w32 = (sz.SFK : ℤ) := by
    have := hsfk_item ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_sfk] at this
    exact this
  have hmn_eq : paramInt L 24 .w32 = (sz.MN : ℤ) := by
    have := hmn_item ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at this
    exact this
  have hpsk_eq : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ) := by
    have := hpsk_item ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_psk, hint_sfk] at this
    rw [hsfk_eq] at this
    have hnn : (0 : ℤ) ≤ (sz.SFK : ℤ) + 3 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at this
    omega
  have hb : sz.MN < 2 ^ 31 ∧ sz.SFK < 2 ^ 31 := by
    have := hbounds ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint_sf, hint_out, hint_mn, hint_sfk] at this
    rw [hmn_eq, hsfk_eq] at this
    omega
  have hgrid : L.nctaid.x = (sz.MN + 127) / 128 ∧
      L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16 ∧ L.nctaid.z = 1 := by
    have h0 := hgrid_item ⟨⟨0, by decide⟩, ()⟩
    have h1 := hgrid_item ⟨⟨1, by decide⟩, ()⟩
    have h2 := hgrid_item ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn, hint_psk] at h0 h1 h2
    rw [hmn_eq] at h0; rw [hpsk_eq] at h1
    have hnn0 : (0 : ℤ) ≤ (sz.MN : ℤ) + 128 - 1 := by omega
    have hnn1 : (0 : ℤ) ≤ (((sz.SFK + 3) / 4 : ℕ) : ℤ) + 16 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn0] at h0
    rw [Int.tdiv_eq_ediv_of_nonneg hnn1] at h1
    omega
  exact {
    hntid_eq := hC.1
    hgx_eq := hgrid.1
    hgy_eq := hgrid.2.1
    hgz_eq := hgrid.2.2
    hmn_eq := hmn_eq
    hsfk_eq := hsfk_eq
    hpsk_eq := hpsk_eq
    hmn_mod4 := hmn_mod4
    hmn_lt := hb.1
    hsfk_lt := hb.2
    hout_0 := hp8.2.2.1
    hout_lt := hp8.2.2.2
    hload_out := hp8.1
    hload_mn := hp24.1
    hload_sfk := hp28.1
    hload_psk := hp32.1
  }

/-- A packed output cell of `spec`: a cell `(p, w)` in `cellsRead` of an output view's expression
`view.expr e`. For packed `ue8m0` outputs (`f_layout = none`, `buffer = none`, `allocated = none`),
this is the exact set of 32-bit `out[...]` words backing `layout.outputs`. -/
def PackedOutputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.outputs,
    ∃ (e : view.shape.Index), (p, w) ∈ cellsRead binding params L M₀ (view.expr e)

private theorem packedOutputCell_out {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (pk m : ℕ) (hpk : pk < (sz.SFK + 3) / 4) (hm : m < sz.MN) :
    PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 8 .w64 + ((pk : ℤ) * (sz.MN : ℤ) + (m : ℤ)) * 4) .w32 := by
  have hint_out : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64) := by simp [MemRead.intAt?, F.hload_out]
  have hint_mn  : MemRead.intAt? L.param 24 .w32 = some (paramInt L 24 .w32) := by simp [MemRead.intAt?, F.hload_mn]
  have hk_lt : 4 * pk < sz.SFK := by omega
  refine ⟨_, rfl, _, List.Mem.head _, ⟨⟨4 * pk, hk_lt⟩, ⟨m, hm⟩, ()⟩, ?_⟩
  dsimp only [MemSpec.of, memSpec, pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.expr, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  have hdiv : ((4 * pk : ℕ) : ℤ).tdiv 4 = (pk : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]; omega
  simp only [Option.map_none, cast_eq]
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint_out, hint_mn, F.hmn_eq, hdiv]
  simp

private theorem packedOutputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hcrim : CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hpoc : PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hpoc with ⟨layout, hlay, view, hv, e, hmem⟩
  exact (hcrim layout hlay).2 view hv e (a, w) hmem

/-- Allowed global write: every global store writes 32-bit `PackedOutputCell`s of `out`. -/
def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32

/-! ## 4. Exact Symbolic Evaluation of Guards, Loop Condition, and Store Address -/

private theorem eval_op {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (ht : t < 512)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hln : env (.sreg .laneid) = some ((t % 32 : ℕ) : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hp8  : env (.param 8 .w64)  = some (paramInt L 8 .w64))
    (hp24 : env (.param 24 .w32) = some (paramInt L 24 .w32))
    (hp32 : env (.param 32 .w32) = some (paramInt L 32 .w32)) :
    let pk := cid.y * 16 + t / 32
    let m0 := cid.x * 128 + (t % 32) * 4
    tCond.eval env = some 0 ∧
    (gLane.eval env ≠ some 0 → m0 + 3 < sz.MN) ∧
    (gWarp.eval env ≠ some 0 → pk < (sz.SFK + 3) / 4) ∧
    (gLane.eval env ≠ some 0 → gWarp.eval env ≠ some 0 →
      wAddr.eval env = some ((paramInt L 8 .w64 + ((pk : ℤ) * (sz.MN : ℤ) + (m0 : ℤ)) * 4) % 2 ^ 64)) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have htx_e  := evalInt_var (M₀ := M₀) htx
  have hln_e  := evalInt_var (M₀ := M₀) hln
  have hcx_e  := evalInt_var (M₀ := M₀) hcx
  have hcy_e  := evalInt_var (M₀ := M₀) hcy
  have hp8_e  := evalInt_var (M₀ := M₀) hp8
  have hp24_e : evalInt venv M₀ (.var (.param 24 .w32)) = some (sz.MN : ℤ) := by
    rw [← F.hmn_eq]; exact evalInt_var hp24
  have hp32_e : evalInt venv M₀ (.var (.param 32 .w32)) = some (((sz.SFK + 3) / 4 : ℕ) : ℤ) := by
    rw [← F.hpsk_eq]; exact evalInt_var hp32
  have hcx128_lt : cid.x * 128 < sz.MN := by have := F.hgx_eq; omega
  have hcy16_lt  : cid.y * 16 < (sz.SFK + 3) / 4 := by have := F.hgy_eq; omega
  have hcx128_ev : evalInt venv M₀ tCx128 = some ((cid.x * 128 : ℕ) : ℤ) := by
    unfold tCx128
    have h := evalInt_shl32_ex hcx_e (k := 7) (by decide) (Int.natCast_nonneg _) (by have := F.hmn_lt; omega)
    refine h.trans ?_; congr 1
  have hcy16_ev : evalInt venv M₀ tCy16 = some ((cid.y * 16 : ℕ) : ℤ) := by
    unfold tCy16
    have h := evalInt_shl32_ex hcy_e (k := 4) (by decide) (Int.natCast_nonneg _) (by have := F.hsfk_lt; omega)
    refine h.trans ?_; congr 1
  have hwarp_ev : evalInt venv M₀ tWarp = some ((t / 32 : ℕ) : ℤ) := by
    unfold tWarp
    exact evalInt_shr_u32_ex 5 (by decide) htx_e (by omega)
  have hsubMN : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) tCx128) =
      some ((sz.MN - cid.x * 128 : ℕ) : ℤ) := by
    have h := evalInt_sub32_ex hp24_e hcx128_ev (by omega) (by have := F.hmn_lt; omega)
    refine h.trans ?_; congr 1; omega
  have hminMN : evalInt venv M₀ tMinMN = some ((min (sz.MN - cid.x * 128) 128 : ℕ) : ℤ) := by
    unfold tMinMN
    exact evalInt_min_u32_ex hsubMN (by have := F.hmn_lt; omega) (by decide)
  have hlBound : evalInt venv M₀ tLaneBound = some ((min (sz.MN - cid.x * 128) 128 / 4 : ℕ) : ℤ) := by
    unfold tLaneBound
    exact evalInt_shr_u32_ex 2 (by decide) hminMN (by omega)
  have hsubPK : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) tCy16) =
      some (((sz.SFK + 3) / 4 - cid.y * 16 : ℕ) : ℤ) := by
    have h := evalInt_sub32_ex hp32_e hcy16_ev (by omega) (by have := F.hsfk_lt; omega)
    refine h.trans ?_; congr 1; omega
  have hwBound : evalInt venv M₀ tWarpBound = some ((min ((sz.SFK + 3) / 4 - cid.y * 16) 16 : ℕ) : ℤ) := by
    unfold tWarpBound
    exact evalInt_min_u32_ex hsubPK (by have := F.hsfk_lt; omega) (by decide)
  have hln32_ev : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .laneid)) (.const 32)) =
      some ((t % 32 + 32 : ℕ) : ℤ) := by
    have h := evalInt_add32_ex hln_e (evalInt_const venv M₀ 32) (by omega) (by omega)
    refine h.trans ?_; congr 1
  have hcond_ev : tCond.eval env = some 0 :=
    eval_of_evalInt (M₀ := M₀) isPureInt_tCond
      (evalInt_setp_lt_u32_false hln32_ev hlBound (by omega) (by omega) (by omega))
  have hgL_ev : gLane.eval env = some (if t % 32 < min (sz.MN - cid.x * 128) 128 / 4 then 1 else 0) :=
    eval_of_evalInt (M₀ := M₀) isPureInt_gLane (evalInt_pnot_ge_u32 hln_e hlBound (by omega) (by omega))
  have hgW_ev : gWarp.eval env = some (if t / 32 < min ((sz.SFK + 3) / 4 - cid.y * 16) 16 then 1 else 0) :=
    eval_of_evalInt (M₀ := M₀) isPureInt_gWarp (evalInt_pnot_ge_u32 hwarp_ev hwBound (by omega) (by omega))
  have hgL_imp : gLane.eval env ≠ some 0 → cid.x * 128 + (t % 32) * 4 + 3 < sz.MN := by
    intro hne; rw [hgL_ev] at hne
    have hlt : t % 32 < min (sz.MN - cid.x * 128) 128 / 4 := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    have := F.hmn_mod4
    omega
  have hgW_imp : gWarp.eval env ≠ some 0 → cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 := by
    intro hne; rw [hgW_ev] at hne
    have hlt : t / 32 < min ((sz.SFK + 3) / 4 - cid.y * 16) 16 := by
      split_ifs at hne with h; exact h; exact absurd rfl hne
    omega
  refine ⟨hcond_ev, hgL_imp, hgW_imp, fun hgL hgW => ?_⟩
  have hcy16_64 := evalInt_mulWide_u32_const hcy_e (Int.natCast_nonneg _) (by have := F.hsfk_lt; omega) 16 (by decide)
  have hwarp64 := evalInt_cvt_u32_u64 hwarp_ev (Int.natCast_nonneg _) (by omega)
  have hpk64 := evalInt_add64_mod hcy16_64 hwarp64
  have hmn64 := evalInt_cvt_u32_u64 hp24_e (Int.natCast_nonneg _) (by have := F.hmn_lt; omega)
  have hmul := evalInt_mulLo64_mod hpk64 hmn64
  rw [emod_mul_l] at hmul
  have hcx64 := evalInt_cvt_u32_u64 hcx128_ev (Int.natCast_nonneg _) (by have := F.hmn_lt; omega)
  have hsum := evalInt_add64_mod hmul hcx64
  rw [emod_add_l] at hsum
  have hsh2 := evalInt_shl64_mod hsum (k := 2) (by decide)
  rw [emod_mul_l] at hsh2
  have hbase := evalInt_add64_mod hp8_e hsh2
  rw [emod_add_r] at hbase
  have hln16 := evalInt_mulWide_u32_const hln_e (Int.natCast_nonneg _) (by omega) 16 (by decide)
  have htot := evalInt_add64_mod hbase hln16
  rw [emod_add_l] at htot
  rw [eval_of_evalInt (M₀ := M₀) isPureInt_wAddr htot]
  congr 1; congr 1; push_cast; ring

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for DeepGEMM `pack_fp32_into_ue8m0` (`572964f7c0`, `sm90`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, any initial global memory `M₀` with
`M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address, EVERY multi-CTA
`SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. Packed-output global memory frame: every address `a` disjoint from all `PackedOutputCell`s
   retains `M₀.rd a`;
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 512)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      (CellFnMem.of g.global).cell a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hops_eq, site, entryRegs, bodyRegs, opSite, hloops_eq, hr38_eq, hr136_eq⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have F₀ := extract_pre_facts hC hpre₀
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
    sgrid_footprint_of_fpExecT_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        let cid := (L.cta c.val).ctaid
        let env : Var → Option ℤ := fun
          | .sreg .tidX   => some (tid.val : ℤ)
          | .sreg .laneid => some ((tid.val % 32 : ℕ) : ℤ)
          | .sreg .ctaidX => some (cid.x : ℤ)
          | .sreg .ctaidY => some (cid.y : ℤ)
          | .sreg .ctaidZ => some (cid.z : ℤ)
          | .param off w  =>
            match L.param.load off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have htid_lt : tid.val < 512 := hn ▸ tid.isLt
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcta_ntid : (L.cta c.val).ntid = some ⟨512, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid_eq]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgx_eq; have := F₀.hmn_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgy_eq; have := F₀.hsfk_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgz_eq; omega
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
            · subst hz
              simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                Dim3.size] at hv
              subst hv; exact ⟨rfl, by omega⟩
          sreg64 := fun sr hw _ _ _ hz => by
            cases sr <;> simp [env, SReg.width] at hw hz
          param := fun off w v hv z hz => by
            rw [hcta_param] at hv
            simp only [env] at hz
            rw [hv] at hz
            cases v with
            | int z' =>
              simp only at hz
              split_ifs at hz with hfit
              injection hz with hz; subst hz
              refine ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2],
                by simp [Val.Fits, hfit.1, hfit.2]⟩
            | num _ _ | pair _ _ => cases hz
        }
        have hp_env : ∀ off w, L.param.load off w = some (.int (paramInt L off w)) →
            0 ≤ paramInt L off w → paramInt L off w < 2 ^ w.bits →
            env (.param off w) = some (paramInt L off w) := by
          intro off w hld hlo hhi; dsimp only [env]; rw [hld]; simp [hlo, hhi]
        have hp8_e  := hp_env 8 .w64 F₀.hload_out F₀.hout_0 F₀.hout_lt
        have hp24_e := hp_env 24 .w32 F₀.hload_mn (by rw [F₀.hmn_eq]; omega)
          (by rw [F₀.hmn_eq]; simp [Width.bits]; have := F₀.hmn_lt; omega)
        have hp32_e := hp_env 32 .w32 F₀.hload_psk (by rw [F₀.hpsk_eq]; omega)
          (by rw [F₀.hpsk_eq]; simp [Width.bits]; have := F₀.hsfk_lt; omega)
        have hev₀ := eval_op (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl rfl hp8_e hp24_e hp32_e
        refine ⟨env, hok, (fun _ hp => nomatch hp), (by rw [hops_eq]; intro op hop; cases hop), ?_⟩
        rw [hloops_eq]
        intro vc hvc
        rw [List.mem_singleton] at hvc; subst hvc
        unfold SymLoopVCT.Valid
        intro _
        refine ⟨fun k => k = 0, rfl, ?_, ?_⟩
        · intro τ idx tInv hlk z hz
          simp only [List.lookup] at hlk
          split at hlk
          · rename_i h1
            rw [beq_iff_eq] at h1
            injection hlk with htInv; subst htInv
            have hτ : τ = .bits .w64 := SymRegs.tyCode_inj (congrArg Prod.fst h1)
            have hi : idx = 38 := congrArg Prod.snd h1
            subst hτ; subst hi; rw [hr38_eq]
            rwa [eval_updEnv_of_not_hasVar isPureInt_tRd38 (by decide : symTermHasVar (.iter 0) tRd38 = false)] at hz
          · split at hlk
            · rename_i h2
              rw [beq_iff_eq] at h2
              injection hlk with htInv; subst htInv
              have hτ : τ = .bits .w32 := SymRegs.tyCode_inj (congrArg Prod.fst h2)
              have hi : idx = 136 := congrArg Prod.snd h2
              subst hτ; subst hi; rw [hr136_eq]
              rwa [eval_updEnv_of_not_hasVar isPureInt_tR136 (by decide : symTermHasVar (.iter 0) tR136 = false)] at hz
            · cases hlk
        · intro k hk
          subst hk
          refine ⟨?_, (fun _ hsl => nomatch hsl), fun _ hcond => ?_⟩
          · intro op hop
            rw [List.mem_singleton] at hop; subst hop
            intro hpc
            have hgL' : gLane.eval (updEnv env (.iter 0) (some 0)) ≠ some 0 := hpc gLane List.mem_cons_self
            have hgW' : gWarp.eval (updEnv env (.iter 0) (some 0)) ≠ some 0 :=
              hpc gWarp (List.mem_cons_of_mem _ List.mem_cons_self)
            have hgL : gLane.eval env ≠ some 0 := by
              rwa [eval_updEnv_of_not_hasVar isPureInt_gLane (by decide : symTermHasVar (.iter 0) gLane = false)] at hgL'
            have hgW : gWarp.eval env ≠ some 0 := by
              rwa [eval_updEnv_of_not_hasVar isPureInt_gWarp (by decide : symTermHasVar (.iter 0) gWarp = false)] at hgW'
            have haddr₀ : wAddr.eval (updEnv env (.iter 0) (some 0)) =
                some ((paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz₀.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
              rw [eval_updEnv_of_not_hasVar isPureInt_wAddr (by decide : symTermHasVar (.iter 0) wAddr = false)]
              exact hev₀.2.2.2 hgL hgW
            refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
            refine ⟨rfl, fun sz s i hpre => ?_⟩
            have F := extract_pre_facts hC hpre
            have hcrim := hpre_all sz s i hpre
            have hp24_e' := hp_env 24 .w32 F.hload_mn (by rw [F.hmn_eq]; omega)
              (by rw [F.hmn_eq]; simp [Width.bits]; have := F.hmn_lt; omega)
            have hp32_e' := hp_env 32 .w32 F.hload_psk (by rw [F.hpsk_eq]; omega)
              (by rw [F.hpsk_eq]; simp [Width.bits]; have := F.hsfk_lt; omega)
            have hev := eval_op (M₀ := M₀) F cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl rfl hp8_e hp24_e' hp32_e'
            have hm_lt : cid.x * 128 + (tid.val % 32) * 4 + j < sz.MN := by have := hev.2.1 hgL; omega
            have hpk_lt : cid.y * 16 + tid.val / 32 < (sz.SFK + 3) / 4 := hev.2.2.1 hgW
            have haddr := hev.2.2.2 hgL hgW
            have hpoc0 := packedOutputCell_out (M₀ := M₀) F (cid.y * 16 + tid.val / 32)
              (cid.x * 128 + (tid.val % 32) * 4) hpk_lt (by omega)
            have hpocj := packedOutputCell_out (M₀ := M₀) F (cid.y * 16 + tid.val / 32)
              (cid.x * 128 + (tid.val % 32) * 4 + j) hpk_lt hm_lt
            have hmem0 := packedOutputCell_inMem hcrim hpoc0
            have haddr₀_env : wAddr.eval env =
                some ((paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz₀.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) :=
              hev₀.2.2.2 hgL hgW
            have heq := Option.some.inj (haddr₀_env.symm.trans haddr)
            have hmod : (paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64 =
                paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 : ℕ) : ℤ)) * 4 := by
              have hw : Width.w32.bytes = 4 := rfl
              rw [hw] at hmem0
              exact Int.emod_eq_of_lt hmem0.1 (by omega)
            have htarget : (((((paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz₀.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat + j * Width.w32.bytes : ℕ) : ℤ)) =
                paramInt L 8 .w64 + (((cid.y * 16 + tid.val / 32 : ℕ) : ℤ) * (sz.MN : ℤ) +
                ((cid.x * 128 + (tid.val % 32) * 4 + j : ℕ) : ℤ)) * 4 := by
              have hw : Width.w32.bytes = 4 := rfl
              rw [hw, Nat.cast_add, Nat.cast_mul, heq, hmod, Int.toNat_of_nonneg hmem0.1]
              push_cast; ring
            rwa [htarget]
          · rw [eval_updEnv_of_not_hasVar isPureInt_tCond (by decide : symTermHasVar (.iter 0) tCond = false)] at hcond
            exact absurd hev₀.1 hcond)
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hcrim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hpoc⟩
          have hm := packedOutputCell_inMem hcrim₀ (hpoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hcrim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hpoc⟩
          have hm := packedOutputCell_inMem hcrim₀ (hpoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hpoc⟩
    have h1 := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (hpoc sz₀ s₀ i₀ hpre₀)
    have hw : Width.w32.bytes = 4 := rfl
    rw [hw] at h1 ⊢
    rcases h1 with h1 | h1
    · right; exact_mod_cast h1
    · left; exact_mod_cast h1
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Concrete
