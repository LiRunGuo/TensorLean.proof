import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm100.flash_bwd_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_bwd_convert_dq_kernel` (`sm100_92dafa3090`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `flash::flash_bwd_convert_dq_kernel` (`kHeadDim=128, kBlockM=64, kBlockN=128, bf16, sm100`) directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for fixed-length (non-varlen) launches (`params.cu_seqlens_q = 0`), using `fpExecStmtA`
to prune the unreachable varlen `ld.global` branches cleanly.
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
open _ZN5flash27flash_bwd_convert_dq_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsEi
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_convert_dq_kernel_spec flash_bwd_convert_dq_kernel_In flash_bwd_convert_dq_kernel_Out)

namespace FA_2.flash_bwd_convert_dq_kernel.sm100_92dafa3090.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtA` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash27flash_bwd_convert_dq_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsEi"

private def t0 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)
private def t1 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t0
private def t2 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 576 .w64)) t1
private def t8 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) (.const 56)
private def t9 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t8
private def t10 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t2 t9
private def t11 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))
private def t12 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 552 .w64)) t11
private def t13 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t10 t12
private def t14 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
private def t15 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 600 .w64)) t14
private def t16 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t13 t15
private def t17 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 3)
private def t18 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t17
private def t25 : SymTerm := .app1 (.cvt false .w64 false .w32 .w32) t18
private def t26 : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 180 .w32)) t0
private def t31_eq : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
private def t31_ne : SymTerm := .app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
private def t31_m1 : SymTerm := .app2 (.setp .ne ⟨.s, .w32⟩) (.const 4294967295) (.const 4294967295)

private def row64 (r : ℕ) : SymTerm :=
  if r = 0 then t18 else .app2 (.ibin .add ⟨.s, .w64⟩) t18 (.const ((32 * r : ℕ) : ℤ))

private def rowBaseAddr (r : ℕ) : SymTerm :=
  let mulT := if r = 0
    then .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 576 .w64)) (row64 0)
    else .app2 (.ibin .mulLo ⟨.s, .w64⟩) (row64 r) (.var (.param 576 .w64))
  let sumT := .app2 (.ibin .add ⟨.s, .w64⟩) t16 mulT
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 480 .w64))
    (.app2 (.ibin .add ⟨.s, .w64⟩) sumT sumT)

private def dqAddr (r c : ℕ) : SymTerm :=
  if c = 0 then rowBaseAddr r
  else .app2 (.ibin .add ⟨.b, .w64⟩) (rowBaseAddr r) (.const 128)

private def colGuard (c : ℕ) : SymTerm :=
  let colT := if c = 0 then t8 else .app2 (.ibin .or ⟨.b, .w32⟩) t8 (.const 64)
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) colT (.var (.param 192 .w32)))

private def rowGuard (r : ℕ) : SymTerm :=
  let rowT := if r = 0 then t17 else .app2 (.ibin .add ⟨.s, .w32⟩) t25 (.const 32)
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) rowT t26)

private def fixedAssumes : List (SymTerm × Bool) :=
  [(t31_eq, true), (t31_ne, false), (t31_m1, false)]

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  let r := k / 2
  let c := k % 2
  match op with
  | .memStore _ (gc :: gr :: _) addr .w64 2 =>
    symTermEq gc (colGuard c) && symTermEq gr (rowGuard r) && symTermEq addr (dqAddr r c)
  | _ => false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 4)
  | k, op :: rest => decide (k < 4) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body) = true := by rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops, ∃ r < 2, ∃ col < 2, ∃ site pcRest,
        op = .memStore site (colGuard col :: rowGuard r :: pcRest) (dqAddr r col) .w64 2 := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.mp hop' with rfl | hmem
    · cases op' with
      | load _ _ _ _ _ | store _ _ _ _ _ => simp [matchOp] at hchk
      | memStore site pc addr w cnt =>
        cases pc with
        | nil => simp [matchOp] at hchk
        | cons gc pc1 =>
          cases pc1 with
          | nil => simp [matchOp] at hchk
          | cons gr pcRest =>
            cases w <;> simp [matchOp] at hchk
            by_cases hc2 : cnt = 2
            · subst hc2
              simp only [matchOp, Bool.and_eq_true] at hchk
              have hk := hchk.1.1
              have hgc := (symTermEq_iff _ _).mp hchk.1.2.1.1
              have hgr := (symTermEq_iff _ _).mp hchk.1.2.1.2
              have ha := (symTermEq_iff _ _).mp hchk.1.2.2
              exact ⟨k / 2, by omega, k % 2, by omega, site, pcRest, by rw [hgc, hgr, ha]⟩
            · exfalso
              have hm := hchk.1.2
              split at hm <;> simp_all
    · exact ih hchk.2 op' hmem

private theorem fpExec_spec :
    ∃ out : FpExecOut,
      fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops, ∃ r < 2, ∃ col < 2, ∃ site pcRest,
        op = .memStore site (colGuard col :: rowGuard r :: pcRest) (dqAddr r col) .w64 2 := by
  have hc := checkFp_eq
  cases h : fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body with
  | none => simp [h, checkFp] at hc
  | some out =>
    simp only [h, checkFp, Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨out, rfl, hc.1, mem_of_checkOps hc.2⟩

/-! ## 2. Pure `SymTerm` & Modular-64 Arithmetic Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

private theorem evalVal_eq_map_int_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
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

private theorem eval_of_evalInt_pure {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map Val.int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

private theorem nat_mul8_and56_lt256 (t : Nat) (ht : t < 256) :
    (t * 8) &&& 56 = (t % 8) * 8 := by
  have hc : (List.range 256).all (fun k => ((k * 8) &&& 56) == (k % 8) * 8) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc t (List.mem_range.mpr ht))

private theorem nat_col_or64_lt8 (r : Nat) (hr : r < 8) :
    (r * 8) ||| 64 = r * 8 + 64 := by
  have hc : (List.range 8).all (fun k => ((k * 8) ||| 64) == k * 8 + 64) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc r (List.mem_range.mpr hr))

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_mul_l (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
private theorem emod_mul_r (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mod64_fa2_dq (base sr sb sh cx64 col cy cz rowOff : ℤ) :
    (base +
      (((((sr * cx64 % 2 ^ 64 + col) % 2 ^ 64 + sb * cy % 2 ^ 64) % 2 ^ 64 +
          sh * cz % 2 ^ 64) % 2 ^ 64 + sr * rowOff % 2 ^ 64) % 2 ^ 64 +
       ((((sr * cx64 % 2 ^ 64 + col) % 2 ^ 64 + sb * cy % 2 ^ 64) % 2 ^ 64 +
          sh * cz % 2 ^ 64) % 2 ^ 64 + sr * rowOff % 2 ^ 64) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 =
    (base + (cy * signedBits .w64 sb + (cx64 + rowOff) * signedBits .w64 sr +
      cz * signedBits .w64 sh + col) * 2) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb : (cy * signedBits .w64 sb) % 2 ^ 64 = (cy * sb) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sb, ← Int.mul_emod]
  have hsr : ((cx64 + rowOff) * signedBits .w64 sr) % 2 ^ 64 = ((cx64 + rowOff) * sr) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sr, ← Int.mul_emod]
  have hsh : (cz * signedBits .w64 sh) % 2 ^ 64 = (cz * sh) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sh, ← Int.mul_emod]
  have hL :
      (((((sr * cx64 % 2 ^ 64 + col) % 2 ^ 64 + sb * cy % 2 ^ 64) % 2 ^ 64 +
          sh * cz % 2 ^ 64) % 2 ^ 64 + sr * rowOff % 2 ^ 64) % 2 ^ 64) =
      (sr * cx64 + col + sb * cy + sh * cz + sr * rowOff) % 2 ^ 64 := by
    simp only [emod_add_l, emod_add_r]
  have hR :
      (cy * signedBits .w64 sb + (cx64 + rowOff) * signedBits .w64 sr +
        cz * signedBits .w64 sh + col) % 2 ^ 64 =
      (cy * sb + (cx64 + rowOff) * sr + cz * sh + col) % 2 ^ 64 := by
    rw [Int.add_emod _ col, Int.add_emod _ (cz * signedBits .w64 sh),
      Int.add_emod (cy * signedBits .w64 sb), hsb, hsr, hsh,
      ← Int.add_emod (cy * sb), ← Int.add_emod _ (cz * sh), ← Int.add_emod _ col]
  have hL2 : (base + ((sr * cx64 + col + sb * cy + sh * cz + sr * rowOff) % 2 ^ 64 +
        (sr * cx64 + col + sb * cy + sh * cz + sr * rowOff) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 =
      (base + (sr * cx64 + col + sb * cy + sh * cz + sr * rowOff) * 2) % 2 ^ 64 := by
    rw [Int.add_emod (_ % 2 ^ 64), Int.emod_emod,
      ← Int.add_emod (sr * cx64 + col + sb * cy + sh * cz + sr * rowOff), emod_add_r]
    congr 1; ring
  have hR2 : (base + (cy * signedBits .w64 sb + (cx64 + rowOff) * signedBits .w64 sr +
        cz * signedBits .w64 sh + col) * 2) % 2 ^ 64 =
      (base + (cy * sb + (cx64 + rowOff) * sr + cz * sh + col) * 2) % 2 ^ 64 := by
    rw [Int.add_emod base, Int.mul_emod _ 2, hR, ← Int.mul_emod _ 2, ← Int.add_emod base]
  rw [hL, hL2, hR2]
  congr 1; congr 1; ring

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (bas : Basic)
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  cases bas with
  | s =>
    show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
    rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]
  | b | u | f => rfl

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

private theorem evalInt_shr32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (bas : Basic) {k : ℕ} (hk : k < 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨bas, .w32⟩) a (.const (k : ℤ))) =
      some (((if bas = .s then toSigned .w32 x else x) / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  have hx64 : x < 2 ^ 64 := lt_trans hx1 (by decide)
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx64]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  have hx64 : x < 2 ^ 64 := lt_trans hx1 (by decide)
  rw [Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Cmp.eval, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp only [sx, sy, decide_eq_true_eq]

private theorem evalInt_setp_s64_eq_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_setp_s64_ne_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .ne ⟨.s, .w64⟩) a (.const 0)) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_and_56 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {t : Nat}
    (ha : evalInt env M a = some ((t * 8 : ℕ) : ℤ)) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 56)) = some (((t % 8) * 8 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : (((t * 8 : ℕ) : ℤ) % 2 ^ 32).toNat = t * 8 := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; exact Int.toNat_natCast _
  have h2 : ((56 : ℤ) % 2 ^ 32).toNat = 56 := by decide
  rw [h1, h2, nat_mul8_and56_lt256 t ht]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem evalInt_or_64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {r : Nat}
    (ha : evalInt env M a = some ((r * 8 : ℕ) : ℤ)) (hr : r < 8) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a (.const 64)) = some ((r * 8 + 64 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : (((r * 8 : ℕ) : ℤ) % 2 ^ 32).toNat = r * 8 := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; exact Int.toNat_natCast _
  have h2 : ((64 : ℤ) % 2 ^ 32).toNat = 64 := by decide
  rw [h1, h2, nat_col_or64_lt8 r hr]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ## 3. Launch Precondition Extraction & Output-Cell Bridge -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx      : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hgy      : L.nctaid.y = sz.B
  hgz      : L.nctaid.z = sz.H
  hB_lt    : (sz.B : ℤ) < 2 ^ 31
  hH_lt    : (sz.H : ℤ) < 2 ^ 31
  hlq_pos  : 0 ≤ paramInt L 180 .w32
  hlq_lt   : paramInt L 180 .w32 < 2 ^ 31
  hD_le    : sz.D ≤ 128
  hD_mod8  : sz.D % 8 = 0
  hD_eq    : paramInt L 192 .w32 = (sz.D : ℤ)
  hseq_eq  : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hload_224 : MemRead.load L.param 224 .w64 = some (.int 0)
  hload_480 : MemRead.load L.param 480 .w64 = some (.int (paramInt L 480 .w64))
  hload_552 : MemRead.load L.param 552 .w64 = some (.int (paramInt L 552 .w64))
  hload_576 : MemRead.load L.param 576 .w64 = some (.int (paramInt L 576 .w64))
  hload_600 : MemRead.load L.param 600 .w64 = some (.int (paramInt L 600 .w64))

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
    (hgy_pos : 0 < L.nctaid.y)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp96  := cuda_param_facts hC "params.h" 96  (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp480 := cuda_param_facts hC "params.dq_ptr" 480 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp552 := cuda_param_facts hC "params.dq_batch_stride" 552 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp576 := cuda_param_facts hC "params.dq_row_stride" 576 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp600 := cuda_param_facts hC "params.dq_head_stride" 600 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, hcu0]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, h_seq, _, _, h_B, h_H, h_D, _, _, _, _, _, _, _, _, _, _, _, h_grid, _, h_d_b, _⟩
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := h_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp176.2.1] at this
    omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    have := h_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp96.2.1] at this
    omega
  have hD_sb : signedBits .w32 (paramInt L 192 .w32) = (sz.D : ℤ) := by
    have := h_D ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp192.2.1] at this
    omega
  have hD_eq : paramInt L 192 .w32 = (sz.D : ℤ) := by
    have h1 := hp192.2.2.1; have h2 := hp192.2.2.2
    dsimp [signedBits, Width.bits] at hD_sb h2; split_ifs at hD_sb <;> omega
  have hD_props : sz.D ≤ 128 ∧ sz.D % 8 = 0 := by
    have := h_d_b ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp192.2.1, hD_sb] at this
    omega
  have hgrid_raw : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ∧
      L.nctaid.y = sz.B ∧ L.nctaid.z = sz.H := by
    have h0 := h_grid ⟨⟨0, by decide⟩, ()⟩
    have h1 := h_grid ⟨⟨1, by decide⟩, ()⟩
    have h2 := h_grid ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp180.2.1, hp176.2.1, hp96.2.1, hB_sb, hH_sb] at h0 h1 h2
    exact ⟨h0, by omega, by omega⟩
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by
    have := hC.2.2.1; rw [hgrid_raw.2.1] at this; omega
  have hH_lt : (sz.H : ℤ) < 2 ^ 31 := by
    have := hC.2.2.2.1; rw [hgrid_raw.2.2] at this; omega
  have hB0 : 0 < sz.B := by omega
  have hlq_bounds : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := by
    have := h_seq ⟨⟨0, hB0⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint224, hp180.2.1] at this
    have h1 := hp180.2.2.1; have h2 := hp180.2.2.2
    dsimp [signedBits, Width.bits] at this h2; split_ifs at this <;> omega
  have hlq_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hgx : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64 := by
    have h1 := hgrid_raw.1
    rw [hlq_sb] at h1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
    omega
  have hseq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := by
    intro b
    have := h_seq ⟨b, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint224, hp180.2.1, hlq_sb] at this
    omega
  exact ⟨hgx, hgrid_raw.2.1, hgrid_raw.2.2, hB_lt, hH_lt, hlq_bounds.1, hlq_bounds.2,
    hD_props.1, hD_props.2, hD_eq, hseq_eq,
    hp180.1, hp192.1, hcu0, hp480.1, hp552.1, hp576.1, hp600.1⟩

private theorem outputCell_dq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : (row : ℤ) < paramInt L 180 .w32) (hh : h < sz.H) (hd : d < sz.D) :
    let aZ : ℤ := paramInt L 480 .w64 +
      ((b : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
       (row : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
       (h : ℤ) * signedBits .w64 (paramInt L 600 .w64) + (d : ℤ)) * 2
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w16 := by
  intro aZ
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  have hint480 : MemRead.intAt? L.param 480 .w64 = some (paramInt L 480 .w64) := by simp [MemRead.intAt?, F.hload_480]
  have hint552 : MemRead.intAt? L.param 552 .w64 = some (paramInt L 552 .w64) := by simp [MemRead.intAt?, F.hload_552]
  have hint576 : MemRead.intAt? L.param 576 .w64 = some (paramInt L 576 .w64) := by simp [MemRead.intAt?, F.hload_576]
  have hint600 : MemRead.intAt? L.param 600 .w64 = some (paramInt L 600 .w64) := by simp [MemRead.intAt?, F.hload_600]
  have hsq : row < sz.seqlen_q ⟨b, hb⟩ := by have := F.hseq_eq ⟨b, hb⟩; omega
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hsq⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    hint224, hint480, hint552, hint576, hint600]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w64 ∧
  ∀ k < 4, ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 * k : ℕ) : ℤ) .w16

/-! ## 4. Exact Evaluation of Static Assumptions & All 4 Stores -/

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (ht : t < 256)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp192 : env (.param 192 .w32) = some (paramInt L 192 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp480 : env (.param 480 .w64) = some (paramInt L 480 .w64))
    (hp552 : env (.param 552 .w64) = some (paramInt L 552 .w64))
    (hp576 : env (.param 576 .w64) = some (paramInt L 576 .w64))
    (hp600 : env (.param 600 .w64) = some (paramInt L 600 .w64)) :
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    ∀ r < 2, ∀ c < 2,
      let row : ℕ := cid.x * 64 + t / 8 + 32 * r
      let col : ℕ := (t % 8) * 8 + 64 * c
      (colGuard c).eval env = some (if col < sz.D then 1 else 0) ∧
      (rowGuard r).eval env = some (if ((row : ℤ) < paramInt L 180 .w32) then 1 else 0) ∧
      (dqAddr r c).eval env =
        some ((paramInt L 480 .w64 +
          ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
           (row : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) + (col : ℤ)) * 2) % 2 ^ 64) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hlq_pos := F.hlq_pos
  have hlq_lt := F.hlq_lt
  have hcx_b : (cid.x : ℤ) * 64 < paramInt L 180 .w32 := by
    have : (cid.x : ℤ) < (paramInt L 180 .w32 + 63) / 64 := by rw [← F.hgx]; exact_mod_cast hcx_lt
    omega
  have hcy_b : cid.y < sz.B := F.hgy ▸ hcy_lt
  have hcz_b : cid.z < sz.H := F.hgz ▸ hcz_lt
  have hB_lt := F.hB_lt
  have hH_lt := F.hH_lt
  have hD_le := F.hD_le
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_ev : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcz]
  have hp180_ev : evalInt venv M₀ (.var (.param 180 .w32)) = some (paramInt L 180 .w32) := by
    simp [evalInt, SymTerm.evalVal, venv, hp180]
  have hp192_ev : evalInt venv M₀ (.var (.param 192 .w32)) = some (sz.D : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp192, F.hD_eq]
  have hp224_ev : evalInt venv M₀ (.var (.param 224 .w64)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, venv, hp224]
  have hp480_ev : evalInt venv M₀ (.var (.param 480 .w64)) = some (paramInt L 480 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp480]
  have hp552_ev : evalInt venv M₀ (.var (.param 552 .w64)) = some (paramInt L 552 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp552]
  have hp576_ev : evalInt venv M₀ (.var (.param 576 .w64)) = some (paramInt L 576 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp576]
  have hp600_ev : evalInt venv M₀ (.var (.param 600 .w64)) = some (paramInt L 600 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp600]
  have ht31_eq_ev : evalInt venv M₀ t31_eq = some 1 := evalInt_setp_s64_eq_zero hp224_ev
  have ht31_ne_ev : evalInt venv M₀ t31_ne = some 0 := evalInt_setp_s64_ne_zero hp224_ev
  constructor
  · intro p hp
    dsimp only [fixedAssumes] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht31_eq_ev
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht31_ne_ev
    · rfl
  · have ht0_ev : evalInt venv M₀ t0 = some ((cid.x * 64 : ℕ) : ℤ) := by
      unfold t0
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((6 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 6) (by decide) hcx_ev]
      congr 1; push_cast; omega
    have ht1_ev : evalInt venv M₀ t1 = some ((cid.x * 64 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u64 ht0_ev (by omega) (by omega)
    have ht2_ev : evalInt venv M₀ t2 = some ((paramInt L 576 .w64 * ((cid.x * 64 : ℕ) : ℤ)) % 2 ^ 64) :=
      evalInt_mulLo64 hp576_ev ht1_ev
    have htshl3_ev : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) = some ((t * 8 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const ((3 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 3) (by decide) htid_ev]
      congr 1; push_cast; omega
    have ht8_ev : evalInt venv M₀ t8 = some (((t % 8) * 8 : ℕ) : ℤ) := by
      unfold t8; exact evalInt_and_56 htshl3_ev ht
    have ht9_ev : evalInt venv M₀ t9 = some (((t % 8) * 8 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u64 ht8_ev (by omega) (by omega)
    have ht10_ev := evalInt_add64 .s ht2_ev ht9_ev
    have ht11_ev : evalInt venv M₀ t11 = some (cid.y : ℤ) :=
      evalInt_cvt_u32_u64 hcy_ev (by omega) (by omega)
    have ht12_ev := evalInt_mulLo64 hp552_ev ht11_ev
    have ht13_ev := evalInt_add64 .s ht10_ev ht12_ev
    have ht14_ev : evalInt venv M₀ t14 = some (cid.z : ℤ) :=
      evalInt_cvt_u32_u64 hcz_ev (by omega) (by omega)
    have ht15_ev := evalInt_mulLo64 hp600_ev ht14_ev
    have ht16_ev := evalInt_add64 .s ht13_ev ht15_ev
    have ht17_ev : evalInt venv M₀ t17 = some ((t / 8 : ℕ) : ℤ) := by
      unfold t17
      change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((3 : ℕ) : ℤ))) = _
      rw [evalInt_shr32 (bas := .u) (k := 3) (by decide) htid_ev]
      congr 1; simp; omega
    have ht18_ev : evalInt venv M₀ t18 = some ((t / 8 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u64 ht17_ev (by omega) (by omega)
    have ht25_ev : evalInt venv M₀ t25 = some ((t / 8 : ℕ) : ℤ) :=
      evalInt_cvt_u64_u32 ht18_ev (by omega) (by omega)
    have ht26_ev : evalInt venv M₀ t26 = some (paramInt L 180 .w32 - ((cid.x * 64 : ℕ) : ℤ)) := by
      unfold t26; rw [evalInt_sub32 hp180_ev ht0_ev]
      congr 1; exact Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; omega)
    intro r hr c hc
    have hrow64_ev : evalInt venv M₀ (row64 r) = some ((t / 8 + 32 * r : ℕ) : ℤ) := by
      unfold row64
      split_ifs with h0
      · subst h0; simpa using ht18_ev
      · rw [evalInt_add64 .s ht18_ev (evalInt_const venv M₀ ((32 * r : ℕ) : ℤ))]
        congr 1; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hbase_ev : evalInt venv M₀ (rowBaseAddr r) =
        some ((paramInt L 480 .w64 +
          ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
           ((cid.x * 64 + t / 8 + 32 * r : ℕ) : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) + (((t % 8) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
      unfold rowBaseAddr t16 t15 t13 t12 t10
      dsimp only
      have hmul : evalInt venv M₀ (if r = 0
          then .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 576 .w64)) (row64 0)
          else .app2 (.ibin .mulLo ⟨.s, .w64⟩) (row64 r) (.var (.param 576 .w64))) =
          some ((paramInt L 576 .w64 * ((t / 8 + 32 * r : ℕ) : ℤ)) % 2 ^ 64) := by
        split_ifs with hr0
        · subst hr0; exact evalInt_mulLo64 hp576_ev hrow64_ev
        · rw [evalInt_mulLo64 hrow64_ev hp576_ev]; congr 1; congr 1; ring
      have hsum := evalInt_add64 .s ht16_ev hmul
      have hdbl := evalInt_add64 .s hsum hsum
      rw [evalInt_add64 .s hp480_ev hdbl]
      congr 1
      rw [mod64_fa2_dq (paramInt L 480 .w64) (paramInt L 576 .w64) (paramInt L 552 .w64)
        (paramInt L 600 .w64) ((cid.x * 64 : ℕ) : ℤ) (((t % 8) * 8 : ℕ) : ℤ)
        (cid.y : ℤ) (cid.z : ℤ) ((t / 8 + 32 * r : ℕ) : ℤ)]
      congr 1; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · have hpure : isPureInt (colGuard c) = true := by
        unfold colGuard t8; split_ifs <;> rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      by_cases hc0 : c = 0
      · subst hc0
        dsimp only [colGuard]
        simp only [show (0 : ℕ) = 0 from rfl, ↓reduceIte]
        have hge := evalInt_setp_s32_ge ht8_ev hp192_ev (by omega) (by omega) (by omega) (by omega)
        rw [evalInt_pnot hge]; congr 1; split_ifs <;> omega
      · have hc1 : c = 1 := by omega
        subst hc1
        dsimp only [colGuard]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have hor : evalInt venv M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t8 (.const 64)) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
          evalInt_or_64 ht8_ev (Nat.mod_lt t (by decide))
        have hge := evalInt_setp_s32_ge hor hp192_ev (by omega) (by omega) (by omega) (by omega)
        rw [evalInt_pnot hge]; congr 1; split_ifs <;> omega
    · have hpure : isPureInt (rowGuard r) = true := by
        unfold rowGuard t26 t25 t18 t17 t0; split_ifs <;> rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      by_cases hr0 : r = 0
      · subst hr0
        dsimp only [rowGuard]
        simp only [show (0 : ℕ) = 0 from rfl, ↓reduceIte]
        have hge := evalInt_setp_s32_ge ht17_ev ht26_ev (by omega) (by omega) (by push_cast; omega) (by push_cast; omega)
        rw [evalInt_pnot hge]; congr 1; push_cast; split_ifs <;> omega
      · have hr1 : r = 1 := by omega
        subst hr1
        dsimp only [rowGuard]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have hadd : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t25 (.const 32)) = some ((t / 8 + 32 : ℕ) : ℤ) := by
          rw [evalInt_add32 ht25_ev (evalInt_const venv M₀ 32)]; congr 1; push_cast; omega
        have hge := evalInt_setp_s32_ge hadd ht26_ev (by omega) (by omega) (by push_cast; omega) (by push_cast; omega)
        rw [evalInt_pnot hge]; congr 1; push_cast; split_ifs <;> omega
    · have hpure : isPureInt (dqAddr r c) = true := by
        unfold dqAddr rowBaseAddr row64 t18 t17 t16 t15 t14 t13 t12 t11 t10 t9 t8 t2 t1 t0
        split_ifs <;> rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      unfold dqAddr
      split_ifs with hc0
      · subst hc0; simpa using hbase_ev
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [evalInt_add64 .b hbase_ev (evalInt_const venv M₀ 128)]
        congr 1
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        congr 1; push_cast; ring

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_bwd_convert_dq_kernel` (`sm100_92dafa3090`):
For ANY fixed-length (non-varlen: `params.cu_seqlens_q = 0`) launch `L` satisfying
`CudaLaunchFits memSpec L` and any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair`
cell strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g`
from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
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
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have hgy_pos : 0 < L.nctaid.y := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy_lt
        have F₀ := extract_pre_facts hC hcu0 hgy_pos hpre₀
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
        have hcx_lt32 : cid.x < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgx; have := F₀.hlq_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgy; have := F₀.hB_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgz; have := F₀.hH_lt; omega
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
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp192 := mk_p "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 : env (.param 224 .w64) = some 0 := by
          dsimp only [env]; rw [hcu0]; simp [Width.bits]
        have hp480 := mk_p "params.dq_ptr" 480 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp552 := mk_p "params.dq_batch_stride" 552 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp576 := mk_p "params.dq_row_stride" 576 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp600 := mk_p "params.dq_head_stride" 600 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp180 hp192 hp224 hp480 hp552 hp576 hp600
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        obtain ⟨r, hr, col, hcol, site, pcRest, rfl⟩ := hops_mem op hop
        intro hpc
        have hgc_ne := hpc (colGuard col) List.mem_cons_self
        have hgr_ne := hpc (rowGuard r) (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hgc₀, hgr₀, haddr₀⟩ := hev₀.2 r hr col hcol
        rw [hgc₀] at hgc_ne
        rw [hgr₀] at hgr_ne
        have hcol_lt₀ : (tid.val % 8) * 8 + 64 * col < sz₀.D := by
          split_ifs at hgc_ne with h
          · exact h
          · exact absurd rfl hgc_ne
        have hrow_lt₀ : ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) < paramInt L 180 .w32 := by
          split_ifs at hgr_ne with h
          · exact h
          · exact absurd rfl hgr_ne
        refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
        refine ⟨rfl, fun k hk sz s i hpre => ?_⟩
        have F := extract_pre_facts hC hcu0 hgy_pos hpre
        have hvim := hpre_all sz s i hpre
        have hev := eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp180 hp192 hp224 hp480 hp552 hp576 hp600
        obtain ⟨hgc_e, hgr_e, haddr_e⟩ := hev.2 r hr col hcol
        have hgc_ne' := hpc (colGuard col) List.mem_cons_self
        have hgr_ne' := hpc (rowGuard r) (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hgc_e] at hgc_ne'
        rw [hgr_e] at hgr_ne'
        have hcol_base : (tid.val % 8) * 8 + 64 * col < sz.D := by
          split_ifs at hgc_ne' with h
          · exact h
          · exact absurd rfl hgc_ne'
        have hrow_lt : ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) < paramInt L 180 .w32 := hrow_lt₀
        have hcol_lt : (tid.val % 8) * 8 + 64 * col + 4 * j + k < sz.D := by
          have hd8 := F.hD_mod8; omega
        have hoc0 := outputCell_dq (M₀ := M₀) F cid.y
          (cid.x * 64 + tid.val / 8 + 32 * r) cid.z ((tid.val % 8) * 8 + 64 * col)
          (F.hgy ▸ hcy_lt) hrow_lt (F.hgz ▸ hcz_lt) hcol_base
        have hoc := outputCell_dq (M₀ := M₀) F cid.y
          (cid.x * 64 + tid.val / 8 + 32 * r) cid.z ((tid.val % 8) * 8 + 64 * col + 4 * j + k)
          (F.hgy ▸ hcy_lt) hrow_lt (F.hgz ▸ hcz_lt) hcol_lt
        have hmem0 := outputCell_inMem hvim hoc0
        have heq := Option.some.inj (haddr₀.symm.trans haddr_e)
        have hmod : (paramInt L 480 .w64 +
            ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
             ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
             (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) +
             (((tid.val % 8) * 8 + 64 * col : ℕ) : ℤ)) * 2) % 2 ^ 64 =
            paramInt L 480 .w64 +
            ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
             ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
             (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) +
             (((tid.val % 8) * 8 + 64 * col : ℕ) : ℤ)) * 2 := by
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hmem0
          exact Int.emod_eq_of_lt hmem0.1 (by omega)
        have hpZ_eq : ((((paramInt L 480 .w64 +
            ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
             ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
             (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) +
             (((tid.val % 8) * 8 + 64 * col : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w64.bytes + 2 * k : ℕ) : ℤ) =
            paramInt L 480 .w64 +
            ((cid.y : ℤ) * signedBits .w64 (paramInt L 552 .w64) +
             ((cid.x * 64 + tid.val / 8 + 32 * r : ℕ) : ℤ) * signedBits .w64 (paramInt L 576 .w64) +
             (cid.z : ℤ) * signedBits .w64 (paramInt L 600 .w64) +
             (((tid.val % 8) * 8 + 64 * col + 4 * j + k : ℕ) : ℤ)) * 2 := by
          have hw64 : Width.w64.bytes = 8 := rfl
          rw [hw64, Nat.cast_add, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
          push_cast; ring
        rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc 3 (by decide) sz₀ s₀ i₀ hpre₀)
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hm
          have hm2 : b + 8 ≤ 2 ^ 64 := by
            have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            omega
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc 3 (by decide) sz₀ s₀ i₀ hpre₀)
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hm
          have hm2 : b + 8 ≤ 2 ^ 64 := by
            have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            omega
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hoc⟩
    have hk := fun k (h : k < 4) => ha sz₀ s₀ i₀ hpre₀ ((b + 2 * k : ℕ) : ℤ) .w16 (Or.inl (hoc k h sz₀ s₀ i₀ hpre₀))
    have h0 := hk 0 (by decide)
    have h1 := hk 1 (by decide)
    have h2 := hk 2 (by decide)
    have h3 := hk 3 (by decide)
    have hw16 : Width.w16.bytes = 2 := rfl
    have hw64 : Width.w64.bytes = 8 := rfl
    rw [hw16] at h0 h1 h2 h3
    rw [hw64]
    push_cast at h0 h1 h2 h3
    rcases h0 with h0 | h0
    · right; exact_mod_cast h0
    · rcases h1 with h1 | h1
      · exfalso; omega
      · rcases h2 with h2 | h2
        · exfalso; omega
        · rcases h3 with h3 | h3
          · exfalso; omega
          · left; exact_mod_cast (show (b : ℤ) + 8 ≤ (a : ℤ) by omega)
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_bwd_convert_dq_kernel.sm100_92dafa3090.Concrete
