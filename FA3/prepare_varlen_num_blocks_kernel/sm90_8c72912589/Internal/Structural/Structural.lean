import FA3.prepare_varlen_num_blocks_kernel.sm90_8c72912589.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `prepare_varlen_num_blocks_kernel`
(`8c72912589`, `NumWarps=16`, `Sort=false`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN5flash32prepare_varlen_num_blocks_kernelILi16ELb0EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi
open CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
  (prepare_varlen_num_blocks_kernel_spec PrepareVarlen_In PrepareVarlen_State)

namespace FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t2 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)))
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 64 (Width.w32)))
private def t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (t3))
private def t5 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 992)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1)) (SymTerm.const 31))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t0))
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t7) (SymTerm.const 3968)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t7) (SymTerm.const 3968)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 1)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 124)) (SymTerm.const 16)) (SymTerm.const 32))
private def t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t10) (SymTerm.const 512)
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t10) (SymTerm.const 5))) (SymTerm.const 124)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 31))) (SymTerm.const 4)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.const 0)
private def t14 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 64 (Width.w32))))
private def t15 : SymTerm := SymTerm.app1 (Fn1.pnot) (t3)
private def t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 0)

private theorem summary_eq : summary =
  { ntid := 512
    params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (128, Width.w64), (120, Width.w64), (136, Width.w64)]
    writes := [
  { site := 41
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.var (Var.param 112 (Width.w64))
    bytes := 4
    span := 1
    elem := { view := 4, indices := [] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] },
  { site := 212
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 3, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] },
  { site := 216
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] },
  { site := 219
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] }
  ]
    reads := [
  { site := 66
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.const 0)))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 56
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t13)) (t15)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 92
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 0)) (t3))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 111
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.const 0)))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 101
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t16)) (t15)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 125
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.const 0))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 512 := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## 1b. Basic `EnvAgrees` and `evalInt` Helpers -/

private structure EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  tid : env .tid = some (.int t)
  ctaidX : env (.sreg .ctaidX) = some (.int cid.x)
  ctaidY : env (.sreg .ctaidY) = some (.int cid.y)
  ctaidZ : env (.sreg .ctaidZ) = some (.int cid.z)
  param : ∀ o w, env (.param o w) = MemRead.load L.param o w

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t none 0) where
  tid := rfl
  ctaidX := rfl
  ctaidY := rfl
  ctaidZ := rfl
  param _ _ := rfl

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜)
    {o : Nat} {w : Width} {z : ℤ} (hl : MemRead.load L.param o w = some (.int z)) :
    evalInt env M₀ (.var (.param o w)) = some z := by
  rw [evalInt, SymTerm.evalVal, he.param, hl]

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem evalInt_mulLo32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x * y) (hhi : x * y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) (hc : evalInt env M₀ c = some z)
    (hlo : 0 ≤ x * y + z) (hhi : x * y + z < 2 ^ 31) :
    evalInt env M₀ (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_mulWide_s32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, ITy.read, Width.dbl, Width.bits, toSigned, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hmul : 0 ≤ x * y ∧ x * y < 2 ^ 64 := ⟨by nlinarith, by nlinarith⟩
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  have hy' : ¬ (2 ^ (32 - 1) ≤ y) := by omega
  simp only [hx', hy', ↓reduceIte]
  exact Int.emod_eq_of_lt hmul.1 hmul.2

private theorem evalInt_cvt_s32_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some x := by
  rw [evalInt_cvt_s32_s64 ha]
  congr 1
  simp only [toSigned, Width.bits]
  have hxmod : x % 2 ^ 32 = x := by omega
  rw [hxmod]
  split_ifs <;> omega

private theorem evalInt_mulLo64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x * y) (hhi : x * y < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some (x * y) := by
  rw [evalInt_mulLo64 ha hb]
  congr 1; omega

private theorem evalInt_add64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x + y) (hhi : x + y < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some (x + y) := by
  rw [evalInt_add64 ha hb]
  congr 1; omega

private theorem evalInt_div_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 < y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false]
  have hyne : y ≠ 0 := by omega
  simp only [hyne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / y := Int.ediv_nonneg hx0 (by omega)
  have hqle : x / y ≤ x := Int.ediv_le_self y hx0
  omega

private theorem evalInt_rem_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 < y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false]
  have hyne : y ≠ 0 := by omega
  simp only [hyne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
  have hrlt : x % y < y := Int.emod_lt_of_pos x hy0
  omega

private theorem evalInt_shr_u32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some (x / (2 ^ k : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_setp_s32_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) a b) = some (if x = y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_s32_ne {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) a b) = some (if x ≠ y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_u32_gt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 32) :
    evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) a b) = some (if y < x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, reduceCtorEq, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]

private theorem evalInt_setp_s64_eq0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_pbin_or_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {p q : Prop} [Decidable p] [Decidable q]
    (ha : evalInt env M₀ a = some (if p then 1 else 0))
    (hb : evalInt env M₀ b = some (if q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .or) a b) = some (if p ∨ q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem evalInt_pbin_and_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {p q : Prop} [Decidable p] [Decidable q]
    (ha : evalInt env M₀ a = some (if p then 1 else 0))
    (hb : evalInt env M₀ b = some (if q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if p ∧ q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {p : Prop} [Decidable p]
    (ha : evalInt env M₀ a = some (if p then 1 else 0)) :
    evalInt env M₀ (.app1 .pnot a) = some (if ¬ p then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_pnot, Fn1.eval, Option.map_some]
  by_cases hp : p <;> simp [hp]

private theorem holdsIn_and_not_eq0_param {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {g : SymTerm} {off : Nat} {p : Prop} [Decidable p]
    (hload : MemRead.load L.param off .w64 = some (.int (paramInt L off .w64)))
    (hp0 : 0 ≤ paramInt L off .w64) (hplt : paramInt L off .w64 < 2 ^ 64)
    (he : EnvAgrees L cid t env)
    (hg : evalInt env M₀ g = some (if p then 1 else 0)) :
    HoldsIn env M₀ (.app2 (.pbin .and) g (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)))) ↔
      p ∧ paramInt L off .w64 ≠ 0 := by
  have hp := evalInt_env_param he M₀ hload
  have heq0 := evalInt_setp_s64_eq0 hp hp0 hplt
  have hnot0 := evalInt_pnot_ite heq0
  have hand := evalInt_pbin_and_ite hg hnot0
  rw [holdsIn_iff_evalInt hand]
  split_ifs <;> simp_all

/-! ## 1c. `launch_fits_of_cuda`, `view_forms`, `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"seqused_q", _, 0, .pointer (.int .w32 true), params[6]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"cu_seqlens_q", _, 0, .pointer (.int .w32 true), params[3]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"num_batch", _, 0, .int .w32 true, params[9]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"leftpad_k_ptr", _, 0, .pointer (.int .w32 true), params[8]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"seqused_k", _, 0, .pointer (.int .w32 true), params[7]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"cu_seqlens_k", _, 0, .pointer (.int .w32 true), params[4]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"cu_seqlens_k_new", _, 0, .pointer (.int .w32 true), params[5]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"tile_count_semaphore", _, 0, .pointer (.int .w32 true), params[16]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"num_nheads_in_l2_ptr", _, 0, .pointer (.int .w32 true), params[20]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"num_splits_dynamic_ptr", _, 0, .pointer (.int .w32 true), params[18]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"num_m_blocks_ptr", _, 0, .pointer (.int .w32 true), params[17]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"varlen_batch_idx_ptr", _, 0, .pointer (.int .w32 true), params[19]'(by decide), rfl, List.getElem_mem _, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) : Prop where
  hgx : (L.nctaid.x : ℤ) = ((sz.B : ℤ) + 991) / 992
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hload_64  : MemRead.load L.param 64  .w32 = some (.int (paramInt L 64  .w32))
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hp112     : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hp120     : 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hp128     : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ 64

  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hp144     : 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ 64
  hB_eq     : paramInt L 64 .w32 = (sz.B : ℤ)
  hB_lt     : (sz.B : ℤ) < 2 ^ 31
  hB_nw : (sz.B : ℤ) ≤ 496
  hB_nowrap : (((sz.B : ℤ) + 991) / 992 - 1) * 992 + 512 ≤ 2147483648
  h_vidx_none : s.varlen_batch_idx = none
  h_l2_opt  : paramInt L 144 .w64 = 0 → s.num_nheads_in_l2 = none
  h_sem_opt : paramInt L 112 .w64 = 0 → s.tile_count_semaphore = none

set_option maxHeartbeats 4000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} {i : PrepareVarlen_In sz.B}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (_hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz s := by
  have p64  := hL.intParam_facts (off := 64)  (w := .w32) (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)

  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, prepare_varlen_num_blocks_kernel_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h_B, h_varlen_opt, h_l2_opt_raw, h_sem_opt_raw, h_sort_ptr, h_nw, h_nowrap, h_grid, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p64.2.1, p112.2.1, p120.2.1, p128.2.1, p144.2.1] at h_B h_varlen_opt h_l2_opt_raw h_sem_opt_raw h_sort_ptr h_nw h_nowrap h_grid
  have hB_s := signedBits_eq_of_nonneg p64.2.2.1 p64.2.2.2 (Nat.cast_nonneg sz.B) h_B
  have hB_eq : paramInt L 64 .w32 = (sz.B : ℤ) := hB_s.2
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by have := hB_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
  have hs64 : signedBits .w32 (paramInt L 64 .w32) = (sz.B : ℤ) := h_B
  rw [hs64] at h_nw h_nowrap h_grid
  have htdiv : ((sz.B : ℤ) + 991).tdiv 992 = ((sz.B : ℤ) + 991) / 992 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [htdiv] at h_nowrap h_grid
  have hB_nw : (sz.B : ℤ) ≤ 496 := by omega
  have h_vidx_none : s.varlen_batch_idx = none := by
    rcases h136 : MemRead.intAt? L.param 136 .w64 with _ | v136
    · simp [h136] at h_sort_ptr
    · simp only [h136, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        SrcValue.int.injEq, beq_iff_eq] at h_sort_ptr h_varlen_opt
      have hv0 : v136 = 0 := by simpa using h_sort_ptr
      cases hs : s.varlen_batch_idx <;> simp [hs, hv0] at h_varlen_opt ⊢
  have h_l2_opt : paramInt L 144 .w64 = 0 → s.num_nheads_in_l2 = none := by
    intro h0; cases hs : s.num_nheads_in_l2 <;> simp [hs, h0] at h_l2_opt_raw ⊢
  have h_sem_opt : paramInt L 112 .w64 = 0 → s.tile_count_semaphore = none := by
    intro h0; cases hs : s.tile_count_semaphore <;> simp [hs, h0] at h_sem_opt_raw ⊢
  exact
    { hgx := by omega
      hgy := by omega
      hgz := by omega
      hload_64 := p64.1
      hload_112 := p112.1
      hint_112 := p112.2.1
      hp112 := p112.2.2
      hload_120 := p120.1
      hint_120 := p120.2.1
      hp120 := p120.2.2
      hload_128 := p128.1
      hint_128 := p128.2.1
      hp128 := p128.2.2
      hload_144 := p144.1
      hint_144 := p144.2.1
      hp144 := p144.2.2
      hB_eq := hB_eq
      hB_lt := hB_lt
      hB_nw := hB_nw
      hB_nowrap := by omega
      h_vidx_none := h_vidx_none
      h_l2_opt := h_l2_opt
      h_sem_opt := h_sem_opt }

private theorem holdsIn_sem_guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env) (ht : t < 512) :
    HoldsIn env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.var .tid) (.const 0))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 112 .w64)) (.const 0)))) ↔
      t = 0 ∧ paramInt L 112 .w64 ≠ 0 := by
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    rw [evalInt, SymTerm.evalVal, he.tid]
  have hp112 := evalInt_env_param he M₀ F.hload_112
  have hne := evalInt_setp_s32_ne htid_ev (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)
  have heq := evalInt_setp_s64_eq0 hp112 F.hp112.1 F.hp112.2
  have hor := evalInt_pbin_or_ite hne heq
  have hnot := evalInt_pnot_ite hor
  rw [holdsIn_iff_evalInt hnot]
  split_ifs <;> omega

/-! ## 2. Exact Evaluation of Index, Guard, Address, and Writer Terms (`Sort = false`) -/

private theorem nat_lor_mul32_add (a k : Nat) (ha : a < 32) :
    (a ||| (k * 32)) = k * 32 + a := by
  rw [Nat.or_comm, or_eq_add_of_dvd 5 (by exact ⟨k, by omega⟩) (by omega)]

private theorem evalInt_or32_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxlt, Int.emod_eq_of_lt hy0 hylt]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_batch_nosort {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 512) :
    let b : ℤ := (cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ)
    0 ≤ b ∧ b < 2 ^ 31 ∧
    evalInt env M₀ t0 = some ((t % 32 : ℕ) : ℤ) ∧
    evalInt env M₀ t1 = some ((t / 32 : ℕ) : ℤ) ∧
    evalInt env M₀ t2 = some b ∧
    evalInt env M₀ t5 = some (b * 4) ∧
    evalInt env M₀ t6 = some b ∧
    evalInt env M₀ t4 = some (if t % 32 < 31 ∧ b < (sz.B : ℤ) then 1 else 0) ∧
    (HoldsIn env M₀ t4 ↔ t % 32 < 31 ∧ b < (sz.B : ℤ)) := by
  intro b
  have hcx_le : (cid.x : ℤ) ≤ ((sz.B : ℤ) + 991) / 992 - 1 := by
    have := F.hgx; omega
  have hb0 : 0 ≤ b := by dsimp only [b]; omega
  have hblt : b < 2 ^ 31 := by
    dsimp only [b]
    have := F.hB_nowrap
    have hmul : (cid.x : ℤ) * 992 ≤ (((sz.B : ℤ) + 991) / 992 - 1) * 992 := by omega
    have ht_le : (t / 32 : ℕ) * 31 + (t % 32 : ℕ) < 512 := by omega
    omega
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    rw [evalInt, SymTerm.evalVal, he.tid]
  have ht0 : evalInt env M₀ t0 = some ((t % 32 : ℕ) : ℤ) := by
    unfold t0
    rw [evalInt_and32_b htid_ev (by omega) (by omega) (by decide) (by decide)]
    congr 1
    have h31 : (31 : ℤ).toNat = 2 ^ 5 - 1 := by decide
    rw [Int.toNat_natCast, h31, Nat.and_two_pow_sub_one_eq_mod]
  have ht1 : evalInt env M₀ t1 = some ((t / 32 : ℕ) : ℤ) := by
    unfold t1
    have hsh := evalInt_shr_u32_lit 5 (by decide) htid_ev (by omega) (by omega)
    rw [show evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5)) = _ from hsh]
    congr 1; try omega
  have hmul992 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992)) =
      some ((cid.x : ℤ) * 992) :=
    evalInt_mulLo32_exact (bas := .s) hcx_ev (evalInt_const env M₀ 992) (by omega) (by omega)
  have hor_ev : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t0
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992))) =
      some ((cid.x : ℤ) * 992 + (t % 32 : ℕ)) := by
    rw [evalInt_or32_b ht0 hmul992 (by omega) (by omega) (by omega) (by omega)]
    congr 1
    have h992 : ((cid.x : ℤ) * 992).toNat = (cid.x * 31) * 32 := by omega
    have hm32 : ((t % 32 : ℕ) : ℤ).toNat = t % 32 := Int.toNat_natCast _
    rw [hm32, h992, nat_lor_mul32_add (t % 32) (cid.x * 31) (by omega)]
    push_cast; ring
  have ht2 : evalInt env M₀ t2 = some b := by
    unfold t2
    rw [evalInt_madLo32_exact (bas := .s) ht1 (evalInt_const env M₀ 31) hor_ev (by omega) (by omega)]
    congr 1; dsimp only [b]; ring
  have ht5 : evalInt env M₀ t5 = some (b * 4) := by
    unfold t5
    exact evalInt_mulWide_s32_exact ht2 (evalInt_const env M₀ 4) (by omega) (by omega) (by omega) (by omega)
  have ht6 : evalInt env M₀ t6 = some b := by
    unfold t6
    have hc_cx := evalInt_cvt_s32_u64_exact hcx_ev (by omega) (by omega)
    have hm_cx := evalInt_mulLo64_exact (bas := .s) hc_cx (evalInt_const env M₀ 992) (by omega) (by omega)
    have hc_w := evalInt_cvt_s32_u64_exact ht1 (by omega) (by omega)
    have hm_w := evalInt_mulLo64_exact (bas := .s) hc_w (evalInt_const env M₀ 31) (by omega) (by omega)
    have ha1 := evalInt_add64_exact (bas := .s) hm_cx hm_w (by omega) (by omega)
    have hc_l := evalInt_cvt_s32_u64_exact ht0 (by omega) (by omega)
    exact evalInt_add64_exact (bas := .s) ha1 hc_l (by omega) (by omega)
  have ht4_ev : evalInt env M₀ t4 = some (if t % 32 < 31 ∧ b < (sz.B : ℤ) then 1 else 0) := by
    unfold t4 t3
    have hp64 : evalInt env M₀ (.var (.param 64 .w32)) = some (sz.B : ℤ) := by
      rw [← F.hB_eq]; exact evalInt_env_param he M₀ F.hload_64
    have heq31 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) t0 (.const 31)) =
        some (if ((t % 32 : ℕ) : ℤ) = 31 then 1 else 0) :=
      evalInt_setp_s32_eq ht0 (evalInt_const env M₀ 31) (by omega) (by omega) (by decide) (by decide)
    have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t2 (.var (.param 64 .w32))) =
        some (if (sz.B : ℤ) ≤ b then 1 else 0) :=
      evalInt_setp_s32_ge ht2 hp64 (by omega) (by omega) (by omega) F.hB_lt
    have hor := evalInt_pbin_or_ite heq31 hge
    have hnot := evalInt_pnot_ite hor
    rw [hnot]; congr 1; split_ifs <;> omega
  have ht4 : HoldsIn env M₀ t4 ↔ t % 32 < 31 ∧ b < (sz.B : ℤ) := by
    rw [holdsIn_iff_evalInt ht4_ev]; split_ifs <;> omega
  exact ⟨hb0, hblt, ht0, ht1, ht2, ht5, ht6, ht4_ev, ht4⟩

private theorem eval_writer_nosort {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b : ℕ} (hb : b < sz.B) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ)])
    evalInt env M₀ t8 = some ((b / 992 : ℕ) : ℤ) ∧
    evalInt env M₀ t10 = some (((b % 992) / 31 * 32 + (b % 992) % 31 : ℕ) : ℤ) := by
  intro env
  have hb_lt : (b : ℤ) < 2 ^ 31 := by have := F.hB_lt; omega
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ht7 : evalInt env M₀ t7 = some ((b : ℤ) * 4) := by
    unfold t7
    exact evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht8 : evalInt env M₀ t8 = some ((b / 992 : ℕ) : ℤ) := by
    unfold t8
    rw [evalInt_div_u64_exact ht7 (evalInt_const env M₀ 3968) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have ht9 : evalInt env M₀ t9 = some (((b % 992 : ℕ) : ℤ) * 4) := by
    unfold t9
    rw [evalInt_rem_u64_exact ht7 (evalInt_const env M₀ 3968) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have ht10 : evalInt env M₀ t10 = some (((b % 992) / 31 * 32 + (b % 992) % 31 : ℕ) : ℤ) := by
    unfold t10
    have hdiv4 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 4)) = some ((b % 992 : ℕ) : ℤ) := by
      rw [evalInt_div_u64_exact ht9 (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)]
      congr 1; omega
    have hrem31 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 4)) (.const 31)) =
        some (((b % 992) % 31 : ℕ) : ℤ) := by
      rw [evalInt_rem_u64_exact hdiv4 (evalInt_const env M₀ 31) (by omega) (by omega) (by decide) (by decide)]
      congr 1; try omega
    have hmul1 := evalInt_mulLo64_exact (bas := .u) hrem31 (evalInt_const env M₀ 1) (by omega) (by omega)
    have hdiv124 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 124)) = some (((b % 992) / 31 : ℕ) : ℤ) := by
      rw [evalInt_div_u64_exact ht9 (evalInt_const env M₀ 124) (by omega) (by omega) (by decide) (by decide)]
      congr 1; omega
    have hremnw : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 124)) (.const 16)) =
        some (((b % 992) / 31 : ℕ) : ℤ) := by
      rw [evalInt_rem_u64_exact hdiv124 (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      have hnw := F.hB_nw
      have hq_lt : (b % 992) / 31 < 16 := by omega
      congr 1; omega
    have hmul32 := evalInt_mulLo64_exact (bas := .u) hremnw (evalInt_const env M₀ 32) (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .u) hmul1 hmul32 (by omega) (by omega)]
    congr 1; omega
  exact ⟨ht8, ht10⟩

/-! ## 3. `CutsHold`, `ReadEventsLand`, and `WritesLand` -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ r hr
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ w hw cid t hgrid
  have F := launch_pre_facts hL hM hpre
  obtain ⟨hcx, _, _, ht⟩ := hgrid
  rw [summary_ntid] at ht
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · -- w0: tile_count_semaphore (view 4, indices = [])
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hgd' := (holdsIn_sem_guard F he ht).mp hgd
    have haddr : evalInt env M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) :=
      evalInt_env_param he M₀ F.hload_112
    refine ⟨_, rfl, _, rfl, [], rfl, paramInt L 112 .w64, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by simp [bumpLast, Spec.TensorLayout.withBuffer, Shape.InShape], fun e _ => ?_⟩
    refine ⟨paramInt L 112 .w64, .int .w32 true, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hint_112]
    · simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact (Int.emod_eq_of_lt F.hp112.1 F.hp112.2).symm
  · -- w1: num_nheads_in_l2 (view 3, indices = [t6])
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    obtain ⟨hb0, _, _, _, _, ht5, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨⟨_, hb_lt⟩, _⟩ := (holdsIn_and_not_eq0_param F.hload_144 F.hp144.1 F.hp144.2 he ht4_ev).mp hgd
    have haddr := evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_144) ht5
    have hidx_ev : ViewElem.indicesAt { view := 3, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    refine ⟨_, rfl, _, rfl, [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, ⟨⟩⟩
    change [(b_f : ℤ)] = [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] at he_idx
    injection he_idx with hbf
    refine ⟨paramInt L 144 .w64 + (b_f : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hint_144]
    · rw [hbf]; simp
  · -- w2: num_splits_dynamic (view 0, indices = [t6])
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    obtain ⟨hb0, _, _, _, _, ht5, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨_, hb_lt⟩ := ht4.mp hgd
    have haddr := evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_128) ht5
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    refine ⟨_, rfl, _, rfl, [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, ⟨⟩⟩
    change [(b_f : ℤ)] = [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] at he_idx
    injection he_idx with hbf
    refine ⟨paramInt L 128 .w64 + (b_f : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hint_128]
    · rw [hbf]; simp
  · -- w3: num_m_blocks (view 1, indices = [t6])
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    obtain ⟨hb0, _, _, _, _, ht5, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨_, hb_lt⟩ := ht4.mp hgd
    have haddr := evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_120) ht5
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    refine ⟨_, rfl, _, rfl, [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, ⟨⟩⟩
    change [(b_f : ℤ)] = [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] at he_idx
    injection he_idx with hbf
    refine ⟨paramInt L 120 .w64 + (b_f : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hint_120]
    · rw [hbf]; simp

/-! ## 4. No-Padding Helper, `OneWriter`, and `OutputPlaces` -/

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B)
      (i : PrepareVarlen_In sz.B) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hM _ hpre _ layout hlay o ho cid t iter hgrid hiter hgd idx hwidx
  have F := launch_pre_facts hL hM hpre
  obtain ⟨hcx, _, _, ht⟩ := hgrid
  rw [summary_ntid] at ht
  dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have he := envAgrees_cutIterEnv cuts L cid t
  rcases hw with rfl | rfl | rfl | rfl
  · cases hiter
    refine ⟨0, by decide, ?_⟩
    dsimp only [ViewElem.indicesAt] at hwidx
    injection hwidx with hidx; subst hidx
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    simp [bumpLast, Spec.TensorLayout.withBuffer, Shape.InShape]
  · cases hiter
    obtain ⟨hb0, _, _, _, _, _, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨⟨_, hb_lt⟩, _⟩ := (holdsIn_and_not_eq0_param F.hload_144 F.hp144.1 F.hp144.2 he ht4_ev).mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 3, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩; simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega
  · cases hiter
    obtain ⟨hb0, _, _, _, _, _, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨_, hb_lt⟩ := ht4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩; simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega
  · cases hiter
    obtain ⟨hb0, _, _, _, _, _, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx ht
    have ⟨_, hb_lt⟩ := ht4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t6] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [((cid.x : ℤ) * 992 + (t / 32 : ℕ) * 31 + (t % 32 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t6 = _ from ht6]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩; simp [bumpLast, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil]; omega

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.oneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜))
    (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts _ _ _ _ _ layout _ o _ _ cid cid' t t' iter₁ iter₂
    _ _ _ _ _ _ idx₁ _ _ idx₂ _ _ k₁ hk₁ k₂ hk₂ hbump
  have hlen : summary.writes.length = 4 := rfl
  have hw1 : summary.writes[n₁].span = 1 ∧ summary.writes[n₁].bytes = 4 := by
    match n₁, h₁ with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl⟩
  have hw2 : summary.writes[n₂].span = 1 ∧ summary.writes[n₂].bytes = 4 := by
    match n₂, h₂ with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl⟩
  have hk1 : k₁ = 0 := by omega
  have hk2 : k₂ = 0 := by omega
  subst hk1; subst hk2
  have hzero : ∀ l : List ℤ, bumpLast l 0 = l := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => cases tl with
      | nil => simp [bumpLast]
      | cons b rest => simp [bumpLast]; exact ih
  rw [hzero, hzero] at hbump
  exact ⟨hbump.symm, by omega, by omega⟩

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.outputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

/-! ## 6. `ElementsWritten` (Views 0, 1 Unconditional; View 2 Always `none` for `Sort=false`; Views 3, 4 When Present) -/

private theorem batch_writer_witness {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} (F : PreFacts L M₀ sz s) (cuts : CutVal)
    (b : Fin sz.B) :
    let cid : Dim3 := ⟨(b : ℕ) / 992, 0, 0⟩
    let tid : Nat := ((b : ℕ) % 992) / 31 * 32 + ((b : ℕ) % 992) % 31
    InGrid L summary.ntid cid tid ∧
    evalInt (cutIterEnv cuts L cid tid none 0) M₀ t4 = some (if tid % 32 < 31 ∧ (b : ℤ) < (sz.B : ℤ) then 1 else 0) ∧
    HoldsIn (cutIterEnv cuts L cid tid none 0) M₀ t4 ∧
    evalInt (cutIterEnv cuts L cid tid none 0) M₀ t6 = some (b : ℤ) ∧
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ)])) M₀ t8 = some (cid.x : ℤ) ∧
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ)])) M₀ t10 = some (tid : ℤ) := by
  intro cid tid
  have hb_lt : (b : ℕ) < sz.B := b.isLt
  have hcx : cid.x < L.nctaid.x := by
    dsimp only [cid]; have := F.hgx; omega
  have hcy : cid.y < L.nctaid.y := by dsimp only [cid]; rw [F.hgy]; decide
  have hcz : cid.z < L.nctaid.z := by dsimp only [cid]; rw [F.hgz]; decide
  have htid : tid < 512 := by
    dsimp only [tid]; have := F.hB_nw; omega
  have hgrid : InGrid L summary.ntid cid tid := ⟨hcx, hcy, hcz, summary_ntid.symm ▸ htid⟩
  have he := envAgrees_cutIterEnv cuts L cid tid
  obtain ⟨_, _, _, _, _, _, ht6, ht4_ev, ht4⟩ := eval_batch_nosort F he hcx htid
  have hdiv : tid / 32 = ((b : ℕ) % 992) / 31 := by dsimp only [tid]; omega
  have hmod : tid % 32 = ((b : ℕ) % 992) % 31 := by dsimp only [tid]; omega
  have hbeq : (cid.x : ℤ) * 992 + (tid / 32 : ℕ) * 31 + (tid % 32 : ℕ) = (b : ℤ) := by
    dsimp only [cid]; rw [hdiv, hmod]; omega
  rw [hbeq] at ht6 ht4_ev ht4
  have hgd : HoldsIn (cutIterEnv cuts L cid tid none 0) M₀ t4 :=
    ht4.mpr ⟨by rw [hmod]; omega, by omega⟩
  obtain ⟨hw8, hw10⟩ := eval_writer_nosort F cuts hb_lt
  exact ⟨hgrid, ht4_ev, hgd, ht6, hw8, hw10⟩

private theorem writerAt_batch {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {w : WriteEventSummary} {b : ℤ} {cid : Dim3} {tid : Nat}
    (hwl : w.loop = none)
    (hwcta : w.writerCta = [(.sreg .ctaidX, t8)])
    (hwth : w.writerThread = t10)
    (hcy : cid.y = 0) (hcz : cid.z = 0)
    (h8 : evalInt (withCutVal cuts (atIndices (launchEnv L) [b])) M₀ t8 = some (cid.x : ℤ))
    (h10 : evalInt (withCutVal cuts (atIndices (launchEnv L) [b])) M₀ t10 = some (tid : ℤ)) :
    w.writerAt L M₀ cuts [b] = some (cid, tid, 0) := by
  rw [WriteEventSummary.writerAt, hwl, hwcta, hwth]
  have hlx : List.lookup (Var.sreg .ctaidX) [(Var.sreg .ctaidX, t8)] = some t8 := rfl
  have hly : List.lookup (Var.sreg .ctaidY) [(Var.sreg .ctaidX, t8)] = none := rfl
  have hlz : List.lookup (Var.sreg .ctaidZ) [(Var.sreg .ctaidX, t8)] = none := rfl
  simp only [hlx, hly, hlz, h8, h10, Option.map_some, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]
  cases cid; simp only at hcy hcz; subst hcy; subst hcz; rfl

theorem elements_written_view0 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, ⟨⟩⟩
  obtain ⟨hgrid, _, hgd, ht6, hw8, hw10⟩ := batch_writer_witness F cuts b
  rw [summary_eq]
  refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl,
    ⟨(b : ℕ) / 992, 0, 0⟩, ((b : ℕ) % 992) / 31 * 32 + ((b : ℕ) % 992) % 31, 0,
    writerAt_batch rfl rfl rfl rfl rfl hw8 hw10, hgrid, rfl, hgd, by simp [runPos], ?_⟩
  simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, ht6, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos, List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero]; rfl

theorem elements_written_view1 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, ⟨⟩⟩
  obtain ⟨hgrid, _, hgd, ht6, hw8, hw10⟩ := batch_writer_witness F cuts b
  rw [summary_eq]
  refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl,
    ⟨(b : ℕ) / 992, 0, 0⟩, ((b : ℕ) % 992) / 31 * 32 + ((b : ℕ) % 992) % 31, 0,
    writerAt_batch rfl rfl rfl rfl rfl hw8 hw10, hgrid, rfl, hgd, by simp [runPos], ?_⟩
  simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, ht6, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos, List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero]; rfl

theorem view2_absent_under_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : PrepareVarlen_State sz.B} {i : PrepareVarlen_In sz.B}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    s.varlen_batch_idx = none :=
  (launch_pre_facts hL hM hpre).h_vidx_none

theorem elements_written_view3_when_present :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B)
      (cuts : CutVal),
      paramInt L 144 .w64 ≠ 0 →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[3]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 3 ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts h144 hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, ⟨⟩⟩
  obtain ⟨hgrid, ht4_ev, _, ht6, hw8, hw10⟩ := batch_writer_witness F cuts b
  have he := envAgrees_cutIterEnv cuts L ⟨(b : ℕ) / 992, 0, 0⟩ (((b : ℕ) % 992) / 31 * 32 + ((b : ℕ) % 992) % 31)
  have hgd3 := (holdsIn_and_not_eq0_param F.hload_144 F.hp144.1 F.hp144.2 he ht4_ev).mpr ⟨⟨by omega, by omega⟩, h144⟩
  rw [summary_eq]
  refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl,
    ⟨(b : ℕ) / 992, 0, 0⟩, ((b : ℕ) % 992) / 31 * 32 + ((b : ℕ) % 992) % 31, 0,
    writerAt_batch rfl rfl rfl rfl rfl hw8 hw10, hgrid, rfl, hgd3, by simp [runPos], ?_⟩
  simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, ht6, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos, List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero]; rfl

theorem elements_written_view4_when_present :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B)
      (cuts : CutVal),
      0 < L.nctaid.x ∧ paramInt L 112 .w64 ≠ 0 →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[4]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 4 ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts ⟨hgrid_pos, h112⟩ hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨⟩
  let cid : Dim3 := ⟨0, 0, 0⟩
  have hgrid : InGrid L summary.ntid cid 0 :=
    ⟨hgrid_pos, F.hgy.symm ▸ by decide, F.hgz.symm ▸ by decide, summary_ntid.symm ▸ by decide⟩
  have he := envAgrees_cutIterEnv cuts L cid 0
  have hgd := (holdsIn_sem_guard F he (by decide)).mpr ⟨rfl, h112⟩
  rw [summary_eq]
  refine ⟨_, List.Mem.head _, rfl, cid, 0, 0, ?_, hgrid, rfl, hgd, by simp [runPos], rfl⟩
  simp [WriteEventSummary.writerAt, evalInt, SymTerm.evalVal, cid]

/-- Every output element that is actually present (non-`none` in `Option.entries`) is written by a
derived grid writer under a non-empty CUDA grid (`0 < L.nctaid.x`, matching `StmtQueries.lean:207`). -/
theorem elements_written_present :
    ∀ (k : Nat) (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B)
      (cuts : CutVal),
      0 < L.nctaid.x →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index,
          ((k = 2 ∧ s.varlen_batch_idx = none) ∨
           (k = 3 ∧ s.num_nheads_in_l2 = none) ∨
           (k = 4 ∧ s.tile_count_semaphore = none)) ∨
          (∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts) := by
  intro k L M₀ sz s i cuts hpos hL hM hS hpre hcuts layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  match k with
  | 0 => exact Or.inr (elements_written_view0 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx)
  | 1 => exact Or.inr (elements_written_view1 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx)
  | 2 => exact Or.inl (Or.inl ⟨rfl, F.h_vidx_none⟩)
  | 3 =>
    by_cases h144 : paramInt L 144 .w64 = 0
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, F.h_l2_opt h144⟩))
    · exact Or.inr (elements_written_view3_when_present L M₀ sz s i cuts h144 hL hM hS hpre hcuts layout hlay view hview idx)
  | 4 =>
    by_cases h112 : paramInt L 112 .w64 = 0
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, F.h_sem_opt h112⟩))
    · exact Or.inr (elements_written_view4_when_present L M₀ sz s i cuts ⟨hpos, h112⟩ hL hM hS hpre hcuts layout hlay view hview idx)
  | k + 5 =>
    dsimp only [MemSpec.of, memSpec, prepare_varlen_num_blocks_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hnone := hview.symm.trans (List.getElem?_eq_none (by show 5 ≤ k + 5; omega))
    cases hnone

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written_view0
#print axioms elements_written_view1
#print axioms view2_absent_under_pre
#print axioms elements_written_view3_when_present
#print axioms elements_written_view4_when_present
#print axioms elements_written_present

end FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Structural
