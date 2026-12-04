import DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm90_1286628b11.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof and formal upstream bug disproof
for DeepGEMM `transpose_and_pack_fp32_into_ue8m0` (`1286628b11`, SM90, `smxx_layout.cuh:78`):

- **Layer 1 (Unconditional under `memSpec`)**: `cuts_hold`, `read_events_land`,
  `writes_land_packed`, `one_writer_packed`, `elements_written_packed`, and
  `vector_aligned_under_aligned_spec` all hold for EVERY valid launch of `memSpec`
  (all global read/write address arithmetic is 64-bit, so Issue #490 does not affect this
  kernel, and `memSpec` enforces `sf % 16 = 0`).
- **Layer 3 (Formal Concrete Counterexample Disproof — DeepGEMM Issue #518)**:
  `not_vector_aligned_issue518`: On a valid 4-byte-aligned FP32 slice (`G = 1, MN = 4,
  SFK = 32, sf = 4100`, `4100 % 16 = 4 ≠ 0`), CTA `(0, 0, 0)`, thread `0` issues a
  128-bit vector load `ld.global.nc.v4.u32` (site 26, `t123`) at misaligned address `4100`,
  proving `¬ VectorAligned16UnalignedHost`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm34transpose_and_pack_fp32_into_ue8m0ILj512ELj48ELj32ELj128ELj1ELb0EEEvPfPjjPKjj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (transpose_and_pack_fp32_into_ue8m0_spec transpose_and_pack_fp32_into_ue8m0_In
   transpose_and_pack_fp32_into_ue8m0_Out IsUE8M0)

namespace DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Structural

/-! ## 1. Kernel-Checked `summary` Projections -/

private def wGuard : SymTerm :=
  SymTerm.app2 (Fn2.pbin (PBin.and))
    (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 383)))
    (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.var (Var.param 16 (Width.w32)))))

private def wAddr : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
    (SymTerm.var (Var.param 8 (Width.w64)))
    (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 8))
            (t4))
          (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 16 (Width.w32))))
              (SymTerm.const 3))
            (SymTerm.const 8589934588)))
        (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)))
      (SymTerm.const 2))

private def wElem : ViewElem :=
  { view := 0
    indices := [
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 8),
      SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 48))
        (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 8)] }

private theorem summary_ntid : summary.ntid = 512 := rfl
private theorem summary_params_eq : summary.params = [(16, Width.w32), (0, Width.w64), (8, Width.w64)] := rfl
private theorem summary_cutLines_eq : summary.cutLines = [] := rfl
private theorem summary_writes_len : summary.writes.length = 1 := rfl

private theorem summary_write0_fields :
    let w := summary.writes[0]'(by rw [summary_writes_len]; decide)
    w.site = 142 ∧ w.guard = wGuard ∧ w.addr = wAddr ∧ w.bytes = 4 ∧ w.span = 1 ∧
      w.elem = wElem ∧ w.loop = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem summary_reads_eq : summary.reads = [
  { site := 26, guard := t121, addr := t123, bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t126 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t126 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 26, guard := t121, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 4), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t127 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t127 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 26, guard := t121, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 8), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t128 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t128 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 26, guard := t121, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 12), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t129 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t129 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 35, guard := t130, addr := t131, bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 35, guard := t130, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t131 (.const 4), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t133 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t133 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 35, guard := t130, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t131 (.const 8), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t134 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t134 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 35, guard := t130, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t131 (.const 12), bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t135 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t135 (SymTerm.const 32)] }) 1,
    cells := [] },
  { site := 45,
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t137) (t136)),
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t137) (SymTerm.const 4)),
    bytes := 4, loop := none,
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
      SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t138 (SymTerm.const 32),
      SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t138 (SymTerm.const 32)] }) 1,
    cells := [] }
] := rfl

/-! ## 2. Arithmetic Evaluation Helpers -/

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w16 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u64 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w16 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_mulWide_u16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 16) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, ITy.read, Width.dbl, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_mulLo_s16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 15) (hprod : x * y < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hx_m : x % 2 ^ 16 = x := Int.emod_eq_of_lt hx0 (by omega)
  have hy_m : y % 2 ^ 16 = y := Int.emod_eq_of_lt hy0 (by omega)
  simp only [hx_m, hy_m, show ¬ (x ≥ 2 ^ (16 - 1)) by omega, show ¬ (y ≥ 2 ^ (16 - 1)) by omega, ↓reduceIte]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod

private theorem evalInt_sub_s16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxl : x < 2 ^ 15) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hx_m : x % 2 ^ 16 = x := Int.emod_eq_of_lt (by omega) (by omega)
  have hy_m : y % 2 ^ 16 = y := Int.emod_eq_of_lt hy0 (by omega)
  simp only [hx_m, hy_m, show ¬ (x ≥ 2 ^ (16 - 1)) by omega, show ¬ (y ≥ 2 ^ (16 - 1)) by omega, ↓reduceIte]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem nat_and_align4 (n : ℕ) (hn : n < 2147483651) :
    n &&& 8589934588 = (n / 4) * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h4 : ((n / 4) * 4).testBit i = if i < 2 then false else n.testBit i := by
    have hmul : (n / 4) * 4 = 2 ^ 2 * (n / 4) + 0 := by omega
    rw [hmul, Nat.testBit_two_pow_mul_add (n / 4) (by decide) i]
    split_ifs with h2
    · simp
    · rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.testBit_div_two_pow]; congr 1; omega
  rw [h4]
  by_cases hi : i < 2
  · have hm : (8589934588 : ℕ).testBit i = false := by interval_cases i <;> decide
    simp [hi, hm]
  · by_cases hi33 : i < 33
    · have hm : (8589934588 : ℕ).testBit i = true := by interval_cases i <;> decide
      simp [hi, hm]
    · have hn0 : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (by
          have : 2147483651 ≤ 2 ^ 33 := by decide
          exact le_trans this (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))))
      simp [hi, hn0]

private theorem evalInt_and_b64_align4 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {n : ℕ}
    (ha : evalInt env M a = some (n : ℤ)) (hn : n < 2147483651) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w64⟩) a (.const 8589934588)) = some (((n / 4) * 4 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have h1 : ((n : ℤ) % 2 ^ 64).toNat = n := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast n
  have h2 : ((8589934588 : ℤ) % 2 ^ 64).toNat = 8589934588 := by decide
  rw [h1, h2, nat_and_align4 n hn]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem load_of_paramFits {L : Launch ℝ} {off : Nat} {w : Width}
    (h : ParamFits L off w) : L.param.load off w = some (.int (paramInt L off w)) := by
  rcases Option.isSome_iff_exists.mp h with ⟨z, hz⟩
  have hl := load_of_intAt? hz
  have hp : paramInt L off w = z := by simp [paramInt, Mem.intAt?, hz]
  rwa [hp]

private structure EnvAgrees (L : Launch ℝ) (cid : Dim3) (t : Nat) (env : Var → Option (Val ℝ)) where
  hcx    : env (.sreg .ctaidX) = some (.int cid.x)
  hcy    : env (.sreg .ctaidY) = some (.int cid.y)
  htid   : env .tid = some (.int t)
  hparam : ∀ off w, env (.param off w) = L.param.load off w

private theorem EnvAgrees.ctaidX {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcx]

private theorem EnvAgrees.ctaidY {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcy]

private theorem EnvAgrees.tid {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var .tid) = some (t : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.htid]

private theorem evalInt_env_param {L : Launch ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) (M : Mem ℝ) {off : Nat} {w : Width} {z : ℤ}
    (h : L.param.load off w = some (.int z)) :
    evalInt env M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, he.hparam, h]

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (t : Nat) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t none iter) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem indicesAt_3_eq {env : Var → Option (Val ℝ)} {M : Mem ℝ} {v : Nat}
    {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    ViewElem.indicesAt { view := v, indices := [a, b, c] } env M = some [x, y, z] := by
  simp [ViewElem.indicesAt, Option.bind_eq_bind, ha, hb, hc]

/-! ## 3. Launch Precondition Extraction & Core `SymTerm` Evaluation -/

private structure CorePreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) where
  hntid_eq  : L.ntid = some ⟨512, 1, 1⟩
  hny_lt    : L.nctaid.y < 65536
  hload_sf  : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hsf_0     : 0 ≤ paramInt L 0 .w64
  hsf_lt    : paramInt L 0 .w64 < 2 ^ 64
  hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hout_0    : 0 ≤ paramInt L 8 .w64
  hout_lt   : paramInt L 8 .w64 < 2 ^ 64
  hload_mn  : L.param.load 16 .w32 = some (.int (paramInt L 16 .w32))
  hmn_eq    : paramInt L 16 .w32 = (sz.MN : ℤ)
  hmn_lt    : sz.MN < 2147483648
  hsfk_eq   : sz.SFK = 32
  hgx_eq    : L.nctaid.x = (sz.MN + 47) / 48
  hgy_eq    : L.nctaid.y = sz.G
  hgz_eq    : L.nctaid.z = 1

private structure PreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) extends CorePreFacts L M₀ sz where
  hsf_align : paramInt L 0 .w64 % 16 = 0

private theorem extract_pre {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hp_mem : ∀ p ∈ summary.params, ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits := by
    intro p hp
    rcases hL.2.2.2.2.2 p hp with h | ⟨hni, _⟩
    · exact h
    · rw [summary_params_eq] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact absurd hni (by decide)
  have hp0  := hp_mem (0, .w64) (by rw [summary_params_eq]; simp)
  have hp8  := hp_mem (8, .w64) (by rw [summary_params_eq]; simp)
  have hp16 := hp_mem (16, .w32) (by rw [summary_params_eq]; simp)
  have hload_sf  := load_of_paramFits hp0.1
  have hload_out := load_of_paramFits hp8.1
  have hload_mn  := load_of_paramFits hp16.1
  have hint_sf  : L.param.intAt? 0  .w64 = some (paramInt L 0  .w64) := by simp [Mem.intAt?, MemRead.intAt?, hload_sf]
  have hint_mn  : L.param.intAt? 16 .w32 = some (paramInt L 16 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_mn]
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_and_pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hmn_item, hsfk_item, hbounds, hgrid_item, _⟩ := hitems
  have hmn_eq : paramInt L 16 .w32 = (sz.MN : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hmn_item
    exact hmn_item
  have hsfk_eq : sz.SFK = 32 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hsfk_item
    omega
  have hb : paramInt L 0 .w64 % 16 = 0 ∧ sz.MN < 2147483648 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_sf, hint_mn] at hbounds
    rw [hmn_eq] at hbounds
    exact ⟨Int.emod_eq_zero_of_dvd hbounds.1, by omega⟩
  have hgrid : L.nctaid.x = (sz.MN + 47) / 48 ∧ L.nctaid.y = sz.G ∧ L.nctaid.z = 1 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hgrid_item
    rw [hmn_eq] at hgrid_item
    have h159 : Int.tdiv 159 128 = 1 := rfl
    have h1 : ((sz.MN : ℤ) + 48 - 1).tdiv 48 = (((sz.MN + 47) / 48 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h159, h1, mul_one] at hgrid_item
    omega
  exact ⟨⟨hL.1, hL.2.2.2.1, hload_sf, hp0.2.1, hp0.2.2, hload_out, hp8.2.1, hp8.2.2,
    hload_mn, hmn_eq, hb.2, hsfk_eq, hgrid.1, hgrid.2.1, hgrid.2.2⟩, hb.1⟩

private structure CoreEval {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) where
  ht1     : evalInt env M₀ t1    = some ((t / 48 : ℕ) : ℤ)
  ht2     : evalInt env M₀ t2    = some ((t % 48 : ℕ) : ℤ)
  ht3     : evalInt env M₀ t3    = some ((cid.x * 48 + t % 48 : ℕ) : ℤ)
  ht5     : evalInt env M₀ t5    = some ((cid.y * 8 + t / 48 : ℕ) : ℤ)
  hwGd    : HoldsIn env M₀ wGuard ↔ (t ≤ 383 ∧ cid.x * 48 + t % 48 < sz.MN)
  hwAddr  : evalInt env M₀ wAddr = some ((paramInt L 8 .w64 + ((cid.y * 8 + t / 48) * ((sz.MN + 3) / 4 * 4) + (cid.x * 48 + t % 48) : ℕ) * 4) % 2 ^ 64)
  ht121   : HoldsIn env M₀ t121  ↔ (t < 384 ∧ cid.x * 48 + t / 8 < sz.MN)
  ht123   : evalInt env M₀ t123  = some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 48 + t / 8) * 32 + (t % 8) * 4 : ℕ) * 4) % 2 ^ 64)
  ht126   : evalInt env M₀ t126  = some ((cid.x * 1536 + t * 4 : ℕ) : ℤ)
  ht127   : evalInt env M₀ t127  = some ((cid.x * 1536 + t * 4 + 1 : ℕ) : ℤ)
  ht128   : evalInt env M₀ t128  = some ((cid.x * 1536 + t * 4 + 2 : ℕ) : ℤ)
  ht129   : evalInt env M₀ t129  = some ((cid.x * 1536 + t * 4 + 3 : ℕ) : ℤ)
  ht130   : ¬ HoldsIn env M₀ t130
  ht137_g : ¬ HoldsIn env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) t137 t136))

private theorem eval_core {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) : CoreEval F he hgrid := by
  have hcx_lt : cid.x < (sz.MN + 47) / 48 := F.hgx_eq ▸ hgrid.1
  have hcy_lt_g : cid.y < sz.G := F.hgy_eq ▸ hgrid.2.1
  have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
  have ht_lt : t < 512 := hgrid.2.2.2
  have hcx_b : cid.x * 48 < sz.MN := by omega
  have hmn_lt := F.hmn_lt
  have hcx_v  : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := he.ctaidX
  have hcy_v  : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := he.ctaidY
  have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := he.tid
  have hsf_v  : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := evalInt_env_param he M₀ F.hload_sf
  have hout_v : evalInt env M₀ (.var (.param 8 .w64)) = some (paramInt L 8 .w64) := evalInt_env_param he M₀ F.hload_out
  have hmn_v  : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.MN : ℤ) := by rw [evalInt_env_param he M₀ F.hload_mn, F.hmn_eq]
  have ht0 : evalInt env M₀ t0 = some (t : ℤ) := evalInt_cvt_u32_u16 htid_v (by omega) (by omega)
  have ht1 : evalInt env M₀ t1 = some ((t / 48 : ℕ) : ℤ) := by
    unfold t1
    have hmw := evalInt_mulWide_u16 ht0 (evalInt_const env M₀ 43691) (by omega) (by omega) (by decide) (by decide)
    have hsh : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.mulWide ⟨.u, .w16⟩) t0 (.const 43691)) (.const 21)) =
        some ((t / 48 : ℕ) : ℤ) := by
      rw [show (21 : ℤ) = ((21 : ℕ) : ℤ) from rfl, evalInt_shr32_u (by decide) hmw]
      congr 1
      have hq : ((t : ℤ) * 43691) / (2 : ℤ) ^ 21 = ((t / 48 : ℕ) : ℤ) := by
        rw [show ((2 : ℤ) ^ 21) = 2097152 from rfl]; omega
      rw [hq]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalInt_cvt_u32_u16 hsh (by omega) (by omega)
  have ht2 : evalInt env M₀ t2 = some ((t % 48 : ℕ) : ℤ) := by
    unfold t2
    have hm := evalInt_mulLo_s16 ht1 (evalInt_const env M₀ 48) (by omega) (by omega) (by decide) (by decide) (by omega)
    have hs := evalInt_sub_s16 ht0 hm (by omega) (by omega) (by omega)
    rw [evalInt_cvt_u16_u32 hs (by omega) (by omega)]
    congr 1; omega
  have ht3 : evalInt env M₀ t3 = some ((cid.x * 48 + t % 48 : ℕ) : ℤ) := by
    unfold t3
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 48)) = some ((cid.x * 48 : ℕ) : ℤ) := by
      rw [evalInt_mulLo32 hcx_v (evalInt_const env M₀ 48)]; congr 1; push_cast; omega
    rw [evalInt_add32 hm ht2]; congr 1; push_cast; omega
  have ht4 : evalInt env M₀ t4 = some ((t / 48 : ℕ) : ℤ) := evalInt_cvt_u16_u64 ht1 (by omega) (by omega)
  have ht5 : evalInt env M₀ t5 = some ((cid.y * 8 + t / 48 : ℕ) : ℤ) := by
    unfold t5
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidY)) (.const 8)) = some ((cid.y * 8 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcy_v (evalInt_const env M₀ 8)]; congr 1; push_cast; omega
    rw [evalInt_add64 hm ht4]; congr 1; push_cast; omega
  have hwGd : HoldsIn env M₀ wGuard ↔ (t ≤ 383 ∧ cid.x * 48 + t % 48 < sz.MN) := by
    unfold wGuard
    have hgt := evalInt_setp_u (c := .gt) (w := .w32) htid_v (evalInt_const env M₀ 383)
    have hp1 := evalInt_pnot hgt
    have hge := evalInt_setp_u (c := .ge) (w := .w32) ht3 hmn_v
    have hp2 := evalInt_pnot hge
    have hand := evalInt_pbin_and hp1 hp2
    rw [holdsIn_iff_evalInt hand]
    have h1 : (Cmp.gt.eval (t : ℤ) 383 = true) ↔ ¬ (t ≤ 383) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    have h2 : (Cmp.ge.eval ((cid.x * 48 + t % 48 : ℕ) : ℤ) (sz.MN : ℤ) = true) ↔ ¬ (cid.x * 48 + t % 48 < sz.MN) := by
      simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA : t ≤ 383 <;> by_cases hB : cid.x * 48 + t % 48 < sz.MN <;>
      (simp only [h1, h2, hA, hB]; decide)
  have hwAddr : evalInt env M₀ wAddr =
      some ((paramInt L 8 .w64 + ((cid.y * 8 + t / 48) * ((sz.MN + 3) / 4 * 4) + (cid.x * 48 + t % 48) : ℕ) * 4) % 2 ^ 64) := by
    unfold wAddr
    set al := (sz.MN + 3) / 4 * 4
    have hmw := evalInt_mulWide_u32 hcy_v (evalInt_const env M₀ 8) (by omega) (by omega) (by decide) (by decide)
    have hrow : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidY)) (.const 8)) t4) =
        some ((cid.y * 8 + t / 48 : ℕ) : ℤ) := by
      rw [evalInt_add64 hmw ht4]; congr 1; push_cast; omega
    have hal : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 16 .w32))) (.const 3)) (.const 8589934588)) =
        some (al : ℤ) := by
      have hc := evalInt_cvt_u32_u64 hmn_v (by omega) (by omega)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 16 .w32))) (.const 3)) =
          some (((sz.MN + 3 : ℕ) : ℤ)) := by
        rw [evalInt_add64 hc (evalInt_const env M₀ 3)]; congr 1; push_cast; omega
      exact evalInt_and_b64_align4 ha (by omega)
    have hm1 := evalInt_mulLo64 (bas := .s) hrow hal
    have ht3_64 := evalInt_cvt_u32_u64 ht3 (by omega) (by omega)
    have ha1 := evalInt_add64 (bas := .s) hm1 ht3_64
    have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) =
        some ((((((cid.y * 8 + t / 48 : ℕ) : ℤ) * (al : ℤ)) % 2 ^ 64 + ((cid.x * 48 + t % 48 : ℕ) : ℤ)) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha1
    rw [evalInt_add64 (bas := .s) hout_v hsh]
    congr 1
    have hmod : ∀ p a b : ℤ, (p + ((a % 2 ^ 64 + b) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) % 2 ^ 64 = (p + (a + b) * 4) % 2 ^ 64 := by
      intro p a b; omega
    rw [hmod]; push_cast; ring
  have ht119 : evalInt env M₀ t119 = some (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48) := by
    unfold t119
    have hmad : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967248) (.var (.param 16 .w32))) =
        some (((sz.MN - cid.x * 48 : ℕ) : ℤ)) := by
      rw [evalInt_madLo32 hcx_v (evalInt_const env M₀ 4294967248) hmn_v]
      congr 1
      have hsub : ((cid.x : ℤ) * 4294967248 + (sz.MN : ℤ)) % 2 ^ 32 = ((sz.MN - cid.x * 48 : ℕ) : ℤ) % 2 ^ 32 := by
        have : (cid.x : ℤ) * 4294967248 + (sz.MN : ℤ) = ((sz.MN - cid.x * 48 : ℕ) : ℤ) + (cid.x : ℤ) * 2 ^ 32 := by omega
        rw [this, Int.add_mul_emod_self_right]
      rw [hsub]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalInt_min_u32 hmad (evalInt_const env M₀ 48), Int.emod_eq_of_lt (by omega) (by omega)]
  have ht120 : evalInt env M₀ t120 = some (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 8) := by
    unfold t120; rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht119]; congr 1; omega
  have ht121_ev : evalInt env M₀ t121 = some (if t < 384 ∧ cid.x * 48 + t / 8 < sz.MN then 1 else 0) := by
    unfold t121
    have hge := evalInt_setp_u (c := .ge) (w := .w32) htid_v ht120
    rw [evalInt_pnot hge]; congr 1
    have hge_iff : (Cmp.ge.eval (t : ℤ) (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 8) = true) ↔
        ¬ (t < 384 ∧ cid.x * 48 + t / 8 < sz.MN) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA : t < 384 <;> by_cases hB : cid.x * 48 + t / 8 < sz.MN <;>
      (simp only [hge_iff, hA, hB]; decide)
  have ht121 : HoldsIn env M₀ t121 ↔ (t < 384 ∧ cid.x * 48 + t / 8 < sz.MN) := by
    rw [holdsIn_iff_evalInt ht121_ev]; split_ifs <;> omega
  have ht122 : evalInt env M₀ t122 =
      some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 48) * 32 : ℕ) * 4) % 2 ^ 64) := by
    unfold t122
    have hmw1 := evalInt_mulWide_u32 hcy_v hmn_v (by omega) (by omega) (by omega) (by omega)
    have hsh1 : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidY)) (.var (.param 16 .w32))) (.const 5)) =
        some (((cid.y : ℤ) * (sz.MN : ℤ) * 2 ^ 5) % 2 ^ 64) :=
      evalInt_shl64 (bas := .b) (k := 5) (by decide) hmw1
    have hmw2 := evalInt_mulWide_u32 hcx_v (evalInt_const env M₀ 1536) (by omega) (by omega) (by decide) (by decide)
    have ha1 := evalInt_add64 (bas := .s) hsh1 hmw2
    have hsh2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) =
        some (((((cid.y : ℤ) * (sz.MN : ℤ) * 2 ^ 5) % 2 ^ 64 + (cid.x : ℤ) * 1536) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha1
    rw [evalInt_add64 (bas := .s) hsf_v hsh2]
    congr 1
    have hmod : ∀ p a b : ℤ, (p + ((a % 2 ^ 64 + b) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) % 2 ^ 64 = (p + (a + b) * 4) % 2 ^ 64 := by
      intro p a b; omega
    rw [hmod]
    congr 1; push_cast; ring
  have ht123 : evalInt env M₀ t123 =
      some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 48 + t / 8) * 32 + (t % 8) * 4 : ℕ) * 4) % 2 ^ 64) := by
    unfold t123
    have hmw3 := evalInt_mulWide_u32 htid_v (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64 (bas := .s) ht122 hmw3]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1
    have ht_div : (t : ℤ) = ((t / 8 : ℕ) : ℤ) * 8 + ((t % 8 : ℕ) : ℤ) := by omega
    push_cast at ht_div ⊢; linarith
  have ht124 : evalInt env M₀ t124 = some ((cid.x * 1536 : ℕ) : ℤ) := by
    unfold t124; rw [evalInt_mulLo64 hcx_v (evalInt_const env M₀ 1536)]; congr 1; push_cast; omega
  have ht125 : evalInt env M₀ t125 = some ((t * 4 : ℕ) : ℤ) := by
    unfold t125; rw [evalInt_mulLo64 htid_v (evalInt_const env M₀ 4)]; congr 1; push_cast; omega
  have ht126 : evalInt env M₀ t126 = some ((cid.x * 1536 + t * 4 : ℕ) : ℤ) := by
    unfold t126; rw [evalInt_add64 ht124 ht125]; congr 1; push_cast; omega
  have ht127 : evalInt env M₀ t127 = some ((cid.x * 1536 + t * 4 + 1 : ℕ) : ℤ) := by
    unfold t127
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) ht124
    rw [evalInt_add64 ha ht125]; congr 1
    have hm : (1 + ((cid.x * 1536 : ℕ) : ℤ)) % 2 ^ 64 = 1 + ((cid.x * 1536 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht128 : evalInt env M₀ t128 = some ((cid.x * 1536 + t * 4 + 2 : ℕ) : ℤ) := by
    unfold t128
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) ht124
    rw [evalInt_add64 ha ht125]; congr 1
    have hm : (2 + ((cid.x * 1536 : ℕ) : ℤ)) % 2 ^ 64 = 2 + ((cid.x * 1536 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht129 : evalInt env M₀ t129 = some ((cid.x * 1536 + t * 4 + 3 : ℕ) : ℤ) := by
    unfold t129
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) ht124
    rw [evalInt_add64 ha ht125]; congr 1
    have hm : (3 + ((cid.x * 1536 : ℕ) : ℤ)) % 2 ^ 64 = 3 + ((cid.x * 1536 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht130 : ¬ HoldsIn env M₀ t130 := by
    unfold t130
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512)) = some ((t + 512 : ℕ) : ℤ) := by
      rw [evalInt_add32 htid_v (evalInt_const env M₀ 512)]; congr 1; push_cast; omega
    have hge := evalInt_setp_u (c := .ge) (w := .w32) ha ht120
    have hge_true : Cmp.ge.eval ((t + 512 : ℕ) : ℤ) (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 8) = true := by
      simp only [Cmp.eval, decide_eq_true_eq]; omega
    have hpn : evalInt env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 512)) t120)) = some 0 := by
      rw [evalInt_pnot hge, hge_true]; rfl
    have hand := evalInt_pbin_and ht121_ev hpn
    rw [holdsIn_iff_evalInt hand]
    simp
  have ht136 : evalInt env M₀ t136 = some (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 32) := by
    unfold t136; rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht119]; congr 1; omega
  have ht137 : evalInt env M₀ t137 = some (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 32 + (t : ℤ)) := by
    unfold t137; rw [evalInt_add32 ht136 htid_v]; congr 1; omega
  have ht137_g : ¬ HoldsIn env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) t137 t136)) := by
    have hge := evalInt_setp_u (c := .ge) (w := .w32) ht137 ht136
    have hge_true : Cmp.ge.eval (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 32 + (t : ℤ))
        (min ((sz.MN - cid.x * 48 : ℕ) : ℤ) 48 * 32) = true := by
      simp only [Cmp.eval, decide_eq_true_eq]; omega
    have hpn : evalInt env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) t137 t136)) = some 0 := by
      rw [evalInt_pnot hge, hge_true]; rfl
    rw [holdsIn_iff_evalInt hpn]; decide
  exact ⟨ht1, ht2, ht3, ht5, hwGd, hwAddr, ht121, ht123, ht126, ht127, ht128, ht129, ht130, ht137_g⟩

private theorem eval_input_sf_addr {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    (F : CorePreFacts L M₀ sz) :
    ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
    ∃ (view : TensorLayout _), layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ g m k : ℤ, view.shape.InShape [g, m, k] ↔
        (0 ≤ g ∧ g < sz.G) ∧ (0 ≤ m ∧ m < sz.MN) ∧ (0 ≤ k ∧ k < sz.SFK)) ∧
      (∀ (e : view.shape.Index) (g m k : ℤ), e.toInts = [g, m, k] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 0 .w64 + ((g * (sz.MN : ℤ) + m) * 32 + k) * 4) (.float .fp32))) := by
  intro layout hlay
  dsimp only [MemSpec.of, memSpec, transpose_and_pack_fp32_into_ue8m0_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro g m k
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape, exists_prop, and_true]
  · intro e g m k he
    rcases e with ⟨⟨g', hg⟩, ⟨m', hm⟩, ⟨k', hk⟩, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hsf_i : L.param.intAt? 0 .w64 = some (paramInt L 0 .w64) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_sf]
    have hmn_i : L.param.intAt? 16 .w32 = some (paramInt L 16 .w32) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_mn]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hsf_i, hmn_i, F.hmn_eq, F.hsfk_eq]

/-! ## 4. Layer 1 — Unconditional Structural Theorems under `memSpec` -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := ℝ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_cutLines_eq] at hcl; cases hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro L M₀ sz s i cuts hL _ _ hpre _ r hr
  have F := extract_pre hL hpre
  rw [summary_reads_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have mk_read : ∀ (off : Nat) (hoff : off < 4) (idxT addrT : SymTerm),
      (∀ {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)} (he : EnvAgrees L cid t env)
          (hgrid : InGrid L 512 cid t),
        evalInt env M₀ idxT = some ((cid.x * 1536 + t * 4 + off : ℕ) : ℤ) ∧
        evalInt env M₀ addrT = some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 48 + t / 8) * 32 + ((t % 8) * 4 + off) : ℕ) * 4) % 2 ^ 64)) →
      summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts
        { site := 26, guard := t121, addr := addrT, bytes := 4, loop := none,
          lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)),
            SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) idxT (SymTerm.const 32),
            SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) idxT (SymTerm.const 32)] }) 1,
          cells := [] } := by
    intro off hoff idxT addrT hev cid t hgrid
    have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
    have C := eval_core F.toCorePreFacts he hgrid512
    obtain ⟨ht384, hm_lt⟩ := C.ht121.mp hgd
    obtain ⟨hidx, haddr⟩ := hev he hgrid512
    have hidx_lt : ((cid.x * 1536 + t * 4 + off : ℕ) : ℤ) < 2 ^ 63 := by
      have : cid.x * 48 < sz.MN := by omega
      have := F.hmn_lt; omega
    have hdiv := evalInt_div_s64 (d := 32) hidx (by omega) hidx_lt (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 32) hidx (by omega) hidx_lt (by decide) (by decide)
    have hm_eq : ((cid.x * 1536 + t * 4 + off : ℕ) : ℤ) / 32 = ((cid.x * 48 + t / 8 : ℕ) : ℤ) := by omega
    have hk_eq : ((cid.x * 1536 + t * 4 + off : ℕ) : ℤ) % 32 = (((t % 8) * 4 + off : ℕ) : ℤ) := by omega
    rw [hm_eq] at hdiv; rw [hk_eq] at hrem
    obtain ⟨view, hview, f_layout, hflay, hinsh, haddr_spec⟩ := eval_input_sf_addr F.toCorePreFacts layout hlay
    refine ⟨view, hview, f_layout, hflay, _, indicesAt_3_eq (v := 0) he.ctaidY hdiv hrem, _, haddr, by decide, ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    have hcy_lt : cid.y < sz.G := F.hgy_eq ▸ hgrid512.2.1
    have hin : view.shape.InShape (bumpLast [((cid.y : ℕ) : ℤ), ((cid.x * 48 + t / 8 : ℕ) : ℤ), (((t % 8) * 4 + off : ℕ) : ℤ)] 0) := by
      simp only [bumpLast, Nat.cast_zero, add_zero]
      exact (hinsh _ _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by rw [F.hsfk_eq]; omega⟩⟩
    refine ⟨Or.inr hin, fun e he_eq => ?_⟩
    simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq
    refine ⟨_, _, .w32, haddr_spec e _ _ _ he_eq, rfl, rfl, ?_, Or.inl rfl⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; push_cast; ring
  have mk_dead : ∀ (ev : ReadEventSummary) elem span,
      ev.loop = none → ev.lift = .elems elem span →
      (∀ cid t, InGrid L 512 cid t → ¬ HoldsIn (cutIterEnv cuts L cid t none 0) M₀ ev.guard) →
      summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts ev := by
    intro ev elem span hloop hlift hfalse
    dsimp only [StructuralSummary.ReadEventLands]
    rw [hlift]
    intro cid t hgrid
    have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
    refine ⟨by rw [hloop]; trivial, fun iter hiter hgd => ?_⟩
    rw [hloop] at hiter hgd; subst hiter
    exact absurd hgd (hfalse cid t hgrid512)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk_read 0 (by decide) t126 t123 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht126, C.ht123⟩)
  · exact mk_read 1 (by decide) t127 (.app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 4)) (fun he hg =>
      let C := eval_core F.toCorePreFacts he hg
      ⟨C.ht127, by rw [evalInt_add64 C.ht123 (evalInt_const _ _ 4)]; congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)
  · exact mk_read 2 (by decide) t128 (.app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 8)) (fun he hg =>
      let C := eval_core F.toCorePreFacts he hg
      ⟨C.ht128, by rw [evalInt_add64 C.ht123 (evalInt_const _ _ 8)]; congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)
  · exact mk_read 3 (by decide) t129 (.app2 (.ibin .add ⟨.b, .w64⟩) t123 (.const 12)) (fun he hg =>
      let C := eval_core F.toCorePreFacts he hg
      ⟨C.ht129, by rw [evalInt_add64 C.ht123 (evalInt_const _ _ 12)]; congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)
  · exact mk_dead _ _ _ rfl rfl (fun cid t hg => (eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg).ht130)
  · exact mk_dead _ _ _ rfl rfl (fun cid t hg => (eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg).ht130)
  · exact mk_dead _ _ _ rfl rfl (fun cid t hg => (eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg).ht130)
  · exact mk_dead _ _ _ rfl rfl (fun cid t hg => (eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg).ht130)
  · exact mk_dead _ _ _ rfl rfl (fun cid t hg => (eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg).ht137_g)

theorem writes_land_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
        let w := summary.writes[0]'(by rw [summary_writes_len]; decide)
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard →
        ∃ (g m kp : Nat), g < sz.G ∧ m < sz.MN ∧ kp < 8 ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some [(g : ℤ), (m : ℤ), (kp : ℤ)] ∧
          evalInt (cutIterEnv cuts L cid t none 0) M₀ w.addr =
            some ((paramInt L 8 .w64 + ((g * 8 + kp) * ((sz.MN + 3) / 4 * 4) + m : ℕ) * 4) % 2 ^ 64) := by
  intro L M₀ sz s i cuts hL _ _ hpre cid t hgrid w hgd
  dsimp only [w] at hgd ⊢
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
  have C := eval_core F.toCorePreFacts he hgrid512
  obtain ⟨_, hwg, hwa, _, _, hwe, _⟩ := summary_write0_fields
  rw [hwg] at hgd
  obtain ⟨ht383, hm_lt⟩ := C.hwGd.mp hgd
  have hcy_lt : cid.y < sz.G := F.hgy_eq ▸ hgrid512.2.1
  have hcy_b : cid.y < 65536 := lt_trans hgrid512.2.1 F.hny_lt
  refine ⟨cid.y, cid.x * 48 + t % 48, t / 48, hcy_lt, hm_lt, by omega, ?_, ?_⟩
  · rw [hwe]
    have ht5_lt : ((cid.y * 8 + t / 48 : ℕ) : ℤ) < 2 ^ 63 := by omega
    have hd := evalInt_div_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hr := evalInt_rem_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hd_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) / 8 = (cid.y : ℤ) := by omega
    have hr_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) % 8 = ((t / 48 : ℕ) : ℤ) := by omega
    rw [hd_eq] at hd; rw [hr_eq] at hr
    have hcx48 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48)) = some ((cid.x * 48 : ℕ) : ℤ) := by
      have : cid.x * 48 < sz.MN := by omega
      have := F.hmn_lt
      rw [evalInt_mulLo64 he.ctaidX (evalInt_const env M₀ 48)]; congr 1; push_cast; omega
    have ht2_64 := evalInt_cvt_u32_u64 C.ht2 (by omega) (by omega)
    have hm_ev : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48))
        (.app1 (.cvt false .w32 false .w64 .w64) t2)) = some ((cid.x * 48 + t % 48 : ℕ) : ℤ) := by
      have : cid.x * 48 < sz.MN := by omega
      have := F.hmn_lt
      rw [evalInt_add64 hcx48 ht2_64]; congr 1; push_cast; omega
    exact indicesAt_3_eq (v := 0) hd hm_ev hr
  · rw [hwa, C.hwAddr]

theorem one_writer_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (cid1 cid2 : Dim3) (t1 t2 : Nat),
        InGrid L summary.ntid cid1 t1 → InGrid L summary.ntid cid2 t2 →
        let w := summary.writes[0]'(by rw [summary_writes_len]; decide)
        HoldsIn (cutIterEnv cuts L cid1 t1 none 0) M₀ w.guard →
        HoldsIn (cutIterEnv cuts L cid2 t2 none 0) M₀ w.guard →
        w.elem.indicesAt (cutIterEnv cuts L cid1 t1 none 0) M₀ =
        w.elem.indicesAt (cutIterEnv cuts L cid2 t2 none 0) M₀ →
        cid1 = cid2 ∧ t1 = t2 := by
  intro L M₀ sz s i cuts hL hM hsp hpre cid1 cid2 th1 th2 hg1 hg2 w hgd1 hgd2 heq
  dsimp only [w] at hgd1 hgd2 heq
  have F := extract_pre hL hpre
  have hg1' : InGrid L 512 cid1 th1 := by rwa [summary_ntid] at hg1
  have hg2' : InGrid L 512 cid2 th2 := by rwa [summary_ntid] at hg2
  obtain ⟨_, hwg, _, _, _, hwe, _⟩ := summary_write0_fields
  have C1 := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid1 th1 0) hg1'
  have C2 := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid2 th2 0) hg2'
  rw [hwg] at hgd1 hgd2
  obtain ⟨ht1_le, _⟩ := C1.hwGd.mp hgd1
  obtain ⟨ht2_le, _⟩ := C2.hwGd.mp hgd2
  have hind : ∀ (cid : Dim3) (t : Nat) (hg : InGrid L 512 cid t) (ht : t ≤ 383),
      wElem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), ((cid.x * 48 + t % 48 : ℕ) : ℤ), ((t / 48 : ℕ) : ℤ)] := by
    intro cid t hg ht
    have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg
    have hcy_b : cid.y < 65536 := lt_trans hg.2.1 F.hny_lt
    have ht5_lt : ((cid.y * 8 + t / 48 : ℕ) : ℤ) < 2 ^ 63 := by omega
    have hd := evalInt_div_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hr := evalInt_rem_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hd_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) / 8 = (cid.y : ℤ) := by omega
    have hr_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) % 8 = ((t / 48 : ℕ) : ℤ) := by omega
    rw [hd_eq] at hd; rw [hr_eq] at hr
    have hcx_b : cid.x * 48 < sz.MN := by have := F.hgx_eq ▸ hg.1; omega
    have := F.hmn_lt
    have hcx48 : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48)) = some ((cid.x * 48 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 (envAgrees_cutIterEnv cuts L cid t 0).ctaidX (evalInt_const _ M₀ 48)]; congr 1; push_cast; omega
    have ht2_64 := evalInt_cvt_u32_u64 C.ht2 (by omega) (by omega)
    have hm_ev : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48))
        (.app1 (.cvt false .w32 false .w64 .w64) t2)) = some ((cid.x * 48 + t % 48 : ℕ) : ℤ) := by
      rw [evalInt_add64 hcx48 ht2_64]; congr 1; push_cast; omega
    exact indicesAt_3_eq (v := 0) hd hm_ev hr
  rw [hwe, hind cid1 th1 hg1' ht1_le, hind cid2 th2 hg2' ht2_le] at heq
  simp only [Option.some.injEq, List.cons.injEq, and_true] at heq
  have hz1 : cid1.z = 0 := by have := F.hgz_eq ▸ hg1'.2.2.1; omega
  have hz2 : cid2.z = 0 := by have := F.hgz_eq ▸ hg2'.2.2.1; omega
  rcases cid1 with ⟨x1, y1, z1⟩; rcases cid2 with ⟨x2, y2, z2⟩
  dsimp only at heq hz1 hz2
  refine ⟨by congr 1 <;> omega, by omega⟩

theorem elements_written_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (g m kp : Nat), g < sz.G → m < sz.MN → kp < 8 →
        ∃ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t ∧
          let w := summary.writes[0]'(by rw [summary_writes_len]; decide)
          HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some [(g : ℤ), (m : ℤ), (kp : ℤ)] := by
  intro L M₀ sz s i cuts hL _ _ hpre g m kp hg hm hkp
  have F := extract_pre hL hpre
  let cid : Dim3 := ⟨m / 48, g, 0⟩
  let t : Nat := kp * 48 + m % 48
  have hgrid512 : InGrid L 512 cid t :=
    ⟨by rw [F.hgx_eq]; dsimp only [cid]; omega,
     by rw [F.hgy_eq]; exact hg,
     by rw [F.hgz_eq]; exact Nat.zero_lt_one,
     by dsimp only [t]; omega⟩
  have hgrid : InGrid L summary.ntid cid t := by rwa [summary_ntid]
  let env := cutIterEnv cuts L cid t none 0
  have he := envAgrees_cutIterEnv cuts L cid t 0
  have C := eval_core F.toCorePreFacts he hgrid512
  obtain ⟨_, hwg, _, _, _, hwe, _⟩ := summary_write0_fields
  refine ⟨cid, t, hgrid, ?_, ?_⟩
  · rw [hwg]; exact C.hwGd.mpr ⟨by dsimp only [t]; omega, by simp only [cid, t]; omega⟩
  · rw [hwe]
    have hcy_b : cid.y < 65536 := lt_trans hgrid512.2.1 F.hny_lt
    have ht5_lt : ((cid.y * 8 + t / 48 : ℕ) : ℤ) < 2 ^ 63 := by omega
    have hd := evalInt_div_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hr := evalInt_rem_s64 (d := 8) C.ht5 (by omega) ht5_lt (by decide) (by decide)
    have hd_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) / 8 = (g : ℤ) := by simp only [cid, t]; omega
    have hr_eq : ((cid.y * 8 + t / 48 : ℕ) : ℤ) % 8 = (kp : ℤ) := by simp only [cid, t]; omega
    rw [hd_eq] at hd; rw [hr_eq] at hr
    have hcx_b : cid.x * 48 < sz.MN := by simp only [cid]; omega
    have := F.hmn_lt
    have hcx48 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48)) = some ((cid.x * 48 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 he.ctaidX (evalInt_const env M₀ 48)]; congr 1; push_cast; omega
    have ht2_64 := evalInt_cvt_u32_u64 C.ht2 (by omega) (by omega)
    have hm_ev : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 48))
        (.app1 (.cvt false .w32 false .w64 .w64) t2)) = some (m : ℤ) := by
      rw [evalInt_add64 hcx48 ht2_64]; congr 1; simp only [cid, t]; push_cast; omega
    exact indicesAt_3_eq (v := 0) hd hm_ev hr

theorem vector_aligned_under_aligned_spec :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t121 →
        ∀ a, evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = some a → a % 16 = 0 := by
  intro L M₀ sz s i cuts hL _ _ hpre cid t hgrid _ a ha
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hgrid512
  rw [C.ht123] at ha; injection ha with ha; subst ha
  have hsf := F.hsf_align
  have hdiv16 : (16 : ℤ) ∣ (2 ^ 64 : ℤ) := ⟨2 ^ 60, by decide⟩
  rw [Int.emod_emod_of_dvd _ hdiv16]
  push_cast; omega

/-! ## 5. Layer 3 — Concrete Bug #518 Disproof (`not_vector_aligned_issue518`) -/

section Counterexample518

def VectorAligned16UnalignedHost : Prop :=
  ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (cuts : CutVal),
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → CorePreFacts L M₀ sz →
    ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t121 →
      ∀ a, evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = some a → a % 16 = 0

private def writeRange (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) : Nat → Mem ℝ
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

private theorem rd_writeRange_cases (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) :
    ∀ (n a : Nat), (writeRange m base step c n).rd a = some c ∨ (writeRange m base step c n).rd a = m.rd a
  | 0, _ => Or.inr rfl
  | n + 1, a => by
    dsimp only [writeRange]
    by_cases heq : base + n * step = a
    · subst heq; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ heq]; exact rd_writeRange_cases m base step c n a

private theorem load_of_rd_some {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?
  rw [Mem.memRead_rd, h]; simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h
  exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private theorem memIntFits_writeRange_fp32 (base n : Nat) :
    MemIntFits (writeRange Mem.empty base 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ n) := by
  set M := writeRange Mem.empty base 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ n
  have hrd_form : ∀ (b : Addr) (c : Cell ℝ), M.rd b = some c → c = ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ := by
    intro b c hc
    rcases rd_writeRange_cases Mem.empty base 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ n b with h | h
    · rw [h] at hc; exact Option.some.inj hc.symm
    · rw [h, Mem.rd_empty] at hc; nomatch hc
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : M.rd a with
    | none => simp [hrd] at h1
    | some c => have hc := hrd_form a c hrd; subst hc; simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? M a hw' with
          | none => simp [hlo] at h3
          | some vlo =>
            simp only [hlo, Option.bind_some] at h3
            cases hhi : MemRead.cellAt? M (a + hw'.bytes) hw' with
            | none => simp [hhi] at h3
            | some vhi => simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨l₁, ⟨d, cw⟩, l₂, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : M.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            have hc := hrd_form _ c hrd; subst hc
            by_cases hcw : Width.w32 = cw
            · simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
            · simp [hrd, hcw] at hfn
        · have h5_unfold : MemRead.loadParts M 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? M a hw' <|> MemRead.loadParts M 3 a hw'
                  let v2 ← MemRead.cellAt? M (a + hw'.bytes) hw' <|> MemRead.loadParts M 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? M a hw' <|> MemRead.loadParts M 3 a hw') with
            | none => simp [hp1] at h5
            | some v1 =>
              simp only [hp1, Option.bind_some] at h5
              cases hp2 : (MemRead.cellAt? M (a + hw'.bytes) hw' <|> MemRead.loadParts M 3 (a + hw'.bytes) hw') with
              | none => simp [hp2] at h5
              | some v2 => simp [hp2] at h5

private def paramMem518 : Mem ℝ :=
  (((Mem.empty.wr 0 (some ⟨.w64, .int 4100⟩)).wr 8 (some ⟨.w64, .int 65536⟩)).wr 16 (some ⟨.w32, .int 4⟩))

private def L518 : Launch ℝ := {
  param := paramMem518
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def M518 : Mem ℝ :=
  writeRange Mem.empty 4100 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ (4 * 32)

private def sz518 : Sizes := { G := 1, MN := 4, SFK := 32 }

/-- Concrete counterexample proving `¬ VectorAligned16UnalignedHost` on a valid 4-byte-aligned
FP32 slice `sf = 4100` (`4100 % 16 = 4 ≠ 0`, DeepGEMM Issue #518): CTA `(0, 0, 0)`, thread `0`
issues `ld.global.nc.v4.u32` (site 26, `t123`) at misaligned address `4100`. -/
theorem not_vector_aligned_issue518 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 ∧
    MemIntFits M518 ∧
    ¬ VectorAligned16UnalignedHost := by
  have r0  : paramMem518.rd 0  = some ⟨.w64, .int 4100⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem518.rd 8  = some ⟨.w64, .int 65536⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r16 : paramMem518.rd 16 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i16 := intAt?_of_rd_int r16
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem518 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L518 off w ∧ 0 ≤ paramInt L518 off w ∧ paramInt L518 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L518, hz], by simp [paramInt, L518, Mem.intAt?, hz, h0], by simp [paramInt, L518, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
    intro p hp; rw [summary_params_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (mk_pfit i16.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2  (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2  (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M518 := memIntFits_writeRange_fp32 4100 (4 * 32)
  have hCore : CorePreFacts L518 M518 sz518 := {
    hntid_eq := rfl
    hny_lt := by dsimp [L518]; omega
    hload_sf := by simpa [paramInt, L518, Mem.intAt?, i0.2] using i0.1
    hsf_0 := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hsf_lt := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hload_out := by simpa [paramInt, L518, Mem.intAt?, i8.2] using i8.1
    hout_0 := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hout_lt := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hload_mn := by simpa [paramInt, L518, Mem.intAt?, i16.2] using i16.1
    hmn_eq := by simp [paramInt, L518, Mem.intAt?, i16.2, sz518]
    hmn_lt := by dsimp [sz518]; omega
    hsfk_eq := rfl
    hgx_eq := rfl
    hgy_eq := rfl
    hgz_eq := rfl
  }
  refine ⟨hL_fits, hM_fits, ?_⟩
  intro hVA
  let cid : Dim3 := ⟨0, 0, 0⟩
  have hgrid512 : InGrid L518 512 cid 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hgrid : InGrid L518 summary.ntid cid 0 := by rwa [summary_ntid]
  have C := eval_core hCore (envAgrees_cutIterEnv zeroCutVal L518 cid 0 0) hgrid512
  have hgd : HoldsIn (cutIterEnv zeroCutVal L518 cid 0 none 0) M518 t121 := C.ht121.mpr ⟨by decide, by decide⟩
  have hmod := hVA L518 M518 sz518 zeroCutVal hL_fits hM_fits hCore cid 0 hgrid hgd _ C.ht123
  have hsf_v : paramInt L518 0 .w64 = 4100 := by simp [paramInt, L518, Mem.intAt?, i0.2]
  simp only [hsf_v, cid, sz518] at hmod
  omega

end Counterexample518

/-! ## 6. Axiom Audit -/

#print axioms cuts_hold
#print axioms read_events_land
#print axioms writes_land_packed
#print axioms one_writer_packed
#print axioms elements_written_packed
#print axioms vector_aligned_under_aligned_spec
#print axioms not_vector_aligned_issue518

end DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Structural
