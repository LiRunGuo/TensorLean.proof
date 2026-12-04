import DeepGEMM.pack_fp32_into_ue8m0.sm90_572964f7c0.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof and formal upstream bug disproofs
for DeepGEMM `pack_fp32_into_ue8m0` (`sm90` / `572964f7c0`, `smxx_layout.cuh:195`):

- **Layer 1 (Unconditional)**: `cuts_hold`, `writes_land_packed`, `one_writer_packed`, and
  `elements_written_packed` hold for ALL valid launches of `memSpec` (output word addressing uses
  64-bit `mulLo_s64` and never overflows).
- **Layer 2 (Exact Safe Domain)**: Under `SafeFromIssue490` (`(sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2^32`,
  i.e. 32-bit `mulLo_s32` in `smxx_layout.cuh:257` does not wrap), `read_events_land_under_safe490`
  holds across all 16 global reads (sites 66, 90, 114, 138), and all 128-bit `ld.global.nc.v4.u32`
  loads are 16-byte aligned (`vector_aligned_under_aligned_spec`).
- **Layer 3 (Formal Concrete Counterexample Disproofs)**:
  1. `not_read_events_land_issue490`: Concrete valid launch (`SFK = 453, MN = 9523212`) satisfying
     `LaunchFits`, `MemIntFits`, `Specialized`, and `LoweredSpec.pre`, proving
     `¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ))` due to 32-bit integer overflow in
     `smxx_layout.cuh:257` (DeepGEMM Issue #490): CTA `(0, 7, 0)`, thread `32`, iter `0` reads
     `sf[452, 0]` from `sf + 38098112` instead of `sf + 17217967296`.
  2. `not_vector_aligned_issue518`: Concrete valid 4-byte-aligned FP32 slice launch
     (`SFK = 4, MN = 4, sf = 4100`, `4100 % 16 = 4 ≠ 0`) proving `¬ VectorAligned16UnalignedHost`
     on site 66 (`ld.global.nc.v4.u32`), witnessing DeepGEMM Issue #518. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm20pack_fp32_into_ue8m0ILj1ELj512ELj128ELj16ELb1ELb0EEEvPfPjS2_jjjjj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (pack_fp32_into_ue8m0_spec pack_fp32_into_ue8m0_In pack_fp32_into_ue8m0_Out IsUE8M0)

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Structural

/-! ## 1. Loop Handle, Summary Helpers & Arithmetic Lemmas -/

private def packLoop : LoopSummary :=
  { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }

private theorem summary_ntid : summary.ntid = 512 := rfl
private theorem summary_params_eq : summary.params = [(32, Width.w32), (24, Width.w32), (28, Width.w32), (0, Width.w64), (8, Width.w64)] := rfl
private theorem summary_cutLines_eq : summary.cutLines = [] := rfl
private theorem summary_cutFacts_eq : summary.cutFacts = [] := rfl
private theorem summary_writes_len : summary.writes.length = 4 := rfl

private theorem summary_writes_fields :
    (∀ j : Fin 4,
      let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
      w.site = 184 ∧ w.guard = t4 ∧ w.bytes = 4 ∧ w.span = 1 ∧ w.loop = some packLoop ∧ w.elem.view = 0) ∧
    (summary.writes[0]'(by rw [summary_writes_len]; decide)).addr = t9 ∧
    (summary.writes[1]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t9 (.const 4) ∧
    (summary.writes[2]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t9 (.const 8) ∧
    (summary.writes[3]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t9 (.const 12) ∧
    (summary.writes[0]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t10, t14] } ∧
    (summary.writes[1]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t10, t19] } ∧
    (summary.writes[2]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t10, t20] } ∧
    (summary.writes[3]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t10, t21] } := by
  refine ⟨fun j => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nat_or_mul4 (k r : Nat) (hr : r < 4) :
    (4 * k) ||| r = 4 * k + r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1 : (4 * k).testBit i = if i < 2 then false else k.testBit (i - 2) := by
    have : 4 * k = 2 ^ 2 * k + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add k (by decide) i]
    split_ifs <;> simp
  have h2 : (4 * k + r).testBit i = if i < 2 then r.testBit i else k.testBit (i - 2) := by
    have : 4 * k + r = 2 ^ 2 * k + r := by omega
    rw [this, Nat.testBit_two_pow_mul_add k hr i]
  rw [h1, h2]
  by_cases hi : i < 2
  · simp [hi]
  · have hr0 : r.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i)))
    simp [hi, hr0]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_div_s64_32_zero {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {d : ℤ}
    (ha : evalInt env M a = some (d % 2 ^ 64)) (hlo : -31 ≤ d) (hhi : d ≤ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) a (.const 32)) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte]
  have hd : toSigned .w64 (d % 2 ^ 64) = d := by
    dsimp only [toSigned, Width.bits]; split_ifs <;> omega
  have h32 : toSigned .w64 32 = 32 := by decide
  rw [hd, h32]
  simp only [show ¬ ((32 : ℤ) = 0) by decide, show ¬ ((32 : ℤ) = -1) by decide,
    and_false, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
  have htdiv : Int.tdiv d 32 = 0 := by
    by_cases h0 : 0 ≤ d
    · rw [Int.tdiv_eq_ediv_of_nonneg h0]; omega
    · have : -Int.tdiv (-d) 32 = Int.tdiv d 32 := by rw [Int.neg_tdiv]; simp
      rw [← this, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  rw [htdiv]; rfl

private theorem evalInt_max_s64_zero {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm}
    (ha : evalInt env M a = some 0) (hb : evalInt env M b = some 0) :
    evalInt env M (.app2 (.ibin .max ⟨.s, .w64⟩) a b) = some 0 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  decide

private theorem evalInt_setp_le_s64 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 63) (hle : x ≤ y) :
    evalInt env M (.app2 (.setp .le ⟨.s, .w64⟩) a b) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, Cmp.eval,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  have hx : toSigned .w64 x = x := by
    dsimp only [toSigned, Width.bits]; split_ifs <;> omega
  have hy : toSigned .w64 y = y := by
    dsimp only [toSigned, Width.bits]; split_ifs <;> omega
  rw [hx, hy]
  simp [hle]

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

private theorem envAgrees_cutThreadEnv (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutThreadEnv cuts L cid t) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem envAgrees_cutIterEnv_some (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (t : Nat) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t (some packLoop) iter) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem evalInt_iter0_packLoop (cuts : CutVal) (L : Launch ℝ) (M : Mem ℝ) (cid : Dim3) (t iter : Nat) :
    evalInt (cutIterEnv cuts L cid t (some packLoop) iter) M (.var (.iter 0)) = some (iter : ℤ) := by
  simp [evalInt, SymTerm.evalVal, cutIterEnv, LoopSummary.envAt, packLoop]

private theorem indicesAt_2_eq {env : Var → Option (Val ℝ)} {M : Mem ℝ} {v : Nat}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    ViewElem.indicesAt { view := v, indices := [a, b] } env M = some [x, y] := by
  simp [ViewElem.indicesAt, Option.bind_eq_bind, ha, hb]

/-! ## 2. Launch Precondition Extraction & Core `SymTerm` Evaluation -/

/-- Host layout facts shared by both aligned (`memSpec`) and unaligned-slice (`#518`) launches. -/
private structure CorePreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) where
  hntid_eq  : L.ntid = some ⟨512, 1, 1⟩
  hny_lt    : L.nctaid.y < 65536
  hload_sf  : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hsf_0     : 0 ≤ paramInt L 0 .w64
  hsf_lt    : paramInt L 0 .w64 < 2 ^ 64
  hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hout_0    : 0 ≤ paramInt L 8 .w64
  hout_lt   : paramInt L 8 .w64 < 2 ^ 64
  hload_mn  : L.param.load 24 .w32 = some (.int (paramInt L 24 .w32))
  hmn_eq    : paramInt L 24 .w32 = (sz.MN : ℤ)
  hmn_mod4  : sz.MN % 4 = 0
  hmn_lt    : sz.MN < 2147483648
  hload_sfk : L.param.load 28 .w32 = some (.int (paramInt L 28 .w32))
  hsfk_eq   : paramInt L 28 .w32 = (sz.SFK : ℤ)
  hsfk_lt   : sz.SFK < 2147483648
  hload_psk : L.param.load 32 .w32 = some (.int (paramInt L 32 .w32))
  hpsk_eq   : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ)
  hgx_eq    : L.nctaid.x = (sz.MN + 127) / 128
  hgy_eq    : L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16
  hgz_eq    : L.nctaid.z = 1

private structure PreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) extends CorePreFacts L M₀ sz where
  hsf_align  : paramInt L 0 .w64 % 16 = 0
  hout_align : paramInt L 8 .w64 % 16 = 0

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
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hni (by decide)
  have hp0  := hp_mem (0, .w64) (by rw [summary_params_eq]; simp)
  have hp8  := hp_mem (8, .w64) (by rw [summary_params_eq]; simp)
  have hp24 := hp_mem (24, .w32) (by rw [summary_params_eq]; simp)
  have hp28 := hp_mem (28, .w32) (by rw [summary_params_eq]; simp)
  have hp32 := hp_mem (32, .w32) (by rw [summary_params_eq]; simp)
  have hload_sf  := load_of_paramFits hp0.1
  have hload_out := load_of_paramFits hp8.1
  have hload_mn  := load_of_paramFits hp24.1
  have hload_sfk := load_of_paramFits hp28.1
  have hload_psk := load_of_paramFits hp32.1
  have hint_sf  : L.param.intAt? 0  .w64 = some (paramInt L 0  .w64) := by simp [Mem.intAt?, MemRead.intAt?, hload_sf]
  have hint_out : L.param.intAt? 8  .w64 = some (paramInt L 8  .w64) := by simp [Mem.intAt?, MemRead.intAt?, hload_out]
  have hint_mn  : L.param.intAt? 24 .w32 = some (paramInt L 24 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_mn]
  have hint_sfk : L.param.intAt? 28 .w32 = some (paramInt L 28 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_sfk]
  have hint_psk : L.param.intAt? 32 .w32 = some (paramInt L 32 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_psk]
  have hmn_mod4 : sz.MN % 4 = 0 := hpre.1.1
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hsfk_item, hmn_item, hpsk_item, hbounds, hgrid_item, _⟩ := hitems
  have hsfk_eq : paramInt L 28 .w32 = (sz.SFK : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_sfk] at hsfk_item
    exact hsfk_item
  have hmn_eq : paramInt L 24 .w32 = (sz.MN : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hmn_item
    exact hmn_item
  have hpsk_eq : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_psk, hint_sfk] at hpsk_item
    rw [hsfk_eq] at hpsk_item
    have hnn : (0 : ℤ) ≤ (sz.SFK : ℤ) + 3 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at hpsk_item
    omega
  have hb : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧ sz.MN < 2147483648 ∧ sz.SFK < 2147483648 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint_sf, hint_out, hint_mn, hint_sfk] at hbounds
    rw [hmn_eq, hsfk_eq] at hbounds
    exact ⟨Int.emod_eq_zero_of_dvd hbounds.1, Int.emod_eq_zero_of_dvd hbounds.2.1,
      by omega, by omega⟩
  have hgrid : L.nctaid.x = (sz.MN + 127) / 128 ∧ L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16 ∧ L.nctaid.z = 1 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn, hint_psk] at hgrid_item
    rw [hmn_eq, hpsk_eq] at hgrid_item
    have h1 : ((sz.MN : ℤ) + 128 - 1).tdiv 128 = (((sz.MN + 127) / 128 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have h2 : ((((sz.SFK + 3) / 4 : ℕ) : ℤ) + 16 - 1).tdiv 16 = ((((sz.SFK + 3) / 4 + 15) / 16 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1, h2] at hgrid_item
    omega
  exact ⟨⟨hL.1, hL.2.2.2.1, hload_sf, hp0.2.1, hp0.2.2, hload_out, hp8.2.1, hp8.2.2,
    hload_mn, hmn_eq, hmn_mod4, hb.2.2.1, hload_sfk, hsfk_eq, hb.2.2.2, hload_psk, hpsk_eq,
    hgrid.1, hgrid.2.1, hgrid.2.2⟩, hb.1, hb.2.1⟩

private structure CoreEval {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) where
  ht0  : evalInt env M₀ t0  = some ((t / 32 : ℕ) : ℤ)
  ht1  : evalInt env M₀ t1  = some ((t % 32 : ℕ) : ℤ)
  ht2  : evalInt env M₀ t2  = some ((cid.x * 128 : ℕ) : ℤ)
  ht3  : evalInt env M₀ t3  = some (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4)
  ht4  : HoldsIn env M₀ t4 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN)
  ht6  : evalInt env M₀ t6  = some ((cid.y * 16 + t / 32 : ℕ) : ℤ)
  ht7  : evalInt env M₀ t7  = some ((cid.x * 128 : ℕ) : ℤ)
  ht10 : evalInt env M₀ t10 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ)
  ht11 : evalInt env M₀ t11 = some ((cid.x * 128 : ℕ) : ℤ)
  ht12 : evalInt env M₀ t12 = some (((t % 32) * 4 : ℕ) : ℤ)
  ht16 : evalInt env M₀ t16 = some 0
  ht17 : evalInt env M₀ t17 = some 1
  ht18 : HoldsIn env M₀ t18
  ht22 : evalInt env M₀ t22 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ)
  ht23 : evalInt env M₀ t23 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ)
  ht24 : HoldsIn env M₀ t24 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) < sz.SFK)
  ht28 : HoldsIn env M₀ t28 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 1 < sz.SFK)
  ht32 : HoldsIn env M₀ t32 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 2 < sz.SFK)
  ht36 : HoldsIn env M₀ t36 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 3 < sz.SFK)
  ht25 : evalInt env M₀ t25 = some ((((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32)
  ht29 : evalInt env M₀ t29 = some ((((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32)
  ht33 : evalInt env M₀ t33 = some ((((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32)
  ht33_p : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t33 (.var (.param 24 .w32))) =
      some ((((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32)
  ht27 : evalInt env M₀ t27 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ)
  ht31 : evalInt env M₀ t31 = some ((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ)
  ht35 : evalInt env M₀ t35 = some ((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ)
  ht38 : evalInt env M₀ t38 = some ((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ)

private theorem eval_core {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) : CoreEval F he hgrid := by
  have hcx_lt : cid.x < (sz.MN + 127) / 128 := F.hgx_eq ▸ hgrid.1
  have hcy_lt_g : cid.y < ((sz.SFK + 3) / 4 + 15) / 16 := F.hgy_eq ▸ hgrid.2.1
  have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
  have ht_lt : t < 512 := hgrid.2.2.2
  have hcx_b : cid.x * 128 < sz.MN := by omega
  have hcy_b : cid.y * 16 < (sz.SFK + 3) / 4 := by omega
  have hmn_lt := F.hmn_lt
  have hsfk_lt := F.hsfk_lt
  have hmn_mod4 := F.hmn_mod4
  set psk := (sz.SFK + 3) / 4
  have hcx_v  : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := he.ctaidX
  have hcy_v  : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := he.ctaidY
  have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := he.tid
  have hmn_v  : evalInt env M₀ (.var (.param 24 .w32)) = some (sz.MN : ℤ) := by rw [evalInt_env_param he M₀ F.hload_mn, F.hmn_eq]
  have hsfk_v : evalInt env M₀ (.var (.param 28 .w32)) = some (sz.SFK : ℤ) := by rw [evalInt_env_param he M₀ F.hload_sfk, F.hsfk_eq]
  have hpsk_v : evalInt env M₀ (.var (.param 32 .w32)) = some (psk : ℤ) := by rw [evalInt_env_param he M₀ F.hload_psk, F.hpsk_eq]
  have ht0 : evalInt env M₀ t0 = some ((t / 32 : ℕ) : ℤ) := by
    unfold t0; rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, evalInt_shr32_u (by decide) htid_v]; congr 1; omega
  have ht1 : evalInt env M₀ t1 = some ((t % 32 : ℕ) : ℤ) := by
    unfold t1; simpa using evalInt_rem_u32 htid_v (by omega) (by decide) (by decide)
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 128 : ℕ) : ℤ) := by
    unfold t2; rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcx_v]; congr 1; push_cast; omega
  have ht3 : evalInt env M₀ t3 = some (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4) := by
    unfold t3
    have hsub2 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) t2) = some (((sz.MN - cid.x * 128 : ℕ) : ℤ)) := by
      rw [evalInt_sub32 hmn_v ht2]; congr 1; omega
    have hmin2 : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) t2) (.const 128)) =
        some (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128) := by
      rw [evalInt_min_u32 hsub2 (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, evalInt_shr32_u (by decide) hmin2]
    congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; norm_num
  have ht4_ev : evalInt env M₀ t4 =
      some (if cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN then 1 else 0) := by
    unfold t4
    have hsh_cy : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 4)) = some ((cid.y * 16 : ℕ) : ℤ) := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcy_v]; congr 1; push_cast; omega
    have hsub1 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 4))) =
        some (((psk - cid.y * 16 : ℕ) : ℤ)) := by
      rw [evalInt_sub32 hpsk_v hsh_cy]; congr 1; omega
    have hmin1 : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 4))) (.const 16)) =
        some (min ((psk - cid.y * 16 : ℕ) : ℤ) 16) := by
      rw [evalInt_min_u32 hsub1 (evalInt_const env M₀ 16), Int.emod_eq_of_lt (by omega) (by omega)]
    have hge1 := evalInt_setp_u (c := .ge) (w := .w32) ht0 hmin1
    have hp1 := evalInt_pnot hge1
    have hge2 := evalInt_setp_u (c := .ge) (w := .w32) ht1 ht3
    have hp2 := evalInt_pnot hge2
    rw [evalInt_pbin_and hp1 hp2]
    congr 1
    have h1 : (Cmp.ge.eval ((t / 32 : ℕ) : ℤ) (min ((psk - cid.y * 16 : ℕ) : ℤ) 16) = true) ↔
        ¬ (cid.y * 16 + t / 32 < psk) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    have h2 : (Cmp.ge.eval ((t % 32 : ℕ) : ℤ) (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4) = true) ↔
        ¬ (cid.x * 128 + (t % 32) * 4 < sz.MN) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA : cid.y * 16 + t / 32 < psk <;> by_cases hB : cid.x * 128 + (t % 32) * 4 < sz.MN <;>
      (simp only [h1, h2, hA, hB]; decide)
  have ht4 : HoldsIn env M₀ t4 ↔ (cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN) := by
    rw [holdsIn_iff_evalInt ht4_ev]; split_ifs <;> omega
  have ht5 : evalInt env M₀ t5 = some ((t / 32 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  have ht6 : evalInt env M₀ t6 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ) := by
    unfold t6
    have hmw := evalInt_mulWide_u32 hcy_v (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64 hmw ht5]; congr 1; push_cast; omega
  have ht7 : evalInt env M₀ t7 = some ((cid.x * 128 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
  have ht10 : evalInt env M₀ t10 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ) := by
    unfold t10
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidY)) (.const 16)) = some ((cid.y * 16 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcy_v (evalInt_const env M₀ 16)]; congr 1; push_cast; omega
    rw [evalInt_add64 hm ht5]; congr 1; push_cast; omega
  have ht11 : evalInt env M₀ t11 = some ((cid.x * 128 : ℕ) : ℤ) := by
    unfold t11; rw [evalInt_mulLo64 hcx_v (evalInt_const env M₀ 128)]; congr 1; push_cast; omega
  have ht12 : evalInt env M₀ t12 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    unfold t12
    have hc := evalInt_cvt_u32_u64 ht1 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 4)]; congr 1; push_cast; omega
  have ht15 : evalInt env M₀ t15 = some ((t % 32 + 32 : ℕ) : ℤ) := by
    unfold t15
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.const 32)) = some ((t % 32 + 32 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht1 (evalInt_const env M₀ 32)]; congr 1; push_cast; omega
    exact evalInt_cvt_u32_u64 ha (by omega) (by omega)
  have ht16 : evalInt env M₀ t16 = some 0 := by
    unfold t16
    have ht3_64 := evalInt_cvt_u32_u64 ht3 (by omega) (by omega)
    have hsub := evalInt_sub64 (bas := .s) ht3_64 ht15
    have hadd31 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) t3) t15) (.const 31)) =
        some ((min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4 - ((t % 32 : ℕ) : ℤ) - 1) % 2 ^ 64) := by
      rw [evalInt_add64 hsub (evalInt_const env M₀ 31)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    have hdiv0 := evalInt_div_s64_32_zero hadd31 (by omega) (by omega)
    exact evalInt_max_s64_zero (evalInt_const env M₀ 0) hdiv0
  have ht17 : evalInt env M₀ t17 = some 1 := by
    unfold t17; rw [evalInt_add64 ht16 (evalInt_const env M₀ 1)]; rfl
  have ht18 : HoldsIn env M₀ t18 := by
    unfold t18
    have hmul0 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 32) t16) = some 0 := by
      rw [evalInt_mulLo64 (evalInt_const env M₀ 32) ht16]; rfl
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t15 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 32) t16)) =
        some ((t % 32 + 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht15 hmul0]; congr 1; omega
    have hle := evalInt_setp_le_s64 hsum (evalInt_const env M₀ 4294967295)
      (by omega) (by omega) (by decide) (by decide) (by omega)
    exact (holdsIn_iff_evalInt hle).mpr rfl
  have ht22 : evalInt env M₀ t22 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ) :=
    evalInt_cvt_u64_u32 ht6 (by omega) (by omega)
  have ht23 : evalInt env M₀ t23 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) := by
    unfold t23; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht22]; congr 1; push_cast; omega
  have mk_guard_r : ∀ (r : Nat) (hr : r < 4) (kTerm : SymTerm),
      evalInt env M₀ kTerm = some ((4 * (cid.y * 16 + t / 32) + r : ℕ) : ℤ) →
      (HoldsIn env M₀ (.app2 (.pbin .and) t4 (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) kTerm (.var (.param 28 .w32))))) ↔
        (cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + r < sz.SFK)) := by
    intro r hr kTerm hk_ev
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hk_ev hsfk_v
    have hpn := evalInt_pnot hge
    have hand := evalInt_pbin_and ht4_ev hpn
    rw [holdsIn_iff_evalInt hand]
    have hB_iff : (Cmp.ge.eval ((4 * (cid.y * 16 + t / 32) + r : ℕ) : ℤ) (sz.SFK : ℤ) = true) ↔
        ¬ (4 * (cid.y * 16 + t / 32) + r < sz.SFK) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA1 : cid.y * 16 + t / 32 < psk <;>
      by_cases hA2 : cid.x * 128 + (t % 32) * 4 < sz.MN <;>
      by_cases hB : 4 * (cid.y * 16 + t / 32) + r < sz.SFK <;>
      (simp only [hB_iff, hA1, hA2, hB]; decide)
  have ht24 : HoldsIn env M₀ t24 ↔ _ := mk_guard_r 0 (by decide) t23 (by simpa using ht23)
  have ht28 : HoldsIn env M₀ t28 ↔ _ := mk_guard_r 1 (by decide) (.app2 (.ibin .or ⟨.b, .w32⟩) t23 (.const 1)) (by
    rw [evalInt_or32_b ht23 (evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_mul4 (cid.y * 16 + t / 32) 1 (by decide))
  have ht32 : HoldsIn env M₀ t32 ↔ _ := mk_guard_r 2 (by decide) (.app2 (.ibin .or ⟨.b, .w32⟩) t23 (.const 2)) (by
    rw [evalInt_or32_b ht23 (evalInt_const env M₀ 2) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_mul4 (cid.y * 16 + t / 32) 2 (by decide))
  have ht36 : HoldsIn env M₀ t36 ↔ _ := mk_guard_r 3 (by decide) (.app2 (.ibin .or ⟨.b, .w32⟩) t23 (.const 3)) (by
    rw [evalInt_or32_b ht23 (evalInt_const env M₀ 3) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_mul4 (cid.y * 16 + t / 32) 3 (by decide))
  have ht25 : evalInt env M₀ t25 = some ((((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) :=
    evalInt_mulLo32 ht23 hmn_v
  have ht29 : evalInt env M₀ t29 = some ((((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    unfold t29; rw [evalInt_add32 ht25 hmn_v]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  have ht33 : evalInt env M₀ t33 = some ((((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    unfold t33; rw [evalInt_add32 ht29 hmn_v]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  have ht33_p : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t33 (.var (.param 24 .w32))) =
      some ((((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    rw [evalInt_add32 ht33 hmn_v]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  have ht27 : evalInt env M₀ t27 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) := by
    unfold t27
    have hc := evalInt_cvt_u32_u64 ht22 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 4)]; congr 1; push_cast; omega
  have ht31 : evalInt env M₀ t31 = some ((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) := by
    unfold t31; rw [evalInt_add64 (evalInt_const env M₀ 1) ht27]; congr 1; push_cast; omega
  have ht35 : evalInt env M₀ t35 = some ((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) := by
    unfold t35; rw [evalInt_add64 (evalInt_const env M₀ 2) ht27]; congr 1; push_cast; omega
  have ht38 : evalInt env M₀ t38 = some ((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) := by
    unfold t38; rw [evalInt_add64 (evalInt_const env M₀ 3) ht27]; congr 1; push_cast; omega
  exact ⟨ht0, ht1, ht2, ht3, ht4, ht6, ht7, ht10, ht11, ht12, ht16, ht17, ht18, ht22, ht23,
    ht24, ht28, ht32, ht36, ht25, ht29, ht33, ht33_p, ht27, ht31, ht35, ht38⟩

private structure Iter0Eval {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {cuts : CutVal} (F : CorePreFacts L M₀ sz) (hgrid : InGrid L 512 cid t) where
  ht9  : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t9 =
      some ((paramInt L 8 .w64 + ((cid.y * 16 + t / 32) * sz.MN + cid.x * 128 + (t % 32) * 4 : ℕ) * 4) % 2 ^ 64)
  ht14 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t14 = some ((cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ)
  ht19 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t19 = some ((cid.x * 128 + (t % 32) * 4 + 1 : ℕ) : ℤ)
  ht20 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t20 = some ((cid.x * 128 + (t % 32) * 4 + 2 : ℕ) : ℤ)
  ht21 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t21 = some ((cid.x * 128 + (t % 32) * 4 + 3 : ℕ) : ℤ)
  ht26 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t26 =
      some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht30 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t30 =
      some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht34 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t34 =
      some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht37 : evalInt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ t37 =
      some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)

private theorem eval_iter0 {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {cuts : CutVal} (F : CorePreFacts L M₀ sz) (hgrid : InGrid L 512 cid t) :
    Iter0Eval (cuts := cuts) F hgrid := by
  let env := cutIterEnv cuts L cid t (some packLoop) 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv_some cuts L cid t 0
  have C := eval_core F he hgrid
  have hcx_lt : cid.x < (sz.MN + 127) / 128 := F.hgx_eq ▸ hgrid.1
  have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
  have ht_lt : t < 512 := hgrid.2.2.2
  have hmn_lt := F.hmn_lt
  have hsf_v  : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := evalInt_env_param he M₀ F.hload_sf
  have hout_v : evalInt env M₀ (.var (.param 8 .w64)) = some (paramInt L 8 .w64) := evalInt_env_param he M₀ F.hload_out
  have hmn_v  : evalInt env M₀ (.var (.param 24 .w32)) = some (sz.MN : ℤ) := by rw [evalInt_env_param he M₀ F.hload_mn, F.hmn_eq]
  have hit0 : evalInt env M₀ (.var (.iter 0)) = some 0 := evalInt_iter0_packLoop cuts L M₀ cid t 0
  have ht8 : evalInt env M₀ t8 = some (((t % 32) * 4 : ℕ) * 4 : ℤ) := by
    unfold t8
    have hmw := evalInt_mulWide_u32 C.ht1 (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    have h0 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) = some 0 := by
      rw [evalInt_mulLo64 hit0 (evalInt_const env M₀ 512)]; rfl
    rw [evalInt_add64 hmw h0]; congr 1; push_cast; omega
  have ht9 : evalInt env M₀ t9 =
      some ((paramInt L 8 .w64 + ((cid.y * 16 + t / 32) * sz.MN + cid.x * 128 + (t % 32) * 4 : ℕ) * 4) % 2 ^ 64) := by
    unfold t9
    have hmn64 := evalInt_cvt_u32_u64 hmn_v (by omega) (by omega)
    have hm1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t6 (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 24 .w32)))) =
        some (((cid.y * 16 + t / 32 : ℕ) : ℤ) * (sz.MN : ℤ)) := by
      rw [evalInt_mulLo64 C.ht6 hmn64]; congr 1
      have h1 : ((cid.y * 16 + t / 32 : ℕ) : ℤ) < 65536 * 16 + 16 := by omega
      have h2 : (sz.MN : ℤ) < 2 ^ 31 := by omega
      exact Int.emod_eq_of_lt (by positivity) (by nlinarith)
    have ha1 := evalInt_add64 (bas := .s) hm1 C.ht7
    have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) =
        some (((((cid.y * 16 + t / 32 : ℕ) : ℤ) * (sz.MN : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha1
    have ha2 := evalInt_add64 (bas := .s) hout_v hsh
    rw [evalInt_add64 (bas := .s) ha2 ht8]
    congr 1
    have hmod : ∀ p a b : ℤ, ((p + (a % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) % 2 ^ 64 + b) % 2 ^ 64 = (p + a * 4 + b) % 2 ^ 64 := by
      intro p a b; omega
    rw [hmod]; congr 1; push_cast; ring
  have ht13 : evalInt env M₀ t13 = some 0 := by
    unfold t13; rw [evalInt_mulLo64 hit0 (evalInt_const env M₀ 128)]; rfl
  have ht14 : evalInt env M₀ t14 = some ((cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
    unfold t14
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t11 t12) = some ((cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 C.ht11 C.ht12]; congr 1; push_cast; omega
    rw [evalInt_add64 ha ht13]; congr 1; omega
  have ht19 : evalInt env M₀ t19 = some ((cid.x * 128 + (t % 32) * 4 + 1 : ℕ) : ℤ) := by
    unfold t19
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t11) = some ((1 + cid.x * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 1) C.ht11]; congr 1; push_cast; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t11) t12) =
        some ((1 + cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 ha1 C.ht12]; congr 1; push_cast; omega
    rw [evalInt_add64 ha2 ht13]; congr 1; push_cast; omega
  have ht20 : evalInt env M₀ t20 = some ((cid.x * 128 + (t % 32) * 4 + 2 : ℕ) : ℤ) := by
    unfold t20
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t11) = some ((2 + cid.x * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 2) C.ht11]; congr 1; push_cast; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t11) t12) =
        some ((2 + cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 ha1 C.ht12]; congr 1; push_cast; omega
    rw [evalInt_add64 ha2 ht13]; congr 1; push_cast; omega
  have ht21 : evalInt env M₀ t21 = some ((cid.x * 128 + (t % 32) * 4 + 3 : ℕ) : ℤ) := by
    unfold t21
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) t11) = some ((3 + cid.x * 128 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const env M₀ 3) C.ht11]; congr 1; push_cast; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) t11) t12) =
        some ((3 + cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 ha1 C.ht12]; congr 1; push_cast; omega
    rw [evalInt_add64 ha2 ht13]; congr 1; push_cast; omega
  have mk_raddr : ∀ (mulTerm : SymTerm) (v : ℤ),
      evalInt env M₀ mulTerm = some (v % 2 ^ 32) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64))
          (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) mulTerm) t7) (.const 2))) t8) =
        some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + (v % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64) := by
    intro mulTerm v hm_ev
    have hc := evalInt_cvt_u32_u64 hm_ev (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    have ha := evalInt_add64 (bas := .s) hc C.ht7
    have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) =
        some (((v % 2 ^ 32 + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha
    have ha2 := evalInt_add64 (bas := .s) hsf_v hsh
    rw [evalInt_add64 (bas := .s) ha2 ht8]
    congr 1
    have hmod : ∀ p a b : ℤ, ((p + (a % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) % 2 ^ 64 + b) % 2 ^ 64 = (p + b + a * 4) % 2 ^ 64 := by
      intro p a b; omega
    rw [hmod]
  exact ⟨ht9, ht14, ht19, ht20, ht21,
    mk_raddr t25 _ C.ht25, mk_raddr t29 _ C.ht29, mk_raddr t33 _ C.ht33, mk_raddr _ _ C.ht33_p⟩

private theorem eval_input_sf_addr {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    (F : CorePreFacts L M₀ sz) :
    ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
    ∃ (view : TensorLayout _), layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ k m : ℤ, view.shape.InShape [k, m] ↔ (0 ≤ k ∧ k < sz.SFK) ∧ (0 ≤ m ∧ m < sz.MN)) ∧
      (∀ (e : view.shape.Index) (k m : ℤ), e.toInts = [k, m] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 0 .w64 + (k * (sz.MN : ℤ) + m) * 4) (.float .fp32))) := by
  intro layout hlay
  dsimp only [MemSpec.of, memSpec, pack_fp32_into_ue8m0_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro k m
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape, exists_prop, and_true]
  · intro e k m he
    rcases e with ⟨⟨k', hk⟩, ⟨m', hm⟩, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    have hsf_i : L.param.intAt? 0 .w64 = some (paramInt L 0 .w64) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_sf]
    have hmn_i : L.param.intAt? 24 .w32 = some (paramInt L 24 .w32) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_mn]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hsf_i, hmn_i, F.hmn_eq]

/-! ## 3. Layer 1 — Unconditional Cuts & Packed Output Properties -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := ℝ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_cutLines_eq] at hcl; cases hcl

/-- Unconditional landing of all 4 packed `uint32` output word stores (site 184) onto the spec's
packed cell address `out + (pk * MN + m) * 4` (`0 ≤ pk < (SFK+3)/4`, `0 ≤ m < MN`). -/
theorem writes_land_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (j : Fin 4) (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
        let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
        HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
        ∃ (pk m : Nat), pk < (sz.SFK + 3) / 4 ∧ m < sz.MN ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some [(pk : ℤ), (m : ℤ)] ∧
          evalInt (cutIterEnv cuts L cid t w.loop iter) M₀ w.addr =
            some ((paramInt L 8 .w64 + (pk * sz.MN + m : ℕ) * 4) % 2 ^ 64) := by
  intro L M₀ sz s i cuts hL _ _ hpre j cid t iter hgrid w hiter hgd
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  obtain ⟨hf, ha0, ha1, ha2, ha3, he0, he1, he2, he3⟩ := summary_writes_fields
  have hloop_w : w.loop = some packLoop := (hf j).2.2.2.2.1
  rw [hloop_w] at hiter hgd ⊢
  have Cth := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid t) hgrid512
  rcases hiter with ⟨ntrips, htrips, hiter_lt⟩
  dsimp only [packLoop] at htrips
  rw [Cth.ht17] at htrips; injection htrips with htrips_eq; subst htrips_eq
  obtain rfl : iter = 0 := by omega
  let env := cutIterEnv cuts L cid t (some packLoop) 0
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L cid t 0) hgrid512
  have I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hgrid512
  have hgd4 : HoldsIn env M₀ t4 := by dsimp only [w] at hgd; rw [(hf j).2.1] at hgd; exact hgd
  obtain ⟨hpk_lt, hm0_lt⟩ := C.ht4.mp hgd4
  have hmn_mod4 := F.hmn_mod4
  refine ⟨cid.y * 16 + t / 32, cid.x * 128 + (t % 32) * 4 + j.val, hpk_lt, by omega, ?_, ?_⟩
  · dsimp only [w]
    fin_cases j
    · rw [he0]; simpa using indicesAt_2_eq (v := 0) C.ht10 I0.ht14
    · rw [he1]; exact indicesAt_2_eq (v := 0) C.ht10 I0.ht19
    · rw [he2]; exact indicesAt_2_eq (v := 0) C.ht10 I0.ht20
    · rw [he3]; exact indicesAt_2_eq (v := 0) C.ht10 I0.ht21
  · dsimp only [w]
    fin_cases j
    · rw [ha0, I0.ht9]; congr 1; congr 1; push_cast; ring
    · rw [ha1, evalInt_add64 I0.ht9 (evalInt_const env M₀ 4)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    · rw [ha2, evalInt_add64 I0.ht9 (evalInt_const env M₀ 8)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    · rw [ha3, evalInt_add64 I0.ht9 (evalInt_const env M₀ 12)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring

/-- Unconditional uniqueness (`OneWriter`) across all 4 packed output stores (site 184). -/
theorem one_writer_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (j1 j2 : Fin 4) (cid1 cid2 : Dim3) (th1 th2 iter1 iter2 : Nat),
        InGrid L summary.ntid cid1 th1 → InGrid L summary.ntid cid2 th2 →
        let w1 := summary.writes[j1.val]'(by rw [summary_writes_len]; exact j1.isLt)
        let w2 := summary.writes[j2.val]'(by rw [summary_writes_len]; exact j2.isLt)
        LoopSummary.InIteration w1.loop (cutThreadEnv cuts L cid1 th1) M₀ iter1 →
        LoopSummary.InIteration w2.loop (cutThreadEnv cuts L cid2 th2) M₀ iter2 →
        HoldsIn (cutIterEnv cuts L cid1 th1 w1.loop iter1) M₀ w1.guard →
        HoldsIn (cutIterEnv cuts L cid2 th2 w2.loop iter2) M₀ w2.guard →
        ∀ idx1 idx2,
          w1.elem.indicesAt (cutIterEnv cuts L cid1 th1 w1.loop iter1) M₀ = some idx1 →
          w2.elem.indicesAt (cutIterEnv cuts L cid2 th2 w2.loop iter2) M₀ = some idx2 →
          idx1 = idx2 →
          j1 = j2 ∧ cid1 = cid2 ∧ th1 = th2 ∧ iter1 = iter2 := by
  intro L M₀ sz s i cuts hL _ _ hpre j1 j2 cid1 cid2 th1 th2 iter1 iter2 hg1 hg2 w1 w2
    hit1 hit2 hgd1 hgd2 idx1 idx2 hi1 hi2 heq
  have F := extract_pre hL hpre
  have hg1' : InGrid L 512 cid1 th1 := by rwa [summary_ntid] at hg1
  have hg2' : InGrid L 512 cid2 th2 := by rwa [summary_ntid] at hg2
  obtain ⟨hf, _, _, _, _, he0, he1, he2, he3⟩ := summary_writes_fields
  rw [(hf j1).2.2.2.2.1] at hit1 hgd1 hi1
  rw [(hf j2).2.2.2.2.1] at hit2 hgd2 hi2
  have Cth1 := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid1 th1) hg1'
  have Cth2 := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid2 th2) hg2'
  rcases hit1 with ⟨n1, hn1, hlt1⟩; dsimp only [packLoop] at hn1; rw [Cth1.ht17] at hn1; injection hn1 with hn1; subst hn1
  rcases hit2 with ⟨n2, hn2, hlt2⟩; dsimp only [packLoop] at hn2; rw [Cth2.ht17] at hn2; injection hn2 with hn2; subst hn2
  obtain rfl : iter1 = 0 := by omega
  obtain rfl : iter2 = 0 := by omega
  have get_idx : ∀ (j : Fin 4) (cid : Dim3) (t : Nat) (hg : InGrid L 512 cid t) (idx : List ℤ),
      (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).elem.indicesAt (cutIterEnv cuts L cid t (some packLoop) 0) M₀ = some idx →
      idx = [((cid.y * 16 + t / 32 : ℕ) : ℤ), ((cid.x * 128 + (t % 32) * 4 + j.val : ℕ) : ℤ)] := by
    intro j cid t hg idx hidx
    have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L cid t 0) hg
    have I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg
    fin_cases j
    · rw [he0, indicesAt_2_eq (v := 0) C.ht10 I0.ht14] at hidx; injection hidx with hidx; simpa using hidx.symm
    · rw [he1, indicesAt_2_eq (v := 0) C.ht10 I0.ht19] at hidx; injection hidx with hidx; exact hidx.symm
    · rw [he2, indicesAt_2_eq (v := 0) C.ht10 I0.ht20] at hidx; injection hidx with hidx; exact hidx.symm
    · rw [he3, indicesAt_2_eq (v := 0) C.ht10 I0.ht21] at hidx; injection hidx with hidx; exact hidx.symm
  have e1 := get_idx j1 cid1 th1 hg1' idx1 hi1
  have e2 := get_idx j2 cid2 th2 hg2' idx2 hi2
  rw [e1, e2] at heq
  simp only [List.cons.injEq, and_true, Nat.cast_inj] at heq
  obtain ⟨hpk, hm⟩ := heq
  have ht1_lt : th1 < 512 := hg1'.2.2.2
  have ht2_lt : th2 < 512 := hg2'.2.2.2
  have hj1_lt : j1.val < 4 := j1.isLt
  have hj2_lt : j2.val < 4 := j2.isLt
  have hcz1 : cid1.z = 0 := by have := F.hgz_eq ▸ hg1'.2.2.1; omega
  have hcz2 : cid2.z = 0 := by have := F.hgz_eq ▸ hg2'.2.2.1; omega
  have hj_eq : j1 = j2 := Fin.ext (by omega)
  have hcid_eq : cid1 = cid2 := by cases cid1; cases cid2; simp_all; omega
  have ht_eq : th1 = th2 := by omega
  exact ⟨hj_eq, hcid_eq, ht_eq, rfl⟩

/-- Unconditional surjectivity (`ElementsWritten`) onto every packed `uint32` output word
`(pk, m)` (`pk < (SFK+3)/4, m < MN`) covering every output element `output.out[k, m]`. -/
theorem elements_written_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (k m : Nat), k < sz.SFK → m < sz.MN →
        ∃ (j : Fin 4) (cid : Dim3) (t : Nat),
          let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
          InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ 0 ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop 0) M₀ w.guard ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t w.loop 0) M₀ = some [((k / 4 : ℕ) : ℤ), (m : ℤ)] ∧
          evalInt (cutIterEnv cuts L cid t w.loop 0) M₀ w.addr =
            some ((paramInt L 8 .w64 + ((k / 4) * sz.MN + m : ℕ) * 4) % 2 ^ 64) := by
  intro L M₀ sz s i cuts hL _ _ hpre k m hk hm
  have F := extract_pre hL hpre
  let pk := k / 4
  have hpk_lt : pk < (sz.SFK + 3) / 4 := by omega
  let cid : Dim3 := ⟨m / 128, pk / 16, 0⟩
  let t : Nat := (pk % 16) * 32 + (m % 128) / 4
  let j : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩
  have hgrid512 : InGrid L 512 cid t :=
    ⟨by rw [F.hgx_eq]; dsimp only [cid]; omega,
     by rw [F.hgy_eq]; dsimp only [cid, pk]; omega,
     by rw [F.hgz_eq]; exact Nat.zero_lt_one,
     by dsimp only [t]; omega⟩
  have hgrid : InGrid L summary.ntid cid t := by rwa [summary_ntid]
  have Cth := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid t) hgrid512
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L cid t 0) hgrid512
  have I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hgrid512
  obtain ⟨hf, ha0, ha1, ha2, ha3, he0, he1, he2, he3⟩ := summary_writes_fields
  have hloop_j : (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).loop = some packLoop := (hf j).2.2.2.2.1
  have hpk_eq : cid.y * 16 + t / 32 = pk := by dsimp only [cid, t]; omega
  have hm0_eq : cid.x * 128 + (t % 32) * 4 = (m / 4) * 4 := by dsimp only [cid, t]; omega
  have hm_eq : cid.x * 128 + (t % 32) * 4 + j.val = m := by dsimp only [cid, t, j]; omega
  have hiter0 : LoopSummary.InIteration (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).loop (cutThreadEnv cuts L cid t) M₀ 0 := by
    rw [hloop_j]; exact ⟨1, Cth.ht17, by decide⟩
  have hgd : HoldsIn (cutIterEnv cuts L cid t (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).loop 0) M₀
      (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).guard := by
    rw [hloop_j, (hf j).2.1]; exact C.ht4.mpr ⟨by omega, by omega⟩
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  refine ⟨j, cid, t, hgrid, hiter0, hgd, ?_, ?_⟩
  · rw [hloop_j]
    rcases hm4 with h0 | h1 | h2 | h3
    · have hj : j = 0 := Fin.ext h0
      rw [hj]; dsimp only [Fin.val_zero]; rw [he0, indicesAt_2_eq (v := 0) C.ht10 I0.ht14]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 1 := Fin.ext h1
      rw [hj]; dsimp only [Fin.val_one]; rw [he1, indicesAt_2_eq (v := 0) C.ht10 I0.ht19]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 2 := Fin.ext h2
      rw [hj]; dsimp only [Fin.val_two]; rw [he2, indicesAt_2_eq (v := 0) C.ht10 I0.ht20]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 3 := Fin.ext h3
      rw [hj]; change (summary.writes[3]'(by rw [summary_writes_len]; decide)).elem.indicesAt _ _ = _
      rw [he3, indicesAt_2_eq (v := 0) C.ht10 I0.ht21]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
  · rw [hloop_j]
    rcases hm4 with h0 | h1 | h2 | h3
    · have hj : j = 0 := Fin.ext h0
      rw [hj]; dsimp only [Fin.val_zero]; rw [ha0, I0.ht9]
      congr 1; congr 1; rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 1 := Fin.ext h1
      rw [hj]; dsimp only [Fin.val_one]; rw [ha1, evalInt_add64 I0.ht9 (evalInt_const _ _ 4)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 2 := Fin.ext h2
      rw [hj]; dsimp only [Fin.val_two]; rw [ha2, evalInt_add64 I0.ht9 (evalInt_const _ _ 8)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 3 := Fin.ext h3
      rw [hj]; change evalInt _ _ (summary.writes[3]'(by rw [summary_writes_len]; decide)).addr = _
      rw [ha3, evalInt_add64 I0.ht9 (evalInt_const _ _ 12)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega

/-! ## 4. Layer 2 — Exact Safe Domain `SafeFromIssue490` & Conditional `ReadEventsLand` -/

/-- Exact arithmetic precondition avoiding the 32-bit `mulLo_s32` overflow in `smxx_layout.cuh:257`
(DeepGEMM Issue #490): `SFK * MN ≤ 2^32`. -/
def SafeFromIssue490 (sz : Sizes) : Prop :=
  (sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2 ^ 32

theorem read_events_land_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hL _ _ hpre _ hsafe r hr
  have F := extract_pre hL hpre
  dsimp only [summary] at hr
  have prove_read : ∀ (siteId rowOff laneOff : Nat) (hrow : rowOff < 4) (hlane : laneOff < 4)
      (gTerm aTerm kTerm mTerm : SymTerm),
      (∀ {cid : Dim3} {t : Nat} (hgrid : InGrid L 512 cid t),
        let env := cutIterEnv cuts L cid t (some packLoop) 0
        (HoldsIn env M₀ gTerm ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + rowOff < sz.SFK)) ∧
        evalInt env M₀ kTerm = some ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) ∧
        evalInt env M₀ mTerm = some ((cid.x * 128 + (t % 32) * 4 + laneOff : ℕ) : ℤ) ∧
        evalInt env M₀ aTerm = some ((paramInt L 0 .w64 + ((t % 32) * 4 + laneOff : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)) →
      summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts
        { site := siteId, guard := gTerm, addr := aTerm, bytes := 4, loop := some packLoop,
          lift := .elems { view := 0, indices := [kTerm, mTerm] } 1, cells := [] } := by
    intro siteId rowOff laneOff hrow hlane gTerm aTerm kTerm mTerm hev cid t hgrid
    have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
    have Cth := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid t) hgrid512
    refine ⟨fun _ => Cth.ht18, fun iter hiter hgd layout hlay => ?_⟩
    rcases hiter with ⟨ntrips, htrips, hiter_lt⟩
    dsimp only [packLoop] at htrips
    rw [Cth.ht17] at htrips; injection htrips with htrips_eq; subst htrips_eq
    obtain rfl : iter = 0 := by omega
    obtain ⟨hgd_iff, hk_ev, hm_ev, ha_ev⟩ := hev hgrid512
    obtain ⟨_, hm0_lt, hk_lt⟩ := hgd_iff.mp hgd
    have hidx := indicesAt_2_eq (v := 0) hk_ev hm_ev
    obtain ⟨view, hv0, f_layout, hfl, hinSh, hptr⟩ := eval_input_sf_addr F.toCorePreFacts layout hlay
    refine ⟨view, hv0, f_layout, hfl, _, hidx, _, ha_ev, by decide, ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    have hmn_mod4 := F.hmn_mod4
    have hin : view.shape.InShape (bumpLast [((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ), ((cid.x * 128 + (t % 32) * 4 + laneOff : ℕ) : ℤ)] 0) := by
      simp only [bumpLast, Nat.cast_zero, add_zero]
      exact (hinSh _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨Or.inr hin, fun e he_eq => ?_⟩
    simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq
    refine ⟨_, _, .w32, hptr e _ _ he_eq, rfl, rfl, ?_, Or.inl rfl⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hno_wrap : ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) * (sz.MN : ℤ) < 2 ^ 32 := by
      have hsfk_safe : (sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2 ^ 32 := hsafe
      have hk_ltZ : ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) + 1 ≤ (sz.SFK : ℤ) := by omega
      have hmn_pos : (1 : ℤ) ≤ (sz.MN : ℤ) := by omega
      nlinarith
    rw [Int.emod_eq_of_lt (by positivity) hno_wrap]
    congr 1; push_cast; ring
  have add_off : ∀ (a : SymTerm) (v c : ℤ) (env : Var → Option (Val ℝ)),
      evalInt env M₀ a = some (v % 2 ^ 64) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)) = some ((v + c) % 2 ^ 64) := by
    intro a v c env ha
    rw [evalInt_add64 ha (evalInt_const env M₀ c)]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prove_read 66 0 0 (by decide) (by decide) t24 t26 t27 t14 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨by simpa using C.ht24, by simpa using C.ht27, by simpa using I0.ht14, by simpa using I0.ht26⟩)
  · exact prove_read 66 0 1 (by decide) (by decide) t24 _ t27 t19 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨by simpa using C.ht24, by simpa using C.ht27, I0.ht19, by rw [add_off _ _ 4 _ I0.ht26]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 66 0 2 (by decide) (by decide) t24 _ t27 t20 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨by simpa using C.ht24, by simpa using C.ht27, I0.ht20, by rw [add_off _ _ 8 _ I0.ht26]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 66 0 3 (by decide) (by decide) t24 _ t27 t21 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨by simpa using C.ht24, by simpa using C.ht27, I0.ht21, by rw [add_off _ _ 12 _ I0.ht26]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 90 1 0 (by decide) (by decide) t28 t30 t31 t14 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht28, C.ht31, by simpa using I0.ht14, by simpa using I0.ht30⟩)
  · exact prove_read 90 1 1 (by decide) (by decide) t28 _ t31 t19 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht28, C.ht31, I0.ht19, by rw [add_off _ _ 4 _ I0.ht30]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 90 1 2 (by decide) (by decide) t28 _ t31 t20 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht28, C.ht31, I0.ht20, by rw [add_off _ _ 8 _ I0.ht30]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 90 1 3 (by decide) (by decide) t28 _ t31 t21 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht28, C.ht31, I0.ht21, by rw [add_off _ _ 12 _ I0.ht30]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 114 2 0 (by decide) (by decide) t32 t34 t35 t14 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht32, C.ht35, by simpa using I0.ht14, by simpa using I0.ht34⟩)
  · exact prove_read 114 2 1 (by decide) (by decide) t32 _ t35 t19 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht32, C.ht35, I0.ht19, by rw [add_off _ _ 4 _ I0.ht34]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 114 2 2 (by decide) (by decide) t32 _ t35 t20 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht32, C.ht35, I0.ht20, by rw [add_off _ _ 8 _ I0.ht34]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 114 2 3 (by decide) (by decide) t32 _ t35 t21 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht32, C.ht35, I0.ht21, by rw [add_off _ _ 12 _ I0.ht34]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 138 3 0 (by decide) (by decide) t36 t37 t38 t14 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht36, C.ht38, by simpa using I0.ht14, by simpa using I0.ht37⟩)
  · exact prove_read 138 3 1 (by decide) (by decide) t36 _ t38 t19 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht36, C.ht38, I0.ht19, by rw [add_off _ _ 4 _ I0.ht37]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 138 3 2 (by decide) (by decide) t36 _ t38 t20 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht36, C.ht38, I0.ht20, by rw [add_off _ _ 8 _ I0.ht37]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 138 3 3 (by decide) (by decide) t36 _ t38 t21 (fun hg => let C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some cuts L _ _ 0) hg; let I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hg; ⟨C.ht36, C.ht38, I0.ht21, by rw [add_off _ _ 12 _ I0.ht37]; congr 1; congr 1; push_cast; ring⟩)

/-- Under the aligned `memSpec` (`sf % 16 = 0` and `MN % 4 = 0`), every 128-bit `ld.global.nc.v4.u32`
load at site 66 (`t26`) is 16-byte aligned. -/
theorem vector_aligned_under_aligned_spec :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ cid t iter, InGrid L summary.ntid cid t →
        LoopSummary.InIteration (some packLoop) (cutThreadEnv cuts L cid t) M₀ iter →
        HoldsIn (cutIterEnv cuts L cid t (some packLoop) iter) M₀ t24 →
        ∃ addr, evalInt (cutIterEnv cuts L cid t (some packLoop) iter) M₀ t26 = some addr ∧ addr % 16 = 0 := by
  intro L M₀ sz s i cuts hL _ _ hpre cid t iter hgrid hiter _
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  have Cth := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv cuts L cid t) hgrid512
  rcases hiter with ⟨ntrips, htrips, hiter_lt⟩
  dsimp only [packLoop] at htrips
  rw [Cth.ht17] at htrips; injection htrips with htrips_eq; subst htrips_eq
  obtain rfl : iter = 0 := by omega
  have I0 := eval_iter0 (cuts := cuts) F.toCorePreFacts hgrid512
  refine ⟨_, I0.ht26, ?_⟩
  have hdiv16 : (16 : ℤ) ∣ (2 ^ 64 : ℤ) := ⟨2 ^ 60, by decide⟩
  rw [Int.emod_emod_of_dvd _ hdiv16]
  set X : ℤ := (((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32
  have hmod4 : X % 4 = 0 := by
    dsimp only [X]
    have hd4 : (4 : ℤ) ∣ (2 ^ 32 : ℤ) := ⟨2 ^ 30, by decide⟩
    rw [Int.emod_emod_of_dvd _ hd4]
    have hmul : (((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) =
        4 * (((cid.y * 16 + t / 32 : ℕ) : ℤ) * (sz.MN : ℤ)) := by push_cast; ring
    rw [hmul, Int.mul_emod_right]
  have hsf := F.hsf_align
  push_cast; omega

/-! ## 5. Layer 3 — Formal Concrete Counterexample Disproofs (Issues #490 and #518) -/

section Counterexamples

private def writeRange (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) : Nat → Mem ℝ
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

private theorem rd_writeRange_hit (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ (n k : Nat), k < n → (writeRange m base step c n).rd (base + k * step) = some c
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    dsimp only [writeRange]
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · rw [Mem.rd_wr_ne _ _ (by intro heq; exact hkn (Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq)).symm)]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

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

private theorem memIntFits_writeRange_fp32 (base n : Nat) (c : Cell ℝ)
    (hc_eq : c = ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩) :
    MemIntFits (writeRange Mem.empty base 4 c n) := by
  subst hc_eq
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

/-! ### 5a. Disproof of DeepGEMM Issue #490 (32-bit `mulLo_s32` overflow in `pack_fp32_into_ue8m0`) -/

private def paramMem490 : Mem ℝ :=
  ((((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4096⟩))
    |>.wr 8  (some ⟨.w64, .int 17592186044416⟩))
    |>.wr 24 (some ⟨.w32, .int 9523212⟩))
    |>.wr 28 (some ⟨.w32, .int 453⟩))
    |>.wr 32 (some ⟨.w32, .int 114⟩)

private def L490 : Launch ℝ := {
  param := paramMem490
  nctaid := ⟨74401, 8, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def c490 : Cell ℝ := ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩
private def N490 : Nat := 453 * 9523212

private noncomputable def M490 : Mem ℝ :=
  writeRange Mem.empty 4096 4 c490 N490

private def sz490 : Sizes := { SFK := 453, MN := 9523212 }
private def s490 : (memSpec (𝕜 := ℝ)).State sz490 := ()
private noncomputable def i490 : (memSpec (𝕜 := ℝ)).In sz490 := { sf := fun _ _ => 1 }

private theorem memIntFits_M490 : MemIntFits M490 :=
  memIntFits_writeRange_fp32 4096 N490 c490 rfl

private theorem load_M490 (k m : Nat) (hk : k < 453) (hm : m < 9523212) :
    MemRead.load M490 (4096 + (k * 9523212 + m) * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
  load_of_rd_some (rd_writeRange_hit Mem.empty 4096 4 c490 (by decide) N490 (k * 9523212 + m) (by dsimp only [N490]; omega))

private theorem pre_490_aux (M : Mem ℝ)
    (hload : ∀ k m, k < 453 → m < 9523212 →
      MemRead.load M (4096 + (k * 9523212 + m) * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)))
    (i0 : MemRead.intAt? paramMem490 0 .w64 = some 4096)
    (i8 : MemRead.intAt? paramMem490 8 .w64 = some 17592186044416)
    (i24 : MemRead.intAt? paramMem490 24 .w32 = some 9523212)
    (i28 : MemRead.intAt? paramMem490 28 .w32 = some 453)
    (i32 : MemRead.intAt? paramMem490 32 .w32 = some 114) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, pack_fp32_into_ue8m0_spec, sz490, s490, i490,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
  refine ⟨⟨by omega,
    fun _ _ => ⟨0, by omega, by omega, by simp⟩,
    fun _ _ => ⟨zpow_le_one_of_nonpos₀ (by norm_num) (by omega), one_le_zpow₀ (by norm_num) (by omega)⟩⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none, Option.map_some, cast_eq]
    have hload_hit := hload k m hk hm
    have hev : eval binding params L490 M
        (Layout.Expr.var "sf" + (Layout.Expr.lit (k : ℤ) * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ))) =
        some (.pointer (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4) (.float .fp32)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i0, i24]
      push_cast; ring
    change SrcValue.Same (deref M (eval binding params L490 M
        (Layout.Expr.var "sf" + (Layout.Expr.lit (k : ℤ) * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ))))) _
    rw [hev]
    have hpos : ¬ (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4 < 0) := by omega
    have htoNat : (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4).toNat = 4096 + (k * 9523212 + m) * 4 := by omega
    have hptx : (SrcType.float Numerics.FloatFormat.fp32).ptxWidth = some .w32 := rfl
    dsimp only [Spec.Lowering.deref, Spec.Lowering.read]
    simp only [hpos, ↓reduceIte, htoNat, hptx, Option.bind_some, hload_hit]
    rfl
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i28]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i24]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i32, i28]; rfl
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i0, i8, i24, i28]; omega
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i24, i32]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490]

private theorem not_read_events_land_issue490_aux (M : Mem ℝ)
    (hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490)
    (hM_fits : MemIntFits M)
    (hSpec : (memSpec (𝕜 := ℝ)).Specialized L490)
    (hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M)
    (i0 : MemRead.intAt? paramMem490 0 .w64 = some 4096) :
    ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro hRL
  have F := extract_pre hL_fits hPre
  have hcuts : summary.CutValSatisfies L490 M zeroCutVal := summary.cutValSatisfies_of_nil summary_cutFacts_eq
  let r0_ev : ReadEventSummary :=
    { site := 66, guard := t24, addr := t26, bytes := 4, loop := some packLoop,
      lift := .elems ({ view := 0, indices := [t27, t14] }) 1, cells := [] }
  have hr0_mem : r0_ev ∈ summary.reads := by dsimp only [summary, r0_ev, packLoop]; simp
  let cid : Dim3 := ⟨0, 7, 0⟩
  have hmn490 : sz490.MN = 9523212 := rfl
  have hsfk490 : sz490.SFK = 453 := rfl
  have hcx490 : cid.x = 0 := rfl
  have hcy490 : cid.y = 7 := rfl
  have hcz490 : cid.z = 0 := rfl
  have hgx490 : L490.nctaid.x = 74401 := rfl
  have hgy490 : L490.nctaid.y = 8 := rfl
  have hgz490 : L490.nctaid.z = 1 := rfl
  have hgrid512 : InGrid L490 512 cid 32 :=
    ⟨by rw [hcx490, hgx490]; omega, by rw [hcy490, hgy490]; omega, by rw [hcz490, hgz490]; omega, by omega⟩
  have hgrid : InGrid L490 summary.ntid cid 32 := by rwa [summary_ntid]
  have Cth := eval_core F.toCorePreFacts (envAgrees_cutThreadEnv zeroCutVal L490 cid 32) hgrid512
  have hiter0 : LoopSummary.InIteration (some packLoop) (cutThreadEnv zeroCutVal L490 cid 32) M 0 :=
    ⟨1, Cth.ht17, by decide⟩
  let env := cutIterEnv zeroCutVal L490 cid 32 (some packLoop) 0
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv_some zeroCutVal L490 cid 32 0) hgrid512
  have I0 := eval_iter0 (cuts := zeroCutVal) F.toCorePreFacts hgrid512
  have hgd : HoldsIn env M t24 := C.ht24.mpr
    ⟨by rw [hcy490, hsfk490]; omega, by rw [hcx490, hmn490]; omega, by rw [hcy490, hsfk490]; omega⟩
  obtain ⟨_, hland⟩ := hRL L490 M sz490 s490 i490 zeroCutVal hL_fits hM_fits hSpec hPre hcuts r0_ev hr0_mem cid 32 hgrid
  obtain ⟨layout, hlay⟩ : ∃ l, ((memSpec (𝕜 := ℝ)).spec sz490).Layout = some l := ⟨_, rfl⟩
  obtain ⟨view, hv0, f_layout, hfl, idx, hidx, start, hstart, _, hrun⟩ := hland 0 hiter0 hgd layout hlay
  have hidx_ev := indicesAt_2_eq (v := 0) C.ht27 I0.ht14
  rw [hidx_ev] at hidx; injection hidx with hidx_eq; subst hidx_eq
  rw [I0.ht26] at hstart; injection hstart with hstart_eq; subst hstart_eq
  obtain ⟨view0, hv0', f0, hfl0, hinSh, hptr⟩ := eval_input_sf_addr F.toCorePreFacts layout hlay
  rw [hv0'] at hv0; injection hv0 with hv_eq; subst hv_eq
  rw [hfl0] at hfl; injection hfl with hfl_eq; subst hfl_eq
  have hk_eq : 4 * (cid.y * 16 + 32 / 32) = 452 := by rw [hcy490]
  have hm_eq : cid.x * 128 + (32 % 32) * 4 = 0 := by rw [hcx490]
  have hin : view0.shape.InShape (bumpLast [((4 * (cid.y * 16 + 32 / 32) : ℕ) : ℤ), ((cid.x * 128 + (32 % 32) * 4 : ℕ) : ℤ)] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]
    rw [hk_eq, hm_eq]
    exact (hinSh _ _).mpr ⟨⟨by omega, by rw [hsfk490]; omega⟩,
      ⟨by omega, by rw [hmn490]; omega⟩⟩
  obtain ⟨e, he_eq⟩ := hin.exists_toInts
  obtain ⟨p, target, w_t, hev, hw_t, _, hstart_p, _⟩ := (hrun 0 (by decide)).2 e he_eq
  have hev0 := hptr e _ _ (by simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq; exact he_eq)
  dsimp only [MemSpec.of, memSpec] at hev
  have hpeq := Option.some.inj (hev.symm.trans hev0)
  injection hpeq with hp_eq _; subst hp_eq
  have hsf_v : paramInt L490 0 .w64 = 4096 := by simp [paramInt, L490, Mem.intAt?, i0]
  rw [hsf_v, hk_eq, hm_eq, hmn490, hcx490] at hstart_p
  omega

/-- Concrete counterexample proving `¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ))` due to upstream
32-bit integer overflow in `smxx_layout.cuh:257` (DeepGEMM Issue #490):
`SFK = 453, MN = 9523212` satisfies `LaunchFits`, `MemIntFits`, `Specialized`, and `LoweredSpec.pre`,
violating ONLY `SafeFromIssue490` (`452 * 9523212 = 4304491824 ≥ 2^32`); CTA `(0, 7, 0)`, thread `32`,
iter `0` reads `sf[452, 0]` from `sf + 38098112` instead of `sf + 17217967296`. -/
theorem not_read_events_land_issue490 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 ∧
    MemIntFits M490 ∧
    (memSpec (𝕜 := ℝ)).Specialized L490 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 ∧
    ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  have r0  : paramMem490.rd 0  = some ⟨.w64, .int 4096⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem490.rd 8  = some ⟨.w64, .int 17592186044416⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r24 : paramMem490.rd 24 = some ⟨.w32, .int 9523212⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r28 : paramMem490.rd 28 = some ⟨.w32, .int 453⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r32 : paramMem490.rd 32 = some ⟨.w32, .int 114⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i24 := intAt?_of_rd_int r24
  have i28 := intAt?_of_rd_int r28
  have i32 := intAt?_of_rd_int r32
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem490 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L490 off w ∧ 0 ≤ paramInt L490 off w ∧ paramInt L490 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L490, hz], by simp [paramInt, L490, Mem.intAt?, hz, h0], by simp [paramInt, L490, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by dsimp [L490]; omega, by dsimp [L490]; omega, by dsimp [L490]; omega, ?_⟩
    intro p hp; rw [summary_params_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (mk_pfit i32.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i24.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i28.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2  (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2  (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M490 := memIntFits_M490
  have hSpec : (memSpec (𝕜 := ℝ)).Specialized L490 := fun _ hd => nomatch hd
  have hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 :=
    pre_490_aux M490 load_M490 i0.2 i8.2 i24.2 i28.2 i32.2
  exact ⟨hL_fits, hM_fits, hSpec, hPre, not_read_events_land_issue490_aux M490 hL_fits hM_fits hSpec hPre i0.2⟩

/-! ### 5b. Disproof of DeepGEMM Issue #518 (unaligned 128-bit load on 4B-aligned FP32 slice) -/

/-- Host precondition of `smxx_layout.hpp` without the unverified 16-byte `sf % 16 = 0` check
(DeepGEMM Issue #518: PyTorch FP32 slices are only guaranteed 4-byte aligned). -/
def VectorAligned16UnalignedHost : Prop :=
  ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (cuts : CutVal),
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ →
    CorePreFacts L M₀ sz → SafeFromIssue490 sz →
    ∀ cid t iter, InGrid L summary.ntid cid t →
      LoopSummary.InIteration (some packLoop) (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t (some packLoop) iter) M₀ t24 →
      ∀ addr, evalInt (cutIterEnv cuts L cid t (some packLoop) iter) M₀ t26 = some addr → addr % 16 = 0

private def paramMem518 : Mem ℝ :=
  ((((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4100⟩))
    |>.wr 8  (some ⟨.w64, .int 65536⟩))
    |>.wr 24 (some ⟨.w32, .int 4⟩))
    |>.wr 28 (some ⟨.w32, .int 4⟩))
    |>.wr 32 (some ⟨.w32, .int 1⟩)

private def L518 : Launch ℝ := {
  param := paramMem518
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def M518 : Mem ℝ :=
  writeRange Mem.empty 4100 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ (4 * 4)

private def sz518 : Sizes := { SFK := 4, MN := 4 }

/-- Concrete counterexample proving `¬ VectorAligned16UnalignedHost` on a valid 4-byte-aligned
FP32 slice `sf = 4100` (`4100 % 16 = 4 ≠ 0`, DeepGEMM Issue #518): CTA `(0, 0, 0)`, thread `0`,
iter `0` issues `ld.global.nc.v4.u32` (site 66, `t26`) at misaligned address `4100`. -/
theorem not_vector_aligned_issue518 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 ∧
    MemIntFits M518 ∧
    SafeFromIssue490 sz518 ∧
    ¬ VectorAligned16UnalignedHost := by
  have r0  : paramMem518.rd 0  = some ⟨.w64, .int 4100⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem518.rd 8  = some ⟨.w64, .int 65536⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r24 : paramMem518.rd 24 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r28 : paramMem518.rd 28 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r32 : paramMem518.rd 32 = some ⟨.w32, .int 1⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i24 := intAt?_of_rd_int r24
  have i28 := intAt?_of_rd_int r28
  have i32 := intAt?_of_rd_int r32
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem518 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L518 off w ∧ 0 ≤ paramInt L518 off w ∧ paramInt L518 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L518, hz], by simp [paramInt, L518, Mem.intAt?, hz, h0], by simp [paramInt, L518, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
    intro p hp; rw [summary_params_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (mk_pfit i32.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i24.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i28.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2  (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2  (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M518 := memIntFits_writeRange_fp32 4100 (4 * 4) _ rfl
  have hSafe490 : SafeFromIssue490 sz518 := by dsimp [SafeFromIssue490, sz518]; omega
  have hCore : CorePreFacts L518 M518 sz518 := {
    hntid_eq := rfl
    hny_lt := by dsimp [L518]; omega
    hload_sf := by simpa [paramInt, L518, Mem.intAt?, i0.2] using i0.1
    hsf_0 := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hsf_lt := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hload_out := by simpa [paramInt, L518, Mem.intAt?, i8.2] using i8.1
    hout_0 := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hout_lt := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hload_mn := by simpa [paramInt, L518, Mem.intAt?, i24.2] using i24.1
    hmn_eq := by simp [paramInt, L518, Mem.intAt?, i24.2, sz518]
    hmn_mod4 := rfl
    hmn_lt := by dsimp [sz518]; omega
    hload_sfk := by simpa [paramInt, L518, Mem.intAt?, i28.2] using i28.1
    hsfk_eq := by simp [paramInt, L518, Mem.intAt?, i28.2, sz518]
    hsfk_lt := by dsimp [sz518]; omega
    hload_psk := by simpa [paramInt, L518, Mem.intAt?, i32.2] using i32.1
    hpsk_eq := by simp [paramInt, L518, Mem.intAt?, i32.2, sz518]
    hgx_eq := rfl
    hgy_eq := rfl
    hgz_eq := rfl
  }
  refine ⟨hL_fits, hM_fits, hSafe490, ?_⟩
  intro hVA
  let cid : Dim3 := ⟨0, 0, 0⟩
  have hgrid512 : InGrid L518 512 cid 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hgrid : InGrid L518 summary.ntid cid 0 := by rwa [summary_ntid]
  have Cth := eval_core hCore (envAgrees_cutThreadEnv zeroCutVal L518 cid 0) hgrid512
  have hiter0 : LoopSummary.InIteration (some packLoop) (cutThreadEnv zeroCutVal L518 cid 0) M518 0 :=
    ⟨1, Cth.ht17, by decide⟩
  have C := eval_core hCore (envAgrees_cutIterEnv_some zeroCutVal L518 cid 0 0) hgrid512
  have I0 := eval_iter0 (cuts := zeroCutVal) hCore hgrid512
  have hgd : HoldsIn (cutIterEnv zeroCutVal L518 cid 0 (some packLoop) 0) M518 t24 := C.ht24.mpr ⟨by decide, by decide, by decide⟩
  have hmod := hVA L518 M518 sz518 zeroCutVal hL_fits hM_fits hCore hSafe490 cid 0 0 hgrid hiter0 hgd _ I0.ht26
  have hsf_v : paramInt L518 0 .w64 = 4100 := by simp [paramInt, L518, Mem.intAt?, i0.2]
  simp only [hsf_v, cid, sz518] at hmod
  omega

end Counterexamples

/-! ## 6. Axiom Audit -/

#print axioms cuts_hold
#print axioms writes_land_packed
#print axioms one_writer_packed
#print axioms elements_written_packed
#print axioms read_events_land_under_safe490
#print axioms vector_aligned_under_aligned_spec
#print axioms not_read_events_land_issue490
#print axioms not_vector_aligned_issue518

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Structural
