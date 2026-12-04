import FA3.prepare_varlen_num_blocks_kernel.sm90_107fe06823.Internal.Functional.Summary

/-!
# Standalone, Decoupled, Release-Clean Functional Proof (`FinalValues`)
for `FA-3/prepare_varlen_num_blocks_kernel` (`sm90`, `107fe06823`, `NumWarps=32, Sort=true`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT, zero `Structural`,
zero `Numerics`, zero `sorryAx`, zero `native_decide`) functional correctness proof
establishing that all 5 global stores (`w_0..w_4`: `tile_count_semaphore`, `num_nheads_in_l2`,
`num_m_blocks`, `num_splits_dynamic`, `varlen_batch_idx`) evaluate in exact PTX semantics
(`exactVal`) to `prepare_varlen_num_blocks_kernel_spec.f_machine` under the satisfiable
CUB `BlockMergeSort::Sort` + `fast_math.h:337` cut contract `CutOk` (`cutOk_satisfiable`,
matching `Asserts.FlashPrepareScheduler.prep`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.FinalValue
open _ZN5flash32prepare_varlen_num_blocks_kernelILi32ELb1EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi
open CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler

namespace FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Functional

/-! ## 1. Pure Integer & PTX Evaluation Helpers -/

private theorem toSigned_w32_mod {z : ℤ} (hlo : -(2 ^ 31 : ℤ) ≤ z) (hhi : z < 2 ^ 31) :
    toSigned .w32 (z % 2 ^ 32) = z := by
  simp only [toSigned, Width.bits]
  omega

private theorem toSigned_w32_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  simp only [toSigned, Width.bits]
  omega

private theorem toSigned_w64_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 63) :
    toSigned .w64 x = x := by
  simp only [toSigned, Width.bits]
  omega

private theorem toSigned_eq_signedBits (w : Width) (x : ℤ) :
    toSigned w x = signedBits w x := by
  simp only [toSigned, signedBits]; split_ifs <;> omega

private theorem param_eq_of_signedBits_nat {raw : ℤ} {n : ℕ}
    (h0 : 0 ≤ raw) (hlt : raw < 2 ^ 32) (hs : signedBits .w32 raw = (n : ℤ)) :
    raw = (n : ℤ) ∧ (n : ℤ) < 2 ^ 31 := by
  simp only [signedBits, Width.bits] at hs
  omega

private theorem numNBlocksSplit_bounds {B : ℕ} (s : PrepareVarlen_State B) (input : PrepareVarlen_In B)
    (hpre : (prepare_varlen_num_blocks_kernel_spec B).Pre s input) (b : Fin B) :
    1 ≤ numSplits input b ∧
    numSplits input b ≤ (input.num_splits_static : ℤ) ∧
    0 ≤ numNBlocksSplit input b ∧
    numNBlocksSplit input b ≤ (numNBlocks input b : ℤ) ∧
    16 * max (numNBlocksSplit input b) 1 < 2 ^ 31 := by
  have h16 := (hpre.2.2.2.2.2.2.2.1 b).2.2
  have hsp_pos : 0 < input.num_splits_static := hpre.2.2.2.2.2.1
  have hsp : 1 ≤ numSplits input b ∧ numSplits input b ≤ (input.num_splits_static : ℤ) := by
    unfold numSplits
    split_ifs <;> omega
  have hnn_nonneg : (0 : ℤ) ≤ (numNBlocks input b : ℤ) := Nat.cast_nonneg _
  have hns_nonneg : 0 ≤ numNBlocksSplit input b := by
    unfold numNBlocksSplit
    exact Int.ediv_nonneg (by omega) (by omega)
  have hns_le : numNBlocksSplit input b ≤ (numNBlocks input b : ℤ) := by
    unfold numNBlocksSplit
    have hpos : (0 : ℤ) < numSplits input b := by omega
    have hmul : (numNBlocks input b : ℤ) + numSplits input b - 1 <
        ((numNBlocks input b : ℤ) + 1) * numSplits input b := by nlinarith
    have hlt : ((numNBlocks input b : ℤ) + numSplits input b - 1) / numSplits input b <
        (numNBlocks input b : ℤ) + 1 :=
      (Int.ediv_lt_iff_lt_mul hpos).mpr hmul
    omega
  refine ⟨hsp.1, hsp.2, hns_nonneg, hns_le, ?_⟩
  omega

private theorem numMBlocks_lt {B : ℕ} (s : PrepareVarlen_State B) (input : PrepareVarlen_In B)
    (hpre : (prepare_varlen_num_blocks_kernel_spec B).Pre s input) (b : Fin B) :
    (numMBlocks input b : ℤ) < 2 ^ 31 := by
  have hsub : ∀ a k : ℕ, 0 < k → a + k ≤ 2 ^ 31 → (a + k - 1) / k < 2 ^ 31 :=
    fun a k hk h => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  unfold numMBlocks
  exact_mod_cast hsub _ _ hpre.1 (hpre.2.2.2.2.2.2.2.1 b).1

private theorem evalVal_cutValue_of_hbase {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {M₀ : Mem 𝕜} {env : Var → Option (Val 𝕜)} {a : SymTerm} {s : Nat} {w : Width} {z : ℤ}
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (ha : a.evalVal env M₀ = some (.int cid.x))
    (hc : cuts s (cid.x : ℤ) (t : ℤ) = z) :
    (SymTerm.app2 (Fn2.cutValue s w) a (.var .tid)).evalVal env M₀ = some (.int z) := by
  have htid : (SymTerm.var .tid).evalVal env M₀ = some (.int t) := by
    rw [SymTerm.evalVal, hbase .tid rfl]; rfl
  rw [SymTerm.evalVal, ha, htid]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal]
  rw [hbase (.cutAt s cid.x t) rfl]
  simp only [writeBaseEnv, envAt, cutThreadEnv, withCutVal, reduceCtorEq, ↓reduceIte, hc]

private theorem srcValue_int {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (z : ℤ) :
    (srcValue z : Option (SrcValue 𝕜)) = some (.int z) := by
  unfold srcValue; dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem srcValue_opt_int_some {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (z : ℤ) :
    (srcValue (some z : Option ℤ) : Option (SrcValue 𝕜)) = some (.int z) := by
  unfold srcValue; dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem decodeVal_s32_mod_of_nonneg {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] {x : ℤ}
    (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    (decodeVal (.int .w32 true) (.int (x % 2 ^ 32)) : Option (SrcValue 𝕜)) = some (.int x) := by
  simp only [decodeVal, SrcType.decode, signedBits, Width.bits]
  congr 1; congr 1; omega

private theorem cutIterEnv_param {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t iter : Nat)
    (off : Nat) (w : Width) :
    cutIterEnv cuts L cid t none iter (.param off w) = MemRead.load L.param off w := rfl

private theorem env_tid_of_hbase {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env) :
    env .tid = some (.int t) := by
  rw [hbase .tid rfl]; rfl

private theorem env_sreg_of_hbase {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (r : SReg) :
    env (.sreg r) = threadEnv L cid t (.sreg r) := by
  rw [hbase (.sreg r) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal]

private theorem env_param_of_hbase {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (off : Nat) (w : Width) :
    env (.param off w) = MemRead.load L.param off w := by
  rw [hbase (.param off w) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]

private theorem env_cutAt_of_hbase {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (s : Nat) (c ti : ℤ) :
    env (.cutAt s c ti) = some (.int (cuts s c ti)) := by
  rw [hbase (.cutAt s c ti) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal]

private theorem env_sreg_ctaidX_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env) :
    env (.sreg .ctaidX) = some (.int cid.x) := by
  rw [env_sreg_of_hbase hbase]; rfl

private theorem env_sreg_ctaidY_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (hy : cid.y = 0) :
    env (.sreg .ctaidY) = some (.int 0) := by
  rw [env_sreg_of_hbase hbase]; simp [threadEnv, Launch.sreg, hy]

private theorem env_sreg_ctaidZ_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env)
    (hz : cid.z = 0) :
    env (.sreg .ctaidZ) = some (.int 0) := by
  rw [env_sreg_of_hbase hbase]; simp [threadEnv, Launch.sreg, hz]

private theorem env_sreg_nctaidX_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t iter : Nat}
    {env : Var → Option (Val 𝕜)} (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none iter) env) :
    env (.sreg .nctaidX) = some (.int L.nctaid.x) := by
  rw [env_sreg_of_hbase hbase]; rfl

private theorem target_of_ptr_add_int {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {b : Binding} {ps : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {e1 e2 : Layout.Expr} {p : ℤ} {target ty : SrcType}
    (h1 : ∀ v, eval b ps L M₀ e1 = some v → ∃ p0, v = .pointer p0 ty)
    (heval : eval b ps L M₀ (e1 + e2) = some (.pointer p target)) :
    target = ty := by
  simp only [eval] at heval
  cases hv1 : eval b ps L M₀ e1 with
  | none => simp [hv1] at heval
  | some v1 =>
    rw [hv1] at heval
    obtain ⟨p0, rfl⟩ := h1 v1 hv1
    cases hv2 : eval b ps L M₀ e2 with
    | none => simp [hv2] at heval
    | some v2 =>
      rw [hv2] at heval
      cases v2 with
      | int k =>
        simp only [Option.bind_some, SrcValue.add] at heval
        cases hw : ty.ptxWidth with
        | none => simp [hw] at heval
        | some w =>
          simp [hw] at heval
          exact heval.2.symm
      | _ => simp [SrcValue.add] at heval

private theorem evalVal_fn1_pnot {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : a.evalVal env M₀ = some (.int x)) :
    (SymTerm.app1 Fn1.pnot a).evalVal env M₀ = some (.int (1 - x)) := by
  simp only [SymTerm.evalVal, ha, Option.bind_some, Fn1.evalVal]
  rfl

private theorem evalVal_fn1_cvt {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ss sd : Bool} {st dt dw : Width} {a : SymTerm} {x : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) :
    (SymTerm.app1 (Fn1.cvt ss st sd dt dw) a).evalVal env M₀ =
      some (.int (
        let z := x % 2 ^ st.bits
        let r := (if ss then toSigned st z else z) % 2 ^ dt.bits
        (if sd ∧ dw ≠ dt then toSigned dt r else r) % 2 ^ dw.bits)) := by
  simp only [SymTerm.evalVal, ha, Option.bind_some, Fn1.evalVal]
  rfl

private theorem evalVal_fn2_ibin {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : IBin} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) (hb : b.evalVal env M₀ = some (.int y)) :
    (SymTerm.app2 (Fn2.ibin op t) a b).evalVal env M₀ =
      ((op.eval t (t.read x) (t.read y)).map (· % 2 ^ t.width.bits)).map .int := by
  simp only [SymTerm.evalVal, ha, hb, Option.bind_some, Fn2.evalVal]
  rfl

private theorem evalVal_fn2_shl {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x n : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) (hb : b.evalVal env M₀ = some (.int n)) :
    (SymTerm.app2 (Fn2.shl t) a b).evalVal env M₀ =
      some (.int (x * 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits)) := by
  simp only [SymTerm.evalVal, ha, hb, Option.bind_some, Fn2.evalVal]
  rfl

private theorem evalVal_fn2_shr {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x n : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) (hb : b.evalVal env M₀ = some (.int n)) :
    (SymTerm.app2 (Fn2.shr t) a b).evalVal env M₀ =
      some (.int (t.read x / 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits)) := by
  simp only [SymTerm.evalVal, ha, hb, Option.bind_some, Fn2.evalVal]
  rfl

private theorem evalVal_fn2_setp {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) (hb : b.evalVal env M₀ = some (.int y)) :
    (SymTerm.app2 (Fn2.setp c t) a b).evalVal env M₀ =
      some (.int (if c.eval (if t.basic = .s then toSigned t.width x else x)
                            (if t.basic = .s then toSigned t.width y else y) then 1 else 0)) := by
  simp only [SymTerm.evalVal, ha, hb, Option.bind_some]
  cases t with
  | mk bs wd => cases bs <;> rfl

private theorem evalVal_fn2_pbin {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : PBin} {a b : SymTerm} {x y : ℤ}
    (ha : a.evalVal env M₀ = some (.int x)) (hb : b.evalVal env M₀ = some (.int y)) :
    (SymTerm.app2 (Fn2.pbin op) a b).evalVal env M₀ =
      some (.int (if (match op with | .and => (x == 1) && (y == 1)
                                    | .or  => (x == 1) || (y == 1)
                                    | .xor => (x == 1) != (y == 1)) then 1 else 0)) := by
  simp only [SymTerm.evalVal, ha, hb, Option.bind_some, Fn2.evalVal]
  rfl

private theorem evalVal_fn3_madLo {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {a b c : SymTerm} {x y z : ℤ}
    (ha : a.evalVal env M₀ = some (.int x))
    (hb : b.evalVal env M₀ = some (.int y))
    (hc : c.evalVal env M₀ = some (.int z)) :
    (SymTerm.app3 (Fn3.madLo t) a b c).evalVal env M₀ =
      some (.int ((x * y + z) % 2 ^ t.width.bits)) := by
  simp only [SymTerm.evalVal, ha, hb, hc, Option.bind_some, Fn3.evalVal]
  rfl

private theorem evalVal_selp_int {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} {p : Prop} [Decidable p] {va vb : Val 𝕜}
    (hc : c.evalVal env M₀ = some (.int (if p then 1 else 0)))
    (ha : a.evalVal env M₀ = some va) (hb : b.evalVal env M₀ = some vb) :
    (SymTerm.app3 Fn3.selp c a b).evalVal env M₀ = some (if p then va else vb) := by
  by_cases hp : p
  · simp [SymTerm.evalVal, hc, ha, hb, hp, Fn3.evalVal]
  · simp [SymTerm.evalVal, hc, ha, hb, hp, Fn3.evalVal]

private theorem evalVal_cvt_s8_s16_eq0 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (hx0 : 0 ≤ x) (hxlt : x < 256)
    (ha : a.evalVal env M₀ = some (.int x)) :
    (SymTerm.app2 (Fn2.setp Cmp.eq { basic := .s, width := .w16 })
      (SymTerm.app1 (Fn1.cvt true .w8 false .w16 .w16) a) (.const 0)).evalVal env M₀ =
      some (.int (if x = 0 then 1 else 0)) := by
  rw [evalVal_fn2_setp (evalVal_fn1_cvt ha) rfl]
  simp only [Width.bits, toSigned, Cmp.eval, ↓reduceIte, Bool.false_eq_true, false_and,
    decide_eq_true_eq]
  congr 1; congr 1
  split_ifs <;> omega

private theorem evalVal_get_nheads_in_l2 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tN tPack : SymTerm} {n l2Raw l2 qpk nh : ℤ} {packgqa : Bool}
    (hn1 : 1 ≤ n) (hn16 : 16 * n < 2 ^ 31)
    (hl2 : toSigned .w32 l2Raw = l2)
    (hqpk1 : 0 < qpk) (hqpk16 : 16 * qpk < 2 ^ 31)
    (hnh1 : 0 < nh) (hnhlt : nh < 2 ^ 31)
    (htN : tN.evalVal env M₀ = some (.int (n % 2 ^ 32)))
    (htPack : tPack.evalVal env M₀ = some (.int (if packgqa = false then 1 else 0)))
    (hp156 : env (.param 156 .w32) = some (.int l2Raw))
    (hp72 : env (.param 72 .w32) = some (.int qpk))
    (hp68 : env (.param 68 .w32) = some (.int nh)) :
    (SymTerm.app2 (Fn2.ibin IBin.min { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .s, width := .w32 })
        (SymTerm.app3 Fn3.selp
          (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
            (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 4))
            (.var (.param 156 .w32)))
          (.const 16)
          (SymTerm.app3 Fn3.selp
            (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
              (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 3))
              (.var (.param 156 .w32)))
            (.const 8)
            (SymTerm.app3 Fn3.selp
              (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
                (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 2))
                (.var (.param 156 .w32)))
              (.const 4)
              (SymTerm.app3 Fn3.selp
                (SymTerm.app2 (Fn2.setp Cmp.gt { basic := .s, width := .w32 })
                  (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 1))
                  (.var (.param 156 .w32)))
                (.const 1)
                (.const 2)))))
        (SymTerm.app3 Fn3.selp tPack (.var (.param 72 .w32)) (.const 1)))
      (.var (.param 68 .w32))).evalVal env M₀ =
    some (.int ((min
      ((if n * 16 ≤ l2 then 16 else if n * 8 ≤ l2 then 8 else if n * 4 ≤ l2 then 4
        else if n * 2 ≤ l2 then 2 else 1) * (if packgqa then 1 else qpk))
      nh) % 2 ^ 32)) := by
  have hsh : ∀ k : Nat, k ≤ 4 →
      (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const (k : ℤ))).evalVal env M₀ =
        some (.int ((n * (2 ^ k : ℤ)) % 2 ^ 32)) := by
    intro k hk
    rw [evalVal_fn2_shl htN rfl]
    simp only [Width.bits]
    have hclamp : min (k : ℤ).toNat 32 = k := by omega
    have hmod : n % 2 ^ 32 = n := by omega
    rw [hclamp, hmod]
  have hcmp : ∀ (cmp : Cmp) (k : Nat), k ≤ 4 →
      (SymTerm.app2 (Fn2.setp cmp { basic := .s, width := .w32 })
        (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const (k : ℤ)))
        (.var (.param 156 .w32))).evalVal env M₀ =
      some (.int (if cmp.eval (n * (2 ^ k : ℤ)) l2 then 1 else 0)) := by
    intro cmp k hk
    rw [evalVal_fn2_setp (hsh k hk) (by rw [SymTerm.evalVal, hp156])]
    simp only [↓reduceIte, hl2]
    have hpow_lo : (1 : ℤ) ≤ (2 ^ k : ℤ) := by interval_cases k <;> norm_num
    have hpow_hi : (2 ^ k : ℤ) ≤ 16 := by interval_cases k <;> norm_num
    have hmul_lo : -(2 ^ 31 : ℤ) ≤ n * (2 ^ k : ℤ) := by nlinarith
    have hmul_hi : n * (2 ^ k : ℤ) < 2 ^ 31 := by nlinarith
    rw [toSigned_w32_mod hmul_lo hmul_hi]
  have hc1 : (SymTerm.app2 (Fn2.setp Cmp.gt { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 1))
      (.var (.param 156 .w32))).evalVal env M₀ = some (.int (if l2 < n * 2 then 1 else 0)) := by
    simpa [Cmp.eval] using hcmp Cmp.gt 1 (by omega)
  have hc2 : (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 2))
      (.var (.param 156 .w32))).evalVal env M₀ = some (.int (if n * 4 ≤ l2 then 1 else 0)) := by
    simpa [Cmp.eval] using hcmp Cmp.le 2 (by omega)
  have hc3 : (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 3))
      (.var (.param 156 .w32))).evalVal env M₀ = some (.int (if n * 8 ≤ l2 then 1 else 0)) := by
    simpa [Cmp.eval] using hcmp Cmp.le 3 (by omega)
  have hc4 : (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 4))
      (.var (.param 156 .w32))).evalVal env M₀ = some (.int (if n * 16 ≤ l2 then 1 else 0)) := by
    simpa [Cmp.eval] using hcmp Cmp.le 4 (by omega)
  have hsel1 : (SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.setp Cmp.gt { basic := .s, width := .w32 })
        (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 1))
        (.var (.param 156 .w32)))
      (.const 1) (.const 2)).evalVal env M₀ =
      some (.int (if n * 2 ≤ l2 then 2 else 1)) := by
    rw [evalVal_selp_int hc1 (a := .const 1) (va := .int 1) rfl (b := .const 2) (vb := .int 2) rfl]
    congr 1; by_cases h : l2 < n * 2
    · simp [h, (by omega : ¬ n * 2 ≤ l2)]
    · simp [h, (by omega : n * 2 ≤ l2)]
  have hsel2 := evalVal_selp_int hc2 (a := .const 4) (va := .int 4) rfl hsel1
  have hsel3 := evalVal_selp_int hc3 (a := .const 8) (va := .int 8) rfl hsel2
  have hsel4 := evalVal_selp_int hc4 (a := .const 16) (va := .int 16) rfl hsel3
  set f1 : ℤ := if n * 16 ≤ l2 then 16 else if n * 8 ≤ l2 then 8 else if n * 4 ≤ l2 then 4
    else if n * 2 ≤ l2 then 2 else 1
  have hsel4' : (SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
        (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 4))
        (.var (.param 156 .w32)))
      (.const 16)
      (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
          (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 3))
          (.var (.param 156 .w32)))
        (.const 8)
        (SymTerm.app3 Fn3.selp
          (SymTerm.app2 (Fn2.setp Cmp.le { basic := .s, width := .w32 })
            (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 2))
            (.var (.param 156 .w32)))
          (.const 4)
          (SymTerm.app3 Fn3.selp
            (SymTerm.app2 (Fn2.setp Cmp.gt { basic := .s, width := .w32 })
              (SymTerm.app2 (Fn2.shl { basic := .b, width := .w32 }) tN (.const 1))
              (.var (.param 156 .w32)))
            (.const 1) (.const 2))))).evalVal env M₀ = some (.int f1) := by
    rw [hsel4]; congr 1; simp only [f1]; split_ifs <;> rfl
  have hpack : (SymTerm.app3 Fn3.selp tPack (.var (.param 72 .w32)) (.const 1)).evalVal env M₀ =
      some (.int (if packgqa then 1 else qpk)) := by
    rw [evalVal_selp_int htPack (by rw [SymTerm.evalVal, hp72]) (b := .const 1) (vb := .int 1) rfl]
    cases packgqa <;> rfl
  have hf1_bounds : 1 ≤ f1 ∧ f1 ≤ 16 := by
    simp only [f1]; split_ifs <;> omega
  have hpack_lo : 0 ≤ (if packgqa then 1 else qpk) := by cases packgqa <;> simp <;> omega
  have hpack_hi : (if packgqa then 1 else qpk) < 2 ^ 31 := by cases packgqa <;> simp <;> omega
  have hmul := evalVal_fn2_ibin (op := IBin.mulLo) (t := { basic := .s, width := .w32 }) hsel4' hpack
  simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some] at hmul
  rw [toSigned_w32_of_nonneg (by omega) (by omega), toSigned_w32_of_nonneg hpack_lo hpack_hi] at hmul
  rw [evalVal_fn2_ibin hmul (by rw [SymTerm.evalVal, hp68])]
  simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
  have hprod_lo : 0 ≤ f1 * (if packgqa then 1 else qpk) := by
    cases packgqa <;> simp <;> nlinarith
  have hprod_hi : f1 * (if packgqa then 1 else qpk) < 2 ^ 31 := by
    cases packgqa <;> simp <;> nlinarith
  rw [toSigned_w32_mod (by omega) hprod_hi, toSigned_w32_of_nonneg (by omega) hnhlt]

private theorem ctaId_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {cx : Nat} (hcx : cx < 2 ^ 31)
    (hx : env (.sreg .ctaidX) = some (.int cx))
    (hy : env (.sreg .ctaidY) = some (.int 0))
    (hz : env (.sreg .ctaidZ) = some (.int 0)) :
    (SymTerm.app2 (Fn2.ibin IBin.add { basic := .u, width := .w64 })
      (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .u, width := .w64 })
        (.var (.sreg .ctaidZ)) (.const 140737488355328))
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := .u, width := .w64 })
        (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .u, width := .w64 })
          (.var (.sreg .ctaidY)) (.const 2147483648))
        (.var (.sreg .ctaidX)))).evalVal env M₀ = some (.int cx) := by
  have hm1 : (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .u, width := .w64 })
      (.var (.sreg .ctaidZ)) (.const 140737488355328)).evalVal env M₀ = some (.int 0) := by
    rw [evalVal_fn2_ibin (by rw [SymTerm.evalVal, hz]) rfl]; rfl
  have hm2 : (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .u, width := .w64 })
      (.var (.sreg .ctaidY)) (.const 2147483648)).evalVal env M₀ = some (.int 0) := by
    rw [evalVal_fn2_ibin (by rw [SymTerm.evalVal, hy]) rfl]; rfl
  have ha1 : (SymTerm.app2 (Fn2.ibin IBin.add { basic := .u, width := .w64 })
      (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .u, width := .w64 })
        (.var (.sreg .ctaidY)) (.const 2147483648))
      (.var (.sreg .ctaidX))).evalVal env M₀ = some (.int cx) := by
    rw [evalVal_fn2_ibin hm2 (by rw [SymTerm.evalVal, hx])]
    simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some]
    congr 1; congr 1; omega
  rw [evalVal_fn2_ibin hm1 ha1]
  simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some]
  congr 1; congr 1; omega

private theorem readExp_self_of_noMath {t : SymTerm} (h : noMathOps t = true) :
    t.readExp = t :=
  readExp_of_noMathOps h

private theorem signedBits_w32_mod_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    signedBits .w32 (x % 2 ^ 32) = x := by
  simp only [signedBits, Width.bits]; omega


/-! ## 2. Bijectivity of `sortedPosition` and `atPosition` Simplification -/

private abbrev sortLt {B : ℕ} (input : PrepareVarlen_In B) (a b : Fin B) : Prop :=
  sortKey input b < sortKey input a ∨ (sortKey input a = sortKey input b ∧ (a : ℕ) < (b : ℕ))

private theorem sortLt_irrefl {B : ℕ} (input : PrepareVarlen_In B) (a : Fin B) :
    ¬ sortLt input a a := by
  unfold sortLt; omega

private theorem sortLt_trans {B : ℕ} (input : PrepareVarlen_In B) {a b c : Fin B}
    (h1 : sortLt input a b) (h2 : sortLt input b c) : sortLt input a c := by
  unfold sortLt at *; omega

private theorem sortLt_total {B : ℕ} (input : PrepareVarlen_In B) {a b : Fin B} (hne : a ≠ b) :
    sortLt input a b ∨ sortLt input b a := by
  unfold sortLt
  have hval : (a : ℕ) ≠ (b : ℕ) := fun h => hne (Fin.ext h)
  omega

private theorem sortedPosition_lt_block {B : ℕ} (input : PrepareVarlen_In B) (b : Fin B) :
    let s := Finset.univ.filter (fun b' : Fin B =>
      (b' : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input b' b)
    s.card < (Finset.univ.filter (fun b' : Fin B => (b' : ℕ) / 992 = (b : ℕ) / 992)).card := by
  intro s
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, ?_, ?_⟩
    · simp
    · simp [s, sortLt_irrefl]
  · intro x hx
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1

private theorem block_card_le {B : ℕ} (q : ℕ) :
    (Finset.univ.filter (fun b' : Fin B => (b' : ℕ) / 992 = q)).card ≤ min 992 (B - 992 * q) := by
  have hsub : (Finset.univ.filter (fun b' : Fin B => (b' : ℕ) / 992 = q)).image (fun x : Fin B => (x : ℕ))
      ⊆ Finset.Ico (992 * q) (min (992 * q + 992) B) := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    simp only [Finset.mem_Ico]
    omega
  have hcard : (Finset.univ.filter (fun b' : Fin B => (b' : ℕ) / 992 = q)).card =
      ((Finset.univ.filter (fun b' : Fin B => (b' : ℕ) / 992 = q)).image (fun x : Fin B => (x : ℕ))).card := by
    symm; exact Finset.card_image_of_injective _ Fin.val_injective
  rw [hcard]
  have hle := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hle
  omega

private theorem sortedPosition_lt {B : ℕ} (input : PrepareVarlen_In B) (b : Fin B) :
    sortedPosition input b < B := by
  unfold sortedPosition
  have hsum : (∑ b' : Fin B,
      if (b' : ℕ) / 992 = (b : ℕ) / 992 ∧
         (sortKey input b < sortKey input b' ∨ (sortKey input b' = sortKey input b ∧ (b' : ℕ) < (b : ℕ)))
      then 1 else 0) =
      (Finset.univ.filter (fun b' : Fin B =>
        (b' : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input b' b)).card := by
    rw [Finset.card_filter]
  rw [hsum]
  have hlt := sortedPosition_lt_block input b
  have hle := block_card_le (B := B) ((b : ℕ) / 992)
  omega

private theorem sortedPosition_div {B : ℕ} (input : PrepareVarlen_In B) (b : Fin B) :
    sortedPosition input b / 992 = (b : ℕ) / 992 := by
  unfold sortedPosition
  have hsum : (∑ b' : Fin B,
      if (b' : ℕ) / 992 = (b : ℕ) / 992 ∧
         (sortKey input b < sortKey input b' ∨ (sortKey input b' = sortKey input b ∧ (b' : ℕ) < (b : ℕ)))
      then 1 else 0) =
      (Finset.univ.filter (fun b' : Fin B =>
        (b' : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input b' b)).card := by
    rw [Finset.card_filter]
  rw [hsum]
  have hlt := sortedPosition_lt_block input b
  have hle := block_card_le (B := B) ((b : ℕ) / 992)
  omega

private theorem sortedPosition_injective {B : ℕ} (input : PrepareVarlen_In B) :
    Function.Injective (fun b : Fin B => (⟨sortedPosition input b, sortedPosition_lt input b⟩ : Fin B)) := by
  intro a b hab
  have hval : sortedPosition input a = sortedPosition input b := congrArg Fin.val hab
  by_contra hne
  have hdiv : (a : ℕ) / 992 = (b : ℕ) / 992 := by
    rw [← sortedPosition_div input a, ← sortedPosition_div input b, hval]
  have hcard_eq :
      (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (a : ℕ) / 992 ∧ sortLt input x a)).card =
      (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input x b)).card := by
    have h1 : sortedPosition input a = 992 * ((a : ℕ) / 992) +
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (a : ℕ) / 992 ∧ sortLt input x a)).card := by
      unfold sortedPosition; rw [Finset.card_filter]
    have h2 : sortedPosition input b = 992 * ((b : ℕ) / 992) +
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input x b)).card := by
      unfold sortedPosition; rw [Finset.card_filter]
    omega
  rcases sortLt_total input hne with hlt | hlt
  · have hstrict :
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (a : ℕ) / 992 ∧ sortLt input x a)).card <
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input x b)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a, ?_, ?_⟩
        · simp [hdiv, hlt]
        · simp [sortLt_irrefl]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1.trans hdiv, sortLt_trans input hx.2 hlt⟩
    omega
  · have hstrict :
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (b : ℕ) / 992 ∧ sortLt input x b)).card <
        (Finset.univ.filter (fun x : Fin B => (x : ℕ) / 992 = (a : ℕ) / 992 ∧ sortLt input x a)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, ?_, ?_⟩
        · simp [hdiv, hlt]
        · simp [sortLt_irrefl]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1.trans hdiv.symm, sortLt_trans input hx.2 hlt⟩
    omega

private theorem sortedPosition_bijective {B : ℕ} (input : PrepareVarlen_In B) :
    Function.Bijective (fun b : Fin B => (⟨sortedPosition input b, sortedPosition_lt input b⟩ : Fin B)) :=
  (Finite.injective_iff_bijective).mp (sortedPosition_injective input)

private theorem atPosition_eq_of_sortedPosition {B : ℕ} (input : PrepareVarlen_In B)
    (hSort : input.«Sort» = true) (f : Fin B → ℤ) (p w : Fin B)
    (hw : sortedPosition input w = (p : ℕ)) :
    atPosition input f p = f w := by
  unfold atPosition
  rw [hSort]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single w]
  · simp [hw]
  · intro b _ hne
    have hneq : sortedPosition input b ≠ (p : ℕ) := by
      intro hEq
      apply hne
      apply sortedPosition_injective input
      exact Fin.ext (hEq.trans hw.symm)
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ w) h

/-! ## 3. Satisfiable CUB `BlockMergeSort::Sort` & Quotient Cut Contract -/

/-- CUB `BlockMergeSort::Sort` contract + `fast_math.h:337` quotient cut matching
`Asserts.FlashPrepareScheduler.prep` (`flash_prepare_scheduler.cu`:179, :188). -/
def CutOk {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜]
    (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) (_s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B)
    (cuts : CutVal) : Prop :=
  ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
    t < 992 →
    let pNat : Nat := cid.x * 992 + t
    ∀ hp : pNat < sz.B,
      ∀ w : Fin sz.B, sortedPosition i w = pNat →
        cuts 258 (cid.x : ℤ) (t : ℤ) = (w : ℤ) % 2 ^ 32 ∧
        cuts 259 (cid.x : ℤ) (t : ℤ) = (numSplits i w) % 2 ^ 32 ∧
        cuts 260 (cid.x : ℤ) (t : ℤ) = (numMBlocks i w : ℤ) % 2 ^ 32 ∧
        cuts 261 (cid.x : ℤ) (t : ℤ) = (sortKey i w) % 2 ^ 32 ∧
        cuts 270 (cid.x : ℤ) (t : ℤ) = (numNBlocksSplit i w) % 2 ^ 32

/-- `CutOk` is unconditionally satisfiable (non-vacuous) by bijectivity of `sortedPosition`. -/
theorem cutOk_satisfiable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B) :
    ∃ cuts : CutVal, CutOk L M₀ sz s i cuts := by
  classical
  have hbij := sortedPosition_bijective i
  refine ⟨fun site cx tid =>
    let pNat : Nat := cx.toNat * 992 + tid.toNat
    if hp : pNat < sz.B then
      let w : Fin sz.B := Classical.choose (hbij.2 ⟨pNat, hp⟩)
      if site = 258 then (w : ℤ) % 2 ^ 32
      else if site = 259 then (numSplits i w) % 2 ^ 32
      else if site = 260 then (numMBlocks i w : ℤ) % 2 ^ 32
      else if site = 261 then (sortKey i w) % 2 ^ 32
      else if site = 270 then (numNBlocksSplit i w) % 2 ^ 32
      else 0
    else 0, ?_⟩
  intro cid t _ _ pNat hp w hw
  have hw_eq : ∀ (h : (cid.x : ℤ).toNat * 992 + (t : ℤ).toNat < sz.B),
      Classical.choose (hbij.2 ⟨(cid.x : ℤ).toNat * 992 + (t : ℤ).toNat, h⟩) = w := fun h => by
    have hspec : sortedPosition i (Classical.choose (hbij.2 ⟨(cid.x : ℤ).toNat * 992 + (t : ℤ).toNat, h⟩)) =
        (cid.x : ℤ).toNat * 992 + (t : ℤ).toNat :=
      congrArg Fin.val (Classical.choose_spec (hbij.2 ⟨(cid.x : ℤ).toNat * 992 + (t : ℤ).toNat, h⟩))
    simp only [Int.toNat_natCast] at hspec
    exact sortedPosition_injective i (Fin.ext (hspec.trans hw.symm))
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [dite_eq_left_of_eq_true (eq_true (by simpa [pNat, Int.toNat_natCast] using hp))]; rw [hw_eq]; simp)

/-! ## 4. Lowered Precondition Extraction -/

private structure LaunchFacts {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (L : Launch 𝕜) (sz : Sizes) (s : PrepareVarlen_State sz.B) (i : PrepareVarlen_In sz.B) : Prop where
  specPre : (prepare_varlen_num_blocks_kernel_spec sz.B).Pre s i
  hSort : i.«Sort» = true
  hGridX : (L.nctaid.x : ℤ) = ((sz.B : ℤ) + 991) / 992
  hGridY : L.nctaid.y = 1
  hGridZ : L.nctaid.z = 1
  hCtaBound : (((sz.B : ℤ) + 991) / 992 - 1) * 992 + 1024 ≤ 2147483648
  hB_raw : paramInt L 64 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  hNH_raw : paramInt L 68 .w32 = (i.num_head : ℤ) ∧ (i.num_head : ℤ) < 2 ^ 31
  hQPK_raw : paramInt L 72 .w32 = (i.qhead_per_khead : ℤ) ∧ (i.qhead_per_khead : ℤ) < 2 ^ 31
  hNS_raw : paramInt L 80 .w32 = (i.num_splits_static : ℤ) ∧ (i.num_splits_static : ℤ) < 2 ^ 31
  hL2_raw : toSigned .w32 (paramInt L 156 .w32) = i.max_kvblocks_in_l2
  hCausal : (paramInt L 153 .w8 ≠ 0) ↔ i.is_causal = true
  hPack : (paramInt L 154 .w8 ≠ 0) ↔ i.packgqa = true
  hVarSome : s.varlen_batch_idx.isSome = true
  hL2Some : (paramInt L 144 .w64 ≠ 0) ↔ s.num_nheads_in_l2.isSome = true
  hSemSome : (paramInt L 112 .w64 ≠ 0) ↔ s.tile_count_semaphore.isSome = true

set_option maxHeartbeats 2000000 in
private theorem extract_launchFacts {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : PrepareVarlen_State sz.B} {i : PrepareVarlen_In sz.B}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    LaunchFacts L sz s i := by
  have hp64 := hL.intParam_facts (off := 64) (w := .w32) (by decide) (by decide)
  have hp68 := hL.intParam_facts (off := 68) (w := .w32) (by decide) (by decide)
  have hp72 := hL.intParam_facts (off := 72) (w := .w32) (by decide) (by decide)
  have hp80 := hL.intParam_facts (off := 80) (w := .w32) (by decide) (by decide)
  have hp112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have hp144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have hp153 := hL.intParam_facts (off := 153) (w := .w8) (by decide) (by decide)
  have hp154 := hL.intParam_facts (off := 154) (w := .w8) (by decide) (by decide)
  have hp156 := hL.intParam_facts (off := 156) (w := .w32) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, prepare_varlen_num_blocks_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨hSpecPre, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, h6, h7, _, h9, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, _, h21, h22, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp64.2.1, hp68.2.1, hp72.2.1, hp80.2.1, hp112.2.1, hp144.2.1, hp153.2.1, hp154.2.1, hp156.2.1] at h6 h7 h9 h10 h11 h12 h13 h15 h16 h17 h18 h19 h21 h22
  have hB_eq := param_eq_of_signedBits_nat hp64.2.2.1 hp64.2.2.2 h15
  have hNH_eq := param_eq_of_signedBits_nat hp68.2.2.1 hp68.2.2.2 h7
  have hQPK_eq := param_eq_of_signedBits_nat hp72.2.2.1 hp72.2.2.2 h6
  have hNS_eq := param_eq_of_signedBits_nat hp80.2.2.1 hp80.2.2.2 h9
  have hSortT : i.«Sort» = true := by
    cases hs : i.«Sort» <;> simp [hs] at h13 ⊢
  have hCausalIff : (paramInt L 153 .w8 ≠ 0) ↔ i.is_causal = true := by
    cases hc : i.is_causal <;> simp [hc] at h11 ⊢ <;> omega
  have hPackIff : (paramInt L 154 .w8 ≠ 0) ↔ i.packgqa = true := by
    cases hp : i.packgqa <;> simp [hp] at h12 ⊢ <;> omega
  have hVarSome : s.varlen_batch_idx.isSome = true := by
    cases hm : MemRead.intAt? L.param 136 .w64 with
    | none => simp [hm] at h19
    | some z =>
      simp [hm] at h16 h19
      by_cases hz : z = 0
      · simp [hz] at h19
      · cases hv : s.varlen_batch_idx.isSome <;> simp [hv, hz] at h16 ⊢
  have hL2Iff : (paramInt L 144 .w64 ≠ 0) ↔ s.num_nheads_in_l2.isSome = true := by
    cases hl : s.num_nheads_in_l2.isSome <;> simp [hl] at h17 ⊢ <;> omega
  have hSemIff : (paramInt L 112 .w64 ≠ 0) ↔ s.tile_count_semaphore.isSome = true := by
    cases hm : s.tile_count_semaphore.isSome <;> simp [hm] at h18 ⊢ <;> omega
  have hgx : (L.nctaid.x : ℤ) = ((sz.B : ℤ) + 991) / 992 := by
    have h1 := h22.1
    rw [h15, Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
    omega
  have hgy : L.nctaid.y = 1 := by have := h22.2.1; omega
  have hgz : L.nctaid.z = 1 := by have := h22.2.2; omega
  have hcta : (((sz.B : ℤ) + 991) / 992 - 1) * 992 + 1024 ≤ 2147483648 := by
    rw [h15, Int.tdiv_eq_ediv_of_nonneg (by omega)] at h21
    omega
  have hl2 : toSigned .w32 (paramInt L 156 .w32) = i.max_kvblocks_in_l2 := by
    rw [toSigned_eq_signedBits]; exact h10
  exact ⟨hSpecPre, hSortT, hgx, hgy, hgz, hcta, hB_eq, hNH_eq, hQPK_eq, hNS_eq,
    hl2, hCausalIff, hPackIff, hVarSome, hL2Iff, hSemIff⟩

/-! ## 5. Active-Position Guard & Index Decoding (`t_0..t_2`) -/

private theorem evalVal_t1_of_cutIterEnv {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : PrepareVarlen_State sz.B} {i : PrepareVarlen_In sz.B}
    {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hF : LaunchFacts L sz s i)
    (hgrid : InGrid L summary.ntid cid t) :
    t_1.evalVal (cutIterEnv cuts L cid t none iter) M₀ =
      some (.int (if 991 < t ∨ sz.B ≤ cid.x * 992 + t then 0 else 1)) := by
  have hp64 := hL.intParam_facts (off := 64) (w := .w32) (by decide) (by decide)
  have htid_lt : t < 1024 := hgrid.2.2.2
  have hcx_lt : cid.x < L.nctaid.x := hgrid.1
  have hcx_bound : (cid.x : ℤ) * 992 + 1024 ≤ 2147483648 := by
    have hgx := hF.hGridX
    have h1 : (cid.x : ℤ) ≤ ((sz.B : ℤ) + 991) / 992 - 1 := by omega
    have := hF.hCtaBound
    nlinarith
  have ht0 : t_0.evalVal (cutIterEnv cuts L cid t none iter) M₀ = some (.int ((cid.x * 992 : Nat) : ℤ)) := by
    rw [t_0, evalVal_fn2_ibin rfl rfl]
    simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
    rw [toSigned_w32_of_nonneg (by omega) (by omega), toSigned_w32_of_nonneg (by omega) (by omega)]
    congr 1; congr 1; push_cast; omega
  have hadd : (SymTerm.app2 (Fn2.ibin IBin.add { basic := .s, width := .w32 }) t_0 (.var .tid)).evalVal
      (cutIterEnv cuts L cid t none iter) M₀ = some (.int ((cid.x * 992 + t : Nat) : ℤ)) := by
    rw [evalVal_fn2_ibin ht0 rfl]
    simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
    rw [toSigned_w32_of_nonneg (by omega) (by omega), toSigned_w32_of_nonneg (by omega) (by omega)]
    congr 1; congr 1; push_cast; omega
  have hgt : (SymTerm.app2 (Fn2.setp Cmp.gt { basic := .u, width := .w32 }) (.var .tid) (.const 991)).evalVal
      (cutIterEnv cuts L cid t none iter) M₀ = some (.int (if 991 < t then 1 else 0)) := by
    rw [evalVal_fn2_setp rfl rfl]
    simp only [reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    congr 1; congr 1; split_ifs <;> omega
  have hge : (SymTerm.app2 (Fn2.setp Cmp.ge { basic := .s, width := .w32 })
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := .s, width := .w32 }) t_0 (.var .tid))
      (.var (.param 64 .w32))).evalVal (cutIterEnv cuts L cid t none iter) M₀ =
      some (.int (if sz.B ≤ cid.x * 992 + t then 1 else 0)) := by
    rw [evalVal_fn2_setp hadd (by rw [SymTerm.evalVal, cutIterEnv_param, hp64.1])]
    have hBlt := hF.hB_raw.2
    simp only [↓reduceIte, hF.hB_raw.1, Cmp.eval, decide_eq_true_eq]
    rw [toSigned_w32_of_nonneg (by omega) hBlt, toSigned_w32_of_nonneg (by omega) (by omega)]
    congr 1; congr 1; split_ifs <;> omega
  have hor := evalVal_fn2_pbin (op := PBin.or) hgt hge
  rw [t_1, evalVal_fn1_pnot hor]
  split_ifs <;> (try simp_all) <;> omega

private theorem decode_t1_and_t2 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : PrepareVarlen_State sz.B} {i : PrepareVarlen_In sz.B}
    {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hF : LaunchFacts L sz s i)
    (hgrid : InGrid L summary.ntid cid t)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none iter) M₀ t_1) :
    t < 992 ∧
    cid.x * 992 + t < sz.B ∧
    t_2.evalVal (cutIterEnv cuts L cid t none iter) M₀ = some (.int ((cid.x * 992 + t : Nat) : ℤ)) := by
  have htid_lt : t < 1024 := hgrid.2.2.2
  have hcx_lt : cid.x < L.nctaid.x := hgrid.1
  have hcx_bound : (cid.x : ℤ) * 992 + 1024 ≤ 2147483648 := by
    have hgx := hF.hGridX
    have h1 : (cid.x : ℤ) ≤ ((sz.B : ℤ) + 991) / 992 - 1 := by omega
    have := hF.hCtaBound
    nlinarith
  have ht1 := evalVal_t1_of_cutIterEnv (cuts := cuts) (M₀ := M₀) (iter := iter) hL hF hgrid
  have hcond : ¬ (991 < t ∨ sz.B ≤ cid.x * 992 + t) := by
    simp only [HoldsIn, evalInt, ht1] at hguard
    split_ifs at hguard with hc
    · cases hguard
    · exact hc
  have ht2 : t_2.evalVal (cutIterEnv cuts L cid t none iter) M₀ = some (.int ((cid.x * 992 + t : Nat) : ℤ)) := by
    have hc_cx : (SymTerm.app1 (Fn1.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))).evalVal
        (cutIterEnv cuts L cid t none iter) M₀ = some (.int cid.x) := by
      rw [evalVal_fn1_cvt rfl]
      simp only [Width.bits, ↓reduceIte, Bool.false_eq_true, false_and]
      have hmod : (cid.x : ℤ) % 2 ^ 32 = (cid.x : ℤ) := by omega
      rw [hmod, toSigned_w32_of_nonneg (by omega) (by omega)]
      congr 1; congr 1; omega
    have hc_tid : (SymTerm.app1 (Fn1.cvt true .w32 false .w64 .w64) (.var .tid)).evalVal
        (cutIterEnv cuts L cid t none iter) M₀ = some (.int t) := by
      rw [evalVal_fn1_cvt rfl]
      simp only [Width.bits, ↓reduceIte, Bool.false_eq_true, false_and]
      have hmod : (t : ℤ) % 2 ^ 32 = (t : ℤ) := by omega
      rw [hmod, toSigned_w32_of_nonneg (by omega) (by omega)]
      congr 1; congr 1; omega
    have hm1 : (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := .s, width := .w64 })
        (SymTerm.app1 (Fn1.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 992)).evalVal
        (cutIterEnv cuts L cid t none iter) M₀ = some (.int ((cid.x * 992 : Nat) : ℤ)) := by
      rw [evalVal_fn2_ibin hc_cx rfl]
      simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
      rw [toSigned_w64_of_nonneg (by omega) (by omega), toSigned_w64_of_nonneg (by omega) (by omega)]
      congr 1; congr 1; push_cast; omega
    rw [t_2, evalVal_fn2_ibin hm1 hc_tid]
    simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
    rw [toSigned_w64_of_nonneg (by omega) (by omega), toSigned_w64_of_nonneg (by omega) (by omega)]
    congr 1; congr 1; push_cast; omega
  exact ⟨by omega, by omega, ht2⟩

/-! ## 6. Per-Write Exact Functional Proofs (`w_0..w_4`) -/

private theorem write_0_exact {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.WriteExactValueAt (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk w_0 := by
  intro L M₀ sz s i cuts env _ hL _ _ _ hpre _ cid t iter hgrid _ hguard _ _ layout hlay view hview idx hidx
  have hF := extract_launchFacts hL hpre
  have hp112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have hsem_nz : paramInt L 112 .w64 ≠ 0 := by
    intro h0
    have hne : (SymTerm.app2 (Fn2.setp Cmp.ne { basic := .s, width := .w32 }) (.var .tid) (.const 0)).evalVal
        (cutIterEnv cuts L cid t none iter) M₀ = some (.int (if t ≠ 0 then 1 else 0)) := by
      rw [evalVal_fn2_setp rfl rfl]
      have htid_lt : t < 1024 := hgrid.2.2.2
      simp only [↓reduceIte, Cmp.eval, decide_eq_true_eq]
      rw [toSigned_w32_of_nonneg (by omega) (by omega), toSigned_w32_of_nonneg (by omega) (by omega)]
      congr 1; congr 1; split_ifs <;> omega
    have heq : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := .s, width := .w64 }) (.var (.param 112 .w64)) (.const 0)).evalVal
        (cutIterEnv cuts L cid t none iter) M₀ = some (.int 1) := by
      rw [evalVal_fn2_setp (by rw [SymTerm.evalVal, cutIterEnv_param, hp112.1, h0]) rfl]
      rfl
    have hor := evalVal_fn2_pbin (op := PBin.or) hne heq
    have hnot := evalVal_fn1_pnot hor
    simp only [w_0, HoldsIn, evalInt, hnot] at hguard
    by_cases ht : t ≠ 0 <;> simp [ht] at hguard
  have hSemSome : s.tile_count_semaphore.isSome = true := hF.hSemSome.mp hsem_nz
  cases hsem : s.tile_count_semaphore with
  | none => simp [hsem] at hSemSome
  | some sem0 =>
    dsimp only [memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec] at hlay
    cases hlay
    simp only [w_0, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    cases hview
    refine ⟨.int 0, rfl, ?_⟩
    intro k hk e _
    cases e
    have hk0 : k = 0 := by simp only [w_0] at hk; omega
    subst hk0
    refine ⟨.int 0, rfl, ?_⟩
    intro f_layout hfl p target heval
    cases hfl
    have htarget : target = .int .w32 true := by
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
        prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
        Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
        Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil] at heval
      refine target_of_ptr_add_int (ty := .int .w32 true) (fun v hv => ?_) heval
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp112.2.1] at hv
      exact ⟨paramInt L 112 .w64, hv.symm⟩
    subst htarget
    suffices hrhs : (srcValue _ : Option (SrcValue 𝕜)) = some (.int 0) by
      change SrcValue.Same (some (.int 0)) _; rw [hrhs]; rfl
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
      prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      HasEntries.entriesOf, Option.entries]
    rw [hsem]
    exact srcValue_opt_int_some 0

private theorem write_2_exact {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.WriteExactValueAt (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk w_2 := by
  intro L M₀ sz s i cuts env _ hL _ _ _ hpre hcut cid t iter hgrid _ hguard hbase _ layout hlay view hview idx hidx
  have hF := extract_launchFacts hL hpre
  obtain ⟨ht992, hp_lt, ht2⟩ := decode_t1_and_t2 hL hF hgrid hguard
  obtain ⟨w, hw_fin⟩ := (sortedPosition_bijective i).2 ⟨cid.x * 992 + t, hp_lt⟩
  have hw : sortedPosition i w = cid.x * 992 + t := congrArg Fin.val hw_fin
  have hcut_w := hcut cid t hgrid ht992 hp_lt w hw
  have hcx_lt : cid.x < 2 ^ 31 := by have := hgrid.1; have := hF.hGridX; have := hF.hB_raw.2; omega
  have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [hF.hGridY] at this; omega
  have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [hF.hGridZ] at this; omega
  have ht4_env : t_4.evalVal env M₀ = some (.int cid.x) :=
    ctaId_eval hcx_lt
      (env_sreg_ctaidX_eq hbase)
      (env_sreg_ctaidY_eq hbase hcy0)
      (env_sreg_ctaidZ_eq hbase hcz0)
  have hval : exactVal env M₀ w_2.value = some (.int ((numMBlocks i w : ℤ) % 2 ^ 32)) := by
    rw [exactVal, readExp_self_of_noMath (by decide)]
    exact evalVal_cutValue_of_hbase hbase ht4_env hcut_w.2.2.1
  dsimp only [memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec] at hlay
  cases hlay
  simp only [w_2, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  cases hview
  simp only [w_2, ViewElem.indicesAt, List.mapM, List.mapM.loop, evalInt, ht2, Option.bind_some,
    Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append] at hidx
  cases hidx
  refine ⟨.int ((numMBlocks i w : ℤ) % 2 ^ 32), hval, ?_⟩
  intro k hk e he
  rcases e with ⟨eb, ⟨⟩⟩
  have hk0 : k = 0 := by simp only [w_2] at hk; omega
  subst hk0
  rw [bumpLast_zero] at he
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation,
    Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
    Spec.HasShape.shape_scalar, Shape.Index.toInts] at he
  simp only [List.cons.injEq, and_true] at he
  have he_eq : eb = ⟨cid.x * 992 + t, hp_lt⟩ := Fin.ext (by exact_mod_cast he)
  subst he_eq
  refine ⟨.int ((numMBlocks i w : ℤ) % 2 ^ 32), rfl, ?_⟩
  intro f_layout hfl p target heval
  cases hfl
  have htarget : target = .int .w32 true := by
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
      prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil] at heval
    simp only [cast_eq] at heval
    refine target_of_ptr_add_int (ty := .int .w32 true) (fun v hv => ?_) heval
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hv
    cases hm : MemRead.intAt? L.param 120 .w64 with
    | none => simp [hm] at hv
    | some z => simp [hm] at hv; exact ⟨z, hv.symm⟩
  subst htarget
  have hm_lt := numMBlocks_lt s i hF.specPre w
  rw [decodeVal_s32_mod_of_nonneg (Nat.cast_nonneg _) hm_lt]
  suffices hrhs : (srcValue _ : Option (SrcValue 𝕜)) = some (.int (numMBlocks i w : ℤ)) by
    rw [hrhs]; rfl
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
    prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
    Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
    Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
  simp only [cast_eq]
  rw [atPosition_eq_of_sortedPosition i hF.hSort _ _ w hw]
  exact srcValue_int _

private theorem write_3_exact {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.WriteExactValueAt (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk w_3 := by
  intro L M₀ sz s i cuts env _ hL _ _ _ hpre hcut cid t iter hgrid _ hguard hbase _ layout hlay view hview idx hidx
  have hF := extract_launchFacts hL hpre
  obtain ⟨ht992, hp_lt, ht2⟩ := decode_t1_and_t2 hL hF hgrid hguard
  obtain ⟨w, hw_fin⟩ := (sortedPosition_bijective i).2 ⟨cid.x * 992 + t, hp_lt⟩
  have hw : sortedPosition i w = cid.x * 992 + t := congrArg Fin.val hw_fin
  have hcut_w := hcut cid t hgrid ht992 hp_lt w hw
  have hcx_lt : cid.x < 2 ^ 31 := by have := hgrid.1; have := hF.hGridX; have := hF.hB_raw.2; omega
  have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [hF.hGridY] at this; omega
  have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [hF.hGridZ] at this; omega
  have ht4_env : t_4.evalVal env M₀ = some (.int cid.x) :=
    ctaId_eval hcx_lt
      (env_sreg_ctaidX_eq hbase)
      (env_sreg_ctaidY_eq hbase hcy0)
      (env_sreg_ctaidZ_eq hbase hcz0)
  have hval : exactVal env M₀ w_3.value = some (.int ((numSplits i w) % 2 ^ 32)) := by
    rw [exactVal, readExp_self_of_noMath (by decide)]
    exact evalVal_cutValue_of_hbase hbase ht4_env hcut_w.2.1
  dsimp only [memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec] at hlay
  cases hlay
  simp only [w_3, List.getElem?_cons_zero] at hview
  cases hview
  simp only [w_3, ViewElem.indicesAt, List.mapM, List.mapM.loop, evalInt, ht2, Option.bind_some,
    Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append] at hidx
  cases hidx
  refine ⟨.int ((numSplits i w) % 2 ^ 32), hval, ?_⟩
  intro k hk e he
  rcases e with ⟨eb, ⟨⟩⟩
  have hk0 : k = 0 := by simp only [w_3] at hk; omega
  subst hk0
  rw [bumpLast_zero] at he
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation,
    Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
    Spec.HasShape.shape_scalar, Shape.Index.toInts] at he
  simp only [List.cons.injEq, and_true] at he
  have he_eq : eb = ⟨cid.x * 992 + t, hp_lt⟩ := Fin.ext (by exact_mod_cast he)
  subst he_eq
  refine ⟨.int ((numSplits i w) % 2 ^ 32), rfl, ?_⟩
  intro f_layout hfl p target heval
  cases hfl
  have htarget : target = .int .w32 true := by
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
      prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil] at heval
    simp only [cast_eq] at heval
    refine target_of_ptr_add_int (ty := .int .w32 true) (fun v hv => ?_) heval
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hv
    cases hm : MemRead.intAt? L.param 128 .w64 with
    | none => simp [hm] at hv
    | some z => simp [hm] at hv; exact ⟨z, hv.symm⟩
  subst htarget
  have hbd := numNBlocksSplit_bounds s i hF.specPre w
  have hnslt := hF.hNS_raw.2
  rw [decodeVal_s32_mod_of_nonneg (by omega) (by omega)]
  suffices hrhs : (srcValue _ : Option (SrcValue 𝕜)) = some (.int (numSplits i w)) by
    rw [hrhs]; rfl
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
    prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
    Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
    Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
  simp only [cast_eq]
  rw [atPosition_eq_of_sortedPosition i hF.hSort _ _ w hw]
  exact srcValue_int _

private theorem write_4_exact {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.WriteExactValueAt (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk w_4 := by
  intro L M₀ sz s i cuts env _ hL _ _ _ hpre hcut cid t iter hgrid _ hguard hbase _ layout hlay view hview idx hidx
  have hF := extract_launchFacts hL hpre
  cases hvopt : s.varlen_batch_idx with
  | none => have := hF.hVarSome; simp [hvopt] at this
  | some vbt =>
    obtain ⟨ht992, hp_lt, ht2⟩ := decode_t1_and_t2 hL hF hgrid hguard
    obtain ⟨w, hw_fin⟩ := (sortedPosition_bijective i).2 ⟨cid.x * 992 + t, hp_lt⟩
    have hw : sortedPosition i w = cid.x * 992 + t := congrArg Fin.val hw_fin
    have hcut_w := hcut cid t hgrid ht992 hp_lt w hw
    have hcx_lt : cid.x < 2 ^ 31 := by have := hgrid.1; have := hF.hGridX; have := hF.hB_raw.2; omega
    have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [hF.hGridY] at this; omega
    have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [hF.hGridZ] at this; omega
    have ht4_env : t_4.evalVal env M₀ = some (.int cid.x) :=
      ctaId_eval hcx_lt
        (env_sreg_ctaidX_eq hbase)
        (env_sreg_ctaidY_eq hbase hcy0)
        (env_sreg_ctaidZ_eq hbase hcz0)
    have hval : exactVal env M₀ w_4.value = some (.int ((w : ℤ) % 2 ^ 32)) := by
      rw [exactVal, readExp_self_of_noMath (by decide)]
      exact evalVal_cutValue_of_hbase hbase ht4_env hcut_w.1
    dsimp only [memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec] at hlay
    cases hlay
    simp only [w_4, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    cases hview
    simp only [w_4, ViewElem.indicesAt, List.mapM, List.mapM.loop, evalInt, ht2, Option.bind_some,
      Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append] at hidx
    cases hidx
    refine ⟨.int ((w : ℤ) % 2 ^ 32), hval, ?_⟩
    intro k hk e he
    rcases e with ⟨eb, ⟨⟩⟩
    have hk0 : k = 0 := by simp only [w_4] at hk; omega
    subst hk0
    rw [bumpLast_zero] at he
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have he_eq : eb = ⟨cid.x * 992 + t, hp_lt⟩ := Fin.ext (by exact_mod_cast he)
    subst he_eq
    refine ⟨.int ((w : ℤ) % 2 ^ 32), rfl, ?_⟩
    intro f_layout hfl p target heval
    cases hfl
    have htarget : target = .int .w32 true := by
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
        prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
        Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
        Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil] at heval
      simp only [cast_eq] at heval
      refine target_of_ptr_add_int (ty := .int .w32 true) (fun v hv => ?_) heval
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hv
      cases hm : MemRead.intAt? L.param 136 .w64 with
      | none => simp [hm] at hv
      | some z => simp [hm] at hv; exact ⟨z, hv.symm⟩
    subst htarget
    have hwlt := w.isLt
    have hblt := hF.hB_raw.2
    rw [decodeVal_s32_mod_of_nonneg (Nat.cast_nonneg _) (by omega)]
    suffices hrhs : (srcValue _ : Option (SrcValue 𝕜)) = some (.int (w : ℤ)) by
      rw [hrhs]; rfl
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
      prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      HasEntries.entriesOf, Option.entries]
    rw [hvopt]
    simp only [cast_eq, id_eq, Option.map_some]
    rw [atPosition_eq_of_sortedPosition i hF.hSort _ _ w hw]
    exact srcValue_opt_int_some _

private theorem write_1_exact {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.WriteExactValueAt (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk w_1 := by
  intro L M₀ sz s i cuts env _ hL _ _ _ hpre hcut cid t iter hgrid _ hguard hbase _ layout hlay view hview idx hidx
  have hF := extract_launchFacts hL hpre
  have hp144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have hp153 := hL.intParam_facts (off := 153) (w := .w8) (by decide) (by decide)
  have hp154 := hL.intParam_facts (off := 154) (w := .w8) (by decide) (by decide)
  have hp156 := hL.intParam_facts (off := 156) (w := .w32) (by decide) (by decide)
  have hp68 := hL.intParam_facts (off := 68) (w := .w32) (by decide) (by decide)
  have hp72 := hL.intParam_facts (off := 72) (w := .w32) (by decide) (by decide)
  have hguard_split : HoldsIn (cutIterEnv cuts L cid t none iter) M₀ t_1 ∧ paramInt L 144 .w64 ≠ 0 := by
    have heq : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := .s, width := .w64 })
        (.var (.param 144 .w64)) (.const 0)).evalVal (cutIterEnv cuts L cid t none iter) M₀ =
        some (.int (if paramInt L 144 .w64 = 0 then 1 else 0)) := by
      rw [evalVal_fn2_setp (by rw [SymTerm.evalVal, cutIterEnv_param, hp144.1]) rfl]
      simp only [Width.bits, toSigned, Cmp.eval, ↓reduceIte, decide_eq_true_eq]
      have h0 := hp144.2.2.1; have h1 := hp144.2.2.2; simp only [Width.bits] at h1
      congr 1; congr 1
      split_ifs <;> omega
    have hnot : (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := .s, width := .w64 })
        (.var (.param 144 .w64)) (.const 0))).evalVal (cutIterEnv cuts L cid t none iter) M₀ =
        some (.int (if paramInt L 144 .w64 = 0 then 0 else 1)) := by
      rw [evalVal_fn1_pnot heq]; split_ifs <;> rfl
    have ht1 := evalVal_t1_of_cutIterEnv (cuts := cuts) (M₀ := M₀) (iter := iter) hL hF hgrid
    have hand := evalVal_fn2_pbin (op := PBin.and) ht1 hnot
    simp only [w_1, HoldsIn, evalInt, hand] at hguard
    by_cases hpz : paramInt L 144 .w64 = 0 <;>
      by_cases hc : 991 < t ∨ sz.B ≤ cid.x * 992 + t
    · simp [hpz, hc] at hguard
    · simp [hpz, hc] at hguard
    · simp [hpz, hc] at hguard
    · exact ⟨by simp [HoldsIn, evalInt, ht1, hc], hpz⟩
  have hL2Some : s.num_nheads_in_l2.isSome = true := hF.hL2Some.mp hguard_split.2
  cases hl2opt : s.num_nheads_in_l2 with
  | none => simp [hl2opt] at hL2Some
  | some l2t =>
    obtain ⟨ht992, hp_lt, ht2⟩ := decode_t1_and_t2 hL hF hgrid hguard_split.1
    obtain ⟨w, hw_fin⟩ := (sortedPosition_bijective i).2 ⟨cid.x * 992 + t, hp_lt⟩
    have hw : sortedPosition i w = cid.x * 992 + t := congrArg Fin.val hw_fin
    have hcut_w := hcut cid t hgrid ht992 hp_lt w hw
    have hcx_lt : cid.x < 2 ^ 31 := by have := hgrid.1; have := hF.hGridX; have := hF.hB_raw.2; omega
    have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [hF.hGridY] at this; omega
    have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [hF.hGridZ] at this; omega
    have ht4_env : t_4.evalVal env M₀ = some (.int cid.x) :=
      ctaId_eval hcx_lt
        (env_sreg_ctaidX_eq hbase)
        (env_sreg_ctaidY_eq hbase hcy0)
        (env_sreg_ctaidZ_eq hbase hcz0)
    have ht3_env : t_3.evalVal env M₀ = some (.int (if i.is_causal = false then 1 else 0)) := by
      rw [t_3, evalVal_cvt_s8_s16_eq0 hp153.2.2.1 hp153.2.2.2
        (by rw [SymTerm.evalVal, env_param_of_hbase hbase, hp153.1])]
      congr 1; congr 1
      have hiff := hF.hCausal
      cases hc : i.is_causal <;> simp [hc] at hiff ⊢ <;> omega
    have ht5_env : t_5.evalVal env M₀ = some (.int ((sortKey i w) % 2 ^ 32)) :=
      evalVal_cutValue_of_hbase hbase ht4_env hcut_w.2.2.2.1
    have ht6_env : t_6.evalVal env M₀ = some (.int ((numNBlocksSplit i w) % 2 ^ 32)) :=
      evalVal_cutValue_of_hbase hbase ht4_env hcut_w.2.2.2.2
    have hbd := numNBlocksSplit_bounds s i hF.specPre w
    have hsel_nb : (SymTerm.app3 Fn3.selp t_3 t_5 t_6).evalVal env M₀ =
        some (.int ((numNBlocksSplit i w) % 2 ^ 32)) := by
      rw [evalVal_selp_int ht3_env ht5_env ht6_env]
      congr 1
      cases hc : i.is_causal
      · simp [sortKey, hc]
      · simp
    have ht7_env : t_7.evalVal env M₀ = some (.int ((max (numNBlocksSplit i w) 1) % 2 ^ 32)) := by
      rw [t_7, evalVal_fn2_ibin hsel_nb rfl]
      simp only [IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some]
      rw [toSigned_w32_mod (by omega) (by omega), toSigned_w32_of_nonneg (by omega) (by omega)]
    have ht8_env : t_8.evalVal env M₀ = some (.int (if i.packgqa = false then 1 else 0)) := by
      rw [t_8, evalVal_cvt_s8_s16_eq0 hp154.2.2.1 hp154.2.2.2
        (by rw [SymTerm.evalVal, env_param_of_hbase hbase, hp154.1])]
      congr 1; congr 1
      have hiff := hF.hPack
      cases hp : i.packgqa <;> simp [hp] at hiff ⊢ <;> omega
    have hval_eval := evalVal_get_nheads_in_l2
      (n := max (numNBlocksSplit i w) 1)
      (l2Raw := paramInt L 156 .w32) (l2 := i.max_kvblocks_in_l2)
      (qpk := (i.qhead_per_khead : ℤ)) (nh := (i.num_head : ℤ)) (packgqa := i.packgqa)
      (by omega) hbd.2.2.2.2 hF.hL2_raw
      (by have := hF.specPre.2.2.2.1; omega) (by have := hF.specPre.2.2.2.2.2.2.1; omega)
      (by have := hF.specPre.2.2.1; omega) hF.hNH_raw.2
      ht7_env ht8_env
      (by rw [env_param_of_hbase hbase, hp156.1])
      (by rw [env_param_of_hbase hbase, hp72.1, hF.hQPK_raw.1])
      (by rw [env_param_of_hbase hbase, hp68.1, hF.hNH_raw.1])
    have hval : exactVal env M₀ w_1.value = some (.int ((numHeadsInL2 i w) % 2 ^ 32)) := by
      rw [exactVal, readExp_self_of_noMath (by decide)]
      dsimp only [w_1, numHeadsInL2]
      convert hval_eval using 3
      cases i.packgqa <;> simp
    dsimp only [memSpec, MemSpec.of, prepare_varlen_num_blocks_kernel_spec] at hlay
    cases hlay
    simp only [w_1, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    cases hview
    simp only [w_1, ViewElem.indicesAt, List.mapM, List.mapM.loop, evalInt, ht2, Option.bind_some,
      Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append] at hidx
    cases hidx
    refine ⟨.int ((numHeadsInL2 i w) % 2 ^ 32), hval, ?_⟩
    intro k hk e he
    rcases e with ⟨eb, ⟨⟩⟩
    have hk0 : k = 0 := by simp only [w_1] at hk; omega
    subst hk0
    rw [bumpLast_zero] at he
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have he_eq : eb = ⟨cid.x * 992 + t, hp_lt⟩ := Fin.ext (by exact_mod_cast he)
    subst he_eq
    refine ⟨.int ((numHeadsInL2 i w) % 2 ^ 32), rfl, ?_⟩
    intro f_layout hfl p target heval
    cases hfl
    have htarget : target = .int .w32 true := by
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
        prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
        Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
        Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil] at heval
      simp only [cast_eq] at heval
      refine target_of_ptr_add_int (ty := .int .w32 true) (fun v hv => ?_) heval
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp144.2.1] at hv
      exact ⟨paramInt L 144 .w64, hv.symm⟩
    subst htarget
    have hl2_bounds : 0 ≤ numHeadsInL2 i w ∧ numHeadsInL2 i w < 2 ^ 31 := by
      dsimp only [numHeadsInL2]
      have hnh := hF.hNH_raw.2
      have hqpk := hF.specPre.2.2.2.1
      have hnh0 := hF.specPre.2.2.1
      split_ifs <;> omega
    rw [decodeVal_s32_mod_of_nonneg hl2_bounds.1 hl2_bounds.2]
    suffices hrhs : (srcValue _ : Option (SrcValue 𝕜)) = some (.int (numHeadsInL2 i w)) by
      rw [hrhs]; rfl
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec,
      prepare_varlen_num_blocks_kernel_spec, Spec.TensorLayout.withAllocation,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      HasEntries.entriesOf, Option.entries]
    rw [hl2opt]
    simp only [cast_eq, id_eq, Option.map_some]
    rw [atPosition_eq_of_sortedPosition i hF.hSort _ _ w hw]
    exact srcValue_opt_int_some _

/-! ## 7. Top-Level Decoupled Functional Correctness Theorem -/

/-- End-to-end decoupled `ProofCore`-only Functional Correctness for
`FA-3/prepare_varlen_num_blocks_kernel` (`sm90`, `107fe06823`, `NumWarps=32, Sort=true`). -/
theorem final_values {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    summary.AllFinalValuesWithCuts (𝕜 := 𝕜) memSpec (fun _ _ _ => True) CutOk := by
  intro j hj
  simp only [summary, List.length_cons, List.length_nil] at hj
  match j with
  | 0 => exact write_0_exact
  | 1 => exact write_1_exact
  | 2 => exact write_2_exact
  | 3 => exact write_3_exact
  | 4 => exact write_4_exact
  | j + 5 => omega

#print axioms cutOk_satisfiable
#print axioms final_values

end FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Functional
