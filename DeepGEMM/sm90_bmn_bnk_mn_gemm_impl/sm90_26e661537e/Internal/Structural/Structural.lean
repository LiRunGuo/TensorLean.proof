import DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.sm90_26e661537e.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_bmn_bnk_mn_gemm_impl` (`26e661537e`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn
  (sm90_bmn_bnk_mn_gemm_impl_spec)

namespace DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Structural Pattern Recognizers -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 12)
private def t2 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 5)
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t4 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.const 2)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 4)) (t2)) (t4)
private def t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.const 511))
private def t10 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t5) (SymTerm.const 9)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t3) (SymTerm.const 1)) (SymTerm.const 6)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 3)
private def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 7)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t11) (t13)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 320 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t10) (t14))) (SymTerm.const 2))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t12)) (SymTerm.const 128)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t1)) (SymTerm.const 16384)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t4)) (SymTerm.const 512)
private def t19 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t11)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)) (SymTerm.const 8192)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (t17)) (t18)) (t19)) (t20)
private def t38 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 8)) (SymTerm.const 511))
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 320 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 4096)) (t14))) (SymTerm.const 2))

private def t1001 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)
private def t1003 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t1005 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1001) (SymTerm.const 9)
private def t1006 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 128)
private def t1007 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t1005) (t2)) (t1006)
private def t1009 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1003)
private def t1010 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t1009) (SymTerm.const 2)
private def t1011 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1007)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t1012 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1006)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1001)) (SymTerm.const 512))
private def t1013 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t1012) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1)) (SymTerm.const 32))
private def t1014 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t1013) (SymTerm.const 512)
private def t1015 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t1013) (SymTerm.const 512)
private def t1016 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t1005) (t13)) (t1006)
private def t1018 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1016)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t1019 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t1012) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t12)) (SymTerm.const 128))
private def t1020 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t1019) (SymTerm.const 512)
private def t1021 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t1019) (SymTerm.const 512)

private def symEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .app1 f1 a1, .app1 f2 a2 => f1 == f2 && symEq a1 a2
  | .app2 f1 a1 b1, .app2 f2 a2 b2 => f1 == f2 && symEq a1 a2 && symEq b1 b2
  | .app3 f1 a1 b1 c1, .app3 f2 a2 b2 c2 => f1 == f2 && symEq a1 a2 && symEq b1 b2 && symEq c1 c2
  | .unknown, .unknown => true
  | _, _ => false

private theorem symEq_eq {a b : SymTerm} (h : symEq a b = true) : a = b := by
  induction a generalizing b with
  | const x => cases b <;> simp_all [symEq]
  | var x => cases b <;> simp_all [symEq]
  | app1 f a ih =>
    cases b <;> simp_all [symEq]
    exact ih h.2
  | app2 f a b iha ihb =>
    cases b <;> simp_all [symEq]
    exact ⟨iha h.1.2, ihb h.2⟩
  | app3 f a b c iha ihb ihc =>
    cases b <;> simp_all [symEq]
    exact ⟨iha h.1.1.2, ihb h.1.2, ihc h.2⟩
  | unknown => cases b <;> simp_all [symEq]

private def symListEq : List SymTerm → List SymTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => symEq a b && symListEq as bs
  | _, _ => false

private theorem symListEq_eq {as bs : List SymTerm} (h : symListEq as bs = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [symListEq]
  | cons a as ih =>
    cases bs with
    | nil => simp [symListEq] at h
    | cons b bs =>
      simp only [symListEq, Bool.and_eq_true] at h
      rw [symEq_eq h.1, ih h.2]

private def matchAddrWithBase (base a : SymTerm) : Option Nat :=
  if symEq a base then some 0
  else match a with
  | .app2 (.ibin .add { basic := .b, width := .w64 }) p (.const 4) =>
    if symEq p base then some 1
    else match p with
    | .app2 (.ibin .add { basic := .s, width := .w64 }) q (.const c) =>
      if symEq q base && decide (0 ≤ c) && decide (c % 4 = 0) && decide (c / 4 ≤ 120) then
        some ((c / 4).toNat + 1)
      else none
    | _ => none
  | .app2 (.ibin .add { basic := .s, width := .w64 }) q (.const c) =>
    if symEq q base && decide (0 ≤ c) && decide (c % 4 = 0) && decide (c / 4 ≤ 120) then
      some (c / 4).toNat
    else none
  | _ => none

private def matchLinTerm (e : SymTerm) : Option Nat :=
  if symEq e t21 then some 0
  else match e with
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.const k) a16) a17) a18) a19) a20 =>
    if decide (0 ≤ k) && symEq a16 t16 && symEq a17 t17 && symEq a18 t18 && symEq a19 t19 && symEq a20 t20 then
      some k.toNat
    else none
  | _ => none

private def isStdWrite (w : WriteEventSummary) : Bool :=
  match w.guard, w.elem.indices with
  | .app2 (.pbin .and) gRow _,
    [.app2 (.ibin .div { basic := .s, width := .w64 }) lin (.const 512),
     .app2 (.ibin .rem { basic := .s, width := .w64 }) lin' (.const 512)] =>
    w.bytes == 4 && w.span == 1 && w.elem.view == 0 && w.loop.isNone &&
    w.boxElems.isNone && w.atomic && symEq lin lin' &&
    if symEq gRow t6 then
      match matchAddrWithBase t15 w.addr, matchLinTerm lin with
      | some c, some off => decide (c ≤ 121) && off == c
      | _, _ => false
    else if symEq gRow t38 then
      match matchAddrWithBase t40 w.addr, matchLinTerm lin with
      | some c, some off => decide (c ≤ 121) && off == 4096 + c
      | _, _ => false
    else false
  | _, _ => false

private def kAddrTerm (k0 : Nat) : SymTerm :=
  if k0 == 0 then t1010
  else SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
    (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64))
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const k0) (t1003)))
    (SymTerm.const 2)

private def kIdxTerm (k0 : Nat) : SymTerm :=
  if k0 == 0 then t1009
  else SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const k0) (t1009)

private def isStdReadFor (viewIdx : Nat) (k0 : Nat) (r : ReadEventSummary) : Bool :=
  let baseOff := if viewIdx == 0 then 64 else 192
  let rowOff := if viewIdx == 0 then t1011 else t1018
  let sIdx := if viewIdx == 0 then t1014 else t1020
  let mnIdx := if viewIdx == 0 then t1015 else t1021
  let expectedAddr :=
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase baseOff)) (kAddrTerm k0)) rowOff
  r.bytes == 2 && r.loop.isNone && r.boxElems == some 8192 && r.cells.isEmpty &&
  symEq r.addr expectedAddr &&
  match r.lift with
  | .elems e 1 => e.view == viewIdx && symListEq e.indices [sIdx, mnIdx, kIdxTerm k0]
  | _ => false

private def kStages : List Nat := [0, 64, 128, 192, 256, 320, 384, 448]

private def isStdRead (r : ReadEventSummary) : Bool :=
  kStages.any (fun k0 => isStdReadFor 0 k0 r || isStdReadFor 1 k0 r)

private theorem summary_ntid : summary.ntid = 384 := by decide
private theorem summary_params : summary.params = [(0, Width.w32), (320, Width.w64)] := by decide
private theorem summary_cutLines : summary.cutLines = [] := by decide
private theorem summary_isAtomic_0 : summary.isAtomicAccumView 0 = true := by decide
private theorem summary_all_writes_std : summary.writes.all isStdWrite = true := by decide
private theorem summary_all_reads_std : summary.reads.all isStdRead = true := by decide

/-! ## 2. Bitwise Helpers & Launch / TensorMap Precondition Extraction -/

private theorem nat_and_3 (x : Nat) : x &&& 3 = x % 4 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 2
  simpa using this

private theorem nat_and_12 (x : Nat) : x &&& 12 = (x / 4 % 4) * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h12 : (12 : Nat).testBit i = (decide (i = 2) || decide (i = 3)) := by
    rcases i with _ | _ | _ | _ | i
    · decide
    · decide
    · decide
    · decide
    · have hlt : (12 : Nat) < 2 ^ (i + 4) :=
        lt_of_lt_of_le (by decide : (12 : Nat) < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  have hR : ((x / 4 % 4) * 4).testBit i = if i < 2 then false else (x / 4 % 4).testBit (i - 2) := by
    have : (x / 4 % 4) * 4 = 2 ^ 2 * (x / 4 % 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [h12, hR]
  rcases i with _ | _ | _ | _ | i
  · simp
  · simp
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show 2 ^ 0 = 1 from rfl,
      Nat.div_one, Bool.true_and, Nat.and_one_is_mod, show ¬ (0 + 1 + 1 < 2) by decide, ↓reduceIte,
      show 0 + 1 + 1 - 2 = 0 from rfl]
    have : x / 4 % 4 % 2 = x / 4 % 2 := by omega
    simp [this]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, show 2 ^ 1 = 2 from rfl,
      Bool.true_and, Nat.and_one_is_mod, show ¬ (0 + 1 + 1 + 1 < 2) by decide, ↓reduceIte,
      show 0 + 1 + 1 + 1 - 2 = 1 from rfl]
    have : x / 4 % 4 / 2 % 2 = x / 8 % 2 := by omega
    simp [this]
  · have hlt : (x / 4 % 4) < 2 ^ (i + 2) :=
      lt_of_lt_of_le (by omega : x / 4 % 4 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem nat_mul2_and_6 (x : Nat) : (x * 2) &&& 6 = (x % 4) * 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h6 : (6 : Nat).testBit i = (decide (i = 1) || decide (i = 2)) := by
    rcases i with _ | _ | _ | i
    · decide
    · decide
    · decide
    · have hlt : (6 : Nat) < 2 ^ (i + 3) :=
        lt_of_lt_of_le (by decide : (6 : Nat) < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  have hL : (x * 2).testBit i = if i < 1 then false else x.testBit (i - 1) := by
    have : x * 2 = 2 ^ 1 * x + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  have hR : ((x % 4) * 2).testBit i = if i < 1 then false else (x % 4).testBit (i - 1) := by
    have : (x % 4) * 2 = 2 ^ 1 * (x % 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [h6, hL, hR]
  rcases i with _ | _ | _ | i
  · simp
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 0 = 1 from rfl, Nat.div_one,
      Nat.and_one_is_mod, show ¬ (0 + 1 < 1) by decide, ↓reduceIte, show 0 + 1 - 1 = 0 from rfl,
      Bool.true_or, Bool.and_true]
    have : x % 4 % 2 = x % 2 := by omega
    simp [this]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl,
      Nat.and_one_is_mod, show ¬ (0 + 1 + 1 < 1) by decide, ↓reduceIte, show 0 + 1 + 1 - 1 = 1 from rfl,
      Bool.or_true, Bool.and_true]
    have : x % 4 / 2 % 2 = x / 2 % 2 := by omega
    simp [this]
  · have hlt : x % 4 < 2 ^ (i + 2) :=
      lt_of_lt_of_le (by omega : x % 4 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem nat_or_disjoint (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hR : (b * 2 ^ k + a).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
    have : b * 2 ^ k + a = 2 ^ k * b + a := by ring
    rw [this, Nat.testBit_two_pow_mul_add _ ha]
  have hB : (b * 2 ^ k).testBit i = if i < k then false else b.testBit (i - k) := by
    have : b * 2 ^ k = 2 ^ k * b + 0 := by ring
    rw [this, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos k)]
    split_ifs <;> simp
  rw [hR, hB]
  by_cases hik : i < k
  · simp [hik]
  · simp only [hik, ↓reduceIte]
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ i)))
    simp [ha0]

private theorem nat_or_disjoint_symm (a b k : Nat) (ha : a < 2 ^ k) :
    (b * 2 ^ k) ||| a = b * 2 ^ k + a := by
  rw [Nat.or_comm]; exact nat_or_disjoint a b k ha

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem holdsIn_pbin_and_left {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x)
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : x = 1 := by
  unfold HoldsIn at h
  simp only [SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some] at h
  cases hb : b.evalVal env M with
  | none => simp [hb] at h
  | some vb =>
    rw [hb, Option.bind_some] at h
    cases vb with
    | int y =>
      simp only [fn2_evalVal_pbin, Fn2.eval, Option.map_some] at h
      split_ifs at h with hxy
      · simp only [Bool.and_eq_true, beq_iff_eq] at hxy; exact hxy.1
      · simp at h
    | num ty v =>
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
        PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set, PtxSem.Semantics.Thread.eval,
        PtxSem.Semantics.Thread.next, PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get,
        PtxSem.Semantics.upd, show (Val.num ty v == Val.int 1) = false from rfl] at h
    | pair lo hi =>
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
        PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set, PtxSem.Semantics.Thread.eval,
        PtxSem.Semantics.Thread.next, PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get,
        PtxSem.Semantics.upd, show (lo.pair hi == Val.int 1) = false from rfl] at h

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p3 : Param := params[3]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have hp3 : p3 ∈ (memSpec (𝕜 := 𝕜)).params :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  intro p hp
  rw [summary_params] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨"shape_s", _, 0, .int .w32 false, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"d", _, 0, .pointer (.float .fp32), p3, rfl, hp3, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_singleton] at hv
    subst hv
    refine ⟨rfl, ?_⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
      Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
    norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (sz.S : ℤ))
  hload_320 : MemRead.load L.param 320 .w64 = some (.int (paramInt L 320 .w64))
  hint_320  : MemRead.intAt? L.param 320 .w64 = some (paramInt L 320 .w64)
  hM        : sz.M = 512
  hN        : sz.N = 512
  hK        : sz.K = 512
  hgx       : L.nctaid.x = 16 * sz.S
  hS_lt     : sz.S < 2 ^ 27
  hma       : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
                ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.S * 512 ≤ 2 ^ 31 ∧
                ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb       : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
                mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧ sz.S * 512 ≤ 2 ^ 31 ∧
                ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hload0_all := hL.intParam_facts (off := 0) (w := .w32) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ := hload0_all
  have hload320_all := hL.intParam_facts (off := 320) (w := .w64) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hload320, hint320, _, _⟩ := hload320_all
  have hcx_lt := hL.2.2.1
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hS_in, hM_in, hN_in, hK_in, hG_in, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hS_in hM_in hN_in hK_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.S : ℤ) := by omega
  have hM_eq : sz.M = 512 := by omega
  have hN_eq : sz.N = 512 := by omega
  have hK_eq : sz.K = 512 := by omega
  have hgx_eq : L.nctaid.x = 16 * sz.S := by
    have hgx := hG_in.1
    rw [show Int.tdiv 639 128 = 4 by decide, show Int.tdiv 512 64 = 8 by decide,
        hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hS_lt : sz.S < 2 ^ 27 := by omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_bmn_bnk_mn_gemm_impl_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  have hma : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
      ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.S * 512 ≤ 2 ^ 31 ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
    intro hSpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [512, sz.S * 512] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hM_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have hdim1_le : sz.S * 512 ≤ 2 ^ 31 := (hmw.2.2 (sz.S * 512) (by rw [hdims]; simp)).2
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
      cases hs : ma.strides with
      | nil => simp [hs] at hslen
      | cons sa ss =>
        cases ss with
        | nil => exact ⟨sa, rfl, hsf sa (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hdim1_le, hsa⟩
  have hmb : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
      mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧ sz.S * 512 ≤ 2 ^ 31 ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
    intro hSpos
    have hv := hb_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [512, sz.S * 512] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hN_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    have hdim1_le : sz.S * 512 ≤ 2 ^ 31 := (hmw.2.2 (sz.S * 512) (by rw [hdims]; simp)).2
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
      cases hs : mb.strides with
      | nil => simp [hs] at hslen
      | cons sb ss =>
        cases ss with
        | nil => exact ⟨sb, rfl, hsf sb (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : mb.elem = .w16 := by
      change some Width.w16 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hdim1_le, hsb⟩
  rw [hp0_eq] at hload0
  exact ⟨hload0, hload320, hint320, hM_eq, hN_eq, hK_eq, hgx_eq, hS_lt, hma, hmb⟩

/-! ## 3. Symbolic Evaluation of Write & Read Terms -/

private theorem eval_write_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat}
    (hg : InGrid L summary.ntid cid t) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    let row0 : ℕ := (t / 32) * 16 + (cid.x / 4 % 4) * 128 + (t % 32) / 4
    let col0 : ℕ := (cid.x % 4) * 128 + (t % 4) * 2
    evalInt env M₀ t5 = some (row0 : ℤ) ∧
    evalInt env M₀ t15 = some ((paramInt L 320 .w64 + ((row0 * 512 + col0 : ℕ) : ℤ) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t40 = some ((paramInt L 320 .w64 + (((row0 + 8) * 512 + col0 : ℕ) : ℤ) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t16 = some (((cid.x % 4) * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t17 = some (((cid.x / 4 % 4) * 65536 : ℕ) : ℤ) ∧
    evalInt env M₀ t18 = some (((t % 32 / 4) * 512 : ℕ) : ℤ) ∧
    evalInt env M₀ t19 = some (((t % 4) * 2 : ℕ) : ℤ) ∧
    evalInt env M₀ t20 = some (((t / 32) * 8192 : ℕ) : ℤ) ∧
    evalInt env M₀ t21 = some ((row0 * 512 + col0 : ℕ) : ℤ) := by
  intro env row0 col0
  have ht_lt : t < 384 := summary_ntid ▸ hg.2.2.2
  have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
  have hS_lt := F.hS_lt
  have hcx_32 : cid.x < 2 ^ 31 := by omega
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := rfl
  have hp320_e : evalInt env M₀ (.var (.param 320 .w64)) = some (paramInt L 320 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_320]
  have ht0 : evalInt env M₀ t0 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t0]
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) htid_e, Option.some.injEq]; omega
  have ht1 : evalInt env M₀ t1 = some (((cid.x / 4 % 4) * 4 : ℕ) : ℤ) := by
    dsimp only [t1]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (12 : ℤ).toNat = 12 from rfl, nat_and_12]
  have ht2 : evalInt env M₀ t2 = some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t2]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht1, Option.some.injEq]; push_cast; omega
  have ht3 : evalInt env M₀ t3 = some ((t % 32 : ℕ) : ℤ) := by
    dsimp only [t3]
    rw [evalInt_rem_u32 htid_e (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t4]
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) ht3, Option.some.injEq]; omega
  have ht5 : evalInt env M₀ t5 = some (row0 : ℤ) := by
    dsimp only [t5]
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t0 (.const 4)) = some (((t / 32) * 16 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (4 : ℕ))) = _
      rw [evalInt_shl32 (by decide) ht0, Option.some.injEq]; push_cast; omega
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t0 (.const 4)) t2) =
        some (((t / 32) * 16 + (cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_add32 hshl ht2, Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 hadd1 ht4, Option.some.injEq]; dsimp [row0]; push_cast; omega
  have ht10 : evalInt env M₀ t10 = some ((row0 * 512 : ℕ) : ℤ) := by
    dsimp only [t10]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (9 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht5, Option.some.injEq]; dsimp [row0]; push_cast; omega
  have ht11 : evalInt env M₀ t11 = some (((t % 4) * 2 : ℕ) : ℤ) := by
    dsimp only [t11]
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t3 (.const 1)) = some (((t % 32) * 2 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (1 : ℕ))) = _
      rw [evalInt_shl32 (by decide) ht3, Option.some.injEq]; push_cast; omega
    rw [evalInt_and32_b hshl (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (6 : ℤ).toNat = 6 from rfl, nat_mul2_and_6]
    have hmod : (t % 32) % 4 = t % 4 := by omega
    rw [hmod]
  have ht12 : evalInt env M₀ t12 = some ((cid.x % 4 : ℕ) : ℤ) := by
    dsimp only [t12]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 from rfl, nat_and_3]
  have ht13 : evalInt env M₀ t13 = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t13]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht12, Option.some.injEq]; push_cast; omega
  have ht14 : evalInt env M₀ t14 = some (col0 : ℤ) := by
    dsimp only [t14]
    rw [evalInt_or32_b ht11 ht13 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    simp only [Int.toNat_natCast]
    have hdisj := nat_or_disjoint ((t % 4) * 2) (cid.x % 4) 7 (by omega)
    dsimp [col0]; exact_mod_cast hdisj
  have ht15 : evalInt env M₀ t15 = some ((paramInt L 320 .w64 + ((row0 * 512 + col0 : ℕ) : ℤ) * 4) % 2 ^ 64) := by
    dsimp only [t15]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t10 t14) = some ((row0 * 512 + col0 : ℕ) : ℤ) := by
      rw [evalInt_or32_b ht10 ht14 (by omega) (by dsimp [row0]; omega) (by omega) (by dsimp [col0]; omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hdisj := nat_or_disjoint_symm col0 row0 9 (by dsimp [col0]; omega)
      exact_mod_cast hdisj
    have hcvt : evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .or ⟨.b, .w32⟩) t10 t14)) =
        some ((row0 * 512 + col0 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u64 hor (by omega) (by dsimp [row0, col0]; omega)
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .or ⟨.b, .w32⟩) t10 t14)) (.const 2)) =
        some (((row0 * 512 + col0 : ℕ) : ℤ) * 4) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const (2 : ℕ))) = _
      rw [evalInt_shl64 (by decide) hcvt, Option.some.injEq]; dsimp [row0, col0]; push_cast; omega
    exact evalInt_add64 hp320_e hshl
  have ht40 : evalInt env M₀ t40 = some ((paramInt L 320 .w64 + (((row0 + 8) * 512 + col0 : ℕ) : ℤ) * 4) % 2 ^ 64) := by
    dsimp only [t40]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4096)) = some (((row0 + 8) * 512 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht10 (evalInt_const env M₀ 4096), Option.some.injEq]; dsimp [row0]; push_cast; omega
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4096)) t14) =
        some (((row0 + 8) * 512 + col0 : ℕ) : ℤ) := by
      rw [evalInt_or32_b hadd ht14 (by omega) (by dsimp [row0]; omega) (by omega) (by dsimp [col0]; omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hdisj := nat_or_disjoint_symm col0 (row0 + 8) 9 (by dsimp [col0]; omega)
      exact_mod_cast hdisj
    have hcvt : evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4096)) t14)) =
        some (((row0 + 8) * 512 + col0 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u64 hor (by omega) (by dsimp [row0, col0]; omega)
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4096)) t14)) (.const 2)) =
        some ((((row0 + 8) * 512 + col0 : ℕ) : ℤ) * 4) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const (2 : ℕ))) = _
      rw [evalInt_shl64 (by decide) hcvt, Option.some.injEq]; dsimp [row0, col0]; push_cast; omega
    exact evalInt_add64 hp320_e hshl
  have ht16 : evalInt env M₀ t16 = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t16]
    have hc := evalInt_cvt_u32_u64 ht12 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
  have ht17 : evalInt env M₀ t17 = some (((cid.x / 4 % 4) * 65536 : ℕ) : ℤ) := by
    dsimp only [t17]
    have hc := evalInt_cvt_u32_u64 ht1 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 16384), Option.some.injEq]; push_cast; omega
  have ht18 : evalInt env M₀ t18 = some (((t % 32 / 4) * 512 : ℕ) : ℤ) := by
    dsimp only [t18]
    have hc := evalInt_cvt_u32_u64 ht4 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 512), Option.some.injEq]; push_cast; omega
  have ht19 : evalInt env M₀ t19 = some (((t % 4) * 2 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht11 (by omega) (by omega)
  have ht20 : evalInt env M₀ t20 = some (((t / 32) * 8192 : ℕ) : ℤ) := by
    dsimp only [t20]
    have hc := evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 8192), Option.some.injEq]; push_cast; omega
  have ht21 : evalInt env M₀ t21 = some ((row0 * 512 + col0 : ℕ) : ℤ) := by
    dsimp only [t21]
    have h1 := evalInt_add64 (bas := .s) ht16 ht17
    have h2 := evalInt_add64 (bas := .s) h1 ht18
    have h3 := evalInt_add64 (bas := .s) h2 ht19
    rw [evalInt_add64 (bas := .s) h3 ht20, Option.some.injEq]
    dsimp [row0, col0]; push_cast; omega
  exact ⟨ht5, ht15, ht40, ht16, ht17, ht18, ht19, ht20, ht21⟩

private theorem eval_matchAddrWithBase {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base a : SymTerm} {p320 : ℤ} {lin0 c : Nat}
    (hbase : evalInt env M₀ base = some ((p320 + (lin0 : ℤ) * 4) % 2 ^ 64))
    (hm : matchAddrWithBase base a = some c) :
    evalInt env M₀ a = some ((p320 + ((lin0 + c : ℕ) : ℤ) * 4) % 2 ^ 64) := by
  unfold matchAddrWithBase at hm
  split at hm
  · rename_i heq
    have := symEq_eq heq; subst this
    injection hm with hc; subst hc; simpa using hbase
  · split at hm
    · rename_i p
      split at hm
      · rename_i hp
        have := symEq_eq hp; subst this
        injection hm with hc; subst hc
        rw [evalInt_add64 (bas := .b) hbase (evalInt_const env M₀ 4), Option.some.injEq]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
      · split at hm
        · rename_i q c' _
          split at hm
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hq, hc0⟩, hc4⟩, hcle⟩ := hcond
            have := symEq_eq hq; subst this
            injection hm with hc; subst hc
            have hinner := evalInt_add64 (bas := .s) hbase (evalInt_const env M₀ c')
            rw [evalInt_add64 (bas := .b) hinner (evalInt_const env M₀ 4), Option.some.injEq]
            have hmod : ∀ x y : ℤ, (x % 2 ^ 64 + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
              rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
            rw [hmod, add_assoc, hmod]; congr 1; push_cast; omega
          · cases hm
        · cases hm
    · rename_i q c' _
      split at hm
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hq, hc0⟩, hc4⟩, hcle⟩ := hcond
        have := symEq_eq hq; subst this
        injection hm with hc; subst hc
        rw [evalInt_add64 (bas := .s) hbase (evalInt_const env M₀ c'), Option.some.injEq]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        congr 1; push_cast; omega
      · cases hm
    · cases hm

private theorem eval_matchLinTerm {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {e : SymTerm} {v16 v17 v18 v19 v20 off : Nat}
    (h16 : evalInt env M₀ t16 = some (v16 : ℤ))
    (h17 : evalInt env M₀ t17 = some (v17 : ℤ))
    (h18 : evalInt env M₀ t18 = some (v18 : ℤ))
    (h19 : evalInt env M₀ t19 = some (v19 : ℤ))
    (h20 : evalInt env M₀ t20 = some (v20 : ℤ))
    (h21 : evalInt env M₀ t21 = some ((v16 + v17 + v18 + v19 + v20 : ℕ) : ℤ))
    (hbound : v16 + v17 + v18 + v19 + v20 + off < 2 ^ 63)
    (hm : matchLinTerm e = some off) :
    evalInt env M₀ e = some ((v16 + v17 + v18 + v19 + v20 + off : ℕ) : ℤ) := by
  unfold matchLinTerm at hm
  split at hm
  · rename_i heq
    have := symEq_eq heq; subst this
    injection hm with ho; subst ho; simpa using h21
  · split at hm
    · rename_i k a16 a17 a18 a19 a20 _
      split at hm
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨⟨hk0, ha16⟩, ha17⟩, ha18⟩, ha19⟩, ha20⟩ := hcond
        have := symEq_eq ha16; subst this
        have := symEq_eq ha17; subst this
        have := symEq_eq ha18; subst this
        have := symEq_eq ha19; subst this
        have := symEq_eq ha20; subst this
        injection hm with ho; subst ho
        have s1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ k) h16
        have s2 := evalInt_add64 (bas := .s) s1 h17
        have s3 := evalInt_add64 (bas := .s) s2 h18
        have s4 := evalInt_add64 (bas := .s) s3 h19
        rw [evalInt_add64 (bas := .s) s4 h20, Option.some.injEq]
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        have hmod : ∀ x y : ℤ, (x % 2 ^ 64 + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        rw [hmod, add_assoc, hmod, add_assoc, hmod, add_assoc, hmod]
        omega
      · cases hm
    · cases hm

/-! ## 4. Main Structural Theorems (`cuts_hold`, `writes_land`, `one_writer`, `output_places`, `elements_written`) -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_cutLines] at hcl; cases hcl

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw cid t hg
  have F := extract_pre_facts hL hT hSp hpre
  have hstd : isStdWrite w = true := List.all_eq_true.mp summary_all_writes_std w hw
  unfold isStdWrite at hstd
  split at hstd
  · rename_i gRow gOther lin lin' hgd_eq hidx_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hstd
    obtain ⟨⟨⟨⟨⟨⟨⟨hbytes, hspan⟩, hview⟩, hloop⟩, hboxE⟩, hatom⟩, hlin_eq⟩, hbranch⟩ := hstd
    have := symEq_eq hlin_eq; subst this
    rw [hloop]
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    rw [hboxE] at hbox
    cases hbox
    rw [hboxE]
    rw [hboxE] at hgd
    set env := cutIterBoxEnv cuts L cid t none 0 none 0
    rw [hgd_eq] at hgd
    obtain ⟨ht5, ht15, ht40, ht16, ht17, ht18, ht19, ht20, ht21⟩ := eval_write_base (cuts := cuts) F hg
    set row0 : ℕ := (t / 32) * 16 + (cid.x / 4 % 4) * 128 + (t % 32) / 4
    set col0 : ℕ := (cid.x % 4) * 128 + (t % 4) * 2
    have ht_lt : t < 384 := summary_ntid ▸ hg.2.2.2
    have hrow0_lt : row0 < 568 := by dsimp [row0]; omega
    have hcol0_lt : col0 ≤ 390 := by dsimp [col0]; omega
    have hsum_eq : (cid.x % 4) * 128 + (cid.x / 4 % 4) * 65536 + (t % 32 / 4) * 512 + (t % 4) * 2 + (t / 32) * 8192 =
        row0 * 512 + col0 := by dsimp [row0, col0]; omega
    have ht21' : evalInt env M₀ t21 =
        some (((cid.x % 4) * 128 + (cid.x / 4 % 4) * 65536 + (t % 32 / 4) * 512 + (t % 4) * 2 + (t / 32) * 8192 : ℕ) : ℤ) := by
      rw [hsum_eq]; exact ht21
    have hcases : ∃ (rowShift colOff : ℕ),
        (rowShift = 0 ∨ rowShift = 8) ∧
        row0 + rowShift < 512 ∧
        colOff ≤ 121 ∧
        evalInt env M₀ w.addr = some ((paramInt L 320 .w64 + (((row0 + rowShift) * 512 + (col0 + colOff) : ℕ) : ℤ) * 4) % 2 ^ 64) ∧
        evalInt env M₀ lin = some (((row0 + rowShift) * 512 + (col0 + colOff) : ℕ) : ℤ) := by
      split at hbranch
      · rename_i h6
        have := symEq_eq h6; subst this
        have hgt := evalInt_setp_u (c := .gt) (w := .w32) ht5 (evalInt_const env M₀ 511)
        have hnot := evalInt_pnot hgt
        have h1 := holdsIn_pbin_and_left hnot hgd
        have hrow_lt : row0 < 512 := by
          simp only [Cmp.eval, decide_eq_true_eq] at h1
          split_ifs at h1 <;> omega
        cases hmA : matchAddrWithBase t15 w.addr with
        | none => simp [hmA] at hbranch
        | some c =>
          cases hmL : matchLinTerm lin with
          | none => simp [hmA, hmL] at hbranch
          | some off =>
            simp only [hmA, hmL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
            obtain ⟨hc_le, hoff_eq⟩ := hbranch
            subst hoff_eq
            have haddr := eval_matchAddrWithBase ht15 hmA
            have hlin := eval_matchLinTerm ht16 ht17 ht18 ht19 ht20 ht21' (by omega) hmL
            rw [hsum_eq] at hlin
            refine ⟨0, off, Or.inl rfl, by omega, hc_le, ?_, ?_⟩
            · rw [haddr, Option.some.injEq]; congr 1; push_cast; ring
            · rw [hlin, Option.some.injEq]; omega
      · split at hbranch
        · rename_i h38
          have := symEq_eq h38; subst this
          have hadd8 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t5 (.const 8)) = some ((row0 + 8 : ℕ) : ℤ) := by
            rw [evalInt_add32 ht5 (evalInt_const env M₀ 8), Option.some.injEq]; push_cast; omega
          have hgt := evalInt_setp_u (c := .gt) (w := .w32) hadd8 (evalInt_const env M₀ 511)
          have hnot := evalInt_pnot hgt
          have h1 := holdsIn_pbin_and_left hnot hgd
          have hrow_lt : row0 + 8 < 512 := by
            simp only [Cmp.eval, decide_eq_true_eq] at h1
            split_ifs at h1 <;> omega
          cases hmA : matchAddrWithBase t40 w.addr with
          | none => simp [hmA] at hbranch
          | some c =>
            cases hmL : matchLinTerm lin with
            | none => simp [hmA, hmL] at hbranch
            | some off =>
              simp only [hmA, hmL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
              obtain ⟨hc_le, hoff_eq⟩ := hbranch
              subst hoff_eq
              have haddr := eval_matchAddrWithBase ht40 hmA
              have hlin := eval_matchLinTerm ht16 ht17 ht18 ht19 ht20 ht21' (by omega) hmL
              rw [hsum_eq] at hlin
              refine ⟨8, c, Or.inr rfl, by omega, hc_le, ?_, ?_⟩
              · rw [haddr, Option.some.injEq]; congr 1; push_cast; ring
              · rw [hlin, Option.some.injEq]; omega
        · cases hbranch
    obtain ⟨rowShift, colOff, _, hrow_lt, hcol_le, haddr, hlin⟩ := hcases
    have hcol_lt : col0 + colOff < 512 := by omega
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) lin (.const 512)) = some ((row0 + rowShift : ℕ) : ℤ) := by
      rw [evalInt_div_s64 hlin (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      omega
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) lin (.const 512)) = some ((col0 + colOff : ℕ) : ℤ) := by
      rw [evalInt_rem_s64 hlin (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      omega
    dsimp only [MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have helem_idx : w.elem.indicesAt env M₀ = some [((row0 + rowShift : ℕ) : ℤ), ((col0 + colOff : ℕ) : ℤ)] := by
      dsimp only [ViewElem.indicesAt]; rw [hidx_eq]; simp [hdiv, hrem]
    rw [hview, hbytes, hspan]
    refine ⟨_, rfl, _, rfl, [((row0 + rowShift : ℕ) : ℤ), ((col0 + colOff : ℕ) : ℤ)], helem_idx, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hM := F.hM; have hN := F.hN
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨em, en, ⟨⟩⟩
    change [((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hem, hen⟩ := he
    refine ⟨paramInt L 320 .w64 + (((row0 + rowShift) * 512 + (col0 + colOff) : ℕ) : ℤ) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at,
      F.hint_320, hem, hen]
    push_cast; ring
  · cases hstd

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  have hland := (writes_land L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw cid t hg).2 iter hit box hbox hgd layout hlay
  obtain ⟨v, hv, _, _, idx', hidx', _, _, hsp0, _, hcase⟩ := hland
  rw [ho] at hv; injection hv with hvo; subst hvo
  rw [hidx] at hidx'; injection hidx' with hi; subst hi
  rcases hcase with hin | ⟨hbuf, _⟩
  · exact ⟨0, hsp0, (hin 0 hsp0).1⟩
  · exfalso
    dsimp only [MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hw_std := List.all_eq_true.mp summary_all_writes_std w hw
    have hw_v : w.elem.view = 0 := by unfold isStdWrite at hw_std; split at hw_std <;> simp_all
    rw [hw_v] at ho; injection ho with ho_eq; subst ho_eq
    simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.TensorLayout.of, memSpec, MemSpec.of, binding] at hbuf

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _
  have hw1 := List.all_eq_true.mp summary_all_writes_std _ (List.getElem_mem h₁)
  have hw2 := List.all_eq_true.mp summary_all_writes_std _ (List.getElem_mem h₂)
  have hsp1 : (summary.writes[n₁]'h₁).span = 1 := by unfold isStdWrite at hw1; split at hw1 <;> simp_all
  have hsp2 : (summary.writes[n₂]'h₂).span = 1 := by unfold isStdWrite at hw2; split at hw2 <;> simp_all
  have hb1 : (summary.writes[n₁]'h₁).bytes = 4 := by unfold isStdWrite at hw1; split at hw1 <;> simp_all
  have hb2 : (summary.writes[n₂]'h₂).bytes = 4 := by unfold isStdWrite at hw2; split at hw2 <;> simp_all
  exact StructuralSummary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary hsp1 hsp2 (by rw [hb1, hb2])

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem elements_written : summary.BoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  cases k with
  | zero => exact Bool.noConfusion (summary_isAtomic_0.symm.trans hk)
  | succ k' =>
    dsimp only [MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases hview

/-! ## 5. TMA Input Reads (`read_events_land`: 16 unrolled TMA loads of `a` and `b`) -/

private theorem eval_read_ab {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box k0 : Nat}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 8192)
    (hk0 : k0 ≤ 448) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let sIdx : ℕ := cid.x / 16
    let mIdx : ℕ := (cid.x / 4 % 4) * 128 + box / 64
    let nIdx : ℕ := (cid.x % 4) * 128 + box / 64
    let kIdx : ℕ := k0 + box % 64
    evalInt env M₀ t1007 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t1014 = some (sIdx : ℤ) ∧
    evalInt env M₀ t1015 = some (mIdx : ℤ) ∧
    evalInt env M₀ t1016 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t1020 = some (sIdx : ℤ) ∧
    evalInt env M₀ t1021 = some (nIdx : ℤ) ∧
    evalInt env M₀ (kAddrTerm k0) = some (((kIdx : ℤ) * 2)) ∧
    evalInt env M₀ (kIdxTerm k0) = some (kIdx : ℤ) := by
  intro env sIdx mIdx nIdx kIdx
  have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
  have hS_pos : 0 < sz.S := by omega
  have hS_lt := F.hS_lt
  obtain ⟨_, _, _, _, _, _, hS512, _⟩ := F.hma hS_pos
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := rfl
  have ht1 : evalInt env M₀ t1 = some (((cid.x / 4 % 4) * 4 : ℕ) : ℤ) := by
    dsimp only [t1]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (12 : ℤ).toNat = 12 from rfl, nat_and_12]
  have ht2 : evalInt env M₀ t2 = some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t2]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht1, Option.some.injEq]; push_cast; omega
  have ht12 : evalInt env M₀ t12 = some ((cid.x % 4 : ℕ) : ℤ) := by
    dsimp only [t12]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 from rfl, nat_and_3]
  have ht13 : evalInt env M₀ t13 = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t13]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht12, Option.some.injEq]; push_cast; omega
  have ht1001 : evalInt env M₀ t1001 = some (sIdx : ℤ) := by
    dsimp only [t1001]
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (4 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hcx_e, Option.some.injEq]; dsimp [sIdx]; omega
  have ht1003 : evalInt env M₀ t1003 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t1003]
    rw [evalInt_rem_u32 hbox_e (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht1005 : evalInt env M₀ t1005 = some ((sIdx * 512 : ℕ) : ℤ) := by
    dsimp only [t1005]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (9 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht1001, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    push_cast; omega
  have ht1006 : evalInt env M₀ t1006 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t1006]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) = some ((box / 64 : ℕ) : ℤ) := by
      rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide), Option.some.injEq]; omega
    rw [evalInt_rem_u32 hd (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht1007 : evalInt env M₀ t1007 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) := by
    dsimp only [t1007]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t1005 t2) = some ((sIdx * 512 + (cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_or32_b ht1005 ht2 (by omega) (by dsimp [sIdx]; omega) (by omega) (by omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hdisj := nat_or_disjoint_symm ((cid.x / 4 % 4) * 128) sIdx 9 (by omega)
      exact_mod_cast hdisj
    rw [evalInt_add32 hor ht1006, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    dsimp [mIdx]; push_cast; omega
  have ht1016 : evalInt env M₀ t1016 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) := by
    dsimp only [t1016]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t1005 t13) = some ((sIdx * 512 + (cid.x % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_or32_b ht1005 ht13 (by omega) (by dsimp [sIdx]; omega) (by omega) (by omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hdisj := nat_or_disjoint_symm ((cid.x % 4) * 128) sIdx 9 (by omega)
      exact_mod_cast hdisj
    rw [evalInt_add32 hor ht1006, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    dsimp [nIdx]; push_cast; omega
  have ht1009 : evalInt env M₀ t1009 = some ((box % 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht1003 (by omega) (by omega)
  have ht1012 : evalInt env M₀ t1012 = some ((box / 64 + sIdx * 512 : ℕ) : ℤ) := by
    dsimp only [t1012]
    have hc1 := evalInt_cvt_s32_s64_of_lt ht1006 (by omega) (by omega)
    have hc2 := evalInt_cvt_s32_s64_of_lt ht1001 (by omega) (by dsimp [sIdx]; omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t1001) (.const 512)) =
        some ((sIdx * 512 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc2 (evalInt_const env M₀ 512), Option.some.injEq]
      have : sIdx < sz.S := by dsimp [sIdx]; omega
      push_cast; omega
    rw [evalInt_add64 hc1 hm, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    push_cast; omega
  have ht1013 : evalInt env M₀ t1013 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) := by
    dsimp only [t1013]
    have hc := evalInt_cvt_s32_s64_of_lt ht1 (by omega) (by omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t1) (.const 32)) =
        some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc (evalInt_const env M₀ 32), Option.some.injEq]; push_cast; omega
    rw [evalInt_add64 ht1012 hm, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    dsimp [mIdx]; push_cast; omega
  have ht1014 : evalInt env M₀ t1014 = some (sIdx : ℤ) := by
    dsimp only [t1014]
    rw [evalInt_div_s64 ht1013 (by omega) (by dsimp [sIdx, mIdx]; omega) (by decide) (by decide), Option.some.injEq]
    dsimp [mIdx]; omega
  have ht1015 : evalInt env M₀ t1015 = some (mIdx : ℤ) := by
    dsimp only [t1015]
    rw [evalInt_rem_s64 ht1013 (by omega) (by dsimp [sIdx, mIdx]; omega) (by decide) (by decide), Option.some.injEq]
    dsimp [mIdx]; omega
  have ht1019 : evalInt env M₀ t1019 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) := by
    dsimp only [t1019]
    have hc := evalInt_cvt_s32_s64_of_lt ht12 (by omega) (by omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t12) (.const 128)) =
        some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
    rw [evalInt_add64 ht1012 hm, Option.some.injEq]
    have : sIdx < sz.S := by dsimp [sIdx]; omega
    dsimp [nIdx]; push_cast; omega
  have ht1020 : evalInt env M₀ t1020 = some (sIdx : ℤ) := by
    dsimp only [t1020]
    rw [evalInt_div_s64 ht1019 (by omega) (by dsimp [sIdx, nIdx]; omega) (by decide) (by decide), Option.some.injEq]
    dsimp [nIdx]; omega
  have ht1021 : evalInt env M₀ t1021 = some (nIdx : ℤ) := by
    dsimp only [t1021]
    rw [evalInt_rem_s64 ht1019 (by omega) (by dsimp [sIdx, nIdx]; omega) (by decide) (by decide), Option.some.injEq]
    dsimp [nIdx]; omega
  have hkAddr : evalInt env M₀ (kAddrTerm k0) = some ((kIdx : ℤ) * 2) := by
    unfold kAddrTerm
    split_ifs with hk0_z
    · rw [beq_iff_eq] at hk0_z; subst hk0_z
      dsimp only [t1010]
      rw [evalInt_mulLo64 ht1009 (evalInt_const env M₀ 2), Option.some.injEq]; dsimp [kIdx]; omega
    · have hk32 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.const k0) t1003) = some (kIdx : ℤ) := by
        rw [evalInt_add32 (evalInt_const env M₀ k0) ht1003, Option.some.injEq]; dsimp [kIdx]; push_cast; omega
      have hkc := evalInt_cvt_s32_s64_of_lt hk32 (by omega) (by dsimp [kIdx]; omega)
      rw [evalInt_mulLo64 hkc (evalInt_const env M₀ 2), Option.some.injEq]; dsimp [kIdx]; omega
  have hkIdx : evalInt env M₀ (kIdxTerm k0) = some (kIdx : ℤ) := by
    unfold kIdxTerm
    split_ifs with hk0_z
    · rw [beq_iff_eq] at hk0_z; subst hk0_z; dsimp [kIdx]; simpa using ht1009
    · rw [evalInt_add64 (evalInt_const env M₀ k0) ht1009, Option.some.injEq]; dsimp [kIdx]; push_cast; omega
  exact ⟨ht1007, ht1014, ht1015, ht1016, ht1020, ht1021, hkAddr, hkIdx⟩

private theorem read_ab_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {cid : Dim3} {t box k0 off rowIdx : Nat} {rowTerm : SymTerm}
    {m : TensorMap} {sm : Nat}
    (hm : L.tmaps off = some m) (hsm : m.strides = [sm]) (hsm_lt : sm < 2 ^ 40) (hbase : m.base < 2 ^ 64)
    (hrow_lt : rowIdx < 2 ^ 31)
    (hrow_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ rowTerm = some (rowIdx : ℤ))
    (hk_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ (kAddrTerm k0) = some (((k0 + box % 64 : ℕ) : ℤ) * 2)) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    evalInt env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase off)) (kAddrTerm k0))
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) rowTerm)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const 2)) (.const 2))))
      = some (((m.base : ℤ) + ((rowIdx : ℤ) * (sm / 2 : ℕ) + (k0 + box % 64 : ℕ)) * 2) % 2 ^ 64) := by
  intro env
  have hbase_e : evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hm]
  have hstr_e : evalInt env M₀ (.var (.tmapStride off 1)) = some (sm : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hm, hsm]
  have hb1 := evalInt_add64 (bas := .u) hbase_e hk_eval
  have hrow64 := evalInt_cvt_s32_s64_of_lt hrow_eval (by omega) (by omega)
  have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const 2)) = some ((sm / 2 : ℕ) : ℤ) := by
    rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
  have hsm2 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const 2)) (.const 2)) =
      some (((sm / 2 : ℕ) : ℤ) * 2) := by
    rw [evalInt_mulLo64 hsd (evalInt_const env M₀ 2), Option.some.injEq]; omega
  have hrm := evalInt_mulLo64 (bas := .u) hrow64 hsm2
  rw [evalInt_add64 hb1 hrm, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

theorem read_events_land : summary.BoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr
  have F := extract_pre_facts hL hT hSp hpre
  have hstd : isStdRead r = true := List.all_eq_true.mp summary_all_reads_std r hr
  unfold isStdRead at hstd
  rw [List.any_eq_true] at hstd
  obtain ⟨k0, hk0_mem, hk0_ok⟩ := hstd
  have hk0_le : k0 ≤ 448 := by
    simp only [kStages, List.mem_cons, List.not_mem_nil, or_false] at hk0_mem
    rcases hk0_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [Bool.or_eq_true] at hk0_ok
  rcases hk0_ok with hA | hB
  · -- Input view 0: tensor_map_a
    unfold isStdReadFor at hA
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      List.isEmpty_iff] at hA
    obtain ⟨⟨⟨⟨⟨hbytes, hloop⟩, hboxE⟩, hcells⟩, haddr_eq⟩, hlift⟩ := hA
    have haddr_eq' := symEq_eq haddr_eq
    cases hlift_eq : r.lift with
    | memory => simp [hlift_eq] at hlift
    | unlifted _ => simp [hlift_eq] at hlift
    | elems elem sp =>
      rw [hlift_eq] at hlift
      cases sp with
      | zero => simp at hlift
      | succ sp' =>
        cases sp' with
        | succ _ => simp at hlift
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hlift
          obtain ⟨hview, hidx_eq⟩ := hlift
          have hidx_eq' := symListEq_eq hidx_eq
          unfold StructuralSummary.BoxReadEventLands
          rw [hloop, hboxE, hlift_eq]
          dsimp only
          intro cid t hg
          rw [hbytes, haddr_eq']
          have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
          have hS_pos : 0 < sz.S := by omega
          refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
          cases hit
          dsimp only [InBox] at hbox
          obtain ⟨ht1007, ht1014, ht1015, _, _, _, hkAddr, hkIdx⟩ := eval_read_ab (cuts := cuts) F hg hbox hk0_le
          obtain ⟨ma, hma, _, _, _, hbase, hS512, sa, hsa, _, hsa_lt⟩ := F.hma hS_pos
          have hrow_s32 : cid.x / 16 * 512 + ((cid.x / 4 % 4) * 128 + box / 64) < 2 ^ 31 := by
            have : cid.x / 16 < sz.S := by omega
            omega
          have haddr := read_ab_addr (cuts := cuts) (off := 64) hma hsa hsa_lt hbase hrow_s32 ht1007 hkAddr
          dsimp only [MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec] at hlay
          injection hlay with hlay_eq; subst hlay_eq
          have helem_idx : elem.indicesAt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ =
              some [((cid.x / 16 : ℕ) : ℤ), (((cid.x / 4 % 4) * 128 + box / 64 : ℕ) : ℤ), ((k0 + box % 64 : ℕ) : ℤ)] := by
            dsimp only [ViewElem.indicesAt]; rw [hidx_eq']; simp [ht1014, ht1015, hkIdx]
          rw [hview]
          refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
          have hM := F.hM; have hK := F.hK
          refine ⟨Or.inr ?_, ?_⟩
          · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
          · intro e he
            rcases e with ⟨es, em, ek, ⟨⟩⟩
            change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
            simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
            obtain ⟨hes, hem, hek⟩ := he
            refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
            dsimp only [memSpec, MemSpec.of]
            have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
                some (.tensorMap "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hma, hsa, hes, hem, hek]
            push_cast; ring
  · -- Input view 1: tensor_map_b
    unfold isStdReadFor at hB
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at hB
    obtain ⟨⟨⟨⟨⟨hbytes, hloop⟩, hboxE⟩, hcells⟩, haddr_eq⟩, hlift⟩ := hB
    have haddr_eq' := symEq_eq haddr_eq
    cases hlift_eq : r.lift with
    | memory => simp [hlift_eq] at hlift
    | unlifted _ => simp [hlift_eq] at hlift
    | elems elem sp =>
      rw [hlift_eq] at hlift
      cases sp with
      | zero => simp at hlift
      | succ sp' =>
        cases sp' with
        | succ _ => simp at hlift
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hlift
          obtain ⟨hview, hidx_eq⟩ := hlift
          have hidx_eq' := symListEq_eq hidx_eq
          unfold StructuralSummary.BoxReadEventLands
          rw [hloop, hboxE, hlift_eq]
          dsimp only
          intro cid t hg
          rw [hbytes, haddr_eq']
          have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
          have hS_pos : 0 < sz.S := by omega
          refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
          cases hit
          dsimp only [InBox] at hbox
          obtain ⟨_, _, _, ht1016, ht1020, ht1021, hkAddr, hkIdx⟩ := eval_read_ab (cuts := cuts) F hg hbox hk0_le
          obtain ⟨mb, hmb, _, _, _, hbase, hS512, sb, hsb, _, hsb_lt⟩ := F.hmb hS_pos
          have hrow_s32 : cid.x / 16 * 512 + ((cid.x % 4) * 128 + box / 64) < 2 ^ 31 := by
            have : cid.x / 16 < sz.S := by omega
            omega
          have haddr := read_ab_addr (cuts := cuts) (off := 192) hmb hsb hsb_lt hbase hrow_s32 ht1016 hkAddr
          dsimp only [MemSpec.of, memSpec, sm90_bmn_bnk_mn_gemm_impl_spec] at hlay
          injection hlay with hlay_eq; subst hlay_eq
          have helem_idx : elem.indicesAt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ =
              some [((cid.x / 16 : ℕ) : ℤ), (((cid.x % 4) * 128 + box / 64 : ℕ) : ℤ), ((k0 + box % 64 : ℕ) : ℤ)] := by
            dsimp only [ViewElem.indicesAt]; rw [hidx_eq']; simp [ht1020, ht1021, hkIdx]
          rw [hview]
          refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
          have hN := F.hN; have hK := F.hK
          refine ⟨Or.inr ?_, ?_⟩
          · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
          · intro e he
            rcases e with ⟨es, en, ek, ⟨⟩⟩
            change [((es : ℕ) : ℤ), ((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
            simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
            obtain ⟨hes, hen, hek⟩ := he
            refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
            dsimp only [memSpec, MemSpec.of]
            have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
                some (.tensorMap "_ZN9deep_gemm25sm90_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj4ELj128ELj256EEEvj14CUtensorMap_stS1_Pf_param_2" 0 (.stride 0 2) (.int .w64 true)) := rfl
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmb, hsb, hes, hen, hek]
            push_cast; ring

/-! ## 6. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.BoxAllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.BoxAllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
    view_forms output_places cuts_hold writes_land read_events_land one_writer elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Structural
