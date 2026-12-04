import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_bf16_gemm_impl` (`a3e3a5db20`, Normal bf16-output persistent TMA GEMM). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
  (sm90_bf16_gemm_impl_spec)
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types (GemmType)

namespace DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Structural Recognizers -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 5)
private def t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t1))
private def t3 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 132) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t3) (SymTerm.const 255)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.const 5)) (SymTerm.const 134217720)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t5)) (SymTerm.const 8)
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t4) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t7) (SymTerm.const 7)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64))
private def t9b : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64))
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t4) (t6)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (t5)) (SymTerm.const 7)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 128))
private def t12 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t9)
private def t12b : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t9b)
private def t13 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t11)
private def t14 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 132) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t1)) (t14)) (SymTerm.const 131)) (SymTerm.const 132))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.const 1)
private def t17 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 132) (t15))) (SymTerm.const 4294967295)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 512)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 128)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t7) (t6))) (t5)) (SymTerm.const 7)) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t27) (SymTerm.var (Var.tmapDim 64 1)))
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t27)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t31 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t26)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t5)) (SymTerm.const 128))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t10)) (SymTerm.const 128))
private def t33 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t23)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 1))) (SymTerm.const 512)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (t26)
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.var (Var.tmapDim 192 1)))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t7)) (SymTerm.const 128))
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 256) (t22)

private def writeCol32 (c0 : Nat) : SymTerm := if c0 == 0 then t9 else t9b
private def writeCol64 (c0 : Nat) : SymTerm := if c0 == 0 then t12 else t12b

private def writeGuard (c0 : Nat) : SymTerm :=
  SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
    (SymTerm.app2 (Fn2.pbin (PBin.and))
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (writeCol32 c0) (SymTerm.const 0))
        (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (writeCol32 c0) (SymTerm.var (Var.tmapDim 320 0))))
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 0))
        (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.var (Var.tmapDim 320 1)))))

private def writeAddr (c0 : Nat) : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
    (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.var (Var.tmapBase 320))
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (writeCol64 c0) (SymTerm.const 2)))
    (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t13)
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 2))
        (SymTerm.const 2)))

private def write0Loop : LoopSummary :=
  { depth := 0, trips := t16, tripsHold := t17, site := 379, entry := t2 }

private def readLoop : LoopSummary :=
  { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 106, entry := SymTerm.const 1, outers := [(93, t16, t17)] }

private def loopEq (l₁ l₂ : LoopSummary) : Bool :=
  l₁.depth == l₂.depth && symTermStructEq l₁.trips l₂.trips &&
  symTermStructEq l₁.tripsHold l₂.tripsHold && l₁.site == l₂.site &&
  symTermStructEq l₁.entry l₂.entry &&
  listEqBy (fun a b => a.1 == b.1 && symTermStructEq a.2.1 b.2.1 && symTermStructEq a.2.2 b.2.2) l₁.outers l₂.outers

private theorem loopEq_eq {l₁ l₂ : LoopSummary} (h : loopEq l₁ l₂ = true) : l₁ = l₂ := by
  cases l₁; cases l₂
  simp only [loopEq, Bool.and_eq_true, beq_iff_eq, symTermStructEq_iff] at h
  obtain ⟨⟨⟨⟨⟨hd, ht⟩, hth⟩, hs⟩, he⟩, ho⟩ := h
  have ho' : _ = _ := eq_of_listEqBy (fun a b hab => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [Bool.and_eq_true, beq_iff_eq, symTermStructEq_iff] at hab
    rw [hab.1.1, hab.1.2, hab.2]) ho
  subst hd ht hth hs he ho'; rfl

private def isStdWriteFor (c0 : Nat) (w : WriteEventSummary) : Bool :=
  w.bytes == 2 && w.span == 1 && w.elem.view == 0 && w.boxElems == some 8192 && !w.atomic &&
  symTermStructEq w.guard (writeGuard c0) && symTermStructEq w.addr (writeAddr c0) &&
  listEqBy symTermStructEq w.elem.indices [SymTerm.const 0, t13, writeCol64 c0] &&
  match w.loop with
  | some l => loopEq l write0Loop
  | none => false

private def isStdWrite (w : WriteEventSummary) : Bool :=
  isStdWriteFor 0 w || isStdWriteFor 64 w

private def kTerm32 (k0 : Nat) : SymTerm :=
  if k0 == 0 then
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t22) (t23)
  else if k0 < 256 then
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t22) (SymTerm.const k0)) (t23)
  else if k0 == 256 then
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t52) (t23)
  else
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t52) (SymTerm.const (k0 - 256))) (t23)

private def kTerm64 (k0 : Nat) : SymTerm :=
  if k0 == 0 then
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (t34)
  else
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const k0) (t33)) (t34)

private def isStdReadFor (viewIdx : Nat) (k0 : Nat) (r : ReadEventSummary) : Bool :=
  let baseOff := if viewIdx == 0 then 64 else 192
  let rowGuard := if viewIdx == 0 then t28 else t37
  let rowOff := if viewIdx == 0 then t30 else t38
  let rowIdx := if viewIdx == 0 then t32 else t39
  let kt32 := kTerm32 k0
  let expectedGuard :=
    SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.pbin (PBin.and))
          (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kt32) (SymTerm.const 0))
          (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kt32) (SymTerm.var (Var.tmapDim baseOff 0))))
        (rowGuard))
  let expectedAddr :=
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase baseOff))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kt32))
          (SymTerm.const 2)))
      (rowOff)
  r.bytes == 2 && r.boxElems == some 8192 && r.cells.isEmpty &&
  symTermStructEq r.guard expectedGuard &&
  symTermStructEq r.addr expectedAddr &&
  (match r.loop with | some l => loopEq l readLoop | none => false) &&
  (match r.lift with
  | .elems e 1 => e.view == viewIdx && listEqBy symTermStructEq e.indices [rowIdx, kTerm64 k0]
  | _ => false)

private def kStages : List Nat := [0, 64, 128, 192, 256, 320, 384, 448]

private def isStdRead (r : ReadEventSummary) : Bool :=
  kStages.any (fun k0 => isStdReadFor 0 k0 r || isStdReadFor 1 k0 r)

private theorem summary_ntid : summary.ntid = 384 := by decide
private theorem summary_params : summary.params = [(8, Width.w32)] := by decide
private theorem summary_cutLines : summary.cutLines = [] := by decide
private theorem summary_writes_len : summary.writes.length = 2 := by decide
private theorem summary_write0_std : isStdWriteFor 0 (summary.writes[0]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_write1_std : isStdWriteFor 64 (summary.writes[1]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_all_writes_std : summary.writes.all isStdWrite = true := by decide
private theorem summary_all_reads_std : summary.reads.all isStdRead = true := by decide

/-! ## 2. Bitwise & Arithmetic Helpers -/

private theorem nat_and_255 (x : Nat) : x &&& 255 = x % 256 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 8
  simpa using this

private theorem nat_and_134217720 (x : Nat) (hx : x < 2 ^ 27) :
    x &&& 134217720 = (x / 8) * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : ((x / 8) * 8).testBit i = if i < 3 then false else x.testBit i := by
    have h1 : (x / 8) * 8 = 2 ^ 3 * (x / 8) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs with hlt
    · simp
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
  rw [hR]
  by_cases hi3 : i < 3
  · have hm : (134217720 : Nat).testBit i = false := by
      interval_cases i <;> decide
    simp [hi3, hm]
  · by_cases hi27 : i < 27
    · have hm : (134217720 : Nat).testBit i = true := by
        have hsum : (134217720 : Nat) = 2 ^ 3 * (2 ^ 24 - 1) + 0 := by decide
        rw [hsum, Nat.testBit_two_pow_mul_add _ (by decide)]
        have : ¬ (i < 3) := hi3
        simp only [this, ↓reduceIte]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi3, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi3, hxb]

section EvalHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_eq_one_of_holdsIn {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm}
    (h : HoldsIn env M₀ t) : evalInt env M₀ t = some 1 := by
  unfold HoldsIn at h
  simp [evalInt, h]

private theorem holdsIn_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M₀ (.app2 (.pbin .and) a b)) :
    HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  unfold HoldsIn at h ⊢
  cases ha : a.evalVal env M₀ with
  | none => simp [SymTerm.evalVal, ha] at h
  | some va =>
    cases hb : b.evalVal env M₀ with
    | none => simp [SymTerm.evalVal, ha, hb] at h
    | some vb =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some] at h
      cases va with
      | int xa =>
        cases vb with
        | int xb =>
          simp only [fn2_evalVal_pbin, Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
          split_ifs at h with hxy
          · simp only [Bool.and_eq_true, beq_iff_eq] at hxy
            exact ⟨by simp [hxy.1], by simp [hxy.2]⟩
          · omega
        | num ty v =>
          simp only [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs,
            Scratch.r, PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set,
            PtxSem.Semantics.Thread.eval, PtxSem.Semantics.Thread.next,
            PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get, PtxSem.Semantics.upd,
            show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
            show (1 - 1 : Nat) = 0 from rfl, show (2 - 1 : Nat) = 1 from rfl,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            show (Val.num ty v == Val.int 1) = false from rfl, Bool.and_false, ↓reduceIte] at h
          cases h
        | pair lo hi =>
          simp only [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs,
            Scratch.r, PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set,
            PtxSem.Semantics.Thread.eval, PtxSem.Semantics.Thread.next,
            PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get, PtxSem.Semantics.upd,
            show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
            show (1 - 1 : Nat) = 0 from rfl, show (2 - 1 : Nat) = 1 from rfl,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.and_false, ↓reduceIte] at h
          cases h
      | num ty v =>
        simp only [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs,
          Scratch.r, PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set,
          PtxSem.Semantics.Thread.eval, PtxSem.Semantics.Thread.next,
          PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get, PtxSem.Semantics.upd,
          show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
          show (1 - 1 : Nat) = 0 from rfl, show (2 - 1 : Nat) = 1 from rfl,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          show (Val.num ty v == Val.int 1) = false from rfl, Bool.false_and, ↓reduceIte] at h
        cases h
      | pair lo hi =>
        simp only [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs,
          Scratch.r, PtxSem.Semantics.exec, PtxSem.Semantics.Thread.set,
          PtxSem.Semantics.Thread.eval, PtxSem.Semantics.Thread.next,
          PtxSem.Semantics.RegFile.set, PtxSem.Semantics.RegFile.get, PtxSem.Semantics.upd,
          show (1 = 0) = False from by decide, show (2 = 0) = False from by decide,
          show (1 - 1 : Nat) = 0 from rfl, show (2 - 1 : Nat) = 1 from rfl,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.false_and, ↓reduceIte] at h
        cases h

private theorem evalInt_sub_s64_wrap {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 }) a b) =
      some ((va - vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w64) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some]

private theorem toSigned_w64_mod {v : ℤ} (hlo : -(2 ^ 63 : ℤ) ≤ v) (hhi : v < 2 ^ 63) :
    toSigned .w64 (v % 2 ^ 64) = v := by
  simp only [toSigned, Width.bits]
  split_ifs <;> omega

private theorem evalInt_div_s64_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some (va % 2 ^ 64)) (hb : evalInt env M₀ b = some vb)
    (hva_lo : -(2 ^ 63 : ℤ) ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : 0 < vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .div { basic := .s, width := .w64 }) a b) =
      some ((va.tdiv vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, toSigned_w64_mod hva_lo hva_hi,
    toSigned_eq_self (w := .w64) hvb_lo.le (by simp [Width.bits]; omega), Width.bits,
    Option.map_some, show ¬ (vb = 0 ∨ True ∧ va = -2 ^ (64 - 1) ∧ vb = -1) by omega]

private theorem evalInt_max_s64_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some (vb % 2 ^ 64))
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : -(2 ^ 63 : ℤ) ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) a b) =
      some ((max va vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, toSigned_w64_mod hvb_lo hvb_hi,
    toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some]

private theorem evalInt_setp_eq_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp .eq { basic := .b, width := .w64 }) a b) =
      some (if va = vb then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, reduceCtorEq, ↓reduceIte, Cmp.eval, Option.map_some, decide_eq_true_eq]

private theorem evalInt_sub_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hlo : 0 ≤ va - vb) (hhi : va - vb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .b, width := .w64 }) a b) =
      some (va - vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits,
    Option.map_some, Int.emod_eq_of_lt hlo hhi]

private theorem evalInt_sub_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hlo : 0 ≤ va - vb) :
    evalInt env M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) a b) =
      some (va - vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some,
    Int.emod_eq_of_lt (b := 2 ^ 32) hlo (by omega)]

private theorem evalInt_mulLo_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hhi : va * vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) a b) =
      some (va * vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some,
    Int.emod_eq_of_lt (mul_nonneg hva_lo hvb_lo) hhi]

private theorem evalInt_madLo_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b c : SymTerm} {va vb vc : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hc : evalInt env M₀ c = some vc)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31)
    (hvc_lo : 0 ≤ vc) (hvc_hi : vc < 2 ^ 31) (hhi : va * vb + vc < 2 ^ 32) :
    evalInt env M₀ (.app3 (.madLo { basic := .s, width := .w32 }) a b c) =
      some (va * vb + vc) := by
  rw [evalInt]
  dsimp only [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    evalVal_of_evalInt hc, Option.bind_some, fn3_evalVal_madLo, Fn3.eval, ITy.read, ↓reduceIte,
    toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w32) hvc_lo (by simp [Width.bits]; omega), Width.bits, Option.map_some,
    Int.emod_eq_of_lt (b := 2 ^ 32) (by nlinarith) hhi]

private theorem evalInt_div_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 32) (hvb_pos : 0 < vb) :
    evalInt env M₀ (.app2 (.ibin .div { basic := .u, width := .w32 }) a b) =
      some (va / vb) := by
  rw [evalInt, SymTerm.evalVal]
  have hq_lo : 0 ≤ va / vb := Int.ediv_nonneg hva_lo hvb_pos.le
  have hq_hi : va / vb < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self vb hva_lo) hva_hi
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Option.map_some, show vb ≠ 0 by omega, ↓reduceIte,
    Int.tdiv_eq_ediv_of_nonneg hva_lo, Int.emod_eq_of_lt hq_lo hq_hi]

private theorem evalInt_rem_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hvb_pos : 0 < vb) (hvb_le : vb ≤ 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .rem { basic := .u, width := .w32 }) a b) =
      some (va % vb) := by
  rw [evalInt, SymTerm.evalVal]
  have hr_lo : 0 ≤ va % vb := Int.emod_nonneg va (by omega)
  have hr_hi : va % vb < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos va hvb_pos) hvb_le
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Option.map_some, show vb ≠ 0 by omega, ↓reduceIte,
    Int.tmod_eq_emod_of_nonneg hva_lo, Int.emod_eq_of_lt hr_lo hr_hi]

end EvalHelpers

/-! ## 3. Launch & Spec Precondition Extraction -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p1 : Param := params[1]'(by decide)
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.head _)
  intro p hp
  rw [summary_params] at hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨"shape_m", _, 0, .int .w32 false, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨t, M, N, K, G, Ks, acc⟩
  cases acc <;> cases t <;>
    dsimp only [sm90_bf16_gemm_impl_spec] at hlay <;>
    cases hlay
  all_goals
    refine ⟨?_, ?_⟩
    · intro view hv
      dsimp only at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      repeat (first | (rcases hv with rfl | hv; · rfl) | (rw [hv]; rfl))
    · intro view hv
      dsimp only at hv
      simp only [List.mem_singleton] at hv
      rw [hv]
      refine ⟨rfl, ?_⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
        Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  ht      : sz.t = .normal
  hacc    : sz.accumulate = false
  hload_8 : MemRead.load L.param 8 .w32 = some (.int (sz.M : ℤ))
  hM_pos  : 0 < sz.M
  hM_lt   : sz.M < 2 ^ 31
  hN      : sz.N = 4096
  hK      : sz.K = 4096
  hG      : sz.G = 1
  hgx     : L.nctaid.x = 132
  hgy     : L.nctaid.y = 1
  hgz     : L.nctaid.z = 1
  hma     : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
              ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
              ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb     : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [4096, 4096] ∧
              mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
              ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40
  hmd     : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, sz.M] ∧
              md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
              ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40

private theorem eval_and_of_toInt {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {v : ℤ}
    (h : (eval binding params L M₀ (a.and b)).bind SrcValue.toInt = some v) (hv : v ≠ 0) :
    (∃ va, (eval binding params L M₀ a).bind SrcValue.toInt = some va ∧ va ≠ 0) ∧
    (∃ vb, (eval binding params L M₀ b).bind SrcValue.toInt = some vb ∧ vb ≠ 0) := by
  simp only [eval, Option.bind_eq_bind] at h
  cases hea : eval binding params L M₀ a with
  | none => simp [hea] at h
  | some sva =>
    rw [hea, Option.bind_some] at h
    cases hta : sva.toInt with
    | none => simp [hta] at h
    | some va =>
      rw [hta, Option.bind_some] at h
      split_ifs at h with h0
      · simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
        exact absurd h.symm hv
      · cases heb : eval binding params L M₀ b with
        | none => simp [heb] at h
        | some svb =>
          rw [heb, Option.bind_some] at h
          cases htb : svb.toInt with
          | none => simp [htb] at h
          | some vb =>
            rw [htb, Option.bind_some] at h
            split_ifs at h with hb0
            · exact ⟨⟨va, by simp [hea, hta], h0⟩, ⟨vb, by simp [heb, htb], hb0⟩⟩
            · simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
              exact absurd h.symm hv

private theorem eval_and_ne_real {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Spec.Layout.Expr} {r}
    (h : eval binding params L M₀ (a.and b) = some (.real r)) : False := by
  simp only [Spec.Lowering.eval, Option.bind_eq_bind, Option.pure_def] at h
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at h
  | some va =>
    rw [ha, Option.bind_some] at h
    cases hat : va.toInt with
    | none => simp [hat] at h
    | some xa =>
      rw [hat, Option.bind_some] at h
      split_ifs at h with h0
      · cases h
      · cases hb : eval binding params L M₀ b with
        | none => simp [hb] at h
        | some vb =>
          rw [hb, Option.bind_some] at h
          cases hbt : vb.toInt with
          | none => simp [hbt] at h
          | some xb => simp [hbt] at h

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hload8_all := hL.intParam_facts (off := 8) (w := .w32) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hload8, hint8, hp8_lo, hp8_hi⟩ := hload8_all
  have hpre_orig := hpre
  rcases sz with ⟨t, M, N, K, G, Ks, acc⟩
  have hpre_raw := hpre
  cases acc with
  | true =>
    cases t with
    | mGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec] at hpre_raw
    | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec] at hpre_raw
    | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec] at hpre_raw
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | normal =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
  | false =>
    cases t with
    | mGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
    | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hgt_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, GemmType.code] at hgt_in
    | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec] at hpre_raw
    | normal =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hM_in, hN_in, hK_in, hG_in, hGrid_in, _, hHolds_in⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hM_in hN_in hK_in hG_in hGrid_in
      have hp8_eq : paramInt L 8 .w32 = (M : ℤ) := by omega
      have hN_eq : N = 4096 := by omega
      have hK_eq : K = 4096 := by omega
      have hG_eq : G = 1 := by omega
      have hgx_eq : L.nctaid.x = 132 := by omega
      have hgy_eq : L.nctaid.y = 1 := by omega
      have hgz_eq : L.nctaid.z = 1 := by omega
      have hHolds_toInt : (eval binding params L M₀
          ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
              ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
                (((Layout.Expr.var "shape_m").lt 2147483648).and
                  (((Layout.Expr.var "shape_n").lt 2147483648).and
                    ((Layout.Expr.var "shape_k").lt 2147483648))))))).bind SrcValue.toInt = some 1 := by
        have hH0 : SrcValue.Same (eval binding params L M₀
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
              ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
                ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
                  (((Layout.Expr.var "shape_m").lt 2147483648).and
                    (((Layout.Expr.var "shape_n").lt 2147483648).and
                      ((Layout.Expr.var "shape_k").lt 2147483648))))))) (some (.int 1)) := by
          have h := hHolds_in PUnit.unit
          simp only [absent, srcValue, HasSpecEntryType.specEntryType, SpecEntryType.type,
            SpecEntryType.lower, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ↓reduceDIte,
            Option.isNone_some, cast_eq] at h
          exact h
        cases he : eval binding params L M₀ _ with
        | none =>
          rw [he] at hH0; dsimp only [SrcValue.Same] at hH0; cases hH0
        | some sv =>
          rw [he] at hH0
          cases sv with
          | int z =>
            simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0
            subst hH0; rfl
          | pointer _ _ =>
            dsimp only [SrcValue.Same] at hH0; cases hH0
          | real _ => exact False.elim (eval_and_ne_real he)
          | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
      obtain ⟨⟨va0, hva0, hva0_ne⟩, ⟨v1, hv1, hv1_ne⟩⟩ := eval_and_of_toInt hHolds_toInt (by decide)
      obtain ⟨-, ⟨v2, hv2, hv2_ne⟩⟩ := eval_and_of_toInt hv1 hv1_ne
      obtain ⟨-, ⟨v3, hv3, hv3_ne⟩⟩ := eval_and_of_toInt hv2 hv2_ne
      obtain ⟨⟨va3, hva3, hva3_ne⟩, -⟩ := eval_and_of_toInt hv3 hv3_ne
      have hM_pos : 0 < M := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hva0
        split_ifs at hva0 with hlt
        · omega
        · cases hva0; exact absurd rfl hva0_ne
      have hM_lt : M < 2 ^ 31 := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hva3
        split_ifs at hva3 with hlt
        · omega
        · cases hva3; exact absurd rfl hva3_ne
      rw [hp8_eq] at hload8
      -- Extract TensorMap descriptors from `hSp`
      dsimp only [memSpec, MemSpec.of] at hSp
      obtain ⟨_, _, _, _, _, hall⟩ := hSp
      have ⟨_, _, _, htmaps, _, _, _⟩ := hall { t := .normal, M, N, K, G, Ks, accumulate := false } s i hpre_orig
      obtain ⟨ht_in, _⟩ := htmaps _ rfl
      dsimp only [sm90_bf16_gemm_impl_spec] at ht_in
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
      rcases ht_in with ⟨ha_map, hb_map, hd_map, _⟩
      have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, M] ∧
          ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
          ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
        have hv := ha_map.1 _ rfl ⟨⟨0, hM_pos⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
          (params[4]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : ma.dims = [4096, M] := by
          cases hd0 : ma.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds =>
            cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 =>
              cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 64 ma hma_eq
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
          change some Width.w16 = some ma.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hsa⟩
      have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [4096, 4096] ∧
          mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
          ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
        have hv := hb_map.1 _ rfl ⟨⟨0, show 0 < N by omega⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
          (params[5]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : mb.dims = [4096, 4096] := by
          cases hd0 : mb.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds =>
            cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 =>
              cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 192 mb hmb_eq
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
          change some Width.w16 = some mb.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hsb⟩
      have hmd : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, M] ∧
          md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
          ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
        have hv := hd_map.1 _ rfl
          ⟨⟨0, show 0 < GemmType.dGroups G .normal by simp [GemmType.dGroups]⟩, ⟨0, hM_pos⟩, ⟨0, show 0 < N by omega⟩, ⟨⟩⟩
          "tensor_map_cd" rfl _ 0 (.float .bf16) rfl
          (params[6]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : md.dims = [4096, M] := by
          cases hd0 : md.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds =>
            cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 =>
              cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 320 md hmd_eq
        obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
        rw [hdims] at hslen
        have hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
          cases hs : md.strides with
          | nil => simp [hs] at hslen
          | cons sd ss =>
            cases ss with
            | nil => exact ⟨sd, rfl, hsf sd (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : md.elem = .w16 := by
          change some Width.w16 = some md.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hsd⟩
      exact ⟨rfl, rfl, hload8, hM_pos, hM_lt, hN_eq, hK_eq, hG_eq, hgx_eq, hgy_eq, hgz_eq, hma, hmb, hmd⟩

/-! ## 4. Scheduler, Swizzle & TMA Address Evaluation -/

/-- Exact outer-loop trip count and `tripsHold` (`t16`, `t17`) for any environment whose
`param 8` is `M` and `ctaidX` is `cid.x < 132`. -/
private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let numBlocks : Nat := mBlk * 32
    let q : Nat := if cid.x < numBlocks then (numBlocks - cid.x - 1) / 132 else 0
    evalInt env M₀ t0 = some (mBlk : ℤ) ∧
    evalInt env M₀ t1 = some (numBlocks : ℤ) ∧
    evalInt env M₀ t2 = some (if cid.x < numBlocks then 1 else 0) ∧
    evalInt env M₀ t16 = some ((q + 1 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t17 := by
  intro mBlk numBlocks q
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hnb_lo : 32 ≤ numBlocks := by dsimp [numBlocks]; omega
  have hnb_hi : numBlocks ≤ 2 ^ 29 := by dsimp [numBlocks]; omega
  have hpM_e : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hpM]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have ht0 : evalInt env M₀ t0 = some (mBlk : ℤ) := by
    dsimp only [t0]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 127)) =
        some ((sz.M + 127 : ℕ) : ℤ) := by
      rw [evalInt_add32 hpM_e (evalInt_const env M₀ 127), Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hadd, Option.some.injEq]
    dsimp [mBlk]; omega
  have ht1 : evalInt env M₀ t1 = some (numBlocks : ℤ) := by
    dsimp only [t1]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (5 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht0, Option.some.injEq]
    dsimp [numBlocks]; push_cast; omega
  have ht2 : evalInt env M₀ t2 = some (if cid.x < numBlocks then 1 else 0) := by
    dsimp only [t2]
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hcx_e ht1
    rw [evalInt_pnot hge, Option.some.injEq]
    simp only [Cmp.eval]
    by_cases h : cid.x < numBlocks
    · have : ¬ ((cid.x : ℤ) ≥ (numBlocks : ℤ)) := by omega
      simp [h, this]
    · have : (cid.x : ℤ) ≥ (numBlocks : ℤ) := by omega
      simp [h, this]
  have ht14 : evalInt env M₀ t14 = some ((132 + cid.x : ℕ) : ℤ) := by
    dsimp only [t14]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.const 132) (.var (.sreg .ctaidX))) =
        some ((132 + cid.x : ℕ) : ℤ) := by
      rw [evalInt_add32 (evalInt_const env M₀ 132) hcx_e, Option.some.injEq]; push_cast; omega
    exact evalInt_cvt_u32_u64 hadd (by omega) (by omega)
  have ht15 : evalInt env M₀ t15 = some (q : ℤ) := by
    dsimp only [t15]
    have ht1_64 := evalInt_cvt_u32_u64 ht1 (by omega) (by omega)
    have hsub := evalInt_sub_s64_wrap ht1_64 ht14 (by omega) (by omega) (by omega) (by omega)
    have hadd_raw : evalInt env M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) t1) t14)
          (.const 131)) =
        some (((numBlocks : ℤ) - (132 + cid.x : ℕ) + 131) % 2 ^ 64) := by
      rw [evalInt_add64 hsub (evalInt_const env M₀ 131), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    set d : ℤ := (numBlocks : ℤ) - (132 + cid.x : ℕ) + 131 with hd_def
    have hd_lo : -(2 ^ 63 : ℤ) ≤ d := by omega
    have hd_hi : d < 2 ^ 63 := by omega
    have hdiv := evalInt_div_s64_signed hadd_raw (evalInt_const env M₀ 132) hd_lo hd_hi (by decide) (by decide)
    have hq_tdiv : max (0 : ℤ) (d.tdiv 132) = (q : ℤ) := by
      dsimp only [q]
      split_ifs with hlt
      · have hd_nn : 0 ≤ d := by omega
        rw [Int.tdiv_eq_ediv_of_nonneg hd_nn]
        have : 0 ≤ d / 132 := Int.ediv_nonneg hd_nn (by decide)
        rw [max_eq_right this]
        omega
      · have hd_neg : -132 < d ∧ d < 0 := by omega
        have htdiv0 : d.tdiv 132 = 0 := by
          rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]
          have : d / 132 = -1 := by omega
          have : d % 132 ≠ 0 := by omega
          split_ifs <;> omega
        rw [htdiv0]; simp
    have htdiv_lo : -(2 ^ 63 : ℤ) ≤ d.tdiv 132 := by
      have : -1 ≤ d.tdiv 132 := by
        by_cases hnn : 0 ≤ d
        · rw [Int.tdiv_eq_ediv_of_nonneg hnn]; omega
        · rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]; split_ifs <;> omega
      omega
    have htdiv_hi : d.tdiv 132 < 2 ^ 63 := by
      by_cases hnn : 0 ≤ d
      · rw [Int.tdiv_eq_ediv_of_nonneg hnn]; omega
      · rw [Int.tdiv_eq_ediv, show Int.sign (132 : ℤ) = 1 from rfl]; split_ifs <;> omega
    have hmax := evalInt_max_s64_signed (evalInt_const env M₀ 0) hdiv (by decide) (by decide) htdiv_lo htdiv_hi
    rw [hq_tdiv, Int.emod_eq_of_lt (by omega) (by dsimp [q]; split_ifs <;> omega)] at hmax
    exact hmax
  have hq_hi : q ≤ numBlocks := by dsimp [q]; split_ifs <;> omega
  have ht16 : evalInt env M₀ t16 = some ((q + 1 : ℕ) : ℤ) := by
    dsimp only [t16]
    rw [evalInt_add64 ht15 (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega
  have ht17 : HoldsIn env M₀ t17 := by
    dsimp only [t17]
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) t15) =
        some ((132 * q : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 (evalInt_const env M₀ 132) ht15, Option.some.injEq]; push_cast; omega
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t14
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) t15)) =
        some ((132 + cid.x + 132 * q : ℕ) : ℤ) := by
      rw [evalInt_add64 ht14 hmul, Option.some.injEq]; push_cast; omega
    have hbound : 132 + cid.x + 132 * q ≤ 4294967295 := by
      dsimp [q]; split_ifs with hlt
      · have : 132 * ((numBlocks - cid.x - 1) / 132) ≤ numBlocks - cid.x - 1 := Nat.mul_div_le _ _
        omega
      · omega
    have hle := evalInt_setp_s (c := .le) (w := .w64) hadd (evalInt_const env M₀ 4294967295)
    rw [toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (w := .w64) (by decide) (by simp [Width.bits])] at hle
    have hle' : evalInt env M₀
        (.app2 (.setp .le ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) t14 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) t15))
          (.const 4294967295)) = some 1 := by
      rw [hle, Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      have : ((132 + cid.x + 132 * q : ℕ) : ℤ) ≤ 4294967295 := by omega
      split_ifs with hc
      · rfl
      · exact absurd this hc
    exact evalVal_of_evalInt hle'
  exact ⟨ht0, ht1, ht2, ht16, ht17⟩

/-- Exact evaluation of persistent swizzled tile coordinates (`t3..t8`, `t10`) for any environment
with `iter 0 ↦ iter0` where `cid.x < numBlocks` and `iter0 < q + 1`. -/
private theorem eval_tile_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cid.x < 132)
    (hcx_nb : cid.x < ((sz.M + 127) / 128) * 32)
    (hiter0 : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cid.x + iter0 * 132
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    bIdx < mBlk * 32 ∧ 1 ≤ gSize ∧ gSize ≤ 8 ∧ nBlk < 32 ∧ mBase + mOff < mBlk ∧
    evalInt env M₀ t3 = some (bIdx : ℤ) ∧
    evalInt env M₀ t4 = some ((bIdx % 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t5 = some (mBase : ℤ) ∧
    evalInt env M₀ t6 = some (gSize : ℤ) ∧
    evalInt env M₀ t7 = some (nBlk : ℤ) ∧
    evalInt env M₀ t8 = some ((nBlk * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t10 = some (mOff : ℤ) := by
  intro mBlk bIdx mBase gSize nBlk mOff
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hbIdx_lt : bIdx < mBlk * 32 := by
    have hmul : iter0 * 132 ≤ ((mBlk * 32 - cid.x - 1) / 132) * 132 :=
      Nat.mul_le_mul_right 132 (by omega)
    have hdiv : ((mBlk * 32 - cid.x - 1) / 132) * 132 ≤ mBlk * 32 - cid.x - 1 :=
      Nat.div_mul_le_self _ _
    dsimp [bIdx]; omega
  have hmBase_lt : mBase < mBlk := by dsimp [mBase]; omega
  have hgSize_lo : 1 ≤ gSize := by dsimp [gSize]; omega
  have hgSize_hi : gSize ≤ 8 := by dsimp [gSize]; omega
  have hmod_lt : bIdx % 256 < gSize * 32 := by
    dsimp [gSize]
    by_cases h8 : mBlk - mBase ≤ 8
    · rw [Nat.min_eq_left h8]
      have : mBase * 32 + bIdx % 256 = bIdx := by dsimp [mBase]; omega
      omega
    · rw [Nat.min_eq_right (by omega)]; omega
  have hnBlk_lt : nBlk < 32 := by
    dsimp [nBlk]
    exact (Nat.div_lt_iff_lt_mul hgSize_lo).mpr (by omega)
  have hmOff_lt : mBase + mOff < mBlk := by
    have : mOff < gSize := Nat.mod_lt _ hgSize_lo
    dsimp [gSize] at this; omega
  obtain ⟨ht0, -, -, -, -⟩ := eval_outer_loop F hcx_lt hpM hcx
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit0]
  have hiter0_hi : iter0 < 2 ^ 24 := by omega
  have ht3 : evalInt env M₀ t3 = some (bIdx : ℤ) := by
    dsimp only [t3]
    have hcond := evalInt_setp_eq_b64 hit0_e (evalInt_const env M₀ 0)
    by_cases hz : iter0 = 0
    · have hcond1 : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 })
          (SymTerm.var (Var.iter 0)) (SymTerm.const 0)).evalVal env M₀ = some (.int 1) := by
        have := evalVal_of_evalInt hcond; simp [hz] at this; exact this
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_true hcond1]
      simp only [SymTerm.evalVal, hcx]
      dsimp [bIdx]; simp [hz]
    · have hcond0 : (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.b, width := Width.w64 })
          (SymTerm.var (Var.iter 0)) (SymTerm.const 0)).evalVal env M₀ = some (.int 0) := by
        have := evalVal_of_evalInt hcond; simp [hz] at this; exact this
      have hsub := evalInt_sub_b64 hit0_e (evalInt_const env M₀ 1) (by omega) (by omega)
      have hmul := evalInt_mulLo_s32 hsub (evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide) (by omega)
      have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1))
          (.const 1)) = some (iter0 : ℤ) := by
        rw [evalInt_add32 hmul (evalInt_const env M₀ 1), Option.some.injEq]; omega
      have hmad := evalInt_madLo_s32 hadd (evalInt_const env M₀ 132) hcx_e
        (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) (by omega)
      have hmad' : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1))
            (.const 1))
          (.const 132) (.var (.sreg .ctaidX))) = some (bIdx : ℤ) := by
        rw [hmad, Option.some.injEq]; dsimp [bIdx]; push_cast; ring
      change (match (SymTerm.app3 .selp _ _ _).evalVal env M₀ with | some (.int z) => some z | _ => none) = _
      rw [evalVal_selp_false hcond0]
      exact hmad'
  have ht4 : evalInt env M₀ t4 = some ((bIdx % 256 : ℕ) : ℤ) := by
    dsimp only [t4]
    rw [evalInt_and32_b ht3 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
  have ht5 : evalInt env M₀ t5 = some (mBase : ℤ) := by
    dsimp only [t5]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t3 (.const 5)) = some ((bIdx / 32 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (5 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht3, Option.some.injEq]; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl]
    rw [nat_and_134217720 (bIdx / 32) (by omega)]
    dsimp [mBase]; congr 1; omega
  have ht6 : evalInt env M₀ t6 = some (gSize : ℤ) := by
    dsimp only [t6]
    have hsub := evalInt_sub_s32 ht0 ht5 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_min_u32 hsub (evalInt_const env M₀ 8), Option.some.injEq]
    dsimp [gSize]; omega
  have ht7 : evalInt env M₀ t7 = some (nBlk : ℤ) := by
    dsimp only [t7]
    rw [evalInt_div_u32 ht4 ht6 (by omega) (by omega) (by omega), Option.some.injEq]
    dsimp [nBlk]
  have ht8 : evalInt env M₀ t8 = some ((nBlk * 128 : ℕ) : ℤ) := by
    dsimp only [t8]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht7, Option.some.injEq]
    have hnn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
    have hlt : (nBlk : ℤ) < 32 := by exact_mod_cast hnBlk_lt
    push_cast; omega
  have ht10 : evalInt env M₀ t10 = some (mOff : ℤ) := by
    dsimp only [t10]
    rw [evalInt_rem_u32 ht4 ht6 (by omega) (by omega) (by omega), Option.some.injEq]
    dsimp [mOff]
  exact ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, ht3, ht4, ht5, ht6, ht7, ht8, ht10⟩

/-- Generic 2D TMA address evaluation: `(base + col * elemBytes) + row * ((stride / elemBytes) * elemBytes)`. -/
private theorem eval_tma_2d_addr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {off elemBytes colIdx rowIdx : Nat} {colTerm rowTerm : SymTerm}
    {m : TensorMap} {sm : Nat}
    (hbase_e : evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ))
    (hstr_e : evalInt env M₀ (.var (.tmapStride off 1)) = some (sm : ℤ))
    (helem_pos : 0 < elemBytes) (helem_dvd : elemBytes ∣ 16)
    (hsm_mod : sm % 16 = 0) (hsm_lt : sm < 2 ^ 40) (hbase : m.base < 2 ^ 64)
    (hcol_lt : colIdx < 2 ^ 31) (hrow_lt : rowIdx < 2 ^ 31)
    (hcol_eval : evalInt env M₀ colTerm = some (colIdx : ℤ))
    (hrow_eval : evalInt env M₀ rowTerm = some (rowIdx : ℤ)) :
    evalInt env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase off))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) colTerm) (.const elemBytes)))
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) rowTerm)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes))
            (.const elemBytes))))
      = some (((m.base : ℤ) + ((rowIdx : ℤ) * (sm / elemBytes : ℕ) + colIdx) * elemBytes) % 2 ^ 64) := by
  have helem_hi : (elemBytes : ℤ) ≤ 16 := by
    have := Nat.le_of_dvd (by decide) helem_dvd; omega
  have hcol64 := evalInt_cvt_s32_s64_of_lt hcol_eval (by omega) (by omega)
  have hrow64 := evalInt_cvt_s32_s64_of_lt hrow_eval (by omega) (by omega)
  have hcolBytes : evalInt env M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) colTerm) (.const elemBytes)) =
      some ((colIdx : ℤ) * elemBytes) := by
    rw [evalInt_mulLo64 hcol64 (evalInt_const env M₀ elemBytes), Option.some.injEq]
    have : (colIdx : ℤ) * elemBytes < 2 ^ 64 := by nlinarith
    have : 0 ≤ (colIdx : ℤ) * elemBytes := by positivity
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hb1 := evalInt_add64 (bas := .u) hbase_e hcolBytes
  have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes)) =
      some ((sm / elemBytes : ℕ) : ℤ) := by
    rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by omega)]; norm_cast
  have hsm_mul : evalInt env M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
        (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const elemBytes))
        (.const elemBytes)) =
      some (((sm / elemBytes : ℕ) : ℤ) * elemBytes) := by
    rw [evalInt_mulLo64 hsd (evalInt_const env M₀ elemBytes), Option.some.injEq]
    have hle : (sm / elemBytes : ℕ) * elemBytes ≤ sm := Nat.div_mul_le_self sm elemBytes
    have : ((sm / elemBytes : ℕ) : ℤ) * elemBytes < 2 ^ 64 := by omega
    have : 0 ≤ ((sm / elemBytes : ℕ) : ℤ) * elemBytes := by positivity
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hrowBytes := evalInt_mulLo64 (bas := .u) hrow64 hsm_mul
  rw [evalInt_add64 (bas := .u) hb1 hrowBytes, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

/-! ## 5. Structural Proof Obligations -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s i cuts _ _ _ _ _ _ cl hcl
  rw [summary_cutLines] at hcl; cases hcl

private theorem eval_write_coords {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {mBase mOff nBlk box c0 : Nat}
    (hc0 : c0 = 0 ∨ c0 = 64)
    (hbox_lt : box < 8192) (hnBlk_lt : nBlk < 32) (hm_lt : (mOff + mBase) * 128 + box / 64 < 2 ^ 31)
    (ht5 : evalInt env M₀ t5 = some (mBase : ℤ))
    (ht8 : evalInt env M₀ t8 = some ((nBlk * 128 : ℕ) : ℤ))
    (ht10 : evalInt env M₀ t10 = some (mOff : ℤ))
    (hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) :
    let colIdx : Nat := nBlk * 128 + c0 + box % 64
    let rowIdx : Nat := (mOff + mBase) * 128 + box / 64
    evalInt env M₀ (writeCol32 c0) = some (colIdx : ℤ) ∧
    evalInt env M₀ (writeCol64 c0) = some (colIdx : ℤ) ∧
    evalInt env M₀ t11 = some (rowIdx : ℤ) ∧
    evalInt env M₀ t13 = some (rowIdx : ℤ) := by
  intro colIdx rowIdx
  have hcol_lt : colIdx < 4096 := by dsimp [colIdx]; omega
  have hrem64 := evalInt_rem_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by decide) (by decide)
  have hcol32 : evalInt env M₀ (writeCol32 c0) = some (colIdx : ℤ) := by
    rcases hc0 with rfl | rfl
    · dsimp only [writeCol32, t9]
      simp only [show (0 == 0) = true from rfl, ↓reduceIte]
      rw [evalInt_add32 ht8 hrem64, Option.some.injEq]; dsimp [colIdx]; push_cast; omega
    · dsimp only [writeCol32, t9b]
      simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t8 (.const 64)) = some ((nBlk * 128 + 64 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht8 (evalInt_const env M₀ 64), Option.some.injEq]; push_cast; omega
      rw [evalInt_add32 ha hrem64, Option.some.injEq]; dsimp [colIdx]; push_cast; omega
  have hcol64 : evalInt env M₀ (writeCol64 c0) = some (colIdx : ℤ) := by
    rcases hc0 with rfl | rfl
    · exact evalInt_cvt_s32_s64_of_lt hcol32 (by omega) (by omega)
    · exact evalInt_cvt_s32_s64_of_lt hcol32 (by omega) (by omega)
  have ht11_e : evalInt env M₀ t11 = some (rowIdx : ℤ) := by
    dsimp only [t11]
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t10 t5) = some ((mOff + mBase : ℕ) : ℤ) := by
      rw [evalInt_add32 ht10 ht5, Option.some.injEq]; push_cast; omega
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t10 t5) (.const 7)) =
        some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
      rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
    have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by omega) (by decide)
    have hrem := evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide)
    rw [evalInt_add32 hshl hrem, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
  have ht13_e : evalInt env M₀ t13 = some (rowIdx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht11_e (by omega) (by omega)
  exact ⟨hcol32, hcol64, ht11_e, ht13_e⟩

private theorem no_padding :
    ∀ w ∈ summary.writes,
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
        (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  dsimp only [memSpec, MemSpec.of]
  intro w hw L M₀ sz s i cuts hL hT _ hSp hpre _ layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  have hw_std : isStdWrite w = true := (List.all_eq_true.mp summary_all_writes_std) w hw
  unfold isStdWrite at hw_std
  rw [Bool.or_eq_true] at hw_std
  obtain ⟨c0, hc0, hw_for⟩ : ∃ c0, (c0 = 0 ∨ c0 = 64) ∧ isStdWriteFor c0 w = true := by
    rcases hw_std with h0 | h64
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨64, Or.inr rfl, h64⟩
  unfold isStdWriteFor at hw_for
  simp only [Bool.and_eq_true, beq_iff_eq, symTermStructEq_iff] at hw_for
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbytes, hspan⟩, hview⟩, hboxE⟩, _⟩, hgd_eq⟩, _⟩, hidx_eq⟩, hloop_m⟩ := hw_for
  have hidx_eq' := eq_of_listEqBy (fun a b h => (symTermStructEq_iff a b).mp h) hidx_eq
  cases hloop_eq : w.loop with
  | none => simp [hloop_eq] at hloop_m
  | some l =>
    rw [hloop_eq] at hloop_m
    have hl_eq : l = write0Loop := loopEq_eq hloop_m
    subst hl_eq
    have F := extract_pre_facts hL hT hSp hpre
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    rw [hloop_eq] at hit hgd hidx
    rw [hboxE] at hbox hgd hidx
    dsimp only [InBox] at hbox
    have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, ht2_t, ht16_t, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    dsimp only [LoopSummary.InIteration, write0Loop] at hit
    obtain ⟨n, hn, hiter_lt⟩ := hit
    rw [ht16_t, Option.some.injEq] at hn; subst hn
    set env := cutIterBoxEnv cuts L cid t (some write0Loop) iter (some 8192) box
    have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
    rw [hgd_eq] at hgd
    obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
    obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_row
    obtain ⟨-, -, ht2_e, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t2
      rw [ht2_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter_lt' : iter < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter_lt; omega
    obtain ⟨_, _, _, hnBlk_lt, hmOff_lt, _, _, ht5, _, _, ht8, ht10⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set nBlk : Nat := (bIdx % 256) / gSize
    set mOff : Nat := (bIdx % 256) % gSize
    set colIdx : Nat := nBlk * 128 + c0 + box % 64
    set rowIdx : Nat := (mOff + mBase) * 128 + box / 64
    have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
    have hcol_lt : colIdx < 4096 := by dsimp [colIdx]; omega
    have hrow_s32 : rowIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [rowIdx]; omega
    obtain ⟨_, hcol64, ht11_e, ht13_e⟩ := eval_write_coords hc0 hbox hnBlk_lt hrow_s32 ht5 ht8 ht10 hbox_e
    obtain ⟨md, hmd, _, hmd_dims, _, _, _⟩ := F.hmd
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht11_e hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      simp [Cmp.eval] at h1
      dsimp [rowIdx]; omega
    have hidx_val : idx = [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, hidx_eq', evalInt_const, ht13_e, hcol64] at hidx
      exact hidx.symm
    have ht_eq := F.ht; have hacc_eq := F.hacc; have hN := F.hN
    clear hL hT hSp hpre F s i
    dsimp only [memSpec, MemSpec.of] at *
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq hN hrow_lt_M
    subst ht_eq; subst hacc_eq
    dsimp only [sm90_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rw [hview] at ho
    dsimp only at ho
    injection ho with ho_eq
    rcases ho_eq with rfl
    refine ⟨0, by omega, ?_⟩
    rw [hidx_val]
    have hrow_lt_M' : rowIdx < M' := hrow_lt_M
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withTolerance,
      Spec.Shape.InShape, hdG]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.BoxWritesLand, StructuralSummary.BoxWriteEventLands,
    memSpec, MemSpec.of]
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ w hw
  have hw_std : isStdWrite w = true := (List.all_eq_true.mp summary_all_writes_std) w hw
  unfold isStdWrite at hw_std
  rw [Bool.or_eq_true] at hw_std
  obtain ⟨c0, hc0, hw_for⟩ : ∃ c0, (c0 = 0 ∨ c0 = 64) ∧ isStdWriteFor c0 w = true := by
    rcases hw_std with h0 | h64
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨64, Or.inr rfl, h64⟩
  unfold isStdWriteFor at hw_for
  simp only [Bool.and_eq_true, beq_iff_eq, symTermStructEq_iff] at hw_for
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbytes, hspan⟩, hview⟩, hboxE⟩, _⟩, hgd_eq⟩, haddr_eq⟩, hidx_eq⟩, hloop_m⟩ := hw_for
  have hidx_eq' := eq_of_listEqBy (fun a b h => (symTermStructEq_iff a b).mp h) hidx_eq
  cases hloop_eq : w.loop with
  | none => simp [hloop_eq] at hloop_m
  | some l =>
    rw [hloop_eq] at hloop_m
    have hl_eq : l = write0Loop := loopEq_eq hloop_m
    subst hl_eq
    have F := extract_pre_facts hL hT hSp hpre
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    rw [hboxE]
    have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨-, -, -, ht16_t, ht17_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨fun _ => ht17_t, ?_⟩
    intro iter hit box hbox hgd layout hlay
    dsimp only [InBox] at hbox
    dsimp only [LoopSummary.InIteration, write0Loop] at hit
    obtain ⟨n, hn, hiter_lt⟩ := hit
    rw [ht16_t, Option.some.injEq] at hn; subst hn
    set env := cutIterBoxEnv cuts L cid t (some write0Loop) iter (some 8192) box
    have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
    rw [hgd_eq] at hgd
    obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
    obtain ⟨-, hgd_row⟩ := holdsIn_pbin_and hgd_rest
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_row
    obtain ⟨-, -, ht2_e, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t2
      rw [ht2_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter_lt' : iter < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
      simp only [hcx_nb, ↓reduceIte] at hiter_lt; omega
    obtain ⟨_, _, _, hnBlk_lt, hmOff_lt, _, _, ht5, _, _, ht8, ht10⟩ :=
      eval_tile_coords F hcx_lt hcx_nb hiter_lt' hpM_e hcx_e hit0_e
    set mBlk : Nat := (sz.M + 127) / 128
    set bIdx : Nat := cid.x + iter * 132
    set mBase : Nat := (bIdx / 256) * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set nBlk : Nat := (bIdx % 256) / gSize
    set mOff : Nat := (bIdx % 256) % gSize
    set colIdx : Nat := nBlk * 128 + c0 + box % 64
    set rowIdx : Nat := (mOff + mBase) * 128 + box / 64
    have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
    have hcol_lt : colIdx < 4096 := by dsimp [colIdx]; omega
    have hrow_s32 : rowIdx < 2 ^ 31 := by
      have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
      dsimp [rowIdx]; omega
    obtain ⟨hcol32, hcol64, ht11_e, ht13_e⟩ := eval_write_coords hc0 hbox hnBlk_lt hrow_s32 ht5 ht8 ht10 hbox_e
    obtain ⟨md, hmd, _, hmd_dims, _, hmd_base, sd, hsd, hsd_mod, hsd_lt⟩ := F.hmd
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hrow_lt_M : rowIdx < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht11_e hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      simp [Cmp.eval] at h1
      dsimp [rowIdx]; omega
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr : evalInt env M₀ w.addr =
        some (((md.base : ℤ) + ((rowIdx : ℤ) * (sd / 2 : ℕ) + colIdx) * 2) % 2 ^ 64) := by
      rw [haddr_eq]; dsimp only [writeAddr, writeCol64, t12, t12b, t13]
      rcases hc0 with rfl | rfl
      · exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsd_mod hsd_lt hmd_base
          (by omega) hrow_s32 hcol32 ht11_e
      · exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsd_mod hsd_lt hmd_base
          (by omega) hrow_s32 hcol32 ht11_e
    have helem_idx : w.elem.indicesAt env M₀ = some [0, (rowIdx : ℤ), (colIdx : ℤ)] := by
      simp [ViewElem.indicesAt, hidx_eq', evalInt_const, ht13_e, hcol64, rowIdx, colIdx]
    have ht_eq := F.ht; have hacc_eq := F.hacc; have hN := F.hN
    clear hL hT hSp hpre F
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq hN hrow_lt_M
    subst ht_eq; subst hacc_eq
    dsimp only [sm90_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rw [hview, hbytes, hspan]
    refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by omega, by decide, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hrow_lt_M' : rowIdx < M' := hrow_lt_M
    have hdG : GemmType.dGroups G' .normal = 1 := rfl
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hdG]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨eg, em, en, ⟨⟩⟩
    change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heg, hem, hen⟩ := he
    refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8__param_6" 0 (.stride 0 2) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
      Option.isSome_some, hmd, hsd, hem, hen]

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

private theorem summary_write0_span : (summary.writes[0]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_write1_span : (summary.writes[1]'(by rw [summary_writes_len]; decide)).span = 1 := by decide
private theorem summary_write0_bytes : (summary.writes[0]'(by rw [summary_writes_len]; decide)).bytes = 2 := by decide
private theorem summary_write1_bytes : (summary.writes[1]'(by rw [summary_writes_len]; decide)).bytes = 2 := by decide

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.boxOneWriter_of_elems_noPadding_pre (memSpec (𝕜 := 𝕜)) _ no_padding
  intro n₁ n₂ h₁ h₂ hle
  have h1 : n₁ = 0 ∨ n₁ = 1 := by rw [summary_writes_len] at h₁; omega
  have h2 : n₂ = 0 ∨ n₂ = 1 := by rw [summary_writes_len] at h₂; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write0_span summary_write0_span rfl
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write0_span summary_write1_span (by rw [summary_write0_bytes, summary_write1_bytes])
  · omega
  · exact summary.boxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) summary_write1_span summary_write1_span rfl

private theorem holdsIn_pbin_and_intro {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 1) (hb : evalInt env M₀ b = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  rfl

theorem elements_written : summary.NestedBoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedBoxElementsWritten, StructuralSummary.NestedBoxElementsWrittenOn,
    memSpec, MemSpec.of]
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  have ht_eq := F.ht; have hacc_eq := F.hacc; have hN := F.hN; have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
  -- Extract numeric coordinates `(em, en)` of `idx`
  have hview_shape : ∃ (m n : Nat), m < sz.M ∧ n < 4096 ∧ idx.toInts = [0, (m : ℤ), (n : ℤ)] := by
    have hk0 : k = 0 := by
      rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
      dsimp only at ht_eq hacc_eq; subst ht_eq; subst hacc_eq
      dsimp only [sm90_bf16_gemm_impl_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      cases k with
      | zero => rfl
      | succ k' => dsimp only at hview; simp [List.getElem?_cons_succ] at hview
    subst hk0
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq hN; subst ht_eq; subst hacc_eq
    dsimp only [sm90_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hview_eq
    subst hview_eq
    rcases idx with ⟨eg, em, en, ⟨⟩⟩
    have heg : eg.val = 0 := by have hlt : eg.val < 1 := eg.isLt; omega
    exact ⟨em.val, en.val, em.isLt, by have := en.isLt; omega,
      by change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _; simp [heg]⟩
  have hk0 : k = 0 := by
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq; subst ht_eq; subst hacc_eq
    dsimp only [sm90_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases k with
    | zero => rfl
    | succ k' => dsimp only at hview; simp [List.getElem?_cons_succ] at hview
  subst hk0
  obtain ⟨m, n, hm_lt, hn_lt, hidx_toInts⟩ := hview_shape
  -- Construct swizzled persistent-tile writer `(w, cid, t=0, iter, box)`
  set mBlk : Nat := (sz.M + 127) / 128
  set mTile : Nat := m / 128
  set nTile : Nat := n / 128
  set mGroup : Nat := mTile / 8
  set mBase : Nat := mGroup * 8
  set mOff : Nat := mTile % 8
  set gSize : Nat := min (mBlk - mBase) 8
  set bIdx : Nat := mGroup * 256 + nTile * gSize + mOff
  have hmTile_lt : mTile < mBlk := by dsimp [mTile, mBlk]; omega
  have hnTile_lt : nTile < 32 := by dsimp [nTile]; omega
  have hgSize_pos : 0 < gSize := by dsimp [gSize, mBase, mGroup]; omega
  have hgSize_le8 : gSize ≤ 8 := Nat.min_le_right _ _
  have hmOff_lt : mOff < gSize := by dsimp [mOff, gSize, mBase, mGroup]; omega
  have hrem_lt256 : nTile * gSize + mOff < 256 := by nlinarith
  have hbIdx_div256 : bIdx / 256 = mGroup := by
    dsimp only [bIdx]; omega
  have hbIdx_mod256 : bIdx % 256 = nTile * gSize + mOff := by
    dsimp only [bIdx]; omega
  have hbIdx_lt : bIdx < mBlk * 32 := by
    have hmBase_le : mGroup * 8 ≤ mBlk := by dsimp [mGroup]; omega
    have hmOff_le : mOff < mBlk - mGroup * 8 := by dsimp [mOff, mGroup]; omega
    have hsum : mBlk = mGroup * 8 + (mBlk - mGroup * 8) := by omega
    dsimp only [bIdx, gSize, mBase]
    by_cases h : mBlk - mGroup * 8 ≤ 8
    · rw [Nat.min_eq_left h]; nlinarith
    · rw [Nat.min_eq_right (by omega)]; omega
  set cid : Dim3 := ⟨bIdx % 132, 0, 0⟩
  set iter : Nat := bIdx / 132
  have hcx_lt : cid.x < 132 := Nat.mod_lt _ (by decide)
  have hcx_nb : cid.x < mBlk * 32 := lt_of_le_of_lt (Nat.mod_le _ _) hbIdx_lt
  have hbIdx_eq : cid.x + iter * 132 = bIdx := by dsimp [cid, iter]; omega
  have hiter_lt : iter < (mBlk * 32 - cid.x - 1) / 132 + 1 := by omega
  have hgrid : InGrid L summary.ntid cid 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [F.hgx]; exact hcx_lt
    · rw [F.hgy]; dsimp [cid]; omega
    · rw [F.hgz]; dsimp [cid]; omega
    · rw [summary_ntid]; decide
  -- Pick write event `w0` (`c0 = 0`) if `n % 128 < 64`, else `w1` (`c0 = 64`)
  set c0 : Nat := if n % 128 < 64 then 0 else 64
  have hc0 : c0 = 0 ∨ c0 = 64 := by dsimp [c0]; split_ifs <;> simp
  set w : WriteEventSummary :=
    if n % 128 < 64 then summary.writes[0]'(by rw [summary_writes_len]; decide)
    else summary.writes[1]'(by rw [summary_writes_len]; decide)
  have hw_mem : w ∈ summary.writes := by dsimp [w]; split_ifs <;> exact List.getElem_mem _
  have hw_for : isStdWriteFor c0 w = true := by
    dsimp [c0, w]; split_ifs
    · exact summary_write0_std
    · exact summary_write1_std
  unfold isStdWriteFor at hw_for
  simp only [Bool.and_eq_true, beq_iff_eq, symTermStructEq_iff] at hw_for
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hspan⟩, hview_w⟩, hboxE⟩, _⟩, hgd_eq⟩, _⟩, hidx_eq⟩, hloop_m⟩ := hw_for
  have hidx_eq' := eq_of_listEqBy (fun a b h => (symTermStructEq_iff a b).mp h) hidx_eq
  cases hloop_eq : w.loop with
  | none => simp [hloop_eq] at hloop_m
  | some l =>
    rw [hloop_eq] at hloop_m
    have hl_eq : l = write0Loop := loopEq_eq hloop_m
    subst hl_eq
    set box : Nat := (m % 128) * 64 + (n % 64)
    have hbox_lt : box < 8192 := by dsimp [box]; omega
    refine ⟨w, hw_mem, hview_w, cid, 0, iter, box, hgrid, ?_, ?_, ?_, ?_, ?_⟩
    · -- InIteration
      rw [hloop_eq]
      dsimp only [LoopSummary.InIteration, write0Loop]
      have hpM_t : cutThreadEnv cuts L cid 0 (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
        simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
      have hcx_t : cutThreadEnv cuts L cid 0 (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [cutThreadEnv, withCutVal, threadEnv]
      obtain ⟨-, -, -, ht16_t, -⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
      refine ⟨_, ht16_t, ?_⟩
      have hcx_nb' : cid.x < (sz.M + 127) / 128 * 32 := hcx_nb
      simp only [hcx_nb', ↓reduceIte]; exact_mod_cast hiter_lt
    · -- InBox
      rw [hboxE]; exact hbox_lt
    · -- HoldsIn w.guard
      rw [hloop_eq, hboxE, hgd_eq]
      set env := cutIterBoxEnv cuts L cid 0 (some write0Loop) iter (some 8192) box
      have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv]
      have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop]
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
      obtain ⟨-, -, ht2_e, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
      have hcx_nb' : cid.x < (sz.M + 127) / 128 * 32 := hcx_nb
      have ht2_1 : evalInt env M₀ t2 = some 1 := by simpa [hcx_nb'] using ht2_e
      obtain ⟨_, _, _, hnBlk_lt, _, _, _, ht5, _, _, ht8, ht10⟩ :=
        eval_tile_coords F hcx_lt hcx_nb hiter_lt hpM_e hcx_e hit0_e
      have hmBase_eq : (cid.x + iter * 132) / 256 * 8 = mBase := by rw [hbIdx_eq, hbIdx_div256]
      have hgSize_eq : min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = gSize := by rw [hmBase_eq]
      have hnBlk_eq : (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = nTile := by
        rw [hgSize_eq, hbIdx_eq, hbIdx_mod256]
        rw [Nat.mul_comm nTile gSize, Nat.mul_add_div hgSize_pos, Nat.div_eq_of_lt hmOff_lt, add_zero]
      have hmOff_eq : (cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = mOff := by
        rw [hgSize_eq, hbIdx_eq, hbIdx_mod256]
        rw [Nat.mul_comm nTile gSize, Nat.mul_add_mod, Nat.mod_eq_of_lt hmOff_lt]
      rw [hmBase_eq] at ht5; rw [hnBlk_eq] at ht8; rw [hmOff_eq] at ht10
      have hrow_eq : (mOff + mBase) * 128 + box / 64 = m := by
        have : mOff + mBase = mTile := by dsimp [mOff, mBase, mGroup]; omega
        dsimp [box]; rw [this]; dsimp [mTile]; omega
      have hcol_eq : nTile * 128 + c0 + box % 64 = n := by
        dsimp [box, c0, nTile]; split_ifs <;> omega
      obtain ⟨hcol32, _, ht11_e, _⟩ := eval_write_coords hc0 hbox_lt hnTile_lt (by rw [hrow_eq]; omega) ht5 ht8 ht10 hbox_e
      rw [hcol_eq] at hcol32; rw [hrow_eq] at ht11_e
      obtain ⟨md, hmd, _, hmd_dims, _, _, _⟩ := F.hmd
      have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 4096 := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have hc_ge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) (writeCol32 c0) (.const 0)) = some 1 := by
        rw [evalInt_setp_s hcol32 (evalInt_const env M₀ 0), toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (by decide) (by decide)]
        simp [Cmp.eval]
      have hc_lt : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) (writeCol32 c0) (.var (.tmapDim 320 0))) = some 1 := by
        rw [evalInt_setp_u hcol32 hdim0]; simp [Cmp.eval, show (n : ℤ) < 4096 by omega]
      have hr_ge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t11 (.const 0)) = some 1 := by
        rw [evalInt_setp_s ht11_e (evalInt_const env M₀ 0), toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (by decide) (by decide)]
        simp [Cmp.eval]
      have hr_lt : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t11 (.var (.tmapDim 320 1))) = some 1 := by
        rw [evalInt_setp_u ht11_e hdim1]; simp [Cmp.eval, show (m : ℤ) < (sz.M : ℤ) by omega]
      exact evalVal_of_evalInt (holdsIn_pbin_and_intro ht2_1
        (holdsIn_pbin_and_intro (holdsIn_pbin_and_intro hc_ge hc_lt) (holdsIn_pbin_and_intro hr_ge hr_lt)))
    · -- runPos < span
      rw [hspan]; simp [runPos]
    · -- indicesAt = some idx.toInts
      rw [hloop_eq, hboxE, hspan, hidx_toInts]
      set env := cutIterBoxEnv cuts L cid 0 (some write0Loop) iter (some 8192) box
      have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop, cutThreadEnv, withCutVal, threadEnv]
      have hit0_e : env (.iter 0) = some (.int (iter : ℤ)) := by
        simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, write0Loop]
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt]
      obtain ⟨_, _, _, _, _, _, _, ht5, _, _, ht8, ht10⟩ :=
        eval_tile_coords F hcx_lt hcx_nb hiter_lt hpM_e hcx_e hit0_e
      have hmBase_eq : (cid.x + iter * 132) / 256 * 8 = mBase := by rw [hbIdx_eq, hbIdx_div256]
      have hgSize_eq : min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = gSize := by rw [hmBase_eq]
      have hnBlk_eq : (cid.x + iter * 132) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = nTile := by
        rw [hgSize_eq, hbIdx_eq, hbIdx_mod256]
        rw [Nat.mul_comm nTile gSize, Nat.mul_add_div hgSize_pos, Nat.div_eq_of_lt hmOff_lt, add_zero]
      have hmOff_eq : (cid.x + iter * 132) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 132) / 256 * 8) 8 = mOff := by
        rw [hgSize_eq, hbIdx_eq, hbIdx_mod256]
        rw [Nat.mul_comm nTile gSize, Nat.mul_add_mod, Nat.mod_eq_of_lt hmOff_lt]
      rw [hmBase_eq] at ht5; rw [hnBlk_eq] at ht8; rw [hmOff_eq] at ht10
      have hrow_eq : (mOff + mBase) * 128 + box / 64 = m := by
        have : mOff + mBase = mTile := by dsimp [mOff, mBase, mGroup]; omega
        dsimp [box]; rw [this]; dsimp [mTile]; omega
      have hcol_eq : nTile * 128 + c0 + box % 64 = n := by
        dsimp [box, c0, nTile]; split_ifs <;> omega
      obtain ⟨_, hcol64, _, ht13_e⟩ := eval_write_coords hc0 hbox_lt hnTile_lt (by rw [hrow_eq]; omega) ht5 ht8 ht10 hbox_e
      rw [hcol_eq] at hcol64; rw [hrow_eq] at ht13_e
      simp [ViewElem.indicesAt, hidx_eq', evalInt_const, ht13_e, hcol64, runPos, bumpLast]

private theorem eval_kTerms {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iter1 box k0 : Nat}
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ)))
    (hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ))
    (hit1_lt : iter1 < 8) (hbox_lt : box < 8192)
    (hk0_mem : k0 ∈ kStages) :
    evalInt env M₀ (kTerm32 k0) = some ((iter1 * 512 + k0 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ (kTerm64 k0) = some ((iter1 * 512 + k0 + box % 64 : ℕ) : ℤ) := by
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit1]
  have ht22 : evalInt env M₀ t22 = some ((iter1 * 512 : ℕ) : ℤ) := by
    dsimp only [t22]
    rw [evalInt_mulLo_s32 hit1_e (evalInt_const env M₀ 512) (by omega) (by omega) (by decide) (by decide) (by omega), Option.some.injEq]
    push_cast; ring
  have ht23 : evalInt env M₀ t23 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t23]
    rw [evalInt_rem_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by decide) (by decide),
      Option.some.injEq]
    omega
  have ht33 : evalInt env M₀ t33 = some ((box % 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht23 (by omega) (by omega)
  have ht34 : evalInt env M₀ t34 = some ((iter1 * 512 : ℕ) : ℤ) := by
    dsimp only [t34]
    have hc := evalInt_cvt_s32_s64_of_lt hit1_e (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 512), Option.some.injEq]; push_cast; omega
  have ht52 : evalInt env M₀ t52 = some ((256 + iter1 * 512 : ℕ) : ℤ) := by
    dsimp only [t52]
    rw [evalInt_add32 (evalInt_const env M₀ 256) ht22, Option.some.injEq]; push_cast; omega
  have hk0_le : k0 ≤ 448 := by
    dsimp only [kStages] at hk0_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk0_mem
    rcases hk0_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · unfold kTerm32
    split_ifs with h0 hlt256 h256
    · rw [beq_iff_eq] at h0; subst h0
      rw [evalInt_add32 ht22 ht23, Option.some.injEq]; push_cast; omega
    · have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t22 (.const k0)) =
          some ((iter1 * 512 + k0 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht22 (evalInt_const env M₀ k0), Option.some.injEq]; push_cast; omega
      rw [evalInt_add32 ha ht23, Option.some.injEq]; push_cast; omega
    · rw [beq_iff_eq] at h256; subst h256
      rw [evalInt_add32 ht52 ht23, Option.some.injEq]; push_cast; omega
    · have hk_ge : 256 ≤ k0 := by omega
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t52 (.const ((k0 : ℤ) - 256))) =
          some ((iter1 * 512 + k0 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht52 (evalInt_const env M₀ _), Option.some.injEq]; push_cast; omega
      rw [evalInt_add32 ha ht23, Option.some.injEq]; push_cast; omega
  · unfold kTerm64
    split_ifs with h0
    · rw [beq_iff_eq] at h0; subst h0
      rw [evalInt_add64 ht33 ht34, Option.some.injEq]; push_cast; omega
    · have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const k0) t33) =
          some ((k0 + box % 64 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ k0) ht33, Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 ha ht34, Option.some.injEq]; push_cast; omega

theorem read_events_land : summary.NestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ r hr
  have F := extract_pre_facts hL hT hSp hpre
  have hr_std : isStdRead r = true := (List.all_eq_true.mp summary_all_reads_std) r hr
  unfold isStdRead at hr_std
  rw [List.any_eq_true] at hr_std
  obtain ⟨k0, hk0_mem, hk0_or⟩ := hr_std
  have hk0_le : k0 ≤ 448 := by
    dsimp only [kStages] at hk0_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk0_mem
    rcases hk0_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [Bool.or_eq_true] at hk0_or
  rcases hk0_or with hA | hB
  · -- Input view 0: `tensor_map_a`
    unfold isStdReadFor at hA
    simp only [show (0 == 0) = true from rfl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      List.isEmpty_iff, symTermStructEq_iff] at hA
    obtain ⟨⟨⟨⟨⟨⟨hbytes, hboxE⟩, _⟩, hgd_eq⟩, haddr_eq⟩, hloop_m⟩, hlift_m⟩ := hA
    cases hloop_eq : r.loop with
    | none => simp [hloop_eq] at hloop_m
    | some l =>
      rw [hloop_eq] at hloop_m
      have hl_eq : l = readLoop := loopEq_eq hloop_m
      subst hl_eq
      cases hlift_eq : r.lift with
      | memory => simp [hlift_eq] at hlift_m
      | unlifted _ => simp [hlift_eq] at hlift_m
      | elems elem sp =>
        rw [hlift_eq] at hlift_m
        cases sp with
        | zero => simp at hlift_m
        | succ sp' =>
          cases sp' with
          | succ _ => simp at hlift_m
          | zero =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hlift_m
            obtain ⟨hview, hidx_eq⟩ := hlift_m
            have hidx_eq' := eq_of_listEqBy (fun a b h => (symTermStructEq_iff a b).mp h) hidx_eq
            unfold StructuralSummary.NestedBoxReadEventLands
            rw [hlift_eq, hloop_eq, hboxE]
            dsimp only
            intro cid t hg
            have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
            have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
              simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
            have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
              simp [cutThreadEnv, withCutVal, threadEnv]
            obtain ⟨-, -, -, ht16_t, ht17_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
            refine ⟨?_, ?_⟩
            · -- NestedTripsCounted
              refine ⟨⟨ht17_t, fun _ _ => trivial⟩, fun _ _ _ => ?_⟩
              exact evalVal_of_evalInt (evalInt_const _ _ 1)
            · intro outers houters iter1 hit1 box hbox hgd layout hlay
              dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
              rcases outers with _ | ⟨iter0, outers'⟩
              · exact False.elim houters
              · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
                dsimp only [LoopSummary.InOuters] at hnil; subst hnil
                rw [ht16_t, Option.some.injEq] at hn0; subst hn0
                dsimp only [LoopSummary.InIteration, readLoop] at hit1
                obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
                rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
                have hiter1_lt' : iter1 < 8 := by omega
                dsimp only [InBox] at hbox
                set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 8192) box
                have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
                    readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
                have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
                    readLoop, cutThreadEnv, withCutVal, threadEnv]
                have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
                have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
                have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
                rw [hgd_eq] at hgd
                obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
                obtain ⟨-, hgd_t28⟩ := holdsIn_pbin_and hgd_rest
                obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_t28
                obtain ⟨-, -, ht2_e, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
                have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
                  have h1 := evalInt_eq_one_of_holdsIn hgd_t2
                  rw [ht2_e, Option.some.injEq] at h1
                  by_contra hnot; simp [hnot] at h1
                have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
                  simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
                obtain ⟨_, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, _, ht4, ht5, ht6, ht7, _, ht10⟩ :=
                  eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
                set mBlk : Nat := (sz.M + 127) / 128
                set bIdx : Nat := cid.x + iter0 * 132
                set mBase : Nat := (bIdx / 256) * 8
                set gSize : Nat := min (mBlk - mBase) 8
                set nBlk : Nat := (bIdx % 256) / gSize
                set mOff : Nat := (bIdx % 256) % gSize
                set rowIdx : Nat := (mOff + mBase) * 128 + box / 64
                set kIdx : Nat := iter1 * 512 + k0 + box % 64
                have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
                have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
                have hrow_s32 : rowIdx < 2 ^ 31 := by
                  have : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
                  dsimp [rowIdx]; omega
                have ht26 : evalInt env M₀ t26 = some ((box / 64 : ℕ) : ℤ) := by
                  dsimp only [t26]
                  have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by omega) (by decide)
                  rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide),
                    Option.some.injEq]; omega
                have hmul_eq : nBlk * gSize + mOff = bIdx % 256 := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod (bIdx % 256) gSize
                have hnBlk_nn : (0 : ℤ) ≤ nBlk := Int.natCast_nonneg _
                have hmul_sub : ((bIdx % 256 : ℕ) : ℤ) - (nBlk : ℤ) * (gSize : ℤ) = (mOff : ℤ) := by
                  have : ((nBlk * gSize + mOff : ℕ) : ℤ) = ((bIdx % 256 : ℕ) : ℤ) := by exact_mod_cast hmul_eq
                  push_cast at this; omega
                have ht27 : evalInt env M₀ t27 = some (rowIdx : ℤ) := by
                  dsimp only [t27]
                  have hng_hi : (nBlk : ℤ) * (gSize : ℤ) < 2 ^ 31 := by
                    have : nBlk * gSize ≤ bIdx % 256 := by omega
                    have : ((nBlk * gSize : ℕ) : ℤ) < 2 ^ 31 := by omega
                    simpa using this
                  have hmul := evalInt_mulLo_s32 ht7 ht6 hnBlk_nn (by omega) (by omega) (by omega) (by omega)
                  have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t4
                      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t7 t6)) = some (mOff : ℤ) := by
                    rw [evalInt_sub_s32 ht4 hmul (by omega) (by omega) (by nlinarith) hng_hi (by omega), hmul_sub]
                  have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
                      (.app2 (.ibin .sub ⟨.s, .w32⟩) t4 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t7 t6)) t5) =
                      some ((mOff + mBase : ℕ) : ℤ) := by
                    rw [evalInt_add32 hsub ht5, Option.some.injEq]; push_cast; omega
                  have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩)
                      (.app2 (.ibin .add ⟨.s, .w32⟩)
                        (.app2 (.ibin .sub ⟨.s, .w32⟩) t4 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t7 t6)) t5)
                      (.const 7)) =
                      some (((mOff + mBase) * 128 : ℕ) : ℤ) := by
                    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
                    rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
                  rw [evalInt_add32 hshl ht26, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
                have ht32 : evalInt env M₀ t32 = some (rowIdx : ℤ) := by
                  dsimp only [t32, t31]
                  have hc26 := evalInt_cvt_s32_s64_of_lt ht26 (by omega) (by omega)
                  have hc5 := evalInt_cvt_s32_s64_of_lt ht5 (by omega) (by omega)
                  have hc10 := evalInt_cvt_s32_s64_of_lt ht10 (by omega) (by omega)
                  have hm5 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t5) (.const 128)) =
                      some ((mBase * 128 : ℕ) : ℤ) := by
                    rw [evalInt_mulLo64 hc5 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
                  have hm10 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t10) (.const 128)) =
                      some ((mOff * 128 : ℕ) : ℤ) := by
                    rw [evalInt_mulLo64 hc10 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
                  have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
                      (.app1 (.cvt true .w32 false .w64 .w64) t26)
                      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t5) (.const 128))) =
                      some ((box / 64 + mBase * 128 : ℕ) : ℤ) := by
                    rw [evalInt_add64 hc26 hm5, Option.some.injEq]; push_cast; omega
                  rw [evalInt_add64 ha1 hm10, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
                obtain ⟨hk32, hk64⟩ := eval_kTerms hit1_e hbox_e hiter1_lt' hbox hk0_mem
                obtain ⟨ma, hma, _, hma_dims, _, hma_base, sa, hsa, hsa_mod, hsa_lt⟩ := F.hma
                have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
                    LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
                have hrow_lt_M : rowIdx < sz.M := by
                  have hcmp := evalInt_setp_u (c := .lt) (w := .w32) ht27 hdim1
                  have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
                  rw [hcmp, Option.some.injEq] at h1
                  by_contra hnot
                  have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
                  simp [Cmp.eval, this] at h1
                have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
                    LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma]
                have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
                    LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hsa]
                have haddr : evalInt env M₀ r.addr =
                    some (((ma.base : ℤ) + ((rowIdx : ℤ) * (sa / 2 : ℕ) + kIdx) * 2) % 2 ^ 64) := by
                  rw [haddr_eq]; dsimp only [t30]
                  exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsa_mod hsa_lt hma_base
                    (by omega) hrow_s32 hk32 ht27
                have helem_idx : elem.indicesAt env M₀ = some [(rowIdx : ℤ), (kIdx : ℤ)] := by
                  simp [ViewElem.indicesAt, hidx_eq', ht32, hk64, kIdx]
                have ht_eq := F.ht; have hacc_eq := F.hacc; have hK := F.hK
                clear hL hT hSp hpre F
                dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
                rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
                dsimp only at ht_eq hacc_eq hK hrow_lt_M
                subst ht_eq; subst hacc_eq
                dsimp only [sm90_bf16_gemm_impl_spec] at hlay
                injection hlay with hlay_eq; subst hlay_eq
                rw [hview, hbytes]
                refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
                intro j hj
                have hj0 : j = 0 := by omega
                subst hj0
                simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
                refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
                intro e he
                rcases e with ⟨em, ek, ⟨⟩⟩
                change [((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
                simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
                obtain ⟨hem, hek⟩ := he
                refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
                dsimp only [memSpec, MemSpec.of]
                have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
                    some (.tensorMap "_ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8__param_4" 0 (.stride 0 2) (.int .w64 true)) := rfl
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                  Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
                  Option.isSome_some, hma, hsa, hem, hek]
  · -- Input view 1: `tensor_map_b`
    unfold isStdReadFor at hB
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, List.isEmpty_iff, symTermStructEq_iff] at hB
    obtain ⟨⟨⟨⟨⟨⟨hbytes, hboxE⟩, _⟩, hgd_eq⟩, haddr_eq⟩, hloop_m⟩, hlift_m⟩ := hB
    cases hloop_eq : r.loop with
    | none => simp [hloop_eq] at hloop_m
    | some l =>
      rw [hloop_eq] at hloop_m
      have hl_eq : l = readLoop := loopEq_eq hloop_m
      subst hl_eq
      cases hlift_eq : r.lift with
      | memory => simp [hlift_eq] at hlift_m
      | unlifted _ => simp [hlift_eq] at hlift_m
      | elems elem sp =>
        rw [hlift_eq] at hlift_m
        cases sp with
        | zero => simp at hlift_m
        | succ sp' =>
          cases sp' with
          | succ _ => simp at hlift_m
          | zero =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hlift_m
            obtain ⟨hview, hidx_eq⟩ := hlift_m
            have hidx_eq' := eq_of_listEqBy (fun a b h => (symTermStructEq_iff a b).mp h) hidx_eq
            unfold StructuralSummary.NestedBoxReadEventLands
            rw [hlift_eq, hloop_eq, hboxE]
            dsimp only
            intro cid t hg
            have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
            have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
              simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
            have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
              simp [cutThreadEnv, withCutVal, threadEnv]
            obtain ⟨-, -, -, ht16_t, ht17_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
            refine ⟨?_, ?_⟩
            · refine ⟨⟨ht17_t, fun _ _ => trivial⟩, fun _ _ _ => ?_⟩
              exact evalVal_of_evalInt (evalInt_const _ _ 1)
            · intro outers houters iter1 hit1 box hbox hgd layout hlay
              dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at houters
              rcases outers with _ | ⟨iter0, outers'⟩
              · exact False.elim houters
              · obtain ⟨⟨n0, hn0, hiter0_lt⟩, hnil⟩ := houters
                dsimp only [LoopSummary.InOuters] at hnil; subst hnil
                rw [ht16_t, Option.some.injEq] at hn0; subst hn0
                dsimp only [LoopSummary.InIteration, readLoop] at hit1
                obtain ⟨n1, hn1, hiter1_lt⟩ := hit1
                rw [evalInt_const, Option.some.injEq] at hn1; subst hn1
                have hiter1_lt' : iter1 < 8 := by omega
                dsimp only [InBox] at hbox
                set env := cutNestedIterBoxEnv cuts L cid t (some readLoop) [iter0] iter1 (some 8192) box
                have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
                    readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
                have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
                    readLoop, cutThreadEnv, withCutVal, threadEnv]
                have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
                have hit1_e : env (.iter 1) = some (.int (iter1 : ℤ)) := by
                  simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
                have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
                rw [hgd_eq] at hgd
                obtain ⟨hgd_t2, _⟩ := holdsIn_pbin_and hgd
                obtain ⟨-, -, ht2_e, -, -⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
                have hcx_nb : cid.x < ((sz.M + 127) / 128) * 32 := by
                  have h1 := evalInt_eq_one_of_holdsIn hgd_t2
                  rw [ht2_e, Option.some.injEq] at h1
                  by_contra hnot; simp [hnot] at h1
                have hiter0_lt' : iter0 < ((sz.M + 127) / 128 * 32 - cid.x - 1) / 132 + 1 := by
                  simp only [hcx_nb, ↓reduceIte] at hiter0_lt; omega
                obtain ⟨_, _, _, hnBlk_lt, _, _, _, _, _, ht7, ht8, _⟩ :=
                  eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit0_e
                set mBlk : Nat := (sz.M + 127) / 128
                set bIdx : Nat := cid.x + iter0 * 132
                set mBase : Nat := (bIdx / 256) * 8
                set gSize : Nat := min (mBlk - mBase) 8
                set nBlk : Nat := (bIdx % 256) / gSize
                set rowIdx : Nat := nBlk * 128 + box / 64
                set kIdx : Nat := iter1 * 512 + k0 + box % 64
                have hrow_lt : rowIdx < 4096 := by dsimp [rowIdx]; omega
                have hk_lt : kIdx < 4096 := by dsimp [kIdx]; omega
                have ht26 : evalInt env M₀ t26 = some ((box / 64 : ℕ) : ℤ) := by
                  dsimp only [t26]
                  have hdiv := evalInt_div_u32 hbox_e (evalInt_const env M₀ 64) (by omega) (by omega) (by decide)
                  rw [evalInt_rem_u32 hdiv (evalInt_const env M₀ 128) (by omega) (by decide) (by decide),
                    Option.some.injEq]; omega
                have ht36 : evalInt env M₀ t36 = some (rowIdx : ℤ) := by
                  dsimp only [t36]
                  rw [evalInt_add32 ht8 ht26, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
                have ht39 : evalInt env M₀ t39 = some (rowIdx : ℤ) := by
                  dsimp only [t39, t31]
                  have hc26 := evalInt_cvt_s32_s64_of_lt ht26 (by omega) (by omega)
                  have hc7 := evalInt_cvt_s32_s64_of_lt ht7 (by omega) (by omega)
                  have hm7 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t7) (.const 128)) =
                      some ((nBlk * 128 : ℕ) : ℤ) := by
                    rw [evalInt_mulLo64 hc7 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
                  rw [evalInt_add64 hc26 hm7, Option.some.injEq]; dsimp [rowIdx]; push_cast; omega
                obtain ⟨hk32, hk64⟩ := eval_kTerms hit1_e hbox_e hiter1_lt' hbox hk0_mem
                obtain ⟨mb, hmb, _, _, _, hmb_base, sb, hsb, hsb_mod, hsb_lt⟩ := F.hmb
                have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
                    LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb]
                have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by
                  simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
                    LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
                have haddr : evalInt env M₀ r.addr =
                    some (((mb.base : ℤ) + ((rowIdx : ℤ) * (sb / 2 : ℕ) + kIdx) * 2) % 2 ^ 64) := by
                  rw [haddr_eq]; dsimp only [t38]
                  exact eval_tma_2d_addr hbase_e hstr_e (by decide) (by decide) hsb_mod hsb_lt hmb_base
                    (by omega) (by omega) hk32 ht36
                have helem_idx : elem.indicesAt env M₀ = some [(rowIdx : ℤ), (kIdx : ℤ)] := by
                  simp [ViewElem.indicesAt, hidx_eq', ht39, hk64, kIdx]
                have ht_eq := F.ht; have hacc_eq := F.hacc; have hN := F.hN; have hK := F.hK
                clear hL hT hSp hpre F
                dsimp only [memSpec, MemSpec.of] at sz s i layout hlay
                rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
                dsimp only at ht_eq hacc_eq hN hK
                subst ht_eq; subst hacc_eq
                dsimp only [sm90_bf16_gemm_impl_spec] at hlay
                injection hlay with hlay_eq; subst hlay_eq
                rw [hview, hbytes]
                refine ⟨_, rfl, _, rfl, _, helem_idx, _, haddr, by decide, ?_⟩
                intro j hj
                have hj0 : j = 0 := by omega
                subst hj0
                simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
                refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
                intro e he
                rcases e with ⟨en, ek, ⟨⟩⟩
                change [((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
                simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
                obtain ⟨hen, hek⟩ := he
                refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
                dsimp only [memSpec, MemSpec.of]
                have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
                    some (.tensorMap "_ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8__param_5" 0 (.stride 0 2) (.int .w64 true)) := rfl
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                  Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b,
                  Option.isSome_some, hmb, hsb, hen, hek]

/-! ## 6. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.NestedBoxAllStructural (memSpec (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold
  writes_land := writes_land
  read_events_land := read_events_land
  one_writer := one_writer
  elements_written := elements_written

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

end DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Structural
