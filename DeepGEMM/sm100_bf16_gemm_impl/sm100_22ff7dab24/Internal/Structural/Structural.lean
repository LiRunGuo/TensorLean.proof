import DeepGEMM.sm100_bf16_gemm_impl.sm100_22ff7dab24.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm100_bf16_gemm_impl` (`sm100_22ff7dab24`, Normal bf16-output persistent TMA GEMM). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj128ELj256ELj64ELj1ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb0ELb0ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm
  (sm100_bf16_gemm_impl_spec)
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types (GemmType)

namespace DeepGEMM.sm100_bf16_gemm_impl.sm100_22ff7dab24.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Structural Recognizers -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 4)
private def t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t1))
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 148))
private def t4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t3)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.const 4)) (SymTerm.const 268435440)
private def t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t5)) (SymTerm.const 16))
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t4) (SymTerm.const 255)) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w16 }) (t7) (SymTerm.const 256)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t4) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t7) (t6)))) (SymTerm.const 255)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (t11)) (SymTerm.const 7)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 128))
private def t15 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 0)
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.var (Var.tmapDim 320 1)))
private def t18 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t14)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))))) (SymTerm.const 2)) (SymTerm.const 464320789)) (SymTerm.const 2))) (SymTerm.const 1))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t20)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.const 1)
private def t23 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t21))) (SymTerm.const 2147483647))

private def rBoxRem : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def rBoxRem64 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (rBoxRem)
private def rBoxDiv : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def rBoxRowA : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (rBoxDiv) (SymTerm.const 128)
private def rRowA32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (t11)) (SymTerm.const 7)) (rBoxRowA)
private def rRowAGuard : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (rRowA32) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (rRowA32) (SymTerm.var (Var.tmapDim 64 1)))
private def rRowAOff : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (rRowA32)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def rRowAIdx : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (rBoxRowA)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t11)) (SymTerm.const 128))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t5)) (SymTerm.const 128))
private def rBoxRowB : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (rBoxDiv) (SymTerm.const 256)
private def rRowB32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (rBoxRowB)
private def rRowBGuard : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (rRowB32) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (rRowB32) (SymTerm.var (Var.tmapDim 192 1)))
private def rRowBOff : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (rRowB32)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def rRowBIdx : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (rBoxRowB)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t7))) (SymTerm.const 256))

private def writeCol32 (c0 : Nat) : SymTerm :=
  if c0 == 0 then
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (t9)
  else
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const c0)) (t9)

private def writeCol64 (c0 : Nat) : SymTerm :=
  SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (writeCol32 c0)

private def writeGuard (c0 : Nat) : SymTerm :=
  SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
    (SymTerm.app2 (Fn2.pbin (PBin.and))
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (writeCol32 c0) (SymTerm.const 0))
        (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (writeCol32 c0) (SymTerm.var (Var.tmapDim 320 0))))
      (t16))

private def writeAddr (c0 : Nat) : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
    (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.var (Var.tmapBase 320))
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (writeCol64 c0) (SymTerm.const 2)))
    (t19)

private def write0Loop : LoopSummary :=
  { depth := 0, trips := t22, tripsHold := t23, site := 1478, entry := t2 }

private def readLoop : LoopSummary :=
  { depth := 0, trips := t22, tripsHold := t23, site := 94, entry := t2 }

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

private def cStages : List Nat := [0, 64, 128, 192]

private def isStdWriteFor (c0 : Nat) (w : WriteEventSummary) : Bool :=
  w.bytes == 2 && w.span == 1 && w.elem.view == 0 && w.boxElems == some 8192 && !w.atomic &&
  symTermStructEq w.guard (writeGuard c0) && symTermStructEq w.addr (writeAddr c0) &&
  listEqBy symTermStructEq w.elem.indices [SymTerm.const 0, t18, writeCol64 c0] &&
  match w.loop with
  | some l => loopEq l write0Loop
  | none => false

private def isStdWrite (w : WriteEventSummary) : Bool :=
  cStages.any (fun c0 => isStdWriteFor c0 w)

private def kTerm32 (k0 : Nat) : SymTerm :=
  if k0 == 0 then rBoxRem
  else SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const k0) (rBoxRem)

private def kTerm64 (k0 : Nat) : SymTerm :=
  if k0 == 0 then rBoxRem64
  else SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const k0) (rBoxRem64)

private def isStdReadA (k0 : Nat) (r : ReadEventSummary) : Bool :=
  let kt32 := kTerm32 k0
  let expectedGuard :=
    SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.pbin (PBin.and))
          (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kt32) (SymTerm.const 0))
          (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kt32) (SymTerm.var (Var.tmapDim 64 0))))
        (rRowAGuard))
  let expectedAddr :=
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase 64))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kt32))
          (SymTerm.const 2)))
      (rRowAOff)
  r.bytes == 2 && r.boxElems == some 8192 && r.cells.isEmpty &&
  symTermStructEq r.guard expectedGuard &&
  symTermStructEq r.addr expectedAddr &&
  (match r.loop with | some l => loopEq l readLoop | none => false) &&
  (match r.lift with
  | .elems e 1 => e.view == 0 && listEqBy symTermStructEq e.indices [rRowAIdx, kTerm64 k0]
  | _ => false)

private def isStdReadB (k0 : Nat) (r : ReadEventSummary) : Bool :=
  let kt32 := kTerm32 k0
  let expectedGuard :=
    SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.pbin (PBin.and))
          (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kt32) (SymTerm.const 0))
          (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kt32) (SymTerm.var (Var.tmapDim 192 0))))
        (rRowBGuard))
  let expectedAddr :=
    SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase 192))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kt32))
          (SymTerm.const 2)))
      (rRowBOff)
  r.bytes == 2 && r.boxElems == some 16384 && r.cells.isEmpty &&
  symTermStructEq r.guard expectedGuard &&
  symTermStructEq r.addr expectedAddr &&
  (match r.loop with | some l => loopEq l readLoop | none => false) &&
  (match r.lift with
  | .elems e 1 => e.view == 1 && listEqBy symTermStructEq e.indices [rRowBIdx, kTerm64 k0]
  | _ => false)

private def kStages : List Nat := (List.range 64).map (· * 64)

private def isStdRead (r : ReadEventSummary) : Bool :=
  kStages.any (fun k0 => isStdReadA k0 r || isStdReadB k0 r)

private theorem summary_ntid : summary.ntid = 256 := by decide
private theorem summary_params : summary.params = [(8, Width.w32)] := by decide
private theorem summary_cutLines : summary.cutLines = [] := by decide
private theorem summary_writes_len : summary.writes.length = 4 := by decide
private theorem summary_write0_std : isStdWriteFor 0 (summary.writes[0]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_write1_std : isStdWriteFor 64 (summary.writes[1]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_write2_std : isStdWriteFor 128 (summary.writes[2]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_write3_std : isStdWriteFor 192 (summary.writes[3]'(by rw [summary_writes_len]; decide)) = true := by decide
private theorem summary_all_writes_std : summary.writes.all isStdWrite = true := by decide
private theorem summary_all_reads_std : summary.reads.all isStdRead = true := by decide

/-! ## 2. Bitwise & Arithmetic Helpers -/

private theorem bumpLast_zero_local : ∀ xs : List ℤ, bumpLast xs 0 = xs
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: ys => by simp [bumpLast, bumpLast_zero_local (y :: ys)]

private theorem nat_and_255 (x : Nat) : x &&& 255 = x % 256 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 8
  simpa using this

private theorem nat_and_268435440 (x : Nat) (hx : x < 2 ^ 28) :
    x &&& 268435440 = (x / 16) * 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : ((x / 16) * 16).testBit i = if i < 4 then false else x.testBit i := by
    have h1 : (x / 16) * 16 = 2 ^ 4 * (x / 16) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs with hlt
    · simp
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (i - 4) = i by omega]
  rw [hR]
  by_cases hi4 : i < 4
  · have hm : (268435440 : Nat).testBit i = false := by
      interval_cases i <;> decide
    simp [hi4, hm]
  · by_cases hi28 : i < 28
    · have hm : (268435440 : Nat).testBit i = true := by
        have hsum : (268435440 : Nat) = 2 ^ 4 * (2 ^ 24 - 1) + 0 := by decide
        rw [hsum, Nat.testBit_two_pow_mul_add _ (by decide)]
        have : ¬ (i < 4) := hi4
        simp only [this, ↓reduceIte]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi4, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28 ≤ i)))
      simp [hi4, hxb]

private theorem nat_magic_div148 (x : Nat) (hx : x < 2 ^ 28) :
    (((x / 4) * 464320789) / 4294967296) / 4 = x / 148 := by
  omega

section EvalHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_eq_one_of_holdsIn {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : SymTerm}
    (h : HoldsIn env M₀ p) : evalInt env M₀ p = some 1 := by
  dsimp only [HoldsIn] at h
  simp [evalInt, h]

private theorem holdsIn_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M₀ (.app2 (.pbin .and) a b)) :
    HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  dsimp only [HoldsIn, SymTerm.evalVal] at h ⊢
  cases ha : SymTerm.evalVal env M₀ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : SymTerm.evalVal env M₀ b with
    | none => simp [ha, hb] at h
    | some vb =>
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
      cases va with
      | int xa =>
        cases vb with
        | int xb =>
          rw [fn2_evalVal_pbin] at h
          simp only [Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
          by_cases h1 : (xa == 1) && (xb == 1)
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact ⟨by rw [h1.1], by rw [h1.2]⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
            omega
        | num f v =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.num f v) = some (.int 0) := by
            dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
            simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
              ↓reduceIte, show (Val.num f v == Val.int 1) = false from rfl, Bool.and_false, Bool.false_eq_true]
          rw [h0] at h; cases h
        | pair lo hi =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.pair lo hi) = some (.int 0) := by
            dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
            simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
              ↓reduceIte, show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.and_false, Bool.false_eq_true]
          rw [h0] at h; cases h
      | num f v =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.num f v) vb = some (.int 0) := by
          dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
          simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
            ↓reduceIte, show (Val.num f v == Val.int 1) = false from rfl, Bool.false_and, Bool.false_eq_true]
        rw [h0] at h; cases h
      | pair lo hi =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.pair lo hi) vb = some (.int 0) := by
          dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
          simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
            ↓reduceIte, show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.false_and, Bool.false_eq_true]
        rw [h0] at h; cases h

private theorem evalInt_not_b32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 32) :
    evalInt env M₀ (.app1 (.iun .not ⟨.b, .w32⟩) a) = some ((2 ^ 32 - 1 - va : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Option.map_some, Width.bits, Option.some.injEq]
  omega

private theorem evalInt_mulHi_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulHi ⟨.u, .w32⟩) a b) = some (((va * vb) / 2 ^ 32 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hlt : (va * vb) / 2 ^ 32 < 2 ^ 32 := by
    have : va * vb < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hva hvb
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr this
  have h1 : (va : ℤ) * (vb : ℤ) / 2 ^ 32 = (((va * vb) / 2 ^ 32 : ℕ) : ℤ) := by
    rw [← Int.natCast_mul]
    change ((va * vb : ℕ) : ℤ) / ((2 ^ 32 : ℕ) : ℤ) = _
    rw [← Int.natCast_ediv]
  rw [h1]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_neg_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 31) :
    evalInt env M₀ (.app1 (.iun .neg ⟨.s, .w32⟩) a) = some ((-(va : ℤ)) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Option.map_some, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16) a) = some ((va % 65536 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Option.map_some, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 65536) :
    evalInt env M₀ (.app1 (.cvt false .w16 false .w32 .w32) a) = some (va : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Option.map_some, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.some.injEq]
  omega

private theorem evalInt_and_b16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) a b) = some ((va &&& vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, bitsOf, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hva' : (va : ℤ) < 2 ^ 16 := by omega
  have hvb' : (vb : ℤ) < 2 ^ 16 := by omega
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hva',
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hvb',
    Int.toNat_natCast, Int.toNat_natCast]
  have hlt : va &&& vb < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_div_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb0 : 0 < vb) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w16⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show (vb : ℤ) ≠ 0 by omega, ↓reduceIte, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := Nat.div_le_self va vb; omega)

private theorem evalInt_mulLo_s16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 32768) (hvb : vb < 32768) (hprod : va * vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
    Option.some.injEq]
  rw [toSigned_eq_self (w := .w16) (by omega) (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w16) (by omega) (by simp [Width.bits]; omega)]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; ring]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_sub_s16_wrap {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some (((va : ℤ) - (vb : ℤ)) % 65536) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
    Option.some.injEq]
  have h1 : toSigned .w16 (va : ℤ) ≡ (va : ℤ) [ZMOD 65536] := by
    simp only [toSigned, Width.bits, Int.ModEq]; split_ifs <;> omega
  have h2 : toSigned .w16 (vb : ℤ) ≡ (vb : ℤ) [ZMOD 65536] := by
    simp only [toSigned, Width.bits, Int.ModEq]; split_ifs <;> omega
  exact h1.sub h2

private theorem evalInt_mulWide_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w16⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, Option.map_some, ITy.read, Width.dbl, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; ring]
  have hlt : va * vb < 2 ^ 32 := by nlinarith
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_setp_le_s64_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some (va % 2 ^ 64)) (hb : evalInt env M₀ b = some (vb % 2 ^ 64))
    (hva_lo : -(2 ^ 63 : ℤ) ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : -(2 ^ 63 : ℤ) ≤ vb) (hvb_hi : vb < 2 ^ 63) (hle : va ≤ vb) :
    evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) a b) = some 1 := by
  rw [evalInt_setp_s (c := .le) (w := .w64) ha hb]
  have hts : ∀ x : ℤ, -(2 ^ 63 : ℤ) ≤ x → x < 2 ^ 63 → toSigned .w64 (x % 2 ^ 64) = x := by
    intro x hlo hhi; simp only [toSigned, Width.bits]
    by_cases hnn : 0 ≤ x
    · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
    · have hm : x % 2 ^ 64 = x + 2 ^ 64 := by
        have h1 : (x + 2 ^ 64) % 2 ^ 64 = x + 2 ^ 64 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [← h1]; simp
      rw [hm]; split_ifs <;> omega
  rw [hts va hva_lo hva_hi, hts vb hvb_lo hvb_hi, Option.some.injEq]
  simp only [Cmp.eval, hle, decide_true, ↓reduceIte]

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
    dsimp only [sm100_bf16_gemm_impl_spec] at hlay <;>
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
  hgx     : L.nctaid.x = 148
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

set_option maxHeartbeats 800000 in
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
    | mGroupedContiguous | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec] at hpre_raw
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | normal | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
  | false =>
    cases t with
    | mGroupedContiguous | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | normal =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hM_in, hN_in, hK_in, hG_in, _, _, hGrid_in, _, _, hHolds_in⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hM_in hN_in hK_in hG_in hGrid_in
      have hp8_eq : paramInt L 8 .w32 = (M : ℤ) := by omega
      have hN_eq : N = 4096 := by omega
      have hK_eq : K = 4096 := by omega
      have hG_eq : G = 1 := by omega
      have hgx_eq : L.nctaid.x = 148 := by omega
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
        | none => rw [he] at hH0; dsimp only [SrcValue.Same] at hH0; cases hH0
        | some sv =>
          rw [he] at hH0
          cases sv with
          | int z =>
            simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0
            subst hH0; rfl
          | pointer _ _ | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
          | real _ => exact False.elim (eval_and_ne_real he)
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
      dsimp only [memSpec, MemSpec.of] at hSp
      obtain ⟨_, _, _, _, _, hall⟩ := hSp
      have ⟨_, _, _, htmaps, _, _, _⟩ := hall { t := .normal, M, N, K, G, Ks, accumulate := false } s i hpre_orig
      obtain ⟨ht_in, _⟩ := htmaps _ rfl
      dsimp only [sm100_bf16_gemm_impl_spec] at ht_in
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
      rcases ht_in with ⟨ha_map, hb_map, hd_map, _⟩
      have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, M] ∧
          ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
          ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
        have hv := ha_map.1 _ rfl ⟨⟨0, hM_pos⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
          (params[5]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : ma.dims = [4096, M] := by
          cases hd0 : ma.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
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
          | cons sa ss => cases ss with
            | nil => exact ⟨sa, rfl, hsf sa (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : ma.elem = .w16 := by
          change some Width.w16 = some ma.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hsa⟩
      have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [4096, 4096] ∧
          mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
          ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
        have hv := hb_map.1 _ rfl ⟨⟨0, show 0 < N by omega⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
          (params[6]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : mb.dims = [4096, 4096] := by
          cases hd0 : mb.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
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
          | cons sb ss => cases ss with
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
          (params[7]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : md.dims = [4096, M] := by
          cases hd0 : md.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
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
          | cons sd ss => cases ss with
            | nil => exact ⟨sd, rfl, hsf sd (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : md.elem = .w16 := by
          change some Width.w16 = some md.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hsd⟩
      exact ⟨rfl, rfl, hload8, hM_pos, hM_lt, hN_eq, hK_eq, hG_eq, hgx_eq, hgy_eq, hgz_eq, hma, hmb, hmd⟩

/-! ## 4. Scheduler, Swizzle & TMA Address Evaluation -/

private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let numBlocks : Nat := mBlk * 16
    evalInt env M₀ t0 = some (mBlk : ℤ) ∧
    evalInt env M₀ t1 = some (numBlocks : ℤ) ∧
    evalInt env M₀ t2 = some (if cx < numBlocks then 1 else 0) ∧
    (cx < numBlocks →
      let q : Nat := (numBlocks - cx - 1) / 148
      evalInt env M₀ t22 = some ((q + 1 : ℕ) : ℤ) ∧ HoldsIn env M₀ t23) := by
  intro mBlk numBlocks
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hnb_lo : 16 ≤ numBlocks := by dsimp [numBlocks]; omega
  have hnb_hi : numBlocks ≤ 2 ^ 28 := by dsimp [numBlocks]; omega
  have hpM_e : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hpM]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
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
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (4 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht0, Option.some.injEq]
    dsimp [numBlocks]; push_cast; omega
  have ht2 : evalInt env M₀ t2 = some (if cx < numBlocks then 1 else 0) := by
    dsimp only [t2]
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hcx_e ht1
    rw [evalInt_pnot hge, Option.some.injEq]
    simp only [Cmp.eval]
    by_cases h : cx < numBlocks
    · have : ¬ ((cx : ℤ) ≥ (numBlocks : ℤ)) := by omega
      simp [h, this]
    · have : (cx : ℤ) ≥ (numBlocks : ℤ) := by omega
      simp [h, this]
  refine ⟨ht0, ht1, ht2, fun hcx_nb => ?_⟩
  intro q
  have hrem_lt : numBlocks - cx - 1 < 2 ^ 28 := by omega
  have hq_lt : q < 2 ^ 21 := by dsimp [q]; omega
  have hnot := evalInt_not_b32 hcx_e (by omega)
  have hadd_not : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1
      (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) =
      some ((numBlocks - cx - 1 : ℕ) : ℤ) := by
    rw [evalInt_add32 ht1 hnot, Option.some.injEq]
    have h1 : (numBlocks : ℤ) + ((2 ^ 32 - 1 - cx : ℕ) : ℤ) =
        ((numBlocks - cx - 1 : ℕ) : ℤ) + 2 ^ 32 := by omega
    rw [h1, Int.add_emod_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  have hshr1 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2)) =
      some (((numBlocks - cx - 1) / 4 : ℕ) : ℤ) := by
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hadd_not, Option.some.injEq]; omega
  have hmulhi := evalInt_mulHi_u32 hshr1 (evalInt_const env M₀ 464320789) (by omega) (by decide)
  have hshr2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .mulHi ⟨.u, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2))
        (.const 464320789)) (.const 2)) = some (q : ℤ) := by
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hmulhi, Option.some.injEq]
    have hmag := nat_magic_div148 (numBlocks - cx - 1) hrem_lt
    dsimp only [q]
    have hdiv_eq : ((((numBlocks - cx - 1) / 4 * 464320789) / 2 ^ 32 : ℕ) : ℤ) / 2 ^ 2 =
        ((((numBlocks - cx - 1) / 4 * 464320789) / 4294967296) / 4 : ℕ) := by omega
    rw [hdiv_eq, hmag]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hneg := evalInt_neg_s32 hshr2 (by omega)
  have hneg1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app1 (.iun .neg ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.ibin .mulHi ⟨.u, .w32⟩)
            (.app2 (.shr ⟨.u, .w32⟩)
              (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2))
            (.const 464320789)) (.const 2))) (.const 1)) = some ((1 - (q : ℤ)) % 2 ^ 32) := by
    rw [evalInt_add32 hneg (evalInt_const env M₀ 1), Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; ring_nf
  have ht20 : evalInt env M₀ t20 = some ((1 - (q : ℤ)) % 2 ^ 64) := by
    dsimp only [t20]
    rw [evalInt_cvt_s32_s64 hneg1, Int.emod_emod, Option.some.injEq]
    have hts : toSigned .w32 ((1 - (q : ℤ)) % 2 ^ 32) = 1 - (q : ℤ) := by
      simp only [toSigned, Width.bits]
      by_cases hnn : 0 ≤ (1 - (q : ℤ))
      · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
      · have hm : (1 - (q : ℤ)) % 2 ^ 32 = (1 - (q : ℤ)) + 2 ^ 32 := by
          have h1 : ((1 - (q : ℤ)) + 2 ^ 32) % 2 ^ 32 = (1 - (q : ℤ)) + 2 ^ 32 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [← h1]; simp
        rw [hm]; split_ifs <;> omega
    rw [hts]
  have ht21 : evalInt env M₀ t21 = some (q : ℤ) := by
    dsimp only [t21]
    rw [evalInt_sub64 (evalInt_const env M₀ 1) ht20, Option.some.injEq]
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, show (1 : ℤ) - (1 - (q : ℤ)) = (q : ℤ) by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht22 : evalInt env M₀ t22 = some ((q + 1 : ℕ) : ℤ) := by
    dsimp only [t22]
    rw [evalInt_add64 ht21 (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega
  have ht23 : HoldsIn env M₀ t23 := by
    dsimp only [t23]
    have hc1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) t20 (.const 1)) = some 1 :=
      evalInt_setp_le_s64_signed (va := 1 - (q : ℤ)) (vb := 1) ht20
        (by simpa using evalInt_const env M₀ 1) (by omega) (by omega) (by decide) (by decide) (by omega)
    have hrem1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t21 (.const 1)) = some 0 := by
      have h := evalInt_rem_s64 (d := 1) ht21 (by omega) (by omega) (by decide) (by decide)
      simpa using h
    have hc2 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) t21 (.const 1)) (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .eq) (w := .w64) hrem1 (evalInt_const env M₀ 0)]
      simp [toSigned, Cmp.eval]
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t21) = some (q : ℤ) := by
      rw [evalInt_mulLo64 (evalInt_const env M₀ 1) ht21, Option.some.injEq]; omega
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t20
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t21)) = some ((1 : ℤ) % 2 ^ 64) := by
      rw [evalInt_add64 ht20 hmul, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, show (1 - (q : ℤ)) + (q : ℤ) = 1 by ring]
    have hc3 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t20 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t21))
        (.const 2147483647)) = some 1 :=
      evalInt_setp_le_s64_signed (va := 1) (vb := 2147483647) hadd
        (by simpa using evalInt_const env M₀ 2147483647) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) t20 (.const 1))
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t21 (.const 1)) (.const 0))) = some 1 := by
      rw [evalInt_pbin_and hc1 hc2]; rfl
    have h123 : evalInt env M₀ (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) t20 (.const 1))
          (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t21 (.const 1)) (.const 0)))
        (.app2 (.setp .le ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) t20 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t21))
          (.const 2147483647))) = some 1 := by
      rw [evalInt_pbin_and h12 hc3]; rfl
    exact evalVal_of_evalInt h123
  exact ⟨ht22, ht23⟩

private theorem eval_tile_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hcx_nb : cx < ((sz.M + 127) / 128) * 16)
    (hiter0_lt : iter0 < (((sz.M + 127) / 128) * 16 - cx - 1) / 148 + 1)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cx + iter0 * 148
    let mBase : Nat := (bIdx / 256) * 16
    let gSize : Nat := min (mBlk - mBase) 16
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    bIdx < mBlk * 16 ∧ 1 ≤ gSize ∧ gSize ≤ 16 ∧ nBlk < 16 ∧ mOff < gSize ∧ mBase + mOff < mBlk ∧
    evalInt env M₀ t3 = some (bIdx : ℤ) ∧
    evalInt env M₀ t4 = some ((bIdx % 65536 : ℕ) : ℤ) ∧
    evalInt env M₀ t6 = some (gSize : ℤ) ∧
    evalInt env M₀ t7 = some (nBlk : ℤ) ∧
    evalInt env M₀ t8 = some ((nBlk * 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t11 = some (mOff : ℤ) ∧
    evalInt env M₀ t5 = some (mBase : ℤ) := by
  intro mBlk bIdx mBase gSize nBlk mOff
  have hM_pos := F.hM_pos
  have hM_lt := F.hM_lt
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 24 := by dsimp [mBlk]; omega
  have hnb_hi : mBlk * 16 ≤ 2 ^ 28 := by omega
  have hbIdx_lt : bIdx < mBlk * 16 := by
    have : iter0 ≤ (mBlk * 16 - cx - 1) / 148 := by omega
    have hmul : iter0 * 148 ≤ mBlk * 16 - cx - 1 := by
      have h1 := Nat.mul_le_mul_right 148 this
      have h2 := Nat.div_mul_le_self (mBlk * 16 - cx - 1) 148
      omega
    dsimp [bIdx]; omega
  have hbIdx_hi : bIdx < 2 ^ 28 := by omega
  have hmBase_lt : mBase < mBlk := by dsimp [mBase]; omega
  have hgSize_lo : 1 ≤ gSize := by dsimp [gSize]; omega
  have hgSize_hi : gSize ≤ 16 := Nat.min_le_right _ _
  have hmOff_lt : mOff < gSize := Nat.mod_lt _ (by omega)
  have hmSum_lt : mBase + mOff < mBlk := by dsimp [gSize] at hmOff_lt; omega
  have hnBlk_lt : nBlk < 16 := by
    dsimp only [nBlk, gSize]
    by_cases hle : mBlk - mBase ≤ 16
    · have hmin : min (mBlk - mBase) 16 = mBlk - mBase := Nat.min_eq_left hle
      rw [hmin]
      have hrem_lt : bIdx % 256 < (mBlk - mBase) * 16 := by
        have h1 : mBase * 16 = (bIdx / 256) * 256 := by dsimp [mBase]; omega
        have h2 : (bIdx / 256) * 256 + bIdx % 256 = bIdx := by
          have := Nat.div_add_mod bIdx 256; omega
        have h3 : mBase * 16 + (mBlk - mBase) * 16 = mBlk * 16 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hrem_lt)
    · have hmin : min (mBlk - mBase) 16 = 16 := Nat.min_eq_right (by omega)
      rw [hmin]; omega
  obtain ⟨ht0, _, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hit0]
  have ht3 : evalInt env M₀ t3 = some (bIdx : ℤ) := by
    dsimp only [t3]
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 148)) =
        some ((iter0 * 148 : ℕ) : ℤ) := by
      rw [evalInt_mulLo32 hit0_e (evalInt_const env M₀ 148), Option.some.injEq]
      have : iter0 * 148 < 2 ^ 28 := by dsimp [bIdx] at hbIdx_hi; omega
      push_cast; omega
    rw [evalInt_add32 hcx_e hmul, Option.some.injEq]
    dsimp [bIdx]; push_cast; omega
  have ht4 : evalInt env M₀ t4 = some ((bIdx % 65536 : ℕ) : ℤ) := by
    dsimp only [t4]; exact evalInt_cvt_u32_u16 ht3
  have ht5 : evalInt env M₀ t5 = some (mBase : ℤ) := by
    dsimp only [t5]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t3 (.const 4)) = some ((bIdx / 16 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t3 (.const (4 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht3, Option.some.injEq]; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    rw [Int.toNat_natCast]
    have hand := nat_and_268435440 (bIdx / 16) (by omega)
    have hdiv : (bIdx / 16) / 16 = bIdx / 256 := by omega
    rw [show (268435440 : ℤ).toNat = 268435440 from rfl, hand, hdiv]
  have ht6 : evalInt env M₀ t6 = some (gSize : ℤ) := by
    dsimp only [t6]
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t5) = some ((mBlk - mBase : ℕ) : ℤ) := by
      rw [evalInt_sub32 ht0 ht5, Option.some.injEq]; omega
    have hmin : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t5) (.const 16)) = some (gSize : ℤ) := by
      rw [evalInt_min_u32 hsub (evalInt_const env M₀ 16), Option.some.injEq]
      dsimp [gSize]
      rw [show min ((mBlk - mBase : ℕ) : ℤ) (16 : ℤ) = ((min (mBlk - mBase) 16 : ℕ) : ℤ) by omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalInt_cvt_u32_u16 hmin, Option.some.injEq]; omega
  have ht7 : evalInt env M₀ t7 = some (nBlk : ℤ) := by
    dsimp only [t7]
    have hand := evalInt_and_b16 ht4 (evalInt_const env M₀ 255) (Nat.mod_lt _ (by decide)) (by decide)
    rw [nat_and_255, show (bIdx % 65536) % 256 = bIdx % 256 by omega] at hand
    exact evalInt_div_u16 hand ht6 (by omega) (by omega) (by omega)
  have ht8 : evalInt env M₀ t8 = some ((nBlk * 256 : ℕ) : ℤ) := by
    dsimp only [t8]
    exact evalInt_mulWide_u16 ht7 (evalInt_const env M₀ 256) (by omega) (by decide)
  have ht11 : evalInt env M₀ t11 = some (mOff : ℤ) := by
    dsimp only [t11]
    have hmul := evalInt_mulLo_s16 ht7 ht6 (by omega) (by omega) (by nlinarith)
    have hsub := evalInt_sub_s16_wrap ht4 hmul (Nat.mod_lt _ (by decide)) (by nlinarith)
    have hng_le : nBlk * gSize ≤ bIdx % 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (bIdx % 256) gSize
    have hsub_nat : (((bIdx % 65536 : ℕ) : ℤ) - ((nBlk * gSize : ℕ) : ℤ)) % 65536 =
        (((bIdx % 65536 + 65536 - nBlk * gSize) % 65536 : ℕ) : ℤ) := by omega
    rw [hsub_nat] at hsub
    have hcvt := evalInt_cvt_u16_u32 hsub (Nat.mod_lt _ (by decide))
    rw [evalInt_and32_b hcvt (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    rw [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
    have hmod256 : ((bIdx % 65536 + 65536 - nBlk * gSize) % 65536) % 256 = mOff := by
      have h1 : (bIdx % 65536 + 65536 - nBlk * gSize) % 256 = (bIdx % 256) - nBlk * gSize := by omega
      have h2 : ((bIdx % 65536 + 65536 - nBlk * gSize) % 65536) % 256 = (bIdx % 65536 + 65536 - nBlk * gSize) % 256 := by omega
      have h3 : nBlk * gSize + mOff = bIdx % 256 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (bIdx % 256) gSize
      omega
    exact_mod_cast hmod256
  exact ⟨hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, hmSum_lt, ht3, ht4, ht6, ht7, ht8, ht11, ht5⟩

private theorem eval_write_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx iter0 box c0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hcx_nb : cx < ((sz.M + 127) / 128) * 16)
    (hiter0_lt : iter0 < (((sz.M + 127) / 128) * 16 - cx - 1) / 148 + 1)
    (hbox : box < 8192)
    (hc0 : c0 ∈ cStages)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ)))
    (hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ)) :
    let mBlk : Nat := (sz.M + 127) / 128
    let bIdx : Nat := cx + iter0 * 148
    let mBase : Nat := (bIdx / 256) * 16
    let gSize : Nat := min (mBlk - mBase) 16
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    let col : Nat := nBlk * 256 + c0 + box % 64
    let row : Nat := (mBase + mOff) * 128 + box / 64
    evalInt env M₀ (writeCol32 c0) = some (col : ℤ) ∧
    evalInt env M₀ (writeCol64 c0) = some (col : ℤ) ∧
    evalInt env M₀ t14 = some (row : ℤ) ∧
    evalInt env M₀ t18 = some (row : ℤ) := by
  intro mBlk bIdx mBase gSize nBlk mOff col row
  obtain ⟨_, _, _, hnBlk_lt0, _, hmSum_lt0, _, _, _, _, ht8_0, ht11_0, ht5_0⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0_lt hpM hcx hit0
  have hnBlk_lt : nBlk < 16 := hnBlk_lt0
  have hmSum_lt : mBase + mOff < mBlk := hmSum_lt0
  have ht8 : evalInt env M₀ t8 = some ((nBlk * 256 : ℕ) : ℤ) := ht8_0
  have ht11 : evalInt env M₀ t11 = some (mOff : ℤ) := ht11_0
  have ht5 : evalInt env M₀ t5 = some (mBase : ℤ) := ht5_0
  have hM_lt := F.hM_lt
  have hmBlk_le : mBlk ≤ 2 ^ 24 := by dsimp only [mBlk]; omega
  have hc0_le : c0 ≤ 192 := by
    dsimp [cStages] at hc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0
    rcases hc0 with rfl | rfl | rfl | rfl <;> decide
  have hcol_lt : col < 4096 := by dsimp only [col]; omega
  have hrow_s32 : row < 2 ^ 31 := by dsimp only [row]; omega
  have ht9 : evalInt env M₀ t9 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t9]
    have h := evalInt_rem_u32 (d := 64) hbox_e (by omega) (by decide) (by decide)
    rw [h, Option.some.injEq]; omega
  have hcol32 : evalInt env M₀ (writeCol32 c0) = some (col : ℤ) := by
    dsimp only [writeCol32]
    split_ifs with h0
    · have hc00 : c0 = 0 := beq_iff_eq.mp h0
      rw [evalInt_add32 ht8 ht9, Option.some.injEq]
      dsimp only [col]; rw [hc00]; push_cast; omega
    · have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t8 (.const c0)) =
          some ((nBlk * 256 + c0 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht8 (evalInt_const env M₀ c0), Option.some.injEq]; push_cast; omega
      rw [evalInt_add32 hadd1 ht9, Option.some.injEq]
      dsimp only [col]; push_cast; omega
  have hcol64 : evalInt env M₀ (writeCol64 c0) = some (col : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hcol32 (by omega) (by omega)
  have hrow32 : evalInt env M₀ t14 = some (row : ℤ) := by
    dsimp only [t14]
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) =
        some ((box / 64 : ℕ) : ℤ) := by
      have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
      rw [h, Option.some.injEq]; omega
    have hrem' : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩)
        (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) (.const 128)) =
        some ((box / 64 : ℕ) : ℤ) := by
      have h := evalInt_rem_u32 (d := 128) hdiv (by omega) (by decide) (by decide)
      rw [h, Option.some.injEq]; omega
    have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t5 t11) = some ((mBase + mOff : ℕ) : ℤ) := by
      rw [evalInt_add32 ht5 ht11, Option.some.injEq]; push_cast; omega
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t5 t11) (.const 7)) =
        some (((mBase + mOff) * 128 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
      rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 hshl hrem', Option.some.injEq]
    dsimp only [row]; push_cast; omega
  have hrow64 : evalInt env M₀ t18 = some (row : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hrow32 (by omega) (by omega)
  exact ⟨hcol32, hcol64, hrow32, hrow64⟩

private theorem isStdWriteFor_unpack {c0 : Nat} {w : WriteEventSummary} (h : isStdWriteFor c0 w = true) :
    w.bytes = 2 ∧ w.span = 1 ∧ w.elem.view = 0 ∧ w.boxElems = some 8192 ∧ w.atomic = false ∧
    w.guard = writeGuard c0 ∧ w.addr = writeAddr c0 ∧
    w.elem.indices = [SymTerm.const 0, t18, writeCol64 c0] ∧ w.loop = some write0Loop := by
  simp only [isStdWriteFor, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, symTermStructEq_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hsp⟩, hv⟩, hbx⟩, hat⟩, hgd⟩, had⟩, hind⟩, hlp⟩ := h
  have hind' := eq_of_listEqBy (fun a b hab => (symTermStructEq_iff a b).mp hab) hind
  cases hl : w.loop with
  | none => simp [hl] at hlp
  | some l =>
    rw [hl] at hlp
    have hleq := loopEq_eq hlp
    exact ⟨hb, hsp, hv, hbx, hat, hgd, had, hind', by rw [hleq]⟩

private theorem isStdReadA_unpack {k0 : Nat} {r : ReadEventSummary} (h : isStdReadA k0 r = true) :
    r.bytes = 2 ∧ r.boxElems = some 8192 ∧ r.cells = [] ∧
    r.guard = SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.pbin (PBin.and))
          (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kTerm32 k0) (SymTerm.const 0))
          (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kTerm32 k0) (SymTerm.var (Var.tmapDim 64 0))))
        (rRowAGuard)) ∧
    r.addr = SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase 64))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kTerm32 k0))
          (SymTerm.const 2)))
      (rRowAOff) ∧
    r.loop = some readLoop ∧
    ∃ e, r.lift = .elems e 1 ∧ e.view = 0 ∧ e.indices = [rRowAIdx, kTerm64 k0] := by
  dsimp only [isStdReadA] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, symTermStructEq_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hbx⟩, hc⟩, hgd⟩, had⟩, hlp⟩, hlf⟩ := h
  cases hl : r.loop with
  | none => simp [hl] at hlp
  | some l =>
    rw [hl] at hlp
    have hleq := loopEq_eq hlp
    cases hf : r.lift with
    | memory => simp [hf] at hlf
    | unlifted => simp [hf] at hlf
    | elems e span =>
      rw [hf] at hlf
      cases span with
      | zero => simp at hlf
      | succ sp =>
        cases sp with
        | succ _ => simp at hlf
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hlf
          have hind' := eq_of_listEqBy (fun a b hab => (symTermStructEq_iff a b).mp hab) hlf.2
          exact ⟨hb, hbx, hc, hgd, had, by rw [hleq], e, rfl, hlf.1, hind'⟩

private theorem isStdReadB_unpack {k0 : Nat} {r : ReadEventSummary} (h : isStdReadB k0 r = true) :
    r.bytes = 2 ∧ r.boxElems = some 16384 ∧ r.cells = [] ∧
    r.guard = SymTerm.app2 (Fn2.pbin (PBin.and)) (t2)
      (SymTerm.app2 (Fn2.pbin (PBin.and))
        (SymTerm.app2 (Fn2.pbin (PBin.and))
          (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (kTerm32 k0) (SymTerm.const 0))
          (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (kTerm32 k0) (SymTerm.var (Var.tmapDim 192 0))))
        (rRowBGuard)) ∧
    r.addr = SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase 192))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (kTerm32 k0))
          (SymTerm.const 2)))
      (rRowBOff) ∧
    r.loop = some readLoop ∧
    ∃ e, r.lift = .elems e 1 ∧ e.view = 1 ∧ e.indices = [rRowBIdx, kTerm64 k0] := by
  dsimp only [isStdReadB] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, symTermStructEq_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hbx⟩, hc⟩, hgd⟩, had⟩, hlp⟩, hlf⟩ := h
  cases hl : r.loop with
  | none => simp [hl] at hlp
  | some l =>
    rw [hl] at hlp
    have hleq := loopEq_eq hlp
    cases hf : r.lift with
    | memory => simp [hf] at hlf
    | unlifted => simp [hf] at hlf
    | elems e span =>
      rw [hf] at hlf
      cases span with
      | zero => simp at hlf
      | succ sp =>
        cases sp with
        | succ _ => simp at hlf
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hlf
          have hind' := eq_of_listEqBy (fun a b hab => (symTermStructEq_iff a b).mp hab) hlf.2
          exact ⟨hb, hbx, hc, hgd, had, by rw [hleq], e, rfl, hlf.1, hind'⟩

/-! ## 5. Structural Theorems -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_cutLines] at hcl; cases hcl

private theorem d_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {md : TensorMap} {sd : Nat}
    {row col : Nat}
    (ht : sz.t = .normal) (hacc : sz.accumulate = false) (hN : sz.N = 4096)
    (hmd : L.tmaps 320 = some md) (hsd : md.strides = [sd]) (hsd16 : sd % 16 = 0)
    (hrow : row < sz.M) (hcol : col < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[0]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [0, (row : ℤ), (col : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [0, (row : ℤ), (col : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((md.base + col * 2 + row * sd : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hN hrow ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · exact ⟨⟨by decide, by simp [GemmType.dGroups]⟩, ⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩, trivial⟩
  · intro e he
    rcases e with ⟨eg, em, en, ⟨⟩⟩
    have heg : eg.val = 0 := by have hlt := eg.isLt; dsimp only [GemmType.dGroups] at hlt; omega
    dsimp only [Shape.Index.toInts] at he
    injection he with _ he1
    injection he1 with hm_eq he2
    injection he2 with hn_eq _
    have hem : em.val = row := by omega
    have hen : en.val = col := by omega
    have hstr_b : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj128ELj256ELj64ELj1ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb0ELb0ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_7" 0 (.stride 0 2) (.int .w64 true)) := rfl
    change eval binding params L M₀
      ((Layout.Expr.var "tensor_map_cd").add
        (((Layout.Expr.lit (em.val : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1))).add
          (Layout.Expr.lit (en.val : ℤ)))) =
      some (.pointer ((md.base + col * 2 + row * sd : ℕ) : ℤ) (.float .bf16))
    rw [hem, hen]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hstr_b, Option.isSome_some, hmd, hsd]
    have hsdb : sd / 2 * 2 = sd := by omega
    have hnat : md.base + (row * (sd / 2) + col) * 2 = md.base + col * 2 + row * sd := by
      rw [Nat.add_mul, Nat.mul_assoc, hsdb]; ring
    exact_mod_cast hnat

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
  have hstd := List.all_eq_true.mp summary_all_writes_std w hw
  simp only [isStdWrite, List.any_eq_true] at hstd
  obtain ⟨c0, hc0_mem, hstd_c0⟩ := hstd
  obtain ⟨_, hspan_eq, hview_eq, hbox_eq, _, hgd_eq, _, hidx_eq, hloop_eq⟩ := isStdWriteFor_unpack hstd_c0
  have F := extract_pre_facts hL hT hSp hpre
  have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
  rw [hbox_eq] at hbox; dsimp only [InBox] at hbox
  set env := cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box
  have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
      cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
      cutThreadEnv, withCutVal, threadEnv]
  have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
    simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, hbox_eq]
  rw [hgd_eq] at hgd
  obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
  obtain ⟨hgd_col, hgd_row⟩ := holdsIn_pbin_and hgd_rest
  obtain ⟨-, hgd_col_lt⟩ := holdsIn_pbin_and hgd_col
  obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_row
  obtain ⟨-, -, ht2_e, _⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
  have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
    have h1 := evalInt_eq_one_of_holdsIn hgd_t2
    rw [ht2_e, Option.some.injEq] at h1
    by_contra hnot; simp [hnot] at h1
  have hiter_lt : iter < (((sz.M + 127) / 128) * 16 - cid.x - 1) / 148 + 1 := by
    rw [hloop_eq] at hit; dsimp only [LoopSummary.InIteration, write0Loop] at hit
    obtain ⟨tr, htr, hlt⟩ := hit
    obtain ⟨_, _, _, htrips_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    obtain ⟨ht22_t, _⟩ := htrips_t hcx_nb
    rw [ht22_t, Option.some.injEq] at htr; omega
  obtain ⟨hcol32, hcol64, hrow32, hrow64⟩ :=
    eval_write_coords F hcx_lt hcx_nb hiter_lt hbox hc0_mem hpM_e hcx_e hit_e hbox_e
  obtain ⟨md, hmd, _, hmd_dims, _, _, sd, hsd, hsd16, _⟩ := F.hmd
  have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some (4096 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
      write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
      write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
  set col : Nat := (cid.x + iter * 148) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 148) / 256 * 16) 16 * 256 + c0 + box % 64
  set row : Nat := ((cid.x + iter * 148) / 256 * 16 + (cid.x + iter * 148) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 148) / 256 * 16) 16) * 128 + box / 64
  have hcol_lt : col < 4096 := by
    have hcmp := evalInt_setp_u (c := .lt) (w := .w32) hcol32 hdim0
    have h1 := evalInt_eq_one_of_holdsIn hgd_col_lt
    rw [hcmp, Option.some.injEq] at h1
    by_contra hnot
    have : ¬ ((col : ℤ) < 4096) := by omega
    simp [Cmp.eval, this] at h1
  have hrow_lt : row < sz.M := by
    have hcmp := evalInt_setp_u (c := .lt) (w := .w32) hrow32 hdim1
    have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
    rw [hcmp, Option.some.injEq] at h1
    by_contra hnot
    have : ¬ ((row : ℤ) < (sz.M : ℤ)) := by omega
    simp [Cmp.eval, this] at h1
  have hind : idx = [0, (row : ℤ), (col : ℤ)] := by
    simp only [ViewElem.indicesAt, hidx_eq, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, evalInt_const, hrow64, hcol64, Option.bind_some, Option.some.injEq] at hidx
    exact hidx.symm
  obtain ⟨view, hview0, _, _, hsh, _⟩ := d_eval_ptr (M₀ := M₀) F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol_lt layout hlay
  rw [hview_eq] at ho; rw [hview0, Option.some.injEq] at ho; subst ho
  refine ⟨0, by rw [hspan_eq]; decide, ?_⟩
  rw [hind]; simpa [bumpLast] using hsh

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.BoxWritesLand, StructuralSummary.BoxWriteEventLands]
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw cid t hg
  have hstd := List.all_eq_true.mp summary_all_writes_std w hw
  simp only [isStdWrite, List.any_eq_true] at hstd
  obtain ⟨c0, hc0_mem, hstd_c0⟩ := hstd
  obtain ⟨hbytes_eq, hspan_eq, hview_eq, hbox_eq, _, hgd_eq, haddr_eq, hidx_eq, hloop_eq⟩ := isStdWriteFor_unpack hstd_c0
  have F := extract_pre_facts hL hT hSp hpre
  have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
  have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, ht2_t, htrips_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
  refine ⟨?_, ?_⟩
  · rw [hloop_eq]; dsimp only [LoopSummary.TripsCounted, write0Loop]
    intro hent
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
      have h1 := evalInt_eq_one_of_holdsIn hent
      rw [ht2_t, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    exact (htrips_t hcx_nb).2
  · intro iter hit box hbox hgd layout hlay
    rw [hbox_eq] at hbox; dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box
    have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv]
    have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, hbox_eq]
    rw [hgd_eq] at hgd
    obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
    obtain ⟨hgd_col, hgd_row⟩ := holdsIn_pbin_and hgd_rest
    obtain ⟨-, hgd_col_lt⟩ := holdsIn_pbin_and hgd_col
    obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_row
    obtain ⟨-, -, ht2_e, _⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
      have h1 := evalInt_eq_one_of_holdsIn hgd_t2
      rw [ht2_e, Option.some.injEq] at h1
      by_contra hnot; simp [hnot] at h1
    have hiter_lt : iter < (((sz.M + 127) / 128) * 16 - cid.x - 1) / 148 + 1 := by
      rw [hloop_eq] at hit; dsimp only [LoopSummary.InIteration, write0Loop] at hit
      obtain ⟨tr, htr, hlt⟩ := hit
      obtain ⟨ht22_t, _⟩ := htrips_t hcx_nb
      rw [ht22_t, Option.some.injEq] at htr; omega
    obtain ⟨hcol32, hcol64, hrow32, hrow64⟩ :=
      eval_write_coords F hcx_lt hcx_nb hiter_lt hbox hc0_mem hpM_e hcx_e hit_e hbox_e
    set col : Nat := (cid.x + iter * 148) % 256 / min ((sz.M + 127) / 128 - (cid.x + iter * 148) / 256 * 16) 16 * 256 + c0 + box % 64
    set row : Nat := ((cid.x + iter * 148) / 256 * 16 + (cid.x + iter * 148) % 256 % min ((sz.M + 127) / 128 - (cid.x + iter * 148) / 256 * 16) 16) * 128 + box / 64
    obtain ⟨md, hmd, _, hmd_dims, _, hmd_base, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some (4096 : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hcol_lt : col < 4096 := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) hcol32 hdim0
      have h1 := evalInt_eq_one_of_holdsIn hgd_col_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((col : ℤ) < 4096) := by omega
      simp [Cmp.eval, this] at h1
    have hrow_lt : row < sz.M := by
      have hcmp := evalInt_setp_u (c := .lt) (w := .w32) hrow32 hdim1
      have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
      rw [hcmp, Option.some.injEq] at h1
      by_contra hnot
      have : ¬ ((row : ℤ) < (sz.M : ℤ)) := by omega
      simp [Cmp.eval, this] at h1
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr_eval : evalInt env M₀ w.addr = some (((md.base + col * 2 + row * sd : ℕ) : ℤ) % 2 ^ 64) := by
      rw [haddr_eq]; dsimp only [writeAddr, t19]
      have hcmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (writeCol64 c0) (.const 2)) =
          some ((col * 2 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 hcol64 (evalInt_const env M₀ 2), Option.some.injEq]; push_cast; omega
      have hbc : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 320))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (writeCol64 c0) (.const 2))) =
          some (((md.base + col * 2 : ℕ) : ℤ) % 2 ^ 64) := by
        rw [evalInt_add64 hbase_e hcmul, Option.some.injEq]; push_cast; ring_nf
      have hsdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 2)) =
          some ((sd / 2 : ℕ) : ℤ) := by
        have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
        rw [h, Option.some.injEq]; omega
      have hsmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
          (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 2)) (.const 2)) =
          some (sd : ℤ) := by
        rw [evalInt_mulLo64 hsdiv (evalInt_const env M₀ 2), Option.some.injEq]
        have : sd / 2 * 2 = sd := by omega
        push_cast; rw [show (sd / 2 : ℤ) * 2 = ((sd / 2 * 2 : ℕ) : ℤ) by push_cast; ring, this]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hrmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t18
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 2)) (.const 2))) =
          some (((row * sd : ℕ) : ℤ) % 2 ^ 64) := by
        rw [evalInt_mulLo64 hrow64 hsmul, Option.some.injEq]; push_cast; ring_nf
      rw [evalInt_add64 hbc hrmul, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; push_cast; ring_nf
    obtain ⟨view, hview0, fl, hfl, hsh, hev⟩ :=
      d_eval_ptr F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol_lt layout hlay
    have hind : w.elem.indicesAt env M₀ = some [0, (row : ℤ), (col : ℤ)] := by
      simp [ViewElem.indicesAt, hidx_eq, evalInt_const, hrow64, hcol64]
    refine ⟨view, by rw [hview_eq]; exact hview0, fl, hfl, [0, (row : ℤ), (col : ℤ)], hind,
      ((md.base + col * 2 + row * sd : ℕ) : ℤ) % 2 ^ 64, haddr_eval,
      by rw [hspan_eq]; decide, by rw [hbytes_eq]; decide, Or.inl (fun k hk => ?_)⟩
    have hk0 : k = 0 := by rw [hspan_eq] at hk; omega
    subst hk0
    refine ⟨by simpa [bumpLast] using hsh, fun e he => ?_⟩
    have he' : e.toInts = [0, (row : ℤ), (col : ℤ)] := by simpa [bumpLast] using he
    refine ⟨((md.base + col * 2 + row * sd : ℕ) : ℤ), .float .bf16, .w16,
      hev e he', rfl, by rw [hspan_eq, hbytes_eq]; decide, by simp, Or.inl hspan_eq⟩

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding_pre (memSpec (𝕜 := 𝕜)) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho hview
    cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hgd₁ hgd₂
    idx₁ hi₁ _ idx₂ hi₂ _ k₁ hk₁ k₂ hk₂ he
  have hstd₁ := List.all_eq_true.mp summary_all_writes_std summary.writes[n₁] (List.getElem_mem h₁)
  have hstd₂ := List.all_eq_true.mp summary_all_writes_std summary.writes[n₂] (List.getElem_mem h₂)
  simp only [isStdWrite, List.any_eq_true] at hstd₁ hstd₂
  obtain ⟨c₁, _, hstd₁⟩ := hstd₁
  obtain ⟨c₂, _, hstd₂⟩ := hstd₂
  obtain ⟨hb₁_eq, hsp₁_eq, _, _, _, _, _, _, _⟩ := isStdWriteFor_unpack hstd₁
  obtain ⟨hb₂_eq, hsp₂_eq, _, _, _, _, _, _, _⟩ := isStdWriteFor_unpack hstd₂
  have hk₁0 : k₁ = 0 := by rw [hsp₁_eq] at hk₁; omega
  have hk₂0 : k₂ = 0 := by rw [hsp₂_eq] at hk₂; omega
  subst hk₁0; subst hk₂0
  rw [bumpLast_zero_local, bumpLast_zero_local] at he
  exact ⟨he.symm, by rw [hsp₁_eq, hsp₂_eq], by rw [hb₁_eq, hb₂_eq]⟩

private theorem evalInt_pbin_and_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 1) (hb : evalInt env M₀ b = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalInt_pbin_and ha hb]; rfl

theorem elements_written : summary.NestedBoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedBoxElementsWritten, StructuralSummary.NestedBoxElementsWrittenOn,
    memSpec, MemSpec.of]
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  have ht_eq := F.ht; have hacc_eq := F.hacc; have hN := F.hN; have hM_pos := F.hM_pos; have hM_lt := F.hM_lt
  have hk0 : k = 0 := by
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq; subst ht_eq; subst hacc_eq
    dsimp only [sm100_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases k with
    | zero => rfl
    | succ k' => simp at hview
  subst hk0
  have hview_shape : ∃ (m n : Nat), m < sz.M ∧ n < 4096 ∧ idx.toInts = [0, (m : ℤ), (n : ℤ)] := by
    rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
    dsimp only at ht_eq hacc_eq hN; subst ht_eq; subst hacc_eq
    dsimp only [sm100_bf16_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hview_eq; subst hview_eq
    rcases idx with ⟨eg, em, en, ⟨⟩⟩
    have heg : eg.val = 0 := by have hlt : eg.val < 1 := eg.isLt; omega
    exact ⟨em.val, en.val, em.isLt, by have := en.isLt; omega,
      by change [((eg : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _; simp [heg]⟩
  obtain ⟨m, n, hm_lt, hn_lt, hidx_toInts⟩ := hview_shape
  set mBlk : Nat := (sz.M + 127) / 128
  set mTile : Nat := m / 128
  set nTile : Nat := n / 256
  set mGroup : Nat := mTile / 16
  set mBase : Nat := mGroup * 16
  set mOff : Nat := mTile % 16
  set gSize : Nat := min (mBlk - mBase) 16
  set bIdx : Nat := mGroup * 256 + nTile * gSize + mOff
  have hmTile_lt : mTile < mBlk := by dsimp [mTile, mBlk]; omega
  have hnTile_lt : nTile < 16 := by dsimp [nTile]; omega
  have hgSize_pos : 0 < gSize := by dsimp [gSize, mBase, mGroup]; omega
  have hgSize_le16 : gSize ≤ 16 := Nat.min_le_right _ _
  have hmOff_lt : mOff < gSize := by dsimp [mOff, gSize, mBase, mGroup]; omega
  have hrem_lt256 : nTile * gSize + mOff < 256 := by nlinarith
  have hbIdx_div256 : bIdx / 256 = mGroup := by dsimp only [bIdx]; omega
  have hbIdx_mod256 : bIdx % 256 = nTile * gSize + mOff := by dsimp only [bIdx]; omega
  have hbIdx_lt : bIdx < mBlk * 16 := by
    have hmBase_le : mGroup * 16 ≤ mBlk := by dsimp [mGroup]; omega
    have hmOff_le : mOff < mBlk - mGroup * 16 := by dsimp [mOff, mGroup]; omega
    have hsum : mBlk = mGroup * 16 + (mBlk - mGroup * 16) := by omega
    dsimp only [bIdx, gSize, mBase]
    by_cases h : mBlk - mGroup * 16 ≤ 16
    · have hmin : min (mBlk - mGroup * 16) 16 = mBlk - mGroup * 16 := Nat.min_eq_left h
      rw [hmin]; nlinarith
    · have hmin : min (mBlk - mGroup * 16) 16 = 16 := Nat.min_eq_right (by omega)
      rw [hmin]; nlinarith
  set cx : Nat := bIdx % 148
  set iter : Nat := bIdx / 148
  set cid : Dim3 := ⟨cx, 0, 0⟩
  have hcx_lt : cx < 148 := Nat.mod_lt _ (by decide)
  have hbIdx_eq : cx + iter * 148 = bIdx := by
    dsimp [cx, iter]; have := Nat.div_add_mod bIdx 148; omega
  have hcx_nb : cx < mBlk * 16 := by omega
  have hiter_lt : iter < (mBlk * 16 - cx - 1) / 148 + 1 := by
    have : iter * 148 ≤ mBlk * 16 - cx - 1 := by omega
    have := Nat.le_div_iff_mul_le (by decide : 0 < 148) |>.mpr (by omega : iter * 148 ≤ mBlk * 16 - cx - 1)
    omega
  set box : Nat := (m % 128) * 64 + (n % 64)
  have hbox_lt : box < 8192 := by dsimp [box]; omega
  have hbox_rem : box % 64 = n % 64 := by dsimp [box]; omega
  have hbox_div : box / 64 = m % 128 := by dsimp [box]; omega
  set wIdx : Nat := (n % 256) / 64
  set c0 : Nat := wIdx * 64
  have hwIdx_lt : wIdx < 4 := by dsimp [wIdx]; omega
  have hw_mem : summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt) ∈ summary.writes :=
    List.getElem_mem _
  have hw_std : isStdWriteFor c0 (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)) = true := by
    dsimp only [c0]
    interval_cases wIdx
    · exact summary_write0_std
    · exact summary_write1_std
    · exact summary_write2_std
    · exact summary_write3_std
  have hc0_mem : c0 ∈ cStages := by
    dsimp [cStages, c0]; interval_cases wIdx <;> decide
  obtain ⟨_, hspan_eq, hview_eq, hbox_eq, _, hgd_eq, _, hidx_eq, hloop_eq⟩ := isStdWriteFor_unpack hw_std
  have hdiv_b : (cx + iter * 148) / 256 = mGroup := by rw [hbIdx_eq]; exact hbIdx_div256
  have hmod_b : (cx + iter * 148) % 256 = nTile * gSize + mOff := by rw [hbIdx_eq]; exact hbIdx_mod256
  have hn_eq : ((cx + iter * 148) % 256) / min (mBlk - (cx + iter * 148) / 256 * 16) 16 = nTile := by
    rw [hdiv_b, hmod_b]
    change (nTile * gSize + mOff) / gSize = nTile
    rw [Nat.mul_comm, Nat.mul_add_div hgSize_pos, Nat.div_eq_of_lt hmOff_lt]; omega
  have hm_eq : ((cx + iter * 148) % 256) % min (mBlk - (cx + iter * 148) / 256 * 16) 16 = mOff := by
    rw [hdiv_b, hmod_b]
    change (nTile * gSize + mOff) % gSize = mOff
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmOff_lt]
  have hcol_val : nTile * 256 + c0 + box % 64 = n := by
    rw [hbox_rem]; dsimp [nTile, c0, wIdx]; omega
  have hrow_val : (mBase + mOff) * 128 + box / 64 = m := by
    rw [hbox_div]; dsimp [mBase, mOff, mGroup, mTile]; omega
  refine ⟨summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt), hw_mem, hview_eq,
    cid, 0, iter, box, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, by rw [summary_ntid]; decide⟩
    · change cx < L.nctaid.x; rw [F.hgx]; exact hcx_lt
    · change 0 < L.nctaid.y; rw [F.hgy]; decide
    · change 0 < L.nctaid.z; rw [F.hgz]; decide
  · rw [hloop_eq]; dsimp only [LoopSummary.InIteration, write0Loop]
    have hpM_t : cutThreadEnv cuts L cid 0 (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_t : cutThreadEnv cuts L cid 0 (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, cid]
    obtain ⟨_, _, _, htrips_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    obtain ⟨htrips_val, _⟩ := htrips_t hcx_nb
    exact ⟨((mBlk * 16 - cx - 1) / 148 + 1 : ℕ), htrips_val, by omega⟩
  · rw [hbox_eq]; exact hbox_lt
  · set env := cutIterBoxEnv cuts L cid 0 (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)).loop iter
      (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)).boxElems box
    have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, cid]
    have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, hbox_eq]
    obtain ⟨_, _, ht2_e, _⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
    have ht2_1 : evalInt env M₀ t2 = some 1 := by
      rw [ht2_e]; simp only [show cx < (sz.M + 127) / 128 * 16 from hcx_nb, ↓reduceIte]
    obtain ⟨hcol32, _, hrow32, _⟩ := eval_write_coords F hcx_lt hcx_nb hiter_lt hbox_lt hc0_mem hpM_e hcx_e hit_e hbox_e
    have hcol32' : evalInt env M₀ (writeCol32 c0) = some (n : ℤ) := by
      rw [hcol32, Option.some.injEq]
      have : ((cx + iter * 148) % 256 / min (mBlk - (cx + iter * 148) / 256 * 16) 16) * 256 + c0 + box % 64 = n := by
        rw [hn_eq]; exact hcol_val
      exact_mod_cast this
    have hrow32' : evalInt env M₀ t14 = some (m : ℤ) := by
      rw [hrow32, Option.some.injEq]
      have : (((cx + iter * 148) / 256) * 16 + (cx + iter * 148) % 256 % min (mBlk - (cx + iter * 148) / 256 * 16) 16) * 128 + box / 64 = m := by
        rw [hm_eq, hdiv_b]; exact hrow_val
      exact_mod_cast this
    obtain ⟨md, hmd, _, hmd_dims, _, _, _, _, _, _⟩ := F.hmd
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some (4096 : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq,
        write0Loop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hc_ge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) (writeCol32 c0) (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) hcol32' (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have hc_lt : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) (writeCol32 c0) (.var (.tmapDim 320 0))) = some 1 := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) hcol32' hdim0, Option.some.injEq]
      simp only [Cmp.eval, show (n : ℤ) < 4096 by omega, decide_true, ↓reduceIte]
    have hr_ge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t14 (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) hrow32' (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have hr_lt : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t14 (.var (.tmapDim 320 1))) = some 1 := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) hrow32' hdim1, Option.some.injEq]
      simp only [Cmp.eval, show (m : ℤ) < (sz.M : ℤ) by omega, decide_true, ↓reduceIte]
    rw [hgd_eq]; dsimp only [writeGuard, t16, t15]
    exact evalVal_of_evalInt (evalInt_pbin_and_one ht2_1
      (evalInt_pbin_and_one (evalInt_pbin_and_one hc_ge hc_lt) (evalInt_pbin_and_one hr_ge hr_lt)))
  · rw [hspan_eq]; simp [runPos]
  · rw [hspan_eq, hidx_toInts]
    set env := cutIterBoxEnv cuts L cid 0 (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)).loop iter
      (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)).boxElems box
    have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop,
        cutThreadEnv, withCutVal, threadEnv, cid]
    have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
      simp [env, cutIterBoxEnv, boxEnvAt, LoopSummary.envAt, hloop_eq, hbox_eq, write0Loop]
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, hbox_eq]
    obtain ⟨_, hcol64, _, hrow64⟩ := eval_write_coords F hcx_lt hcx_nb hiter_lt hbox_lt hc0_mem hpM_e hcx_e hit_e hbox_e
    have hcol64' : evalInt env M₀ (writeCol64 c0) = some (n : ℤ) := by
      rw [hcol64, Option.some.injEq]
      have : ((cx + iter * 148) % 256 / min (mBlk - (cx + iter * 148) / 256 * 16) 16) * 256 + c0 + box % 64 = n := by
        rw [hn_eq]; exact hcol_val
      exact_mod_cast this
    have hrow64' : evalInt env M₀ t18 = some (m : ℤ) := by
      rw [hrow64, Option.some.injEq]
      have : (((cx + iter * 148) / 256) * 16 + (cx + iter * 148) % 256 % min (mBlk - (cx + iter * 148) / 256 * 16) 16) * 128 + box / 64 = m := by
        rw [hm_eq, hdiv_b]; exact hrow_val
      exact_mod_cast this
    have hind : (summary.writes[wIdx]'(by rw [summary_writes_len]; exact hwIdx_lt)).elem.indicesAt env M₀ =
        some [0, (m : ℤ), (n : ℤ)] := by
      simp [ViewElem.indicesAt, hidx_eq, evalInt_const, hrow64', hcol64']
    rw [hind]; simp [runPos, bumpLast_zero_local]

private theorem eval_kTerms {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {box k0 : Nat}
    (hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ))
    (hbox : box < 16384)
    (hk0 : k0 ∈ kStages) :
    evalInt env M₀ (kTerm32 k0) = some ((k0 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ (kTerm64 k0) = some ((k0 + box % 64 : ℕ) : ℤ) := by
  have hk0_le : k0 ≤ 4032 := by
    dsimp [kStages] at hk0
    rcases List.mem_map.mp hk0 with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj; omega
  have hrem : evalInt env M₀ rBoxRem = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [rBoxRem]
    have h := evalInt_rem_u32 (d := 64) hbox_e (by omega) (by decide) (by decide)
    rw [h, Option.some.injEq]; omega
  have hrem64 : evalInt env M₀ rBoxRem64 = some ((box % 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hrem (by omega) (by omega)
  constructor
  · dsimp only [kTerm32]
    split_ifs with h0
    · have hk00 : k0 = 0 := beq_iff_eq.mp h0
      rw [hk00, zero_add]; exact hrem
    · rw [evalInt_add32 (evalInt_const env M₀ k0) hrem, Option.some.injEq]; push_cast; omega
  · dsimp only [kTerm64]
    split_ifs with h0
    · have hk00 : k0 = 0 := beq_iff_eq.mp h0
      rw [hk00, zero_add]; exact hrem64
    · rw [evalInt_add64 (evalInt_const env M₀ k0) hrem64, Option.some.injEq]; push_cast; omega

private theorem a_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ma : TensorMap} {sa : Nat}
    {row kIdx : Nat}
    (ht : sz.t = .normal) (hacc : sz.accumulate = false) (hK : sz.K = 4096)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [sa]) (hsa16 : sa % 16 = 0)
    (hrow : row < sz.M) (hk : kIdx < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[0]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [(row : ℤ), (kIdx : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [(row : ℤ), (kIdx : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((ma.base + kIdx * 2 + row * sa : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hK hrow ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨em, ek, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with hm_eq he1
  injection he1 with hk_eq _
  have hem : em.val = row := by omega
  have hek : ek.val = kIdx := by omega
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj128ELj256ELj64ELj1ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb0ELb0ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_5" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_a").add
      ((Layout.Expr.var "kMajorA").ite
        ((Layout.Expr.lit (em.val : ℤ)).add ((Layout.Expr.lit (ek.val : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))))
        (((Layout.Expr.lit (em.val : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))).add (Layout.Expr.lit (ek.val : ℤ))))) =
    some (.pointer ((ma.base + kIdx * 2 + row * sa : ℕ) : ℤ) (.float .bf16))
  rw [hem, hek]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hma, hsa]
  have hsa2 : sa / 2 * 2 = sa := by omega
  have hnat : ma.base + (row * (sa / 2) + kIdx) * 2 = ma.base + kIdx * 2 + row * sa := by
    rw [Nat.add_mul, Nat.mul_assoc, hsa2]; ring
  exact_mod_cast hnat

private theorem b_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {mb : TensorMap} {sb : Nat}
    {row kIdx : Nat}
    (ht : sz.t = .normal) (hacc : sz.accumulate = false) (hN : sz.N = 4096) (hK : sz.K = 4096)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [sb]) (hsb16 : sb % 16 = 0)
    (hrow : row < 4096) (hk : kIdx < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[1]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [(row : ℤ), (kIdx : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [(row : ℤ), (kIdx : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((mb.base + kIdx * 2 + row * sb : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hN hK ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨en, ek, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with hn_eq he1
  injection he1 with hk_eq _
  have hen : en.val = row := by omega
  have hek : ek.val = kIdx := by omega
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj128ELj256ELj64ELj1ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb0ELb0ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_6" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_b").add
      ((Layout.Expr.var "kMajorB").ite
        ((Layout.Expr.lit (en.val : ℤ)).add ((Layout.Expr.lit (ek.val : ℤ)).mul ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))))
        (((Layout.Expr.lit (en.val : ℤ)).mul ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))).add (Layout.Expr.lit (ek.val : ℤ))))) =
    some (.pointer ((mb.base + kIdx * 2 + row * sb : ℕ) : ℤ) (.float .bf16))
  rw [hen, hek]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hmb, hsb]
  have hsb2 : sb / 2 * 2 = sb := by omega
  have hnat : mb.base + (row * (sb / 2) + kIdx) * 2 = mb.base + kIdx * 2 + row * sb := by
    rw [Nat.add_mul, Nat.mul_assoc, hsb2]; ring
  exact_mod_cast hnat

set_option maxHeartbeats 800000 in
theorem read_events_land : summary.NestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedBoxReadEventsLand, StructuralSummary.NestedBoxReadEventLands]
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr
  have hstd := List.all_eq_true.mp summary_all_reads_std r hr
  simp only [isStdRead, List.any_eq_true, Bool.or_eq_true] at hstd
  obtain ⟨k0, hk0_mem, hstd_k0⟩ := hstd
  have F := extract_pre_facts hL hT hSp hpre
  rcases hstd_k0 with hA | hB
  · -- View 0: TMA read of A (boxElems = 8192)
    obtain ⟨hbytes_eq, hbox_eq, hcells_eq, hgd_eq, haddr_eq, hloop_eq, e, hlift_eq, hev_eq, hind_eq⟩ :=
      isStdReadA_unpack hA
    rw [hlift_eq]; dsimp only
    intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, ht2_t, htrips_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨?_, ?_⟩
    · rw [hloop_eq]; dsimp only [LoopSummary.NestedTripsCounted, readLoop]
      refine ⟨trivial, fun outers hout => ?_⟩
      cases outers with
      | cons _ _ => simp [LoopSummary.InOuters] at hout
      | nil =>
        intro hent
        dsimp only [LoopSummary.bindOuters] at hent ⊢
        have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
          have h1 := evalInt_eq_one_of_holdsIn hent
          rw [ht2_t, Option.some.injEq] at h1
          by_contra hnot; simp [hnot] at h1
        exact (htrips_t hcx_nb).2
    · intro outers hout iter hit box hbox hgd layout hlay
      rw [hloop_eq] at hout hit
      cases outers with
      | cons _ _ => simp [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at hout
      | nil =>
      dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, readLoop] at hit
      obtain ⟨tr, htr, hiter_lt⟩ := hit
      rw [hbox_eq] at hbox; dsimp only [InBox] at hbox
      set env := cutNestedIterBoxEnv cuts L cid t r.loop [] iter r.boxElems box
      have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv]
      have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop]
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, hbox_eq]
      rw [hgd_eq] at hgd
      obtain ⟨hgd_t2, hgd_rest⟩ := holdsIn_pbin_and hgd
      obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and hgd_rest
      obtain ⟨-, hgd_row_lt⟩ := holdsIn_pbin_and hgd_row
      obtain ⟨_, _, ht2_e, _⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
      have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
        have h1 := evalInt_eq_one_of_holdsIn hgd_t2
        rw [ht2_e, Option.some.injEq] at h1
        by_contra hnot; simp [hnot] at h1
      have hiter0_lt' : iter < (((sz.M + 127) / 128) * 16 - cid.x - 1) / 148 + 1 := by
        obtain ⟨ht22_t, _⟩ := htrips_t hcx_nb
        rw [ht22_t, Option.some.injEq] at htr; omega
      obtain ⟨_, _, _, _, _, hmSum_lt0, _, _, _, _, _, ht11_0, ht5_0⟩ :=
        eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit_e
      set mBlk : Nat := (sz.M + 127) / 128
      set bIdx : Nat := cid.x + iter * 148
      set mBase : Nat := (bIdx / 256) * 16
      set gSize : Nat := min (mBlk - mBase) 16
      set mOff : Nat := (bIdx % 256) % gSize
      set rowIdx : Nat := (mBase + mOff) * 128 + box / 64
      set kIdx : Nat := k0 + box % 64
      have hmSum_lt : mBase + mOff < mBlk := hmSum_lt0
      have ht11 : evalInt env M₀ t11 = some (mOff : ℤ) := ht11_0
      have ht5 : evalInt env M₀ t5 = some (mBase : ℤ) := ht5_0
      have hM_lt := F.hM_lt
      have hmBlk_le : mBlk ≤ 2 ^ 24 := by dsimp only [mBlk]; omega
      have hk0_le : k0 ≤ 4032 := by
        dsimp [kStages] at hk0_mem
        rcases List.mem_map.mp hk0_mem with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hj; omega
      have hk_lt : kIdx < 4096 := by dsimp only [kIdx]; omega
      have hrow_s32 : rowIdx < 2 ^ 31 := by dsimp only [rowIdx]; omega
      have hbox_div : evalInt env M₀ rBoxRowA = some ((box / 64 : ℕ) : ℤ) := by
        dsimp only [rBoxRowA, rBoxDiv]
        have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) =
            some ((box / 64 : ℕ) : ℤ) := by
          have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have h := evalInt_rem_u32 (d := 128) hd (by omega) (by decide) (by decide)
        rw [h, Option.some.injEq]; omega
      have hrow32 : evalInt env M₀ rRowA32 = some (rowIdx : ℤ) := by
        dsimp only [rRowA32]
        have hsum : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t5 t11) = some ((mBase + mOff : ℕ) : ℤ) := by
          rw [evalInt_add32 ht5 ht11, Option.some.injEq]; push_cast; omega
        have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t5 t11) (.const 7)) =
            some (((mBase + mOff) * 128 : ℕ) : ℤ) := by
          change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (7 : ℕ))) = _
          rw [evalInt_shl32 (by decide) hsum, Option.some.injEq]; push_cast; omega
        rw [evalInt_add32 hshl hbox_div, Option.some.injEq]; dsimp only [rowIdx]; push_cast; omega
      have hrow64 : evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) rRowA32) = some (rowIdx : ℤ) :=
        evalInt_cvt_s32_s64_of_lt hrow32 (by omega) (by omega)
      have hrowIdx : evalInt env M₀ rRowAIdx = some (rowIdx : ℤ) := by
        dsimp only [rRowAIdx]
        have hc0 := evalInt_cvt_s32_s64_of_lt hbox_div (by omega) (by omega)
        have hc11 := evalInt_cvt_s32_s64_of_lt ht11 (by omega) (by omega)
        have hc5 := evalInt_cvt_s32_s64_of_lt ht5 (by omega) (by omega)
        have hm11 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t11) (.const 128)) =
            some ((mOff * 128 : ℕ) : ℤ) := by
          rw [evalInt_mulLo64 hc11 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
        have hm5 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t5) (.const 128)) =
            some ((mBase * 128 : ℕ) : ℤ) := by
          rw [evalInt_mulLo64 hc5 (evalInt_const env M₀ 128), Option.some.injEq]; push_cast; omega
        have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) rBoxRowA)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t11) (.const 128))) =
            some ((box / 64 + mOff * 128 : ℕ) : ℤ) := by
          rw [evalInt_add64 hc0 hm11, Option.some.injEq]; push_cast; omega
        rw [evalInt_add64 ha1 hm5, Option.some.injEq]; dsimp only [rowIdx]; push_cast; omega
      obtain ⟨hk32, hk64⟩ := eval_kTerms hbox_e (by omega) hk0_mem
      obtain ⟨ma, hma, _, hma_dims, _, hma_base, sa, hsa, hsa16, hsa_lt⟩ := F.hma
      have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
      have hrow_lt : rowIdx < sz.M := by
        have hcmp := evalInt_setp_u (c := .lt) (w := .w32) hrow32 hdim1
        have h1 := evalInt_eq_one_of_holdsIn hgd_row_lt
        rw [hcmp, Option.some.injEq] at h1
        by_contra hnot
        have : ¬ ((rowIdx : ℤ) < (sz.M : ℤ)) := by omega
        simp [Cmp.eval, this] at h1
      have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, hma]
      have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hsa]
      have haddr_eval : evalInt env M₀ r.addr = some (((ma.base + kIdx * 2 + rowIdx * sa : ℕ) : ℤ) % 2 ^ 64) := by
        rw [haddr_eq]; dsimp only [rRowAOff]
        have hk_cvt := evalInt_cvt_s32_s64_of_lt hk32 (by omega) (by omega)
        have hkmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 k0)) (.const 2)) = some ((kIdx * 2 : ℕ) : ℤ) := by
          rw [evalInt_mulLo64 hk_cvt (evalInt_const env M₀ 2), Option.some.injEq]; dsimp only [kIdx]; push_cast; omega
        have hbk : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 64))
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 k0)) (.const 2))) =
            some (((ma.base + kIdx * 2 : ℕ) : ℤ) % 2 ^ 64) := by
          rw [evalInt_add64 hbase_e hkmul, Option.some.injEq]; push_cast; ring_nf
        have hsdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) =
            some ((sa / 2 : ℕ) : ℤ) := by
          have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have hsmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2)) = some (sa : ℤ) := by
          rw [evalInt_mulLo64 hsdiv (evalInt_const env M₀ 2), Option.some.injEq]
          have : sa / 2 * 2 = sa := by omega
          push_cast; rw [show (sa / 2 : ℤ) * 2 = ((sa / 2 * 2 : ℕ) : ℤ) by push_cast; ring, this]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hrmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app1 (.cvt true .w32 false .w64 .w64) rRowA32)
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2))) =
            some (((rowIdx * sa : ℕ) : ℤ) % 2 ^ 64) := by
          rw [evalInt_mulLo64 hrow64 hsmul, Option.some.injEq]; push_cast; ring_nf
        rw [evalInt_add64 hbk hrmul, Option.some.injEq]
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; push_cast; ring_nf
      obtain ⟨view, hview0, fl, hfl, hsh, hev⟩ :=
        a_eval_ptr F.ht F.hacc F.hK hma hsa hsa16 hrow_lt hk_lt layout hlay
      have hind : e.indicesAt env M₀ = some [(rowIdx : ℤ), (kIdx : ℤ)] := by
        simp [ViewElem.indicesAt, hind_eq, hrowIdx, hk64, kIdx]
      refine ⟨view, by rw [hev_eq]; exact hview0, fl, hfl, [(rowIdx : ℤ), (kIdx : ℤ)], hind,
        ((ma.base + kIdx * 2 + rowIdx * sa : ℕ) : ℤ) % 2 ^ 64, haddr_eval, by decide, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨Or.inr (by simpa [bumpLast] using hsh), fun e0 he0 => ?_⟩
      have he0' : e0.toInts = [(rowIdx : ℤ), (kIdx : ℤ)] := by simpa [bumpLast] using he0
      refine ⟨((ma.base + kIdx * 2 + rowIdx * sa : ℕ) : ℤ), .float .bf16, .w16,
        hev e0 he0', rfl, by rw [hbytes_eq]; decide, by simp, Or.inl rfl⟩
  · -- View 1: TMA read of B (boxElems = 16384)
    obtain ⟨hbytes_eq, hbox_eq, hcells_eq, hgd_eq, haddr_eq, hloop_eq, e, hlift_eq, hev_eq, hind_eq⟩ :=
      isStdReadB_unpack hB
    rw [hlift_eq]; dsimp only
    intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hpM_t : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, ht2_t, htrips_t⟩ := eval_outer_loop F hcx_lt hpM_t hcx_t
    refine ⟨?_, ?_⟩
    · rw [hloop_eq]; dsimp only [LoopSummary.NestedTripsCounted, readLoop]
      refine ⟨trivial, fun outers hout => ?_⟩
      cases outers with
      | cons _ _ => simp [LoopSummary.InOuters] at hout
      | nil =>
        intro hent
        dsimp only [LoopSummary.bindOuters] at hent ⊢
        have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
          have h1 := evalInt_eq_one_of_holdsIn hent
          rw [ht2_t, Option.some.injEq] at h1
          by_contra hnot; simp [hnot] at h1
        exact (htrips_t hcx_nb).2
    · intro outers hout iter hit box hbox hgd layout hlay
      rw [hloop_eq] at hout hit
      cases outers with
      | cons _ _ => simp [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at hout
      | nil =>
      dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, readLoop] at hit
      obtain ⟨tr, htr, hiter_lt⟩ := hit
      rw [hbox_eq] at hbox; dsimp only [InBox] at hbox
      set env := cutNestedIterBoxEnv cuts L cid t r.loop [] iter r.boxElems box
      have hpM_e : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv]
      have hit_e : env (.iter 0) = some (.int (iter : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters,
          hloop_eq, hbox_eq, readLoop]
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, hbox_eq]
      rw [hgd_eq] at hgd
      obtain ⟨hgd_t2, _⟩ := holdsIn_pbin_and hgd
      obtain ⟨_, _, ht2_e, _⟩ := eval_outer_loop F hcx_lt hpM_e hcx_e
      have hcx_nb : cid.x < ((sz.M + 127) / 128) * 16 := by
        have h1 := evalInt_eq_one_of_holdsIn hgd_t2
        rw [ht2_e, Option.some.injEq] at h1
        by_contra hnot; simp [hnot] at h1
      have hiter0_lt' : iter < (((sz.M + 127) / 128) * 16 - cid.x - 1) / 148 + 1 := by
        obtain ⟨ht22_t, _⟩ := htrips_t hcx_nb
        rw [ht22_t, Option.some.injEq] at htr; omega
      obtain ⟨_, _, _, hnBlk_lt0, _, _, _, _, _, ht7_0, ht8_0, _, _⟩ :=
        eval_tile_coords F hcx_lt hcx_nb hiter0_lt' hpM_e hcx_e hit_e
      set mBlk : Nat := (sz.M + 127) / 128
      set bIdx : Nat := cid.x + iter * 148
      set mBase : Nat := (bIdx / 256) * 16
      set gSize : Nat := min (mBlk - mBase) 16
      set nBlk : Nat := (bIdx % 256) / gSize
      set rowIdx : Nat := nBlk * 256 + box / 64
      set kIdx : Nat := k0 + box % 64
      have hnBlk_lt : nBlk < 16 := hnBlk_lt0
      have ht7 : evalInt env M₀ t7 = some (nBlk : ℤ) := ht7_0
      have ht8 : evalInt env M₀ t8 = some ((nBlk * 256 : ℕ) : ℤ) := ht8_0
      have hk0_le : k0 ≤ 4032 := by
        dsimp [kStages] at hk0_mem
        rcases List.mem_map.mp hk0_mem with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hj; omega
      have hk_lt : kIdx < 4096 := by dsimp only [kIdx]; omega
      have hrow_lt : rowIdx < 4096 := by dsimp only [rowIdx]; omega
      have hbox_div : evalInt env M₀ rBoxRowB = some ((box / 64 : ℕ) : ℤ) := by
        dsimp only [rBoxRowB, rBoxDiv]
        have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) =
            some ((box / 64 : ℕ) : ℤ) := by
          have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have h := evalInt_rem_u32 (d := 256) hd (by omega) (by decide) (by decide)
        rw [h, Option.some.injEq]; omega
      have hrow32 : evalInt env M₀ rRowB32 = some (rowIdx : ℤ) := by
        dsimp only [rRowB32]
        rw [evalInt_add32 ht8 hbox_div, Option.some.injEq]; dsimp only [rowIdx]; push_cast; omega
      have hrow64 : evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) rRowB32) = some (rowIdx : ℤ) :=
        evalInt_cvt_s32_s64_of_lt hrow32 (by omega) (by omega)
      have hrowIdx : evalInt env M₀ rRowBIdx = some (rowIdx : ℤ) := by
        dsimp only [rRowBIdx]
        have hc0 := evalInt_cvt_s32_s64_of_lt hbox_div (by omega) (by omega)
        have hc7_32 := evalInt_cvt_u16_u32 ht7 (by omega)
        have hc7_64 := evalInt_cvt_u32_u64 hc7_32 (by omega) (by omega)
        have hm7 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
            (.app1 (.cvt false .w32 false .w64 .w64) (.app1 (.cvt false .w16 false .w32 .w32) t7)) (.const 256)) =
            some ((nBlk * 256 : ℕ) : ℤ) := by
          rw [evalInt_mulLo64 hc7_64 (evalInt_const env M₀ 256), Option.some.injEq]; push_cast; omega
        rw [evalInt_add64 hc0 hm7, Option.some.injEq]; dsimp only [rowIdx]; push_cast; omega
      obtain ⟨hk32, hk64⟩ := eval_kTerms hbox_e hbox hk0_mem
      obtain ⟨mb, hmb, _, hmb_dims, _, hmb_base, sb, hsb, hsb16, hsb_lt⟩ := F.hmb
      have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb]
      have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, hloop_eq, hbox_eq, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
      have haddr_eval : evalInt env M₀ r.addr = some (((mb.base + kIdx * 2 + rowIdx * sb : ℕ) : ℤ) % 2 ^ 64) := by
        rw [haddr_eq]; dsimp only [rRowBOff]
        have hk_cvt := evalInt_cvt_s32_s64_of_lt hk32 (by omega) (by omega)
        have hkmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 k0)) (.const 2)) = some ((kIdx * 2 : ℕ) : ℤ) := by
          rw [evalInt_mulLo64 hk_cvt (evalInt_const env M₀ 2), Option.some.injEq]; dsimp only [kIdx]; push_cast; omega
        have hbk : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 192))
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 k0)) (.const 2))) =
            some (((mb.base + kIdx * 2 : ℕ) : ℤ) % 2 ^ 64) := by
          rw [evalInt_add64 hbase_e hkmul, Option.some.injEq]; push_cast; ring_nf
        have hsdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) =
            some ((sb / 2 : ℕ) : ℤ) := by
          have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have hsmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) (.const 2)) = some (sb : ℤ) := by
          rw [evalInt_mulLo64 hsdiv (evalInt_const env M₀ 2), Option.some.injEq]
          have : sb / 2 * 2 = sb := by omega
          push_cast; rw [show (sb / 2 : ℤ) * 2 = ((sb / 2 * 2 : ℕ) : ℤ) by push_cast; ring, this]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hrmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app1 (.cvt true .w32 false .w64 .w64) rRowB32)
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) (.const 2))) =
            some (((rowIdx * sb : ℕ) : ℤ) % 2 ^ 64) := by
          rw [evalInt_mulLo64 hrow64 hsmul, Option.some.injEq]; push_cast; ring_nf
        rw [evalInt_add64 hbk hrmul, Option.some.injEq]
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; push_cast; ring_nf
      obtain ⟨view, hview1, fl, hfl, hsh, hev⟩ :=
        b_eval_ptr F.ht F.hacc F.hN F.hK hmb hsb hsb16 hrow_lt hk_lt layout hlay
      have hind : e.indicesAt env M₀ = some [(rowIdx : ℤ), (kIdx : ℤ)] := by
        simp [ViewElem.indicesAt, hind_eq, hrowIdx, hk64, kIdx]
      refine ⟨view, by rw [hev_eq]; exact hview1, fl, hfl, [(rowIdx : ℤ), (kIdx : ℤ)], hind,
        ((mb.base + kIdx * 2 + rowIdx * sb : ℕ) : ℤ) % 2 ^ 64, haddr_eval, by decide, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨Or.inr (by simpa [bumpLast] using hsh), fun e0 he0 => ?_⟩
      have he0' : e0.toInts = [(rowIdx : ℤ), (kIdx : ℤ)] := by simpa [bumpLast] using he0
      refine ⟨((mb.base + kIdx * 2 + rowIdx * sb : ℕ) : ℤ), .float .bf16, .w16,
        hev e0 he0', rfl, by rw [hbytes_eq]; decide, by simp, Or.inl rfl⟩

/-- End-to-end nested-loop TMA Structural Correctness certificate for DeepGEMM
`sm100_bf16_gemm_impl` (`sm100_22ff7dab24`, Normal bf16-output persistent TMA GEMM). -/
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
#print axioms output_places
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm100_bf16_gemm_impl.sm100_22ff7dab24.Structural
