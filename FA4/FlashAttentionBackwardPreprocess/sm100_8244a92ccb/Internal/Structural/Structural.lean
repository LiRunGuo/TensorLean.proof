import FA4.FlashAttentionBackwardPreprocess.sm100_8244a92ccb.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone ProofCore-only structural proof for FA-4 `FlashAttentionBackwardPreprocess` (sm100):
zero loops, zero cuts, 41 writes (8 `mPdPsum` span=1/bytes=4, 32 `mdQaccum` span=2/bytes=8,
1 `mLSElog2` span=1/bytes=4) and 65 reads (1 `mLSE` span=1/bytes=4, 32 `mO` + 32 `mdO`
span=2/bytes=4). View 2 (`mScaleP.entries`) is absent (`sz.N = 0`). Uses
`BoxPresentAllStructuralUnder` with `CudaLaunchFits`. Zero `Check`, zero SMT, zero `sorryAx`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess
open kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Structural

/-! ## 1. Parameterized Reconstruction of `summary` (`summary_eq := rfl`) -/

private def t0 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 3)) (.const 120)

private def t1 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.const 0))

private def t2 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
private def t3 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))
private def t4 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)
private def t5 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t4
private def t6 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 4)
private def t7 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t6

private def t8 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 96 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 128 .w64)) t2
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 120 .w64)) t3 t5))
        t7)
      (.const 2))

private def t9 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 128)
private def t10 : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)
private def t11 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4)
private def t12 : SymTerm := .app2 (.ibin .div ⟨.u, .w64⟩) t11 (.const 512)
private def t13 : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.const 4)) (.const 4)
private def t14 : SymTerm := .app2 (.ibin .rem ⟨.u, .w64⟩) t11 (.const 512)

-- mPdPsum write constructors (r ∈ 0..7)
private def pdpSub (r : ℕ) : SymTerm :=
  if r = 0 then t11 else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (-(64 * (r : ℤ)))) t11

private def pdpRem (r : ℕ) : SymTerm :=
  .app2 (.ibin .rem ⟨.u, .w64⟩) (pdpSub r) (.const 512)

private def pdpThread (r : ℕ) : SymTerm :=
  .app2 (.ibin .or ⟨.u, .w64⟩)
    (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
      (.app2 (.shl ⟨.u, .w64⟩)
        (.app2 (.ibin .and ⟨.u, .w64⟩)
          (.app2 (.shr ⟨.u, .w64⟩) (pdpRem r) (.const 2))
          (.const 15))
        (.const 4)))
    (.const 0)

private def pdpAddr (r : ℕ) : SymTerm :=
  if r = 0 then t8 else .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const (64 * (r : ℤ)))

private def pdpRowIdx (r : ℕ) : SymTerm :=
  if r = 0 then .app2 (.ibin .add ⟨.s, .w64⟩) t9 t7
  else .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (16 * (r : ℤ))) t9) t7

private def mkPdPsumWrite (r : ℕ) : WriteEventSummary :=
  { site := 368 + 4 * r
    guard := t1
    addr := pdpAddr r
    bytes := 4
    span := 1
    elem := { view := 0, indices := [.var (.sreg .ctaidZ), .var (.sreg .ctaidY), pdpRowIdx r] }
    loop := none
    atomic := false
    writerCta := [(.sreg .ctaidZ, t10), (.sreg .ctaidX, .app2 (.ibin .div ⟨.u, .w64⟩) (pdpSub r) (.const 512)), (.sreg .ctaidY, t13)]
    writerThread := pdpThread r
    writerInst := []
    writerDomain :=
      [.app2 (.setp .lt ⟨.u, .w64⟩) (pdpThread r) (.const 256),
       .app2 (.setp .eq ⟨.u, .w64⟩) (pdpRem r)
         (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
           (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) (pdpThread r) (.const 4)))
           (.const 4))] }

-- mdQaccum write constructors (g ∈ 0..15, half ∈ 0..1; span = 2, bytes = 8)
private def t37 : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64)
    (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2))
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)))

private def t38 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 248 .w64)) t2
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 240 .w64)) t3 t37))
      (.const 2))

private def t39 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) (.const (-4))

private def t40 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 512)
private def t41 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 4)

private def dqaBase (g : ℕ) : SymTerm :=
  if g = 0 then t38 else .app2 (.ibin .add ⟨.b, .w64⟩) t38 (.const (4096 * (g : ℤ)))

private def dqaAddr (g half : ℕ) : SymTerm :=
  if half = 0 then dqaBase g else .app2 (.ibin .add ⟨.b, .w64⟩) (dqaBase g) (.const (8 * (half : ℤ)))

private def dqaFlat (g half : ℕ) : SymTerm :=
  if g = 0 ∧ half = 0 then t37
  else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (1024 * (g : ℤ) + 2 * (half : ℤ))) t37

private def dqaSub (g half : ℕ) : SymTerm :=
  if g = 0 ∧ half = 0 then
    .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t39 t40) t41
  else
    .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (-(4096 * (g : ℤ) + 8 * (half : ℤ)))) t39)
        t40)
      t41

private def dqaRem (g half : ℕ) : SymTerm :=
  .app2 (.ibin .rem ⟨.u, .w64⟩) (dqaSub g half) (.const 65536)

private def dqaThread (g half : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) (dqaRem g half) (.const 16)

private def mkDqaWrite (g half : ℕ) : WriteEventSummary :=
  { site := 407 + g
    guard := .const 1
    addr := dqaAddr g half
    bytes := 8
    span := 2
    elem :=
      { view := 3
        indices :=
          [.var (.sreg .ctaidZ), .var (.sreg .ctaidY),
           .app2 (.ibin .div ⟨.s, .w64⟩) (dqaFlat g half) (.const 128),
           .app2 (.ibin .rem ⟨.s, .w64⟩) (dqaFlat g half) (.const 128)] }
    loop := none
    atomic := false
    writerCta :=
      [(.sreg .ctaidY, t13),
       (.sreg .ctaidX, .app2 (.ibin .div ⟨.u, .w64⟩) (dqaSub g half) (.const 65536)),
       (.sreg .ctaidZ, t10)]
    writerThread := dqaThread g half
    writerInst := []
    writerDomain :=
      [.app2 (.setp .lt ⟨.u, .w64⟩) (dqaThread g half) (.const 256),
       .app2 (.setp .eq ⟨.u, .w64⟩) (dqaRem g half)
         (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (dqaThread g half) (.const 16))] }

-- mLSElog2 write (site 443)
private def t184 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 127)
private def t185 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t5 (.app1 (.cvt false .w32 false .w64 .w64) (.var .tid))
private def t186 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t9 (.var .tid)
private def t187 : SymTerm := .app2 (.ibin .div ⟨.u, .w64⟩) t14 (.const 4)

private def lseLog2Guard : SymTerm :=
  .app1 .pnot
    (.app2 (.setp .le ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) t184
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t184 (.const 31)) (.const 25)))
            (.const 7))
          (.var (.sreg .ctaidX)))
        (.const 7))
      (.var .tid))

private def lseLog2Addr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 176 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t185 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 200 .w64)) t3))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 208 .w64)) t2))
      (.const 2))

private def lseLog2Write : WriteEventSummary :=
  { site := 443
    guard := lseLog2Guard
    addr := lseLog2Addr
    bytes := 4
    span := 1
    elem := { view := 1, indices := [.var (.sreg .ctaidZ), .var (.sreg .ctaidY), t186] }
    loop := none
    atomic := false
    writerCta := [(.sreg .ctaidX, t12), (.sreg .ctaidY, t13), (.sreg .ctaidZ, t10)]
    writerThread := t187
    writerInst := []
    writerDomain :=
      [.app2 (.setp .lt ⟨.u, .w64⟩) t187 (.const 256),
       .app2 (.setp .eq ⟨.u, .w64⟩) t14 (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t187 (.const 4))] }

-- Reads (1 mLSE + 64 mO/mdO)
private def t188 : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 8 .w32)) t4
private def t189 : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) t188 t6
private def t191 : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w64⟩) (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 128)) t7
private def t192 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t0

private def t193 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) t191 (.var (.param 24 .w64))
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 32 .w64)) t3)
            t192)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 40 .w64)) t2)))
      (.const 1))

private def t197 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) t3)
      t192)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) t2)

private def t201 : SymTerm :=
  .app3 (.madLo ⟨.s, .w64⟩) (.var (.param 40 .w64)) t2
    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 32 .w64)) t3 t192)

private def lseRead : ReadEventSummary :=
  { site := 44
    guard := .app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) t188 (.var .tid))
    addr :=
      .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 136 .w64))
        (.app2 (.shl ⟨.b, .w64⟩)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 168 .w64)) t2
            (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 160 .w64)) t3 t185))
          (.const 2))
    bytes := 4
    loop := none
    lift := .elems { view := 2, indices := [.var (.sreg .ctaidZ), .var (.sreg .ctaidY), t186] } 1
    cells := [] }

private def oReadGuard (r : ℕ) : SymTerm :=
  .app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) t189 (.const (16 * (r : ℤ) + 1)))

private def oRowTerm (r : ℕ) : SymTerm :=
  if r = 0 then t191 else .app2 (.ibin .or ⟨.b, .w64⟩) t191 (.const (16 * (r : ℤ)))

private def oColIdxTerm (c : ℕ) : SymTerm :=
  if c = 0 then t192 else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (2 * (c : ℤ))) t192

private def oBaseAddr (r : ℕ) (isdO : Bool) : SymTerm :=
  if !isdO then
    if r = 0 then t193
    else
      .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app3 (.madLo ⟨.s, .w64⟩) (oRowTerm r) (.var (.param 24 .w64)) t201) (.const 1))
  else
    .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 48 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) (.app3 (.madLo ⟨.s, .w64⟩) (oRowTerm r) (.var (.param 72 .w64)) t197) (.const 1))

private def oReadAddr (r : ℕ) (isdO : Bool) (c : ℕ) : SymTerm :=
  if c = 0 then oBaseAddr r isdO
  else .app2 (.ibin .add ⟨.b, .w64⟩) (oBaseAddr r isdO) (.const (4 * (c : ℤ)))

private def mkORead (r : ℕ) (isdO : Bool) (c : ℕ) : ReadEventSummary :=
  { site := if !isdO then 62 + 13 * r else 66 + 13 * r
    guard := oReadGuard r
    addr := oReadAddr r isdO c
    bytes := 4
    loop := none
    lift := .elems { view := if !isdO then 0 else 1, indices := [.var (.sreg .ctaidZ), oRowTerm r, .var (.sreg .ctaidY), oColIdxTerm c] } 2
    cells := [] }

private def pdpWrites : List WriteEventSummary := (List.range 8).map mkPdPsumWrite
private def dqaWrites : List WriteEventSummary :=
  (List.range 16).flatMap fun g => (List.range 2).map fun half => mkDqaWrite g half
private def allWrites : List WriteEventSummary := pdpWrites ++ dqaWrites ++ [lseLog2Write]

private def oReads : List ReadEventSummary :=
  (List.range 8).flatMap fun r =>
    [false, true].flatMap fun isdO =>
      (List.range 4).map fun c => mkORead r isdO c

private def allReads : List ReadEventSummary := lseRead :: oReads

private theorem summary_eq :
    summary =
      { ntid := 256
        params := [(8, .w32), (136, .w64), (168, .w64), (160, .w64),
                   (0, .w64), (24, .w64), (32, .w64), (40, .w64),
                   (48, .w64), (72, .w64), (80, .w64), (88, .w64),
                   (96, .w64), (128, .w64), (120, .w64),
                   (216, .w64), (248, .w64), (240, .w64),
                   (176, .w64), (200, .w64), (208, .w64)]
        writes := allWrites
        reads := allReads
        cutLines := []
        cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 256 := rfl

private theorem mem_allWrites_iff {w : WriteEventSummary} :
    w ∈ allWrites ↔
      (∃ r < 8, w = mkPdPsumWrite r) ∨
      (∃ g < 16, ∃ half < 2, w = mkDqaWrite g half) ∨
      w = lseLog2Write := by
  simp only [allWrites, pdpWrites, dqaWrites, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_singleton]
  constructor
  · rintro ((⟨r, hr, rfl⟩ | ⟨g, hg, half, hh, rfl⟩) | rfl)
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr (Or.inl ⟨g, hg, half, hh, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨r, hr, rfl⟩ | ⟨g, hg, half, hh, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
    · exact Or.inl (Or.inr ⟨g, hg, half, hh, rfl⟩)
    · exact Or.inr rfl

private theorem mem_allReads_iff {rd : ReadEventSummary} :
    rd ∈ allReads ↔
      rd = lseRead ∨ (∃ r < 8, ∃ isdO : Bool, ∃ c < 4, rd = mkORead r isdO c) := by
  simp only [allReads, oReads, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro (rfl | ⟨r, hr, isdO, _, c, hc, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, isdO, c, hc, rfl⟩
  · rintro (rfl | ⟨r, hr, isdO, c, hc, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, isdO, by cases isdO <;> simp, c, hc, rfl⟩

/-! ## 2. CuTe Binding & `Layout.Expr.toString` Reduction Lemmas -/

private abbrev p0Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_0"
private abbrev p1Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_1"
private abbrev p2Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_2"
private abbrev p3Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_3"
private abbrev p4Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_4"
private abbrev p5Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_5"

private theorem h_mO_sh0_str : ((Layout.Expr.var "mO.shape").get (.lit 0)).toString = "mO.shape[0]" := rfl
private theorem h_mO_sh1_str : ((Layout.Expr.var "mO.shape").get (.lit 1)).toString = "mO.shape[1]" := rfl
private theorem h_mO_sh2_str : ((Layout.Expr.var "mO.shape").get (.lit 2)).toString = "mO.shape[2]" := rfl
private theorem h_mO_sh3_str : ((Layout.Expr.var "mO.shape").get (.lit 3)).toString = "mO.shape[3]" := rfl
private theorem h_mO_st0_str : ((Layout.Expr.var "mO.stride").get (.lit 0)).toString = "mO.stride[0]" := rfl
private theorem h_mO_st1_str : ((Layout.Expr.var "mO.stride").get (.lit 1)).toString = "mO.stride[1]" := rfl
private theorem h_mO_st2_str : ((Layout.Expr.var "mO.stride").get (.lit 2)).toString = "mO.stride[2]" := rfl
private theorem h_mO_st3_str : ((Layout.Expr.var "mO.stride").get (.lit 3)).toString = "mO.stride[3]" := rfl

private theorem h_mdO_sh0_str : ((Layout.Expr.var "mdO.shape").get (.lit 0)).toString = "mdO.shape[0]" := rfl
private theorem h_mdO_sh1_str : ((Layout.Expr.var "mdO.shape").get (.lit 1)).toString = "mdO.shape[1]" := rfl
private theorem h_mdO_sh2_str : ((Layout.Expr.var "mdO.shape").get (.lit 2)).toString = "mdO.shape[2]" := rfl
private theorem h_mdO_sh3_str : ((Layout.Expr.var "mdO.shape").get (.lit 3)).toString = "mdO.shape[3]" := rfl
private theorem h_mdO_st0_str : ((Layout.Expr.var "mdO.stride").get (.lit 0)).toString = "mdO.stride[0]" := rfl
private theorem h_mdO_st1_str : ((Layout.Expr.var "mdO.stride").get (.lit 1)).toString = "mdO.stride[1]" := rfl
private theorem h_mdO_st2_str : ((Layout.Expr.var "mdO.stride").get (.lit 2)).toString = "mdO.stride[2]" := rfl
private theorem h_mdO_st3_str : ((Layout.Expr.var "mdO.stride").get (.lit 3)).toString = "mdO.stride[3]" := rfl

private theorem h_mPdP_sh0_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 0)).toString = "mPdPsum.shape[0]" := rfl
private theorem h_mPdP_sh1_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 1)).toString = "mPdPsum.shape[1]" := rfl
private theorem h_mPdP_sh2_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 2)).toString = "mPdPsum.shape[2]" := rfl
private theorem h_mPdP_st0_str : ((Layout.Expr.var "mPdPsum.stride").get (.lit 0)).toString = "mPdPsum.stride[0]" := rfl
private theorem h_mPdP_st1_str : ((Layout.Expr.var "mPdPsum.stride").get (.lit 1)).toString = "mPdPsum.stride[1]" := rfl
private theorem h_mPdP_st2_str : ((Layout.Expr.var "mPdPsum.stride").get (.lit 2)).toString = "mPdPsum.stride[2]" := rfl

private theorem h_mLSE_sh0_str : ((Layout.Expr.var "mLSE.shape").get (.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_mLSE_sh1_str : ((Layout.Expr.var "mLSE.shape").get (.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_mLSE_sh2_str : ((Layout.Expr.var "mLSE.shape").get (.lit 2)).toString = "mLSE.shape[2]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_mLSE2_sh0_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 0)).toString = "mLSElog2.shape[0]" := rfl
private theorem h_mLSE2_sh1_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 1)).toString = "mLSElog2.shape[1]" := rfl
private theorem h_mLSE2_sh2_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 2)).toString = "mLSElog2.shape[2]" := rfl
private theorem h_mLSE2_st0_str : ((Layout.Expr.var "mLSElog2.stride").get (.lit 0)).toString = "mLSElog2.stride[0]" := rfl
private theorem h_mLSE2_st1_str : ((Layout.Expr.var "mLSElog2.stride").get (.lit 1)).toString = "mLSElog2.stride[1]" := rfl
private theorem h_mLSE2_st2_str : ((Layout.Expr.var "mLSElog2.stride").get (.lit 2)).toString = "mLSElog2.stride[2]" := rfl

private theorem h_mdQa_sh0_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 0)).toString = "mdQaccum.shape[0]" := rfl
private theorem h_mdQa_sh1_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 1)).toString = "mdQaccum.shape[1]" := rfl
private theorem h_mdQa_sh2_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 2)).toString = "mdQaccum.shape[2]" := rfl
private theorem h_mdQa_st0_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 0)).toString = "mdQaccum.stride[0]" := rfl
private theorem h_mdQa_st1_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 1)).toString = "mdQaccum.stride[1]" := rfl
private theorem h_mdQa_st2_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 2)).toString = "mdQaccum.stride[2]" := rfl

private theorem h_mO_sh0_val : binding "mO.shape[0]" = some (.param p0Name 8 (.int .w32 true)) := rfl
private theorem h_mO_sh1_val : binding "mO.shape[1]" = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mO_sh2_val : binding "mO.shape[2]" = some (.param p0Name 16 (.int .w32 true)) := rfl
private theorem h_mO_sh3_val : binding "mO.shape[3]" = some (.param p0Name 20 (.int .w32 true)) := rfl
private theorem h_mO_st0_val : binding "mO.stride[0]" = some (.param p0Name 24 (.int .w64 true)) := rfl
private theorem h_mO_st1_val : binding "mO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mO_st2_val : binding "mO.stride[2]" = some (.param p0Name 32 (.int .w64 true)) := rfl
private theorem h_mO_st3_val : binding "mO.stride[3]" = some (.param p0Name 40 (.int .w64 true)) := rfl

private theorem h_mdO_sh0_val : binding "mdO.shape[0]" = some (.param p1Name 8 (.int .w32 true)) := rfl
private theorem h_mdO_sh1_val : binding "mdO.shape[1]" = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mdO_sh2_val : binding "mdO.shape[2]" = some (.param p1Name 16 (.int .w32 true)) := rfl
private theorem h_mdO_sh3_val : binding "mdO.shape[3]" = some (.param p1Name 20 (.int .w32 true)) := rfl
private theorem h_mdO_st0_val : binding "mdO.stride[0]" = some (.param p1Name 24 (.int .w64 true)) := rfl
private theorem h_mdO_st1_val : binding "mdO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdO_st2_val : binding "mdO.stride[2]" = some (.param p1Name 32 (.int .w64 true)) := rfl
private theorem h_mdO_st3_val : binding "mdO.stride[3]" = some (.param p1Name 40 (.int .w64 true)) := rfl

private theorem h_mPdP_sh0_val : binding "mPdPsum.shape[0]" = some (.param p2Name 8 (.int .w32 true)) := rfl
private theorem h_mPdP_sh1_val : binding "mPdPsum.shape[1]" = some (.param p2Name 12 (.int .w32 true)) := rfl
private theorem h_mPdP_sh2_val : binding "mPdPsum.shape[2]" = some (.param p2Name 16 (.int .w32 true)) := rfl
private theorem h_mPdP_st0_val : binding "mPdPsum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mPdP_st1_val : binding "mPdPsum.stride[1]" = some (.param p2Name 24 (.int .w64 true)) := rfl
private theorem h_mPdP_st2_val : binding "mPdPsum.stride[2]" = some (.param p2Name 32 (.int .w64 true)) := rfl

private theorem h_mLSE_sh0_val : binding "mLSE.shape[0]" = some (.param p3Name 8 (.int .w32 true)) := rfl
private theorem h_mLSE_sh1_val : binding "mLSE.shape[1]" = some (.param p3Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE_sh2_val : binding "mLSE.shape[2]" = some (.param p3Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE_st0_val : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE_st1_val : binding "mLSE.stride[1]" = some (.param p3Name 24 (.int .w64 true)) := rfl
private theorem h_mLSE_st2_val : binding "mLSE.stride[2]" = some (.param p3Name 32 (.int .w64 true)) := rfl

private theorem h_mLSE2_sh0_val : binding "mLSElog2.shape[0]" = some (.param p4Name 8 (.int .w32 true)) := rfl
private theorem h_mLSE2_sh1_val : binding "mLSElog2.shape[1]" = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE2_sh2_val : binding "mLSElog2.shape[2]" = some (.param p4Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE2_st0_val : binding "mLSElog2.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE2_st1_val : binding "mLSElog2.stride[1]" = some (.param p4Name 24 (.int .w64 true)) := rfl
private theorem h_mLSE2_st2_val : binding "mLSElog2.stride[2]" = some (.param p4Name 32 (.int .w64 true)) := rfl

private theorem h_mdQa_sh0_val : binding "mdQaccum.shape[0]" = some (.param p5Name 8 (.int .w32 true)) := rfl
private theorem h_mdQa_sh1_val : binding "mdQaccum.shape[1]" = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdQa_sh2_val : binding "mdQaccum.shape[2]" = some (.param p5Name 16 (.int .w32 true)) := rfl
private theorem h_mdQa_st0_val : binding "mdQaccum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mdQa_st1_val : binding "mdQaccum.stride[1]" = some (.param p5Name 24 (.int .w64 true)) := rfl
private theorem h_mdQa_st2_val : binding "mdQaccum.stride[2]" = some (.param p5Name 32 (.int .w64 true)) := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 3. Local `evalInt`, Bitwise, & Arithmetic Helpers -/

private theorem evalInt_shr32_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : ℕ} (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) =
      some ((toSigned .w32 x / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some]

private theorem evalInt_or32_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_zmod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.zbin .emod .int) a (.const y)) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Option.map_some]

private theorem nat_testBit_mul_two_pow_add {k a b : ℕ} (ha : a < 2 ^ k) (i : ℕ) :
    (b * 2 ^ k + a).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  induction k generalizing a i with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hsplit : b * 2 ^ (k + 1) + a = 2 * (b * 2 ^ k + a / 2) + a % 2 := by
      have h1 : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [Nat.pow_succ]; ring
      omega
    rw [hsplit]
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      rw [show (2 * (b * 2 ^ k + a / 2) + a % 2) % 2 = a % 2 by omega]
    | succ i =>
      rw [Nat.testBit_succ, show (2 * (b * 2 ^ k + a / 2) + a % 2) / 2 = b * 2 ^ k + a / 2 by omega,
          ih (by omega) i]
      by_cases hi : i < k
      · have hi1 : i + 1 < k + 1 := by omega
        simp only [hi, hi1, ↓reduceIte, Nat.testBit_succ]
      · have hi1 : ¬(i + 1 < k + 1) := by omega
        have hsub : i + 1 - (k + 1) = i - k := by omega
        simp only [hi, hi1, ↓reduceIte, hsub]

private theorem nat_or_pow2_mul {k a b : ℕ} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, nat_testBit_mul_two_pow_add ha]
  have h0 : (b * 2 ^ k).testBit i = if i < k then false else b.testBit (i - k) := by
    have hz : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos k
    rw [← Nat.add_zero (b * 2 ^ k), nat_testBit_mul_two_pow_add hz]
    split_ifs <;> simp
  rw [h0]
  by_cases hi : i < k
  · simp [hi]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hi, ha0]

private theorem nat_or_mid_bits {cx r q : ℕ} (hr : r < 8) (hq : q < 16) :
    (cx * 128 + q) ||| (16 * r) = cx * 128 + 16 * r + q := by
  have h1 : cx * 128 + q = (cx * 8) * 2 ^ 4 + q := by omega
  have h2 : cx * 128 + 16 * r + q = (cx * 8 + r) * 2 ^ 4 + q := by omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, nat_testBit_mul_two_pow_add (k := 4) (by omega),
      nat_testBit_mul_two_pow_add (k := 4) (by omega)]
  have hM : (16 * r).testBit i = if i < 4 then false else r.testBit (i - 4) := by
    rw [show 16 * r = r * 2 ^ 4 + 0 by omega, nat_testBit_mul_two_pow_add (k := 4) (by decide)]
    split_ifs <;> simp
  rw [hM]
  by_cases hi : i < 4
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hor : r ||| (cx * 2 ^ 3) = cx * 2 ^ 3 + r := nat_or_pow2_mul (k := 3) (by omega)
    rw [show cx * 8 + r = r ||| (cx * 2 ^ 3) by rw [hor]; rfl, Nat.testBit_or, Bool.or_comm]
    rfl

private theorem srcValue_tensor0_real (x : Spec.Tensor 𝕜 []) :
    Spec.Lowering.srcValue (𝕜 := 𝕜) x = some (.real ((x : 𝕜) : ExtReal 𝕜)) :=
  Spec.Lowering.srcValue_real (𝕜 := 𝕜) x

private theorem mod_add_left (a b n : ℤ) : (a % n + b) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_right (a b n : ℤ) : (a + b % n) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod64_signed_linear3 (base a b c s1 s2 : ℤ) (k : ℤ) :
    (base + (a + b * s1 + c * s2) * k) % 2 ^ 64 =
    (base + (a + b * signedBits .w64 s1 + c * signedBits .w64 s2) * k) % 2 ^ 64 := by
  have hm : ∀ u v : ℤ, (u * signedBits .w64 v) % 2 ^ 64 = (u * v) % 2 ^ 64 := fun u v => by
    rw [Int.mul_emod, signedBits_eq_toSigned, show (2 : ℤ) ^ 64 = 2 ^ Width.w64.bits from rfl,
        toSigned_emod .w64 v, ← Int.mul_emod]
  have hsum : (a + b * signedBits .w64 s1 + c * signedBits .w64 s2) % 2 ^ 64 =
      (a + b * s1 + c * s2) % 2 ^ 64 := by
    conv_lhs =>
      rw [Int.add_emod (a + _) (c * _), Int.add_emod a (b * _), hm, hm,
          ← Int.add_emod a (b * _), ← Int.add_emod (a + _) (c * _)]
  rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]

private theorem mod64_signed_linear4 (base a0 a1 a2 a3 s0 s2 s3 : ℤ) (k : ℤ) :
    (base + (a0 * s0 + a1 + a2 * s2 + a3 * s3) * k) % 2 ^ 64 =
    (base + (a0 * signedBits .w64 s0 + a1 + a2 * signedBits .w64 s2 + a3 * signedBits .w64 s3) * k) % 2 ^ 64 := by
  have hm : ∀ u v : ℤ, (u * signedBits .w64 v) % 2 ^ 64 = (u * v) % 2 ^ 64 := fun u v => by
    rw [Int.mul_emod, signedBits_eq_toSigned, show (2 : ℤ) ^ 64 = 2 ^ Width.w64.bits from rfl,
        toSigned_emod .w64 v, ← Int.mul_emod]
  have hsum : (a0 * signedBits .w64 s0 + a1 + a2 * signedBits .w64 s2 + a3 * signedBits .w64 s3) % 2 ^ 64 =
      (a0 * s0 + a1 + a2 * s2 + a3 * s3) % 2 ^ 64 := by
    conv_lhs =>
      rw [Int.add_emod (_ + _ + _) (a3 * _), Int.add_emod (_ + _) (a2 * _),
          Int.add_emod (a0 * _) a1, hm, hm, hm,
          ← Int.add_emod (a0 * _) a1, ← Int.add_emod (_ + _) (a2 * _),
          ← Int.add_emod (_ + _ + _) (a3 * _)]
  rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]

private theorem bumpLast_inj {xs ys : List ℤ} {k : ℕ} (h : bumpLast xs k = bumpLast ys k) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y t => cases t <;> simp [bumpLast] at h
  | cons x l ih =>
    cases ys with
    | nil => cases l <;> simp [bumpLast] at h
    | cons y m =>
      cases l with
      | nil =>
        cases m with
        | nil => simp only [bumpLast, List.cons.injEq, and_true] at h; congr 1; omega
        | cons _ m' => cases m' <;> simp [bumpLast] at h
      | cons x' l' =>
        cases m with
        | nil => cases l' <;> simp [bumpLast] at h
        | cons y' m' =>
          simp only [bumpLast, List.cons.injEq] at h
          exact congrArg₂ List.cons h.1 (ih h.2)

/-! ## 4. `LaunchFits`, `ViewForms`, `CutsHold`, & `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p1 : Param := params[1]'(by decide)
  let p2 : Param := params[2]'(by decide)
  let p3 : Param := params[3]'(by decide)
  let p4 : Param := params[4]'(by decide)
  let p5 : Param := params[5]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.head _)
  have hp2 : p2 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hp3 : p3 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hp4 : p4 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hp5 : p5 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mO.shape[0]", _, 8, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE", _, 0, .pointer (.float .fp32), p3, rfl, hp3, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[2]", _, 32, .int .w64 true, p3, rfl, hp3, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[1]", _, 24, .int .w64 true, p3, rfl, hp3, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mO", _, 0, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mO.stride[0]", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mO.stride[2]", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mO.stride[3]", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdO", _, 0, .pointer (.float .bf16), p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdO.stride[0]", _, 24, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdO.stride[2]", _, 32, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdO.stride[3]", _, 40, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mPdPsum", _, 0, .pointer (.float .fp32), p2, rfl, hp2, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mPdPsum.stride[2]", _, 32, .int .w64 true, p2, rfl, hp2, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mPdPsum.stride[1]", _, 24, .int .w64 true, p2, rfl, hp2, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum", _, 0, .pointer (.float .fp32), p5, rfl, hp5, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[2]", _, 32, .int .w64 true, p5, rfl, hp5, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[1]", _, 24, .int .w64 true, p5, rfl, hp5, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSElog2", _, 0, .pointer (.float .fp32), p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSElog2.stride[1]", _, 24, .int .w64 true, p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSElog2.stride[2]", _, 32, .int .w64 true, p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  cases hcl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    {srcName ptxName : String} {fieldOff : Nat} {ty : SrcType} {fp : Param} {w : Width}
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hw : ty.ptxWidth = some w)
    (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (fp.offset + fieldOff) w = some (.int (paramInt L (fp.offset + fieldOff) w)) ∧
      MemRead.intAt? L.param (fp.offset + fieldOff) w = some (paramInt L (fp.offset + fieldOff) w) ∧
      0 ≤ paramInt L (fp.offset + fieldOff) w ∧ paramInt L (fp.offset + fieldOff) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hw
    have hload : MemRead.load L.param (fp.offset + fieldOff) w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param (fp.offset + fieldOff) w = some z := by
      simp [MemRead.intAt?, hload]
    have hp : paramInt L (fp.offset + fieldOff) w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hp]
    exact ⟨hload, hint, h0, hlt⟩

private theorem of_ite_not_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_one_zero {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.real x) ∧ x = c) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_and2_or {A B C D : Prop} (h : (A ∧ B ∧ C) ∨ (A ∧ B ∧ D)) :
    A ∧ B ∧ (C ∨ D) := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b, d⟩
  · exact ⟨a, b, Or.inl c⟩
  · exact ⟨a, b, Or.inr d⟩

private theorem of_and1_or {A C D : Prop} (h : (A ∧ C) ∨ (A ∧ D)) : A ∧ (C ∨ D) := by
  rcases h with ⟨a, c⟩ | ⟨a, d⟩
  · exact ⟨a, Or.inl c⟩
  · exact ⟨a, Or.inr d⟩

private def isTruthy (e : Option (SrcValue 𝕜)) : Prop :=
  ∃ v, e.bind SrcValue.toInt = some v ∧ v ≠ 0

private theorem isTruthy_of_boolify_or {e : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0))) = some (.int 1) ∨
         ∃ r, (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0))) = some (.real r) ∧ r = c) :
    isTruthy e := by
  rcases h with h | ⟨r, h, _⟩
  · cases e with
    | none => simp at h
    | some a => cases a with
      | int v =>
        simp only [Option.bind_some, Option.some.injEq, SrcValue.int.injEq] at h
        refine ⟨v, rfl, ?_⟩; split_ifs at h <;> omega
      | pointer v _ =>
        simp only [Option.bind_some, Option.some.injEq, SrcValue.int.injEq] at h
        refine ⟨v, rfl, ?_⟩; split_ifs at h <;> omega
      | real _ => simp at h
      | str _ => simp at h
  · cases e with
    | none => simp at h
    | some a => cases a <;> simp at h

private theorem isTruthy_of_boolify {e : Option (SrcValue 𝕜)}
    (h : isTruthy (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0)))) :
    isTruthy e := by
  rcases h with ⟨w, hw, hne⟩
  cases e with
  | none => simp at hw
  | some a => cases a with
    | int v =>
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hw
      refine ⟨v, rfl, ?_⟩; split_ifs at hw <;> omega
    | pointer v _ =>
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hw
      refine ⟨v, rfl, ?_⟩; split_ifs at hw <;> omega
    | real _ => simp at hw
    | str _ => simp at hw

private theorem isTruthy_of_bind_and {e f : Option (SrcValue 𝕜)}
    (h : isTruthy (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => if x = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else f)) :
    isTruthy e ∧ isTruthy f := by
  rcases h with ⟨w, hw, hne⟩
  cases e with
  | none => simp at hw
  | some a => cases a with
    | int v =>
      simp only [Option.bind_some] at hw
      by_cases hv : v = 0
      · simp [hv, SrcValue.toInt] at hw; exact absurd hw.symm hne
      · simp only [hv, ↓reduceIte] at hw; exact ⟨⟨v, rfl, hv⟩, ⟨w, hw, hne⟩⟩
    | pointer v _ =>
      simp only [Option.bind_some] at hw
      by_cases hv : v = 0
      · simp [hv, SrcValue.toInt] at hw; exact absurd hw.symm hne
      · simp only [hv, ↓reduceIte] at hw; exact ⟨⟨v, rfl, hv⟩, ⟨w, hw, hne⟩⟩
    | real _ => simp at hw
    | str _ => simp at hw

private theorem isTruthy_of_ite_not_zero {P : Prop} [Decidable P] {e : Option (SrcValue 𝕜)}
    (h : isTruthy (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else e)) :
    P ∧ isTruthy e := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte, isTruthy, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
    rcases h with ⟨v, hv, hne⟩; exact absurd hv.symm hne

private theorem isTruthy_of_ite_one_zero {P : Prop} [Decidable P]
    (h : isTruthy (some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)))) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte, isTruthy, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
    rcases h with ⟨v, hv, hne⟩; exact absurd hv.symm hne

private theorem isTruthy_of_ite_eq0 {P Q : Prop} [Decidable P] [Decidable Q]
    (h : isTruthy (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0)
                   else some (SrcValue.int (𝕜 := 𝕜) (if ¬(if Q then (1 : ℤ) else 0) = 0 then 1 else 0)))) : Q := by
  by_cases hQ : Q
  · exact hQ
  · by_cases hP : P <;> simp [hP, hQ, isTruthy, SrcValue.toInt] at h

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_eq_signed32 {x y : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (hy0 : 0 ≤ y) (hy32 : y < 2 ^ 32) (h : signedBits .w32 x = signedBits .w32 y) : x = y := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  -- mO (param_0: 0..48)
  hload_0   : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0    : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hint_8    : MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32)
  h8_0      : 0 ≤ paramInt L 8 .w32
  h8_32     : paramInt L 8 .w32 < 2 ^ 32
  hload_24  : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24   : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hload_32  : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32   : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  -- mdO (param_1: 48..96)
  hload_48  : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hload_72  : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hload_80  : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80   : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hload_88  : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88   : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  -- mPdPsum (param_2: 96..136)
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_104  : MemRead.intAt? L.param 104 .w32 = some ((L.nctaid.x * 128 : ℕ) : ℤ)
  hint_108  : MemRead.intAt? L.param 108 .w32 = some (sz.H : ℤ)
  hint_112  : MemRead.intAt? L.param 112 .w32 = some (sz.B : ℤ)
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  -- mLSE (param_3: 136..176)
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  -- mLSElog2 (param_4: 176..216)
  hload_176 : MemRead.load L.param 176 .w64 = some (.int (paramInt L 176 .w64))
  hint_176  : MemRead.intAt? L.param 176 .w64 = some (paramInt L 176 .w64)
  hint_184  : MemRead.intAt? L.param 184 .w32 = some ((L.nctaid.x * 128 : ℕ) : ℤ)
  hint_188  : MemRead.intAt? L.param 188 .w32 = some (sz.H : ℤ)
  hint_192  : MemRead.intAt? L.param 192 .w32 = some (sz.B : ℤ)
  hload_200 : MemRead.load L.param 200 .w64 = some (.int (paramInt L 200 .w64))
  hint_200  : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64)
  hload_208 : MemRead.load L.param 208 .w64 = some (.int (paramInt L 208 .w64))
  hint_208  : MemRead.intAt? L.param 208 .w64 = some (paramInt L 208 .w64)
  -- mdQaccum (param_5: 216..256)
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  hint_224  : MemRead.intAt? L.param 224 .w32 = some ((L.nctaid.x * 16384 : ℕ) : ℤ)
  hint_228  : MemRead.intAt? L.param 228 .w32 = some (sz.H : ℤ)
  hint_232  : MemRead.intAt? L.param 232 .w32 = some (sz.B : ℤ)
  hload_240 : MemRead.load L.param 240 .w64 = some (.int (paramInt L 240 .w64))
  hint_240  : MemRead.intAt? L.param 240 .w64 = some (paramInt L 240 .w64)
  hload_248 : MemRead.load L.param 248 .w64 = some (.int (paramInt L 248 .w64))
  hint_248  : MemRead.intAt? L.param 248 .w64 = some (paramInt L 248 .w64)
  -- Scalars, grid, bounds
  hB_lt     : sz.B < 2 ^ 31
  hH_lt     : sz.H < 2 ^ 31
  hD_eq     : sz.D = 128
  hDv_eq    : sz.Dv = 128
  hN_eq     : sz.N = 0
  hDqa0_lt  : L.nctaid.x * 16384 < 2 ^ 31
  h_gy      : L.nctaid.y = sz.H
  h_gz      : L.nctaid.z = sz.B
  h_gx      : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 8 .w32) + 128 - 1).tdiv 128
  h_seq     : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = signedBits .w32 (paramInt L 8 .w32)
  -- Alignment for mO / mdO 4-byte vectorized bf16 loads
  h_mO_16   : paramInt L 0 .w64 % 16 = 0
  h_mdO_16  : paramInt L 48 .w64 % 16 = 0
  h_mOs0_8  : signedBits .w64 (paramInt L 24 .w64) % 8 = 0
  h_mOs2_8  : signedBits .w64 (paramInt L 32 .w64) % 8 = 0
  h_mOs3_8  : signedBits .w64 (paramInt L 40 .w64) % 8 = 0
  h_mdOs0_8 : signedBits .w64 (paramInt L 72 .w64) % 8 = 0
  h_mdOs2_8 : signedBits .w64 (paramInt L 80 .w64) % 8 = 0
  h_mdOs3_8 : signedBits .w64 (paramInt L 88 .w64) % 8 = 0
  -- Alignment for mdQaccum 8-byte (span=2) fp32 stores
  h_mdQa_16  : paramInt L 216 .w64 % 16 = 0
  h_mdQas1_4 : signedBits .w64 (paramInt L 240 .w64) % 4 = 0
  h_mdQas2_4 : signedBits .w64 (paramInt L 248 .w64) % 4 = 0

private theorem extract_mdQa_align {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    paramInt L 216 .w64 % 16 = 0 ∧
    signedBits .w64 (paramInt L 240 .w64) % 4 = 0 ∧
    signedBits .w64 (paramInt L 248 .w64) % 4 = 0 := by
  let fp2 : Param := params[2]'(by decide)
  let fp4 : Param := params[4]'(by decide)
  let fp5 : Param := params[5]'(by decide)
  have hfp2 : fp2 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hfp4 : fp4 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hfp5 : fp5 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have f96  := cuda_param_facts hC (srcName := "mPdPsum") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f120 := cuda_param_facts hC (srcName := "mPdPsum.stride[1]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f128 := cuda_param_facts hC (srcName := "mPdPsum.stride[2]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f176 := cuda_param_facts hC (srcName := "mLSElog2") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f200 := cuda_param_facts hC (srcName := "mLSElog2.stride[1]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f208 := cuda_param_facts hC (srcName := "mLSElog2.stride[2]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f216 := cuda_param_facts hC (srcName := "mdQaccum") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f240 := cuda_param_facts hC (srcName := "mdQaccum.stride[1]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f248 := cuda_param_facts hC (srcName := "mdQaccum.stride[2]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  simp only [fp2, fp4, fp5, params, List.getElem_cons_zero, List.getElem_cons_succ,
    Width.bits, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f96 f120 f128 f176 f200 f208 f216 f240 f248
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAlOut, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, p4Name, p5Name,
    h_mPdP_st1_str, h_mPdP_st2_str,
    h_mLSE2_st0_str, h_mLSE2_st1_str, h_mLSE2_st2_str,
    h_mdQa_st0_str, h_mdQa_st1_str, h_mdQa_st2_str,
    h_mPdP_st1_val, h_mPdP_st2_val,
    h_mLSE2_st0_val, h_mLSE2_st1_val, h_mLSE2_st2_val,
    h_mdQa_st0_val, h_mdQa_st1_val, h_mdQa_st2_val,
    f96.2.1, f120.2.1, f128.2.1,
    f176.2.1, f200.2.1, f208.2.1,
    f216.2.1, f240.2.1, f248.2.1] at hAlOut
  simp only [Option.isSome_some, Option.bind_some, Int.reduceEq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hAlOut
  obtain ⟨_, hAlOut_rest⟩ := of_and1_or hAlOut
  obtain ⟨_, hAlOut_rest⟩ := of_ite_not_zero hAlOut_rest
  obtain ⟨_, hAlOut_rest⟩ := of_ite_not_zero hAlOut_rest
  have hAlOut_t := isTruthy_of_boolify_or hAlOut_rest
  have hAlOut_t := isTruthy_of_boolify hAlOut_t
  have hAlOut_t := isTruthy_of_boolify hAlOut_t
  obtain ⟨_, hAlOut_t⟩ := isTruthy_of_bind_and hAlOut_t
  have hAlOut_t := isTruthy_of_boolify hAlOut_t
  obtain ⟨h216_16, hAlOut_t⟩ := isTruthy_of_ite_not_zero hAlOut_t
  obtain ⟨h240_4, hAlOut_t⟩ := isTruthy_of_ite_not_zero hAlOut_t
  have h248_4 := isTruthy_of_ite_one_zero hAlOut_t
  exact ⟨Int.emod_eq_zero_of_dvd h216_16, Int.emod_eq_zero_of_dvd h240_4, Int.emod_eq_zero_of_dvd h248_4⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  have ⟨hmdQa_16, hmdQas1_4, hmdQas2_4⟩ := extract_mdQa_align hC hpre
  let fp0 : Param := params[0]'(by decide)
  let fp1 : Param := params[1]'(by decide)
  let fp2 : Param := params[2]'(by decide)
  let fp3 : Param := params[3]'(by decide)
  let fp4 : Param := params[4]'(by decide)
  let fp5 : Param := params[5]'(by decide)
  have hfp0 : fp0 ∈ params := List.Mem.head _
  have hfp1 : fp1 ∈ params := List.Mem.tail _ (List.Mem.head _)
  have hfp2 : fp2 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hfp3 : fp3 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hfp4 : fp4 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hfp5 : fp5 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have f0   := cuda_param_facts hC (srcName := "mO") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f8   := cuda_param_facts hC (srcName := "mO.shape[0]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f12  := cuda_param_facts hC (srcName := "mO.shape[1]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f16  := cuda_param_facts hC (srcName := "mO.shape[2]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f20  := cuda_param_facts hC (srcName := "mO.shape[3]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f24  := cuda_param_facts hC (srcName := "mO.stride[0]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f32  := cuda_param_facts hC (srcName := "mO.stride[2]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f40  := cuda_param_facts hC (srcName := "mO.stride[3]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f48  := cuda_param_facts hC (srcName := "mdO") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f56  := cuda_param_facts hC (srcName := "mdO.shape[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f60  := cuda_param_facts hC (srcName := "mdO.shape[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f64  := cuda_param_facts hC (srcName := "mdO.shape[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f68  := cuda_param_facts hC (srcName := "mdO.shape[3]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f72  := cuda_param_facts hC (srcName := "mdO.stride[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f80  := cuda_param_facts hC (srcName := "mdO.stride[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f88  := cuda_param_facts hC (srcName := "mdO.stride[3]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f96  := cuda_param_facts hC (srcName := "mPdPsum") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f104 := cuda_param_facts hC (srcName := "mPdPsum.shape[0]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f108 := cuda_param_facts hC (srcName := "mPdPsum.shape[1]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f112 := cuda_param_facts hC (srcName := "mPdPsum.shape[2]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f120 := cuda_param_facts hC (srcName := "mPdPsum.stride[1]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f128 := cuda_param_facts hC (srcName := "mPdPsum.stride[2]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f136 := cuda_param_facts hC (srcName := "mLSE") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f144 := cuda_param_facts hC (srcName := "mLSE.shape[0]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f148 := cuda_param_facts hC (srcName := "mLSE.shape[1]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f152 := cuda_param_facts hC (srcName := "mLSE.shape[2]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f160 := cuda_param_facts hC (srcName := "mLSE.stride[1]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f168 := cuda_param_facts hC (srcName := "mLSE.stride[2]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f176 := cuda_param_facts hC (srcName := "mLSElog2") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f184 := cuda_param_facts hC (srcName := "mLSElog2.shape[0]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f188 := cuda_param_facts hC (srcName := "mLSElog2.shape[1]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f192 := cuda_param_facts hC (srcName := "mLSElog2.shape[2]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f200 := cuda_param_facts hC (srcName := "mLSElog2.stride[1]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f208 := cuda_param_facts hC (srcName := "mLSElog2.stride[2]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f216 := cuda_param_facts hC (srcName := "mdQaccum") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f224 := cuda_param_facts hC (srcName := "mdQaccum.shape[0]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f228 := cuda_param_facts hC (srcName := "mdQaccum.shape[1]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f232 := cuda_param_facts hC (srcName := "mdQaccum.shape[2]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f240 := cuda_param_facts hC (srcName := "mdQaccum.stride[1]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f248 := cuda_param_facts hC (srcName := "mdQaccum.stride[2]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  simp only [fp0, fp1, fp2, fp3, fp4, fp5, params, List.getElem_cons_zero, List.getElem_cons_succ,
    Width.bits, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f0 f8 f12 f16 f20 f24 f32 f40 f48 f56 f60 f64 f68 f72 f80 f88 f96 f104 f108 f112 f120 f128 f136 f144 f148 f152 f160 f168 f176 f184 f188 f192 f200 f208 f216 f224 f228 f232 f240 f248
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, hSeq, _, _, _, hB, hH, hDv, hD, hN, hGrid, _, hDvEq, hAlO, _, hSh1, hSh2⟩
  -- 1. Scalars & grid
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name,
    h_mO_sh0_str, h_mO_sh1_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mO_sh0_val, h_mO_sh1_val, h_mO_sh2_val, h_mO_sh3_val,
    f8.2.1, f12.2.1, f16.2.1, f20.2.1] at hSeq hB hH hDv hD hN hGrid hDvEq
  simp only [Option.isSome_some, ↓reduceIte] at hSeq hB hH hDv hD hN hGrid hDvEq
  -- 2. mO / mdO alignment
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name,
    h_mO_st0_str, h_mO_st2_str, h_mO_st3_str, h_mdO_st0_str, h_mdO_st2_str, h_mdO_st3_str,
    h_mO_st0_val, h_mO_st2_val, h_mO_st3_val, h_mdO_st0_val, h_mdO_st2_val, h_mdO_st3_val,
    f0.2.1, f24.2.1, f32.2.1, f40.2.1, f48.2.1, f72.2.1, f80.2.1, f88.2.1] at hAlO
  -- 3. Shape equalities (hSh1)
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name, p2Name, p3Name, p4Name,
    h_mO_sh0_str, h_mO_sh1_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mdO_sh0_str, h_mdO_sh1_str, h_mdO_sh2_str, h_mdO_sh3_str,
    h_mPdP_sh0_str, h_mPdP_sh1_str, h_mPdP_sh2_str,
    h_mLSE_sh0_str, h_mLSE_sh1_str, h_mLSE_sh2_str, h_mLSE_st0_str,
    h_mLSE2_sh0_str, h_mLSE2_sh1_str, h_mLSE2_sh2_str, h_mLSE2_st0_str,
    h_mO_sh0_val, h_mO_sh1_val, h_mO_sh2_val, h_mO_sh3_val,
    h_mdO_sh0_val, h_mdO_sh1_val, h_mdO_sh2_val, h_mdO_sh3_val,
    h_mPdP_sh0_val, h_mPdP_sh1_val, h_mPdP_sh2_val,
    h_mLSE_sh0_val, h_mLSE_sh1_val, h_mLSE_sh2_val, h_mLSE_st0_val,
    h_mLSE2_sh0_val, h_mLSE2_sh1_val, h_mLSE2_sh2_val, h_mLSE2_st0_val,
    f8.2.1, f12.2.1, f16.2.1, f20.2.1,
    f56.2.1, f60.2.1, f64.2.1, f68.2.1,
    f104.2.1, f108.2.1, f112.2.1,
    f144.2.1, f148.2.1, f152.2.1,
    f184.2.1, f188.2.1, f192.2.1] at hSh1
  simp only [Option.isSome_some, Option.bind_some, Int.reduceEq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hSh1
  -- 5. mdQaccum shape equalities (hSh2)
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p5Name,
    h_mO_sh0_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mdQa_sh0_str, h_mdQa_sh1_str, h_mdQa_sh2_str, h_mdQa_st0_str,
    h_mO_sh0_val, h_mO_sh2_val, h_mO_sh3_val,
    h_mdQa_sh0_val, h_mdQa_sh1_val, h_mdQa_sh2_val, h_mdQa_st0_val,
    f8.2.1, f16.2.1, f20.2.1, f224.2.1, f228.2.1, f232.2.1] at hSh2
  simp only [Option.isSome_some, ↓reduceIte] at hSh2
  -- Extract scalars
  have hB_eq : paramInt L 20 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 := signed32_eq_nat f20.2.2.1 f20.2.2.2 hB.2
  have hH_eq : paramInt L 16 .w32 = (sz.H : ℤ) ∧ sz.H < 2 ^ 31 := signed32_eq_nat f16.2.2.1 f16.2.2.2 hH.2
  have hD_eq : sz.D = 128 := by clear hAlO hSh1 hSh2 hGrid hSeq hDvEq; omega
  have hN_eq : sz.N = 0 := by clear hAlO hSh1 hSh2 hGrid hSeq hDvEq; omega
  have hDv_eq : sz.Dv = 128 := by clear hAlO hSh1 hSh2 hGrid hSeq; omega
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  have hgx : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 8 .w32) + 128 - 1).tdiv 128 := hGx
  have hgy : L.nctaid.y = sz.H := by
    have h1 := (signed32_eq_nat f16.2.2.1 f16.2.2.2 hGy.symm).1
    exact Int.ofNat.inj (h1.symm.trans hH_eq.1)
  have hgz : L.nctaid.z = sz.B := by
    have h1 := (signed32_eq_nat f20.2.2.1 f20.2.2.2 hGz.symm).1
    exact Int.ofNat.inj (h1.symm.trans hB_eq.1)
  -- Peel hAlO (8 conjuncts)
  obtain ⟨h0_16, h48_16, hAlO_rest⟩ := of_and2_or hAlO
  obtain ⟨h24_8, hAlO_rest⟩ := of_ite_not_zero hAlO_rest
  obtain ⟨h32_8, hAlO_rest⟩ := of_ite_not_zero hAlO_rest
  obtain ⟨h72_8, hAlO_rest⟩ := of_ite_not_zero hAlO_rest
  obtain ⟨h80_8, hAlO_rest⟩ := of_ite_not_zero hAlO_rest
  obtain ⟨h40_8, hAlO_rest⟩ := of_ite_not_zero hAlO_rest
  have h88_8 := of_ite_one_zero hAlO_rest
  -- Peel hSh1 linearly using `isTruthy`:
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨hPdP1, hSh1⟩ := of_ite_not_zero hSh1
  have hSh1t := isTruthy_of_boolify_or hSh1
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  obtain ⟨_, hSh1t⟩ := isTruthy_of_bind_and hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  obtain ⟨hLSE2_pair, hSh1t⟩ := isTruthy_of_bind_and hSh1t
  obtain ⟨hLSE2_0, hLSE2_1_t⟩ := isTruthy_of_ite_not_zero hLSE2_pair
  have hLSE2_1 := isTruthy_of_ite_one_zero hLSE2_1_t
  obtain ⟨_, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  obtain ⟨hPdP2, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  obtain ⟨hPdP0, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hLSE2_2 := isTruthy_of_ite_eq0 hSh1t
  -- Peel hSh2: mdQa.sh0=(mO.sh0+128-1).tdiv 128 * 128 * 128, mdQa.sh1=mO.sh2, mdQa.sh2=mO.sh3
  obtain ⟨hDqa0, hSh2⟩ := of_ite_not_zero hSh2
  obtain ⟨hDqa1, hSh2⟩ := of_ite_not_zero hSh2
  have hDqa2 := of_ite_one_zero hSh2
  -- Convert shape equalities into paramInt equalities
  have h108_eq : paramInt L 108 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f108.2.2.1 f108.2.2.2 f16.2.2.1 f16.2.2.2 hPdP1).trans hH_eq.1
  have h112_eq : paramInt L 112 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f112.2.2.1 f112.2.2.2 f20.2.2.1 f20.2.2.2 hPdP2).trans hB_eq.1
  have h188_eq : paramInt L 188 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f188.2.2.1 f188.2.2.2 f16.2.2.1 f16.2.2.2 hLSE2_1).trans hH_eq.1
  have h192_eq : paramInt L 192 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f192.2.2.1 f192.2.2.2 f20.2.2.1 f20.2.2.2 hLSE2_2).trans hB_eq.1
  have h228_eq : paramInt L 228 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f228.2.2.1 f228.2.2.2 f16.2.2.1 f16.2.2.2 hDqa1).trans hH_eq.1
  have h232_eq : paramInt L 232 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f232.2.2.1 f232.2.2.2 f20.2.2.1 f20.2.2.2 hDqa2).trans hB_eq.1
  have h104_eq : paramInt L 104 .w32 = ((L.nctaid.x * 128 : ℕ) : ℤ) := by
    rw [← hgx] at hPdP0
    have hPdP0' : signedBits .w32 (paramInt L 104 .w32) = ((L.nctaid.x * 128 : ℕ) : ℤ) := by
      push_cast; rw [hPdP0]
    exact (signed32_eq_nat f104.2.2.1 f104.2.2.2 hPdP0').1
  have h184_eq : paramInt L 184 .w32 = ((L.nctaid.x * 128 : ℕ) : ℤ) :=
    (signed32_eq_signed32 f184.2.2.1 f184.2.2.2 f104.2.2.1 f104.2.2.2 hLSE2_0).trans h104_eq
  have h224_eq : paramInt L 224 .w32 = ((L.nctaid.x * 16384 : ℕ) : ℤ) ∧ L.nctaid.x * 16384 < 2 ^ 31 := by
    rw [← hgx] at hDqa0
    have hDqa0' : signedBits .w32 (paramInt L 224 .w32) = ((L.nctaid.x * 16384 : ℕ) : ℤ) := by
      push_cast; rw [hDqa0]; ring
    exact signed32_eq_nat f224.2.2.1 f224.2.2.2 hDqa0'
  exact
    { hload_0 := f0.1, hint_0 := f0.2.1
      hload_8 := f8.1, hint_8 := f8.2.1, h8_0 := f8.2.2.1, h8_32 := f8.2.2.2
      hload_24 := f24.1, hint_24 := f24.2.1
      hload_32 := f32.1, hint_32 := f32.2.1
      hload_40 := f40.1, hint_40 := f40.2.1
      hload_48 := f48.1, hint_48 := f48.2.1
      hload_72 := f72.1, hint_72 := f72.2.1
      hload_80 := f80.1, hint_80 := f80.2.1
      hload_88 := f88.1, hint_88 := f88.2.1
      hload_96 := f96.1, hint_96 := f96.2.1
      hint_104 := h104_eq ▸ f104.2.1
      hint_108 := h108_eq ▸ f108.2.1
      hint_112 := h112_eq ▸ f112.2.1
      hload_120 := f120.1, hint_120 := f120.2.1
      hload_128 := f128.1, hint_128 := f128.2.1
      hload_136 := f136.1, hint_136 := f136.2.1
      hload_160 := f160.1, hint_160 := f160.2.1
      hload_168 := f168.1, hint_168 := f168.2.1
      hload_176 := f176.1, hint_176 := f176.2.1
      hint_184 := h184_eq ▸ f184.2.1
      hint_188 := h188_eq ▸ f188.2.1
      hint_192 := h192_eq ▸ f192.2.1
      hload_200 := f200.1, hint_200 := f200.2.1
      hload_208 := f208.1, hint_208 := f208.2.1
      hload_216 := f216.1, hint_216 := f216.2.1
      hint_224 := h224_eq.1 ▸ f224.2.1
      hint_228 := h228_eq ▸ f228.2.1
      hint_232 := h232_eq ▸ f232.2.1
      hload_240 := f240.1, hint_240 := f240.2.1
      hload_248 := f248.1, hint_248 := f248.2.1
      hB_lt := hB_eq.2, hH_lt := hH_eq.2, hD_eq := hD_eq, hDv_eq := hDv_eq, hN_eq := hN_eq
      hDqa0_lt := h224_eq.2, h_gy := hgy, h_gz := hgz, h_gx := hgx, h_seq := fun b => (hSeq b).2.symm
      h_mO_16 := Int.emod_eq_zero_of_dvd h0_16
      h_mdO_16 := Int.emod_eq_zero_of_dvd h48_16
      h_mOs0_8 := Int.emod_eq_zero_of_dvd h24_8
      h_mOs2_8 := Int.emod_eq_zero_of_dvd h32_8
      h_mOs3_8 := Int.emod_eq_zero_of_dvd h40_8
      h_mdOs0_8 := Int.emod_eq_zero_of_dvd h72_8
      h_mdOs2_8 := Int.emod_eq_zero_of_dvd h80_8
      h_mdOs3_8 := Int.emod_eq_zero_of_dvd h88_8
      h_mdQa_16 := hmdQa_16
      h_mdQas1_4 := hmdQas1_4
      h_mdQas2_4 := hmdQas2_4 }

private theorem pre_seq_facts {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz) (b : Fin sz.B) :
    paramInt L 8 .w32 = (sz.seqlen_q b : ℤ) ∧
    sz.seqlen_q b ≤ L.nctaid.x * 128 ∧
    L.nctaid.x * 128 < 2 ^ 24 ∧
    L.nctaid.x = (sz.seqlen_q b + 127) / 128 := by
  have hs := F.h_seq b
  have hgx := F.h_gx
  have h80 := F.h8_0
  have h832 := F.h8_32
  have hDqa := F.hDqa0_lt
  rw [← hs] at hgx
  have hgx_nat : L.nctaid.x = (sz.seqlen_q b + 127) / 128 := by
    have h1 : ((sz.seqlen_q b : ℤ) + 128 - 1).tdiv 128 = (((sz.seqlen_q b + 127) / 128 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1] at hgx; exact Int.ofNat.inj hgx
  refine ⟨?_, by omega, by omega, hgx_nat⟩
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hs
  split_ifs at hs <;> omega

/-! ## 5. View Cell & Buffer Evaluation Helpers -/

private theorem mPdPsum_view_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {lay} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    {view} (hv : lay.outputs[0]? = some view) :
    view.hasBuffer binding params L = true ∧
    (∀ (row h b : ℕ), row < L.nctaid.x * 128 → h < sz.H → b < sz.B →
      let p := paramInt L 96 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4
      view.BufferCellAt params binding L [(row : ℤ), (h : ℤ), (b : ℤ)] p .w32 ∧
      view.BufferCell params binding L p .w32) ∧
    (∀ f_layout, view.f_layout = some f_layout → ∀ (e : view.shape.Index),
      ∃ (eb : Fin sz.B) (eh ei : ℕ), eh < sz.H ∧ ei < sz.seqlen_q eb ∧
        e.toInts = [(eb.val : ℤ), (eh : ℤ), (ei : ℤ)] ∧
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 96 .w64 + ((ei : ℤ) +
            (eh : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
            (eb.val : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4) (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hdims : bufferDims binding params L "mPdPsum" =
      some [(((L.nctaid.x * 128 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mPdPsum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mPdPsum.shape[0]" = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh0_val, F.hint_104]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L "mPdPsum.shape[1]" = some (.int (sz.H : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh1_val, F.hint_108]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L "mPdPsum.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh2_val, F.hint_112]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L "mPdPsum.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st0_val]
    have ht1 : srcVar binding params L "mPdPsum.stride[1]" = some (.int (signedBits .w64 (paramInt L 120 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st1_val, F.hint_120]
    have ht2 : srcVar binding params L "mPdPsum.stride[2]" = some (.int (signedBits .w64 (paramInt L 128 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st2_val, F.hint_128]
    have hs0' : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := hs0
    have hs1' : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := hs1
    have hs2' : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := hs2
    have ht0' : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := ht0
    have ht1' : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 120 .w64))) := ht1
    have ht2' : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 128 .w64))) := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mPdPsum" = some (.pointer (paramInt L 96 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, F.hint_96]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of, hdims, h_mPdP_sh0_val], ?_, ?_⟩
  · intro row h b hrow hh hb
    have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(row : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))] :=
      List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩
          (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
    have hpeq : paramInt L 96 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4 =
        paramInt L 96 .w64 + (List.zipWith (fun c d => c * d.2) [(row : ℤ), (h : ℤ), (b : ℤ)]
          [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
           ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
           ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))]).sum * Width.w32.bytes := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
    exact ⟨Or.inl ⟨"mPdPsum", rfl, paramInt L 96 .w64, .float .fp32, hbase, rfl, _, hdims, hf2, hpeq⟩,
           Or.inl ⟨"mPdPsum", rfl, paramInt L 96 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩
  · intro f_layout hfl e
    injection hfl with hfl_eq; subst hfl_eq
    rcases e with ⟨eb, eh, ei, ⟨⟩⟩
    refine ⟨eb, eh.val, ei.val, eh.isLt, ei.isLt, rfl, ?_⟩
    dsimp only [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name,
      h_mPdP_st0_str, h_mPdP_st1_str, h_mPdP_st2_str,
      h_mPdP_st0_val, h_mPdP_st1_val, h_mPdP_st2_val,
      F.hint_96, F.hint_120, F.hint_128]
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]

private theorem mLSElog2_view_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {lay} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    {view} (hv : lay.outputs[1]? = some view) :
    view.hasBuffer binding params L = true ∧
    (∀ (row h b : ℕ), row < L.nctaid.x * 128 → h < sz.H → b < sz.B →
      let p := paramInt L 176 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4
      view.BufferCellAt params binding L [(row : ℤ), (h : ℤ), (b : ℤ)] p .w32 ∧
      view.BufferCell params binding L p .w32) ∧
    (∀ f_layout, view.f_layout = some f_layout → ∀ (e : view.shape.Index),
      ∃ (eb : Fin sz.B) (eh ei : ℕ), eh < sz.H ∧ ei < sz.seqlen_q eb ∧
        e.toInts = [(eb.val : ℤ), (eh : ℤ), (ei : ℤ)] ∧
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 176 .w64 + ((ei : ℤ) +
            (eh : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
            (eb.val : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hdims : bufferDims binding params L "mLSElog2" =
      some [(((L.nctaid.x * 128 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mLSElog2" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mLSElog2.shape[0]" = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh0_val, F.hint_184]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L "mLSElog2.shape[1]" = some (.int (sz.H : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh1_val, F.hint_188]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L "mLSElog2.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh2_val, F.hint_192]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L "mLSElog2.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st0_val]
    have ht1 : srcVar binding params L "mLSElog2.stride[1]" = some (.int (signedBits .w64 (paramInt L 200 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st1_val, F.hint_200]
    have ht2 : srcVar binding params L "mLSElog2.stride[2]" = some (.int (signedBits .w64 (paramInt L 208 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st2_val, F.hint_208]
    have hs0' : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := hs0
    have hs1' : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := hs1
    have hs2' : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := hs2
    have ht0' : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := ht0
    have ht1' : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 200 .w64))) := ht1
    have ht2' : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 208 .w64))) := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mLSElog2" = some (.pointer (paramInt L 176 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, F.hint_176]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of, hdims, h_mLSE2_sh0_val], ?_, ?_⟩
  · intro row h b hrow hh hb
    have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(row : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))] :=
      List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩
          (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
    have hpeq : paramInt L 176 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4 =
        paramInt L 176 .w64 + (List.zipWith (fun c d => c * d.2) [(row : ℤ), (h : ℤ), (b : ℤ)]
          [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
           ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
           ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))]).sum * Width.w32.bytes := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
    exact ⟨Or.inl ⟨"mLSElog2", rfl, paramInt L 176 .w64, .float .fp32, hbase, rfl, _, hdims, hf2, hpeq⟩,
           Or.inl ⟨"mLSElog2", rfl, paramInt L 176 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩
  · intro f_layout hfl e
    injection hfl with hfl_eq; subst hfl_eq
    rcases e with ⟨eb, eh, ei, ⟨⟩⟩
    refine ⟨eb, eh.val, ei.val, eh.isLt, ei.isLt, rfl, ?_⟩
    dsimp only [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name,
      h_mLSE2_st0_str, h_mLSE2_st1_str, h_mLSE2_st2_str,
      h_mLSE2_st0_val, h_mLSE2_st1_val, h_mLSE2_st2_val,
      F.hint_176, F.hint_200, F.hint_208]
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]

private theorem mdQaccum_view_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {lay} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    {view} (hv : lay.outputs[3]? = some view) :
    view.hasBuffer binding params L = true ∧
    (∀ (flat h b : ℕ), flat < L.nctaid.x * 16384 → h < sz.H → b < sz.B →
      let p := paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4
      view.BufferCellAt params binding L [(flat : ℤ), (h : ℤ), (b : ℤ)] p .w32 ∧
      view.BufferCell params binding L p .w32) ∧
    (∀ f_layout, view.f_layout = some f_layout → ∀ (e : view.shape.Index),
      ∃ (eb : Fin sz.B) (eh ei ed : ℕ), eh < sz.H ∧ ei < sz.seqlen_q eb ∧ ed < 128 ∧
        e.toInts = [(eb.val : ℤ), (eh : ℤ), (ei : ℤ), (ed : ℤ)] ∧
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 216 .w64 + (((ei * 128 + ed : ℕ) : ℤ) +
            (eh : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
            (eb.val : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt; have hD_eq := F.hD_eq
  have hdims : bufferDims binding params L "mdQaccum" =
      some [(((L.nctaid.x * 16384 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mdQaccum.shape[0]" = some (.int ((L.nctaid.x * 16384 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh0_val, F.hint_224]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L "mdQaccum.shape[1]" = some (.int (sz.H : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh1_val, F.hint_228]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L "mdQaccum.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh2_val, F.hint_232]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L "mdQaccum.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st0_val]
    have ht1 : srcVar binding params L "mdQaccum.stride[1]" = some (.int (signedBits .w64 (paramInt L 240 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st1_val, F.hint_240]
    have ht2 : srcVar binding params L "mdQaccum.stride[2]" = some (.int (signedBits .w64 (paramInt L 248 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st2_val, F.hint_248]
    have hs0' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 16384 : ℕ) : ℤ)) := hs0
    have hs1' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := hs1
    have hs2' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := hs2
    have ht0' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := ht0
    have ht1' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 240 .w64))) := ht1
    have ht2' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 248 .w64))) := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 216 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, F.hint_216]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, TensorLayout.of, hdims, h_mdQa_sh0_val], ?_, ?_⟩
  · intro flat h b hflat hh hb
    have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(flat : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 16384 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))] :=
      List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩
          (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
    have hpeq : paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 =
        paramInt L 216 .w64 + (List.zipWith (fun c d => c * d.2) [(flat : ℤ), (h : ℤ), (b : ℤ)]
          [(((L.nctaid.x * 16384 : ℕ) : ℤ), (1 : ℤ)),
           ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
           ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))]).sum * Width.w32.bytes := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
    exact ⟨Or.inl ⟨"mdQaccum", rfl, paramInt L 216 .w64, .float .fp32, hbase, rfl, _, hdims, hf2, hpeq⟩,
           Or.inl ⟨"mdQaccum", rfl, paramInt L 216 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩
  · intro f_layout hfl e
    injection hfl with hfl_eq; subst hfl_eq
    rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
    refine ⟨eb, eh.val, ei.val, ed.val, eh.isLt, ei.isLt, by omega, rfl, ?_⟩
    dsimp only [TensorLayout.withBuffer, TensorLayout.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name,
      h_mdQa_st0_str, h_mdQa_st1_str, h_mdQa_st2_str,
      h_mdQa_st0_val, h_mdQa_st1_val, h_mdQa_st2_val,
      F.hint_216, F.hint_240, F.hint_248]
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
    push_cast; ring

-- Disjointness of a padding `BufferCellAt` on output view `k ∈ {0, 1, 3}` from EVERY `o'.CellAt`
private theorem padding_disjoint_outputs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz)
    (hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {lay} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    {k : ℕ} {o} (ho : lay.outputs[k]? = some o)
    {c_pad : List ℤ} {p : ℤ}
    (hbcAt : o.BufferCellAt params binding L c_pad p .w32)
    (hbc : o.BufferCell params binding L p .w32)
    (h_same_ne : ∀ (e : o.shape.Index) (q : ℤ) (wo : Width),
      o.CellAt params binding L M₀ e q wo →
      wo = .w32 ∧ ∃ c_e : List ℤ, o.BufferCellAt params binding L c_e q .w32 ∧ c_pad ≠ c_e)
    (hk_valid : k = 0 ∨ k = 1 ∨ k = 3) :
    ∀ (k' : ℕ) (o' : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
      lay.outputs[k']? = some o' →
      ∀ (e : o'.shape.Index) (q : ℤ) (wo : Width), o'.CellAt params binding L M₀ e q wo →
        p + Width.w32.bytes ≤ q ∨ q + wo.bytes ≤ p := by
  intro k' o' ho' e q wo hcell
  by_cases hkk : k' = k
  · subst k'
    rw [ho, Option.some.injEq] at ho'; subst ho'
    obtain ⟨rfl, c_e, hbcAt_e, hne⟩ := h_same_ne e q wo hcell
    exact (hobuf lay hlay k o ho).2 c_pad c_e p q .w32 hbcAt hbcAt_e hne
  · have hlay' := hlay
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
    injection hlay' with hlay_eq
    match k' with
    | 2 =>
      rw [← hlay_eq] at ho'; injection ho' with ho'_eq; subst ho'_eq
      rcases e with ⟨_, _, en, _, ⟨⟩⟩
      exact absurd en.isLt (by have := F.hN_eq; omega)
    | k' + 4 =>
      rw [← hlay_eq] at ho'; simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'
    | 0 =>
      have hne_buf : o'.buffer ≠ o.buffer := by
        rw [← hlay_eq] at ho ho'; injection ho' with ho'_eq; subst ho'_eq
        rcases hk_valid with rfl | rfl | rfl
        · exact absurd rfl hkk
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
      exact (((hobuf lay hlay k o ho).1 p .w32 hbc).2.2 0 o' ho' hne_buf).1 e q wo hcell
    | 1 =>
      have hne_buf : o'.buffer ≠ o.buffer := by
        rw [← hlay_eq] at ho ho'; injection ho' with ho'_eq; subst ho'_eq
        rcases hk_valid with rfl | rfl | rfl
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
        · exact absurd rfl hkk
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
      exact (((hobuf lay hlay k o ho).1 p .w32 hbc).2.2 1 o' ho' hne_buf).1 e q wo hcell
    | 3 =>
      have hne_buf : o'.buffer ≠ o.buffer := by
        rw [← hlay_eq] at ho ho'; injection ho' with ho'_eq; subst ho'_eq
        rcases hk_valid with rfl | rfl | rfl
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
        · injection ho with ho_eq; subst ho_eq; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
        · exact absurd rfl hkk
      exact (((hobuf lay hlay k o ho).1 p .w32 hbc).2.2 3 o' ho' hne_buf).1 e q wo hcell

/-! ## 6. Shared Thread Evaluation & `BoxWritesLand` -/

private theorem eval_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) :
    let env := cutIterEnv cuts L cid t none 0
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    let S := sz.seqlen_q ⟨cid.z, hBpos⟩
    evalInt env M₀ t0 = some (((t % 16) * 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t1 = some (if t % 16 = 0 then 1 else 0) ∧
    evalInt env M₀ t2 = some (cid.z : ℤ) ∧
    evalInt env M₀ t3 = some (cid.y : ℤ) ∧
    evalInt env M₀ t4 = some ((cid.x * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t5 = some ((cid.x * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t6 = some ((t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t7 = some ((t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t9 = some ((cid.x * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t37 = some ((cid.x * 16384 + t * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t185 = some ((cid.x * 128 + t : ℕ) : ℤ) ∧
    evalInt env M₀ t186 = some ((cid.x * 128 + t : ℕ) : ℤ) ∧
    evalInt env M₀ t188 = some ((S - cid.x * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t191 = some ((cid.x * 128 + t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t192 = some (((t % 16) * 8 : ℕ) : ℤ) := by
  intro env hBpos S
  have ⟨h8_eq, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have hcy_lt : cid.y < sz.H := F.h_gy ▸ hg.2.1
  have ht_lt : t < 256 := hg.2.2.2
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcx : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (S : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal,
      F.hload_8, h8_eq, S]
  have hshl3 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 3)) = some ((t * 8 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 3) (by decide) htid
    simp only [Nat.cast_ofNat] at h
    exact h.trans (by rw [Option.some.injEq]; omega)
  have ht0 : evalInt env M₀ t0 = some (((t % 16) * 8 : ℕ) : ℤ) := by
    rw [t0, evalInt_and32_b hshl3 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    have h120 : ∀ n < 256, (n * 8) &&& 120 = (n % 16) * 8 := by decide
    exact_mod_cast h120 t ht_lt
  have ht1 : evalInt env M₀ t1 = some (if t % 16 = 0 then 1 else 0) := by
    rw [t1, evalInt_pnot (evalInt_setp_b (c := .ne) (w := .w32) ht0 (evalInt_const _ _ 0)), Option.some.injEq]
    simp only [Cmp.eval, bne_iff_ne, ne_eq, decide_eq_true_eq]
    split_ifs <;> omega
  have ht2 : evalInt env M₀ t2 = some (cid.z : ℤ) := evalInt_cvt_u32_u64 hcz (by omega) (by omega)
  have ht3 : evalInt env M₀ t3 = some (cid.y : ℤ) := evalInt_cvt_u32_u64 hcy (by omega) (by omega)
  have ht4 : evalInt env M₀ t4 = some ((cid.x * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hcx
    simp only [Nat.cast_ofNat] at h
    rw [t4, h, Option.some.injEq]; omega
  have ht5 : evalInt env M₀ t5 = some ((cid.x * 128 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht4 (by omega) (by omega)
  have ht6 : evalInt env M₀ t6 = some ((t / 16 : ℕ) : ℤ) := by
    have h := evalInt_shr32_u (k := 4) (by decide) htid
    simp only [Nat.cast_ofNat] at h
    rw [t6, h, Option.some.injEq]; omega
  have ht7 : evalInt env M₀ t7 = some ((t / 16 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht6 (by omega) (by omega)
  have ht9 : evalInt env M₀ t9 = some ((cid.x * 128 : ℕ) : ℤ) := by
    rw [t9, evalInt_mulLo64 hcx (evalInt_const _ _ 128), Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht37 : evalInt env M₀ t37 = some ((cid.x * 16384 + t * 4 : ℕ) : ℤ) := by
    have hsh2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2)) = some ((t * 4 : ℕ) : ℤ) := by
      have h := evalInt_shl32 (bas := .b) (k := 2) (by decide) htid
      simp only [Nat.cast_ofNat] at h
      exact h.trans (by rw [Option.some.injEq]; omega)
    have hsh14 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)) = some ((cid.x * 16384 : ℕ) : ℤ) := by
      have h := evalInt_shl32 (bas := .b) (k := 14) (by decide) hcx
      simp only [Nat.cast_ofNat] at h
      exact h.trans (by rw [Option.some.injEq]; omega)
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩)
        (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2))
        (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14))) = some ((cid.x * 16384 + t * 4 : ℕ) : ℤ) := by
      rw [evalInt_or32_b hsh2 hsh14 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      simp only [Int.toNat_natCast]
      have hnat : (t * 4) ||| (cid.x * 16384) = cid.x * 16384 + t * 4 :=
        nat_or_pow2_mul (k := 14) (by omega)
      exact_mod_cast hnat
    exact evalInt_cvt_u32_u64 hor (by omega) (by omega)
  have ht185 : evalInt env M₀ t185 = some ((cid.x * 128 + t : ℕ) : ℤ) := by
    have hct := evalInt_cvt_u32_u64 htid (by omega) (by omega)
    rw [t185, evalInt_add64 ht5 hct, Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht186 : evalInt env M₀ t186 = some ((cid.x * 128 + t : ℕ) : ℤ) := by
    rw [t186, evalInt_add64 ht9 htid, Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hcx128_lt_S : cid.x * 128 < S := by omega
  have ht188 : evalInt env M₀ t188 = some ((S - cid.x * 128 : ℕ) : ℤ) := by
    rw [t188, evalInt_sub32 hp8 ht4, Option.some.injEq]
    have hsub : (S : ℤ) - ((cid.x * 128 : ℕ) : ℤ) = ((S - cid.x * 128 : ℕ) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht191 : evalInt env M₀ t191 = some ((cid.x * 128 + t / 16 : ℕ) : ℤ) := by
    have hmw : evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 128)) = some ((cid.x * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulWide_u32 hcx (evalInt_const _ _ 128) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      push_cast; rfl
    rw [t191, evalInt_or64_b hmw ht7 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    simp only [Int.toNat_natCast]
    have hnat : (cid.x * 128) ||| (t / 16) = cid.x * 128 + t / 16 := by
      rw [Nat.or_comm]; exact nat_or_pow2_mul (k := 7) (by omega)
    exact_mod_cast hnat
  have ht192 : evalInt env M₀ t192 = some (((t % 16) * 8 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  exact ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht9, ht37, ht185, ht186, ht188, ht191, ht192⟩

private theorem eval_lseLog2Guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) :
    HoldsIn (cutIterEnv cuts L cid t none 0) M₀ lseLog2Guard ↔ cid.x * 128 + t < L.nctaid.x * 128 := by
  set env := cutIterEnv cuts L cid t none 0
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have ⟨h8_eq, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have ht_lt : t < 256 := hg.2.2.2
  have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.seqlen_q ⟨cid.z, hBpos⟩ : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal,
      F.hload_8, h8_eq]
  have hcx : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  set X : ℕ := sz.seqlen_q ⟨cid.z, hBpos⟩ + 127
  have hX_lt : X < 2 ^ 25 := by omega
  have ht184 : evalInt env M₀ t184 = some (X : ℤ) := by
    rw [t184, evalInt_add32 hp8 (evalInt_const _ _ 127), Option.some.injEq]
    have hXeq : (sz.seqlen_q ⟨cid.z, hBpos⟩ : ℤ) + 127 = (X : ℤ) := by omega
    rw [hXeq, Int.emod_eq_of_lt (by omega) (by omega)]
  let s31Term : SymTerm := .app2 (.shr ⟨.s, .w32⟩) t184 (.const 31)
  have hs31 : evalInt env M₀ s31Term = some 0 := by
    have h := evalInt_shr32_s (k := 31) (by decide) ht184
    simp only [Nat.cast_ofNat] at h
    rw [show s31Term = .app2 (.shr ⟨.s, .w32⟩) t184 (.const 31) from rfl, h,
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    have hdiv0 : (X : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hdiv0]; rfl
  let u25Term : SymTerm := .app2 (.shr ⟨.u, .w32⟩) s31Term (.const 25)
  have hu25 : evalInt env M₀ u25Term = some 0 := by
    have h := evalInt_shr32_u (k := 25) (by decide) hs31
    simp only [Nat.cast_ofNat] at h
    exact h.trans (by rw [Option.some.injEq]; rfl)
  let add0Term : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t184 u25Term
  have hadd0 : evalInt env M₀ add0Term = some (X : ℤ) := by
    rw [show add0Term = .app2 (.ibin .add ⟨.s, .w32⟩) t184 u25Term from rfl,
        evalInt_add32 ht184 hu25, Option.some.injEq]
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  let qTerm : SymTerm := .app2 (.shr ⟨.u, .w32⟩) add0Term (.const 7)
  have hq : evalInt env M₀ qTerm = some (L.nctaid.x : ℤ) := by
    have h := evalInt_shr32_u (k := 7) (by decide) hadd0
    simp only [Nat.cast_ofNat] at h
    rw [show qTerm = .app2 (.shr ⟨.u, .w32⟩) add0Term (.const 7) from rfl, h, Option.some.injEq]
    have hdiv : (X : ℤ) / 2 ^ 7 = (L.nctaid.x : ℤ) := by omega
    rw [hdiv, Int.emod_eq_of_lt (by omega) (by omega)]
  let subTerm : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) qTerm (.var (.sreg .ctaidX))
  have hsub : evalInt env M₀ subTerm = some ((L.nctaid.x - cid.x : ℕ) : ℤ) := by
    rw [show subTerm = .app2 (.ibin .sub ⟨.s, .w32⟩) qTerm (.var (.sreg .ctaidX)) from rfl,
        evalInt_sub32 hq hcx, Option.some.injEq]
    have : (L.nctaid.x : ℤ) - (cid.x : ℤ) = ((L.nctaid.x - cid.x : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  let shlTerm : SymTerm := .app2 (.shl ⟨.b, .w32⟩) subTerm (.const 7)
  have hshl : evalInt env M₀ shlTerm = some ((L.nctaid.x * 128 - cid.x * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hsub
    simp only [Nat.cast_ofNat] at h
    rw [show shlTerm = .app2 (.shl ⟨.b, .w32⟩) subTerm (.const 7) from rfl, h, Option.some.injEq]
    have : ((L.nctaid.x - cid.x : ℕ) : ℤ) * 2 ^ 7 = ((L.nctaid.x * 128 - cid.x * 128 : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hle := evalInt_setp_s (c := .le) (w := .w32) hshl htid
  have hnot := evalInt_pnot hle
  rw [show lseLog2Guard = .app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) shlTerm (.var .tid)) from rfl,
      holdsIn_iff_evalInt hnot,
      toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by omega) (by simp [Width.bits]; omega)]
  simp only [Cmp.eval, decide_eq_true_eq]
  constructor
  · intro h; split_ifs at h <;> omega
  · intro h; split_ifs <;> omega

private theorem eval_pdp_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t r : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) (hr : r < 8) :
    let env := cutIterEnv cuts L cid t none 0
    let row := cid.x * 128 + 16 * r + t / 16
    (mkPdPsumWrite r).elem.indicesAt env M₀ = some [(cid.z : ℤ), (cid.y : ℤ), (row : ℤ)] ∧
    evalInt env M₀ (mkPdPsumWrite r).addr =
      some ((paramInt L 96 .w64 + ((row : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4) % 2 ^ 64) := by
  intro env row
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have ⟨_, _, h128_lt, _⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have ht_lt : t < 256 := hg.2.2.2
  have ⟨_, _, ht2, ht3, _, ht5, _, ht7, ht9, _, _, _, _, _, _⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hg
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_96]
  have hp120 : evalInt env M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_120]
  have hp128 : evalInt env M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_128]
  have hrow_idx : evalInt env M₀ (pdpRowIdx r) = some (row : ℤ) := by
    unfold pdpRowIdx; split_ifs with h0
    · subst h0; rw [evalInt_add64 ht9 ht7, Option.some.injEq]
      have : ((cid.x * 128 : ℕ) : ℤ) + ((t / 16 : ℕ) : ℤ) = (row : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    · have ha1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ (16 * (r : ℤ))) ht9
      rw [evalInt_add64 ha1 ht7, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have : (16 * (r : ℤ)) + ((cid.x * 128 : ℕ) : ℤ) + ((t / 16 : ℕ) : ℤ) = (row : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmad1 := evalInt_madLo64 (bas := .s) hp120 ht3 ht5
  have hmad2 := evalInt_madLo64 (bas := .s) hp128 ht2 hmad1
  have hadd7 := evalInt_add64 (bas := .s) hmad2 ht7
  have hshl2 := evalInt_shl64 (bas := .b) (k := 2) (by decide) hadd7
  simp only [Nat.cast_ofNat] at hshl2
  have ht8 : evalInt env M₀ t8 =
      some ((paramInt L 96 .w64 + (((cid.x * 128 + t / 16 : ℕ) : ℤ) +
        (cid.y : ℤ) * paramInt L 120 .w64 + (cid.z : ℤ) * paramInt L 128 .w64) * 4) % 2 ^ 64) := by
    rw [t8, evalInt_add64 hp96 hshl2, Option.some.injEq]
    have hinner :
        ((paramInt L 128 .w64 * (cid.z : ℤ) + (paramInt L 120 .w64 * (cid.y : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 +
          ((t / 16 : ℕ) : ℤ)) % 2 ^ 64 =
        (((cid.x * 128 + t / 16 : ℕ) : ℤ) + (cid.y : ℤ) * paramInt L 120 .w64 + (cid.z : ℤ) * paramInt L 128 .w64) % 2 ^ 64 := by
      rw [mod_add_left]
      have hre : paramInt L 128 .w64 * (cid.z : ℤ) + (paramInt L 120 .w64 * (cid.y : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 +
          ((t / 16 : ℕ) : ℤ) =
          (paramInt L 128 .w64 * (cid.z : ℤ) + ((t / 16 : ℕ) : ℤ)) +
            (paramInt L 120 .w64 * (cid.y : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 := by ring
      rw [hre, mod_add_right]; congr 1; push_cast; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rfl
  have haddr : evalInt env M₀ (pdpAddr r) =
      some ((paramInt L 96 .w64 + ((row : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4) % 2 ^ 64) := by
    unfold pdpAddr; split_ifs with h0
    · subst h0; rw [ht8, Option.some.injEq, ← mod64_signed_linear3]; simp [row]
    · rw [evalInt_add64 ht8 (evalInt_const _ _ _), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear3]
      congr 1; dsimp [row]; ring
  exact ⟨by simp [mkPdPsumWrite, ViewElem.indicesAt, hcz, hcy, hrow_idx], haddr⟩

private theorem eval_dqa_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t g half : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) (hg16 : g < 16) (hh2 : half < 2) :
    let env := cutIterEnv cuts L cid t none 0
    let flat := cid.x * 16384 + 1024 * g + t * 4 + 2 * half
    (mkDqaWrite g half).elem.indicesAt env M₀ =
      some [(cid.z : ℤ), (cid.y : ℤ), ((flat / 128 : ℕ) : ℤ), ((flat % 128 : ℕ) : ℤ)] ∧
    evalInt env M₀ (mkDqaWrite g half).addr =
      some ((paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) % 2 ^ 64) := by
  intro env flat
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have ht_lt : t < 256 := hg.2.2.2
  have hDqa := F.hDqa0_lt
  have hflat_lt : flat < L.nctaid.x * 16384 := by dsimp [flat]; omega
  have ⟨_, _, ht2, ht3, _, _, _, _, _, ht37, _, _, _, _, _⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hg
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp216 : evalInt env M₀ (.var (.param 216 .w64)) = some (paramInt L 216 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_216]
  have hp240 : evalInt env M₀ (.var (.param 240 .w64)) = some (paramInt L 240 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_240]
  have hp248 : evalInt env M₀ (.var (.param 248 .w64)) = some (paramInt L 248 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_248]
  have hflat_ev : evalInt env M₀ (dqaFlat g half) = some (flat : ℤ) := by
    unfold dqaFlat; split_ifs with h0
    · rcases h0 with ⟨rfl, rfl⟩; simpa [flat] using ht37
    · rw [evalInt_add64 (evalInt_const _ _ _) ht37, Option.some.injEq]
      have : (1024 * (g : ℤ) + 2 * (half : ℤ)) + ((cid.x * 16384 + t * 4 : ℕ) : ℤ) = (flat : ℤ) := by
        dsimp [flat]; omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) (dqaFlat g half) (.const 128)) = some ((flat / 128 : ℕ) : ℤ) := by
    rw [evalInt_div_s64 hflat_ev (by omega) (by omega) (by decide) (by decide), Option.some.injEq]; omega
  have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) (dqaFlat g half) (.const 128)) = some ((flat % 128 : ℕ) : ℤ) := by
    rw [evalInt_rem_s64 hflat_ev (by omega) (by omega) (by decide) (by decide), Option.some.injEq]; omega
  have hmad1 := evalInt_madLo64 (bas := .s) hp240 ht3 ht37
  have hmad2 := evalInt_madLo64 (bas := .s) hp248 ht2 hmad1
  have hshl2 := evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad2
  simp only [Nat.cast_ofNat] at hshl2
  have ht38 : evalInt env M₀ t38 =
      some ((paramInt L 216 .w64 + (((cid.x * 16384 + t * 4 : ℕ) : ℤ) +
        (cid.y : ℤ) * paramInt L 240 .w64 + (cid.z : ℤ) * paramInt L 248 .w64) * 4) % 2 ^ 64) := by
    rw [t38, evalInt_add64 hp216 hshl2, Option.some.injEq]
    have hinner :
        (paramInt L 248 .w64 * (cid.z : ℤ) +
          (paramInt L 240 .w64 * (cid.y : ℤ) + ((cid.x * 16384 + t * 4 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 =
        (((cid.x * 16384 + t * 4 : ℕ) : ℤ) + (cid.y : ℤ) * paramInt L 240 .w64 + (cid.z : ℤ) * paramInt L 248 .w64) % 2 ^ 64 := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rfl
  have hbase : evalInt env M₀ (dqaBase g) =
      some ((paramInt L 216 .w64 + (((cid.x * 16384 + 1024 * g + t * 4 : ℕ) : ℤ) +
        (cid.y : ℤ) * paramInt L 240 .w64 + (cid.z : ℤ) * paramInt L 248 .w64) * 4) % 2 ^ 64) := by
    unfold dqaBase; split_ifs with h0
    · subst h0; simpa using ht38
    · rw [evalInt_add64 ht38 (evalInt_const _ _ _), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  have haddr : evalInt env M₀ (dqaAddr g half) =
      some ((paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) % 2 ^ 64) := by
    unfold dqaAddr; split_ifs with h0
    · subst h0; rw [hbase, Option.some.injEq, ← mod64_signed_linear3]; simp [flat]
    · rw [evalInt_add64 hbase (evalInt_const _ _ _), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear3]
      congr 1; dsimp [flat]; ring
  exact ⟨by simp [mkDqaWrite, ViewElem.indicesAt, hcz, hcy, hdiv, hrem], haddr⟩

private theorem eval_lseLog2_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) :
    let env := cutIterEnv cuts L cid t none 0
    let row := cid.x * 128 + t
    lseLog2Write.elem.indicesAt env M₀ = some [(cid.z : ℤ), (cid.y : ℤ), (row : ℤ)] ∧
    evalInt env M₀ lseLog2Write.addr =
      some ((paramInt L 176 .w64 + ((row : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) % 2 ^ 64) := by
  intro env row
  have ⟨_, _, ht2, ht3, _, _, _, _, _, _, ht185, ht186, _, _, _⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hg
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp176 : evalInt env M₀ (.var (.param 176 .w64)) = some (paramInt L 176 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_176]
  have hp200 : evalInt env M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_200]
  have hp208 : evalInt env M₀ (.var (.param 208 .w64)) = some (paramInt L 208 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_208]
  have hm1 := evalInt_mulLo64 (bas := .s) hp200 ht3
  have hm2 := evalInt_mulLo64 (bas := .s) hp208 ht2
  have ha1 := evalInt_add64 (bas := .s) ht185 hm1
  have ha2 := evalInt_add64 (bas := .s) ha1 hm2
  have hshl := evalInt_shl64 (bas := .b) (k := 2) (by decide) ha2
  simp only [Nat.cast_ofNat] at hshl
  have haddr : evalInt env M₀ lseLog2Addr =
      some ((paramInt L 176 .w64 + ((row : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) % 2 ^ 64) := by
    rw [lseLog2Addr, evalInt_add64 hp176 hshl, Option.some.injEq]
    have hinner :
        ((((row : ℤ) + paramInt L 200 .w64 * (cid.y : ℤ) % 2 ^ 64) % 2 ^ 64) +
          paramInt L 208 .w64 * (cid.z : ℤ) % 2 ^ 64) % 2 ^ 64 =
        ((row : ℤ) + (cid.y : ℤ) * paramInt L 200 .w64 + (cid.z : ℤ) * paramInt L 208 .w64) % 2 ^ 64 := by
      rw [mod_add_left, mod_add_right]
      have hre : (row : ℤ) + paramInt L 200 .w64 * (cid.y : ℤ) % 2 ^ 64 + paramInt L 208 .w64 * (cid.z : ℤ) =
          ((row : ℤ) + paramInt L 208 .w64 * (cid.z : ℤ)) + paramInt L 200 .w64 * (cid.y : ℤ) % 2 ^ 64 := by ring
      rw [hre, mod_add_right]; congr 1; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod,
        ← mod64_signed_linear3]
    rfl
  exact ⟨by dsimp only [env] at hcz hcy; simp only [lseLog2Write, ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, env, hcz, hcy, ht186, Option.bind_some]; rfl, haddr⟩

private theorem dqa_align8 {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    (flat h b : ℕ) (heven : flat % 2 = 0) :
    (paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
      (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) % 8 = 0 := by
  obtain ⟨k216, hk216⟩ := Int.dvd_of_emod_eq_zero F.h_mdQa_16
  obtain ⟨ks1, hks1⟩ := Int.dvd_of_emod_eq_zero F.h_mdQas1_4
  obtain ⟨ks2, hks2⟩ := Int.dvd_of_emod_eq_zero F.h_mdQas2_4
  have hflat : (flat : ℤ) = 2 * ((flat / 2 : ℕ) : ℤ) := by omega
  have hdiv8 : paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
      (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 =
      8 * (2 * k216 + ((flat / 2 : ℕ) : ℤ) + (h : ℤ) * 2 * ks1 + (b : ℤ) * 2 * ks2) := by
    rw [hk216, hks1, hks2, hflat]; ring
  rw [hdiv8]; omega

theorem writes_land :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hC _ _ _ hSpre hpre _ w hw
  have F := extract_pre_facts hC hpre
  have hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ :=
    (hSpre.2.2.2.2.2 sz s i hpre).2.2.2.2.2.2
  rw [summary_eq] at hw
  rcases mem_allWrites_iff.mp hw with ⟨r, hr, rfl⟩ | ⟨g, hg16, half, hh2, rfl⟩ | rfl
  · -- Case 1: mPdPsum write (view 0, span 1, bytes 4)
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit box hbox hgd lay hlay => ?_⟩
    dsimp only [mkPdPsumWrite, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
    have hcx_lt : cid.x < L.nctaid.x := hg.1
    have ht_lt : t < 256 := hg.2.2.2
    have ⟨hidx, haddr⟩ := eval_pdp_write F (M₀ := M₀) (cuts := cuts) hg hr
    have hlay' := hlay
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
    injection hlay' with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf, hCellEval⟩ := mPdPsum_view_facts F (M₀ := M₀) hlay (hv := rfl)
    set row : ℕ := cid.x * 128 + 16 * r + t / 16
    have hrow_lt : row < L.nctaid.x * 128 := by dsimp [row]; omega
    refine ⟨_, rfl, _, rfl, _, hidx, _, haddr, by simp [mkPdPsumWrite], by simp [mkPdPsumWrite, widthOfBytes], ?_⟩
    by_cases hIn : row < sz.seqlen_q ⟨cid.z, hBpos⟩
    · left
      intro k hk
      dsimp only [mkPdPsumWrite] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨?_, fun e he => ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast, bumpLast, Nat.cast_zero, add_zero]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by exact_mod_cast hIn⟩, trivial⟩
      · obtain ⟨eb, eh, ei, _, _, he_eq, heval⟩ := hCellEval _ rfl e
        rw [he_eq] at he; simp only [bumpLast, Nat.cast_zero, add_zero, List.cons.injEq, Nat.cast_inj, and_true] at he
        obtain ⟨heb, heh, hei⟩ := he
        refine ⟨_, .float .fp32, .w32, heval, rfl, rfl, ?_, Or.inl rfl⟩
        simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, heb, heh, hei]
    · right
      refine ⟨hhasBuf, fun k hk => ?_⟩
      dsimp only [mkPdPsumWrite] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨hbcAt, hbc⟩ := hBuf row cid.y cid.z hrow_lt hHpos hBpos
      refine ⟨?_, _, .w32, hbc, rfl, by simp only [Nat.cast_zero, zero_mul, sub_zero], Or.inl rfl, ?_⟩
      · rintro ⟨_, _, hri, _⟩
        simp only [Int.toNat_natCast, bumpLast, Nat.cast_zero, add_zero] at hri
        omega
      · refine padding_disjoint_outputs F hobuf hlay (k := 0) rfl hbcAt hbc (fun e q wo hcell => ?_) (Or.inl rfl)
        obtain ⟨fo, hfo, target, hev, hwt⟩ := hcell
        obtain ⟨eb, eh, ei, heh_lt, hei_lt, _, hev0⟩ := hCellEval fo hfo e
        have ⟨_, hS_le_b, _, _⟩ := pre_seq_facts F eb
        have hS_eq : sz.seqlen_q eb = sz.seqlen_q ⟨cid.z, hBpos⟩ := by
          have h1 := F.h_seq eb; have h2 := F.h_seq ⟨cid.z, hBpos⟩; omega
        have heq_ptr := Option.some.inj (hev.symm.trans hev0)
        injection heq_ptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt with hwo_eq; subst hwo_eq
        refine ⟨rfl, [(ei : ℤ), (eh : ℤ), (eb.val : ℤ)], (hBuf ei eh eb.val (by omega) heh_lt eb.isLt).1, ?_⟩
        intro hceq; simp only [List.cons.injEq, Nat.cast_inj] at hceq; omega
  · -- Case 2: mdQaccum write (view 3, span 2, bytes 8)
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit box hbox _ lay hlay => ?_⟩
    dsimp only [mkDqaWrite, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
    have hcx_lt : cid.x < L.nctaid.x := hg.1
    have ht_lt : t < 256 := hg.2.2.2
    have hD_eq := F.hD_eq
    have ⟨hidx, haddr⟩ := eval_dqa_write F (M₀ := M₀) (cuts := cuts) hg hg16 hh2
    have hlay' := hlay
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
    injection hlay' with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf, hCellEval⟩ := mdQaccum_view_facts F (M₀ := M₀) hlay (hv := rfl)
    set flat : ℕ := cid.x * 16384 + 1024 * g + t * 4 + 2 * half
    have hflat_even : flat % 2 = 0 := by dsimp [flat]; omega
    have hflat_lt : flat + 1 < L.nctaid.x * 16384 := by dsimp [flat]; omega
    have halign : (paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) % 8 = 0 :=
      dqa_align8 F flat cid.y cid.z hflat_even
    refine ⟨_, rfl, _, rfl, _, hidx, _, haddr, by simp [mkDqaWrite], by simp [mkDqaWrite, widthOfBytes], ?_⟩
    by_cases hIn : flat / 128 < sz.seqlen_q ⟨cid.z, hBpos⟩
    · left
      intro k hk
      dsimp only [mkDqaWrite] at hk
      refine ⟨?_, fun e he => ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast, bumpLast]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by exact_mod_cast hIn⟩, ⟨by omega, by omega⟩, trivial⟩
      · obtain ⟨eb, eh, ei, ed, _, _, _, he_eq, heval⟩ := hCellEval _ rfl e
        rw [he_eq] at he; simp only [bumpLast, List.cons.injEq, and_true] at he
        obtain ⟨heb, heh, hei, hed⟩ := he
        have hflat_eq : ((ei * 128 + ed : ℕ) : ℤ) = (flat : ℤ) + (k : ℤ) := by omega
        refine ⟨_, .float .fp32, .w32, heval, rfl, rfl, ?_, Or.inr ?_⟩
        · dsimp only [Width.bytes]; congr 1
          rw [hflat_eq, show (eb.val : ℤ) = (cid.z : ℤ) from heb, show (eh : ℤ) = (cid.y : ℤ) from heh]; ring
        · dsimp only [mkDqaWrite, Width.bytes]
          have hsub_eq : paramInt L 216 .w64 + (((ei * 128 + ed : ℕ) : ℤ) +
              (eh : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
              (eb.val : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 - (k : ℤ) * (4 : ℕ) =
              paramInt L 216 .w64 + ((flat : ℤ) +
              (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
              (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 := by
            rw [hflat_eq, show (eb.val : ℤ) = (cid.z : ℤ) from heb, show (eh : ℤ) = (cid.y : ℤ) from heh]
            simp only [Nat.cast_ofNat]; ring
          rw [hsub_eq]; exact_mod_cast halign
    · right
      refine ⟨hhasBuf, fun k hk => ?_⟩
      dsimp only [mkDqaWrite] at hk
      obtain ⟨hbcAt, hbc⟩ := hBuf (flat + k) cid.y cid.z (by omega) hHpos hBpos
      refine ⟨?_, _, .w32, hbc, rfl, ?_, Or.inr ?_, ?_⟩
      · rintro ⟨_, _, hri, _, _⟩
        simp only [Int.toNat_natCast, bumpLast] at hri
        omega
      · dsimp only [Width.bytes]; congr 1; push_cast; ring
      · dsimp only [mkDqaWrite, Width.bytes]
        have hsub_eq : paramInt L 216 .w64 + (((flat + k : ℕ) : ℤ) +
            (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
            (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 - (k : ℤ) * (4 : ℕ) =
            paramInt L 216 .w64 + ((flat : ℤ) +
            (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
            (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 := by
          push_cast; ring
        rw [hsub_eq]; exact_mod_cast halign
      · refine padding_disjoint_outputs F hobuf hlay (k := 3) rfl hbcAt hbc (fun e q wo hcell => ?_) (Or.inr (Or.inr rfl))
        obtain ⟨fo, hfo, target, hev, hwt⟩ := hcell
        obtain ⟨eb, eh, ei, ed, heh_lt, hei_lt, hed_lt, _, hev0⟩ := hCellEval fo hfo e
        have ⟨_, hS_le_b, _, _⟩ := pre_seq_facts F eb
        have hS_eq : sz.seqlen_q eb = sz.seqlen_q ⟨cid.z, hBpos⟩ := by
          have h1 := F.h_seq eb; have h2 := F.h_seq ⟨cid.z, hBpos⟩; omega
        have heq_ptr := Option.some.inj (hev.symm.trans hev0)
        injection heq_ptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt with hwo_eq; subst hwo_eq
        refine ⟨rfl, [((ei * 128 + ed : ℕ) : ℤ), (eh : ℤ), (eb.val : ℤ)], (hBuf (ei * 128 + ed) eh eb.val (by omega) heh_lt eb.isLt).1, ?_⟩
        intro hceq; simp only [List.cons.injEq, Nat.cast_inj] at hceq; omega
  · -- Case 3: mLSElog2 write (view 1, span 1, bytes 4)
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit box hbox hgd lay hlay => ?_⟩
    dsimp only [lseLog2Write, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
    have hrow_lt : cid.x * 128 + t < L.nctaid.x * 128 := (eval_lseLog2Guard F hg).mp hgd
    have ⟨hidx, haddr⟩ := eval_lseLog2_write F (M₀ := M₀) (cuts := cuts) hg
    have hlay' := hlay
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
    injection hlay' with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf, hCellEval⟩ := mLSElog2_view_facts F (M₀ := M₀) hlay (hv := rfl)
    set row : ℕ := cid.x * 128 + t
    refine ⟨_, rfl, _, rfl, _, hidx, _, haddr, by decide, by decide, ?_⟩
    by_cases hIn : row < sz.seqlen_q ⟨cid.z, hBpos⟩
    · left
      intro k hk
      dsimp only [lseLog2Write] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨?_, fun e he => ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast, bumpLast, Nat.cast_zero, add_zero]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by exact_mod_cast hIn⟩, trivial⟩
      · obtain ⟨eb, eh, ei, _, _, he_eq, heval⟩ := hCellEval _ rfl e
        rw [he_eq] at he; simp only [bumpLast, Nat.cast_zero, add_zero, List.cons.injEq, Nat.cast_inj, and_true] at he
        obtain ⟨heb, heh, hei⟩ := he
        refine ⟨_, .float .fp32, .w32, heval, rfl, rfl, ?_, Or.inl rfl⟩
        simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, heb, heh, hei]
    · right
      refine ⟨hhasBuf, fun k hk => ?_⟩
      dsimp only [lseLog2Write] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨hbcAt, hbc⟩ := hBuf row cid.y cid.z hrow_lt hHpos hBpos
      refine ⟨?_, _, .w32, hbc, rfl, by simp only [Nat.cast_zero, zero_mul, sub_zero], Or.inl rfl, ?_⟩
      · rintro ⟨_, _, hri, _⟩
        simp only [Int.toNat_natCast, bumpLast, Nat.cast_zero, add_zero] at hri
        omega
      · refine padding_disjoint_outputs F hobuf hlay (k := 1) rfl hbcAt hbc (fun e q wo hcell => ?_) (Or.inr (Or.inl rfl))
        obtain ⟨fo, hfo, target, hev, hwt⟩ := hcell
        obtain ⟨eb, eh, ei, heh_lt, hei_lt, _, hev0⟩ := hCellEval fo hfo e
        have ⟨_, hS_le_b, _, _⟩ := pre_seq_facts F eb
        have hS_eq : sz.seqlen_q eb = sz.seqlen_q ⟨cid.z, hBpos⟩ := by
          have h1 := F.h_seq eb; have h2 := F.h_seq ⟨cid.z, hBpos⟩; omega
        have heq_ptr := Option.some.inj (hev.symm.trans hev0)
        injection heq_ptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt with hwo_eq; subst hwo_eq
        refine ⟨rfl, [(ei : ℤ), (eh : ℤ), (eb.val : ℤ)], (hBuf ei eh eb.val (by omega) heh_lt eb.isLt).1, ?_⟩
        intro hceq; simp only [List.cons.injEq, Nat.cast_inj] at hceq; omega

/-! ## 7. `BoxReadEventsLand` -/

theorem read_events_land :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hC _ _ _ _ hpre _ rd hrd
  have F := extract_pre_facts hC hpre
  rw [summary_eq] at hrd
  rcases mem_allReads_iff.mp hrd with rfl | ⟨r, hr8, isdO, c, hc4, rfl⟩
  · -- Read 0: mLSE (view 2, span 1, bytes 4)
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit box hbox hgd lay hlay => ?_⟩
    dsimp only [lseRead, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    set env := cutIterEnv cuts L cid t none 0
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
    have ⟨_, hS_le, h128_lt, _⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
    have hcx_lt : cid.x < L.nctaid.x := hg.1
    have ht_lt : t < 256 := hg.2.2.2
    have ⟨_, _, ht2, ht3, _, _, _, _, _, _, ht185, ht186, ht188, _, _⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hg
    have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
    have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
    have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
    have hp136 : evalInt env M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_136]
    have hp160 : evalInt env M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_160]
    have hp168 : evalInt env M₀ (.var (.param 168 .w64)) = some (paramInt L 168 .w64) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_168]
    have hgd' : cid.x * 128 + t < sz.seqlen_q ⟨cid.z, hBpos⟩ := by
      have hle := evalInt_setp_s (c := .le) (w := .w32) ht188 htid
      have hnot := evalInt_pnot hle
      dsimp only [lseRead, cutIterBoxEnv, boxEnvAt] at hgd
      rw [holdsIn_iff_evalInt hnot,
          toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (by omega) (by simp [Width.bits]; omega)] at hgd
      simp only [Cmp.eval, decide_eq_true_eq] at hgd
      split_ifs at hgd <;> omega
    have hmad1 := evalInt_madLo64 (bas := .s) hp160 ht3 ht185
    have hmad2 := evalInt_madLo64 (bas := .s) hp168 ht2 hmad1
    have hshl := evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad2
    simp only [Nat.cast_ofNat] at hshl
    have haddr : evalInt env M₀ lseRead.addr =
        some ((paramInt L 136 .w64 + (((cid.x * 128 + t : ℕ) : ℤ) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 160 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64)) * 4) % 2 ^ 64) := by
      rw [lseRead, evalInt_add64 hp136 hshl, Option.some.injEq]
      have hinner :
          (paramInt L 168 .w64 * (cid.z : ℤ) +
            (paramInt L 160 .w64 * (cid.y : ℤ) + ((cid.x * 128 + t : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 =
          (((cid.x * 128 + t : ℕ) : ℤ) + (cid.y : ℤ) * paramInt L 160 .w64 + (cid.z : ℤ) * paramInt L 168 .w64) % 2 ^ 64 := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
      rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod,
          ← mod64_signed_linear3]
      rfl
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only [lseRead, cutIterBoxEnv, boxEnvAt]
    dsimp only [env] at hcz hcy haddr
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x * 128 + t : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hcz, hcy, ht186, Option.bind_some],
      _, haddr, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [Int.toNat_natCast, bumpLast, Nat.cast_zero, add_zero]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by exact_mod_cast hgd'⟩, trivial⟩
    · rcases e with ⟨eb, eh, ei, ⟨⟩⟩
      change [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)] = _ at he
      simp only [bumpLast, Nat.cast_zero, add_zero, List.cons.injEq, Nat.cast_inj, and_true] at he
      obtain ⟨heb, heh, hei⟩ := he
      refine ⟨paramInt L 136 .w64 + ((ei.val : ℤ) + (eh.val : ℤ) * signedBits .w64 (paramInt L 160 .w64) +
          (eb.val : ℤ) * signedBits .w64 (paramInt L 168 .w64)) * 4, .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
      · dsimp only [MemSpec.of, memSpec, TensorLayout.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p3Name,
          h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
          h_mLSE_st0_val, h_mLSE_st1_val, h_mLSE_st2_val,
          F.hint_136, F.hint_160, F.hint_168]
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
      · simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, heb, heh, hei]
  · -- Reads 1..64: mO (view 0) and mdO (view 1), span 2, bytes 4
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit box hbox hgd lay hlay => ?_⟩
    dsimp only [mkORead, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    set env := cutIterEnv cuts L cid t none 0
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
    have ⟨_, hS_le, h128_lt, _⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
    have hcx_lt : cid.x < L.nctaid.x := hg.1
    have ht_lt : t < 256 := hg.2.2.2
    have hDv_eq := F.hDv_eq
    have ⟨_, _, ht2, ht3, _, _, ht6, _, _, _, _, _, ht188, ht191, ht192⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hg
    have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
    have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
    set row : ℕ := cid.x * 128 + 16 * r + t / 16
    set col : ℕ := (t % 16) * 8 + 2 * c
    -- Guard: t189 ≥ 16 * r + 1 ↔ row < S
    have hgd' : row < sz.seqlen_q ⟨cid.z, hBpos⟩ := by
      have ht189_e := evalInt_sub32 (bas := .s) ht188 ht6
      have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht189_e (evalInt_const _ _ (16 * (r : ℤ) + 1))
      have hnot := evalInt_pnot hlt
      dsimp only [mkORead, oReadGuard, cutIterBoxEnv, boxEnvAt] at hgd
      rw [t189, holdsIn_iff_evalInt hnot] at hgd
      have hts_diff : toSigned .w32 ((((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ)) % 2 ^ 32) =
          ((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ) := by
        simp only [toSigned, Width.bits, Nat.reduceSub, Int.reducePow]
        by_cases hge : t / 16 ≤ sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128
        · have hmod : (((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ)) % 4294967296 =
              ((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          simp only [hmod]; split_ifs <;> omega
        · have hmod : (((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ)) % 4294967296 =
              4294967296 + (((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ)) := by
            have hre : (((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ)) =
                (4294967296 + (((sz.seqlen_q ⟨cid.z, hBpos⟩ - cid.x * 128 : ℕ) : ℤ) - ((t / 16 : ℕ) : ℤ))) + (-1) * 4294967296 := by ring
            conv_lhs => rw [hre]
            rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          simp only [hmod]; split_ifs <;> omega
      rw [hts_diff, toSigned_eq_self (by omega) (by simp [Width.bits]; omega)] at hgd
      simp only [Cmp.eval, decide_eq_true_eq] at hgd
      have hcx128 : cid.x * 128 < sz.seqlen_q ⟨cid.z, hBpos⟩ := by omega
      dsimp [row]; split_ifs at hgd <;> omega
    have hrow_t : evalInt env M₀ (oRowTerm r) = some (row : ℤ) := by
      unfold oRowTerm; split_ifs with h0
      · subst h0; simpa [row] using ht191
      · rw [evalInt_or64_b ht191 (evalInt_const _ _ _) (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
        have h16 : (16 * (r : ℤ)).toNat = 16 * r := by omega
        simp only [Int.toNat_natCast, h16]
        exact_mod_cast nat_or_mid_bits hr8 (by omega : t / 16 < 16)
    have hcol_i : evalInt env M₀ (oColIdxTerm c) = some (col : ℤ) := by
      unfold oColIdxTerm; split_ifs with h0
      · subst h0; simpa [col] using ht192
      · rw [evalInt_add64 (evalInt_const _ _ _) ht192, Option.some.injEq]
        have : (2 * (c : ℤ)) + (((t % 16) * 8 : ℕ) : ℤ) = (col : ℤ) := by dsimp [col]; omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases isdO
    · -- mO (view 0)
      have hp0 : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_0]
      have hp24 : evalInt env M₀ (.var (.param 24 .w64)) = some (paramInt L 24 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_24]
      have hp32 : evalInt env M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_32]
      have hp40 : evalInt env M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_40]
      have hbase : evalInt env M₀ (oBaseAddr r false) =
          some ((paramInt L 0 .w64 + ((row : ℤ) * paramInt L 24 .w64 + (((t % 16) * 8 : ℕ) : ℤ) +
            (cid.y : ℤ) * paramInt L 32 .w64 + (cid.z : ℤ) * paramInt L 40 .w64) * 2) % 2 ^ 64) := by
        rw [oBaseAddr]; simp only [Bool.not_false, ↓reduceIte]
        split_ifs with h0
        · subst h0
          have hm1 := evalInt_mulLo64 (bas := .s) hp32 ht3
          have hm2 := evalInt_mulLo64 (bas := .s) hp40 ht2
          have ha1 := evalInt_add64 (bas := .s) hm1 ht192
          have ha2 := evalInt_add64 (bas := .s) ha1 hm2
          have hmad := evalInt_madLo64 (bas := .s) ht191 hp24 ha2
          have hshl1 := evalInt_shl64 (bas := .b) (k := 1) (by decide) hmad
          simp only [Nat.cast_one] at hshl1
          rw [t193, evalInt_add64 hp0 hshl1, Option.some.injEq]
          have hinner :
              (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 +
                (((paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64 +
                  paramInt L 40 .w64 * (cid.z : ℤ) % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 =
              ((row : ℤ) * paramInt L 24 .w64 + (((t % 16) * 8 : ℕ) : ℤ) +
                (cid.y : ℤ) * paramInt L 32 .w64 + (cid.z : ℤ) * paramInt L 40 .w64) % 2 ^ 64 := by
            rw [mod_add_right]
            have h1 : ((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 +
                ((paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64 +
                  paramInt L 40 .w64 * (cid.z : ℤ) % 2 ^ 64) =
                (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 +
                  (paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) +
                  paramInt L 40 .w64 * (cid.z : ℤ) % 2 ^ 64 := by ring
            rw [h1, mod_add_right]
            have h2 : (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 +
                (paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) +
                paramInt L 40 .w64 * (cid.z : ℤ) =
                (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 + paramInt L 40 .w64 * (cid.z : ℤ)) +
                (paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64 := by ring
            rw [h2, mod_add_right]
            have h3 : (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 + paramInt L 40 .w64 * (cid.z : ℤ)) +
                (paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) =
                (((cid.x * 128 + t / 16 : ℕ) : ℤ) * paramInt L 24 .w64 + paramInt L 40 .w64 * (cid.z : ℤ) +
                  (((t % 16) * 8 : ℕ) : ℤ)) + paramInt L 32 .w64 * (cid.y : ℤ) % 2 ^ 64 := by ring
            rw [h3, mod_add_right]; congr 1; dsimp [row]; ring
          rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]; rfl
        · have ht201 : evalInt env M₀ t201 =
              some ((paramInt L 40 .w64 * (cid.z : ℤ) + paramInt L 32 .w64 * (cid.y : ℤ) +
                (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) := by
            rw [t201, evalInt_madLo64 hp40 ht2 (evalInt_madLo64 hp32 ht3 ht192), Option.some.injEq]
            rw [mod_add_right]; congr 1; ring
          have hshl1 := evalInt_shl64 (bas := .b) (k := 1) (by decide) (evalInt_madLo64 (bas := .s) hrow_t hp24 ht201)
          simp only [Nat.cast_one] at hshl1
          rw [evalInt_add64 hp0 hshl1, Option.some.injEq]
          have hinner :
              ((row : ℤ) * paramInt L 24 .w64 +
                (paramInt L 40 .w64 * (cid.z : ℤ) + paramInt L 32 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 =
              ((row : ℤ) * paramInt L 24 .w64 + (((t % 16) * 8 : ℕ) : ℤ) +
                (cid.y : ℤ) * paramInt L 32 .w64 + (cid.z : ℤ) * paramInt L 40 .w64) % 2 ^ 64 := by
            rw [mod_add_right]; congr 1; ring
          rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]; rfl
      have haddr : evalInt env M₀ (oReadAddr r false c) =
          some ((paramInt L 0 .w64 + ((row : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (col : ℤ) +
            (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
            (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64)) * 2) % 2 ^ 64) := by
        unfold oReadAddr; split_ifs with h0
        · subst h0; rw [hbase, Option.some.injEq, ← mod64_signed_linear4]; simp [col]
        · rw [evalInt_add64 hbase (evalInt_const _ _ _), Option.some.injEq]
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear4]
          congr 1; dsimp [col]; ring
      dsimp only [mkORead, cutIterBoxEnv, boxEnvAt]
      dsimp only [env] at hcz hrow_t hcy hcol_i haddr
      refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)],
        by simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hcz, hrow_t, hcy, hcol_i, Option.bind_some],
        _, haddr, by decide, fun j hj => ?_⟩
      refine ⟨Or.inr ?_, fun e he => ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast, bumpLast]
        exact ⟨⟨by omega, by exact_mod_cast hgd'⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · rcases e with ⟨eb, ei, eh, ed, ⟨⟩⟩
        change [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)] = _ at he
        simp only [bumpLast, List.cons.injEq, and_true] at he
        obtain ⟨heb, hei, heh, hed⟩ := he
        refine ⟨paramInt L 0 .w64 + ((ei.val : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (ed.val : ℤ) +
            (eh.val : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
            (eb.val : ℤ) * signedBits .w64 (paramInt L 40 .w64)) * 2,
          .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, _, by dsimp only [TensorLayout.withBuffer, TensorLayout.of]; exact srcValue_tensor0_real _⟩⟩
        · dsimp only [MemSpec.of, memSpec, TensorLayout.of]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name,
            h_mO_st0_str, h_mO_st1_str, h_mO_st2_str, h_mO_st3_str,
            h_mO_st0_val, h_mO_st1_val, h_mO_st2_val, h_mO_st3_val,
            F.hint_0, F.hint_24, F.hint_32, F.hint_40]
          simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
        · dsimp only [Width.bytes]; congr 1; rw [heb, hei, heh, hed]; ring
        · dsimp only [mkORead, Width.bytes]; rw [heb, hei, heh, hed]
          obtain ⟨k0, hk0⟩ := Int.dvd_of_emod_eq_zero F.h_mO_16
          obtain ⟨ks0, hks0⟩ := Int.dvd_of_emod_eq_zero F.h_mOs0_8
          obtain ⟨ks2, hks2⟩ := Int.dvd_of_emod_eq_zero F.h_mOs2_8
          obtain ⟨ks3, hks3⟩ := Int.dvd_of_emod_eq_zero F.h_mOs3_8
          have hdiv4 : paramInt L 0 .w64 + ((row : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
              ((col : ℤ) + (j : ℤ)) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
              (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64)) * 2 - (j : ℤ) * 2 =
              4 * (4 * k0 + (row : ℤ) * 4 * ks0 + ((t % 16 : ℕ) : ℤ) * 4 + (c : ℤ) +
                (cid.y : ℤ) * 4 * ks2 + (cid.z : ℤ) * 4 * ks3) := by
            rw [hk0, hks0, hks2, hks3]; dsimp [col]; ring
          simp only [Nat.cast_ofNat]; rw [hdiv4]; omega
    · -- mdO (view 1)
      have hp48 : evalInt env M₀ (.var (.param 48 .w64)) = some (paramInt L 48 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_48]
      have hp72 : evalInt env M₀ (.var (.param 72 .w64)) = some (paramInt L 72 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_72]
      have hp80 : evalInt env M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_80]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_88]
      have ht197 : evalInt env M₀ t197 =
          some ((paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ) +
            paramInt L 88 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
        rw [t197, evalInt_add64 (evalInt_add64 (evalInt_mulLo64 hp80 ht3) ht192) (evalInt_mulLo64 hp88 ht2), Option.some.injEq]
        rw [mod_add_left, mod_add_right]
        have hre : paramInt L 80 .w64 * (cid.y : ℤ) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ) + paramInt L 88 .w64 * (cid.z : ℤ) =
            paramInt L 80 .w64 * (cid.y : ℤ) % 2 ^ 64 + ((((t % 16) * 8 : ℕ) : ℤ) + paramInt L 88 .w64 * (cid.z : ℤ)) := by ring
        rw [hre, mod_add_left]; congr 1; ring
      have hshl1 := evalInt_shl64 (bas := .b) (k := 1) (by decide) (evalInt_madLo64 (bas := .s) hrow_t hp72 ht197)
      simp only [Nat.cast_one] at hshl1
      have hbase : evalInt env M₀ (oBaseAddr r true) =
          some ((paramInt L 48 .w64 + ((row : ℤ) * paramInt L 72 .w64 + (((t % 16) * 8 : ℕ) : ℤ) +
            (cid.y : ℤ) * paramInt L 80 .w64 + (cid.z : ℤ) * paramInt L 88 .w64) * 2) % 2 ^ 64) := by
        rw [oBaseAddr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalInt_add64 hp48 hshl1, Option.some.injEq]
        have hinner :
            ((row : ℤ) * paramInt L 72 .w64 +
              (paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ) + paramInt L 88 .w64 * (cid.z : ℤ)) % 2 ^ 64) % 2 ^ 64 =
            ((row : ℤ) * paramInt L 72 .w64 + (((t % 16) * 8 : ℕ) : ℤ) +
              (cid.y : ℤ) * paramInt L 80 .w64 + (cid.z : ℤ) * paramInt L 88 .w64) % 2 ^ 64 := by
          rw [mod_add_right]; congr 1; ring
        rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]; rfl
      have haddr : evalInt env M₀ (oReadAddr r true c) =
          some ((paramInt L 48 .w64 + ((row : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (col : ℤ) +
            (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
            (cid.z : ℤ) * signedBits .w64 (paramInt L 88 .w64)) * 2) % 2 ^ 64) := by
        unfold oReadAddr; split_ifs with h0
        · subst h0; rw [hbase, Option.some.injEq, ← mod64_signed_linear4]; simp [col]
        · rw [evalInt_add64 hbase (evalInt_const _ _ _), Option.some.injEq]
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear4]
          congr 1; dsimp [col]; ring
      dsimp only [mkORead, cutIterBoxEnv, boxEnvAt]
      dsimp only [env] at hcz hrow_t hcy hcol_i haddr
      refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)],
        by simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hcz, hrow_t, hcy, hcol_i, Option.bind_some],
        _, haddr, by decide, fun j hj => ?_⟩
      refine ⟨Or.inr ?_, fun e he => ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Int.toNat_natCast, bumpLast]
        exact ⟨⟨by omega, by exact_mod_cast hgd'⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · rcases e with ⟨eb, ei, eh, ed, ⟨⟩⟩
        change [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)] = _ at he
        simp only [bumpLast, List.cons.injEq, and_true] at he
        obtain ⟨heb, hei, heh, hed⟩ := he
        refine ⟨paramInt L 48 .w64 + ((ei.val : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (ed.val : ℤ) +
            (eh.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
            (eb.val : ℤ) * signedBits .w64 (paramInt L 88 .w64)) * 2,
          .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, _, by dsimp only [TensorLayout.withBuffer, TensorLayout.of]; exact srcValue_tensor0_real _⟩⟩
        · dsimp only [MemSpec.of, memSpec, TensorLayout.of]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p1Name,
            h_mdO_st0_str, h_mdO_st1_str, h_mdO_st2_str, h_mdO_st3_str,
            h_mdO_st0_val, h_mdO_st1_val, h_mdO_st2_val, h_mdO_st3_val,
            F.hint_48, F.hint_72, F.hint_80, F.hint_88]
          simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
        · dsimp only [Width.bytes]; congr 1; rw [heb, hei, heh, hed]; ring
        · dsimp only [mkORead, Width.bytes]; rw [heb, hei, heh, hed]
          obtain ⟨k48, hk48⟩ := Int.dvd_of_emod_eq_zero F.h_mdO_16
          obtain ⟨ks0, hks0⟩ := Int.dvd_of_emod_eq_zero F.h_mdOs0_8
          obtain ⟨ks2, hks2⟩ := Int.dvd_of_emod_eq_zero F.h_mdOs2_8
          obtain ⟨ks3, hks3⟩ := Int.dvd_of_emod_eq_zero F.h_mdOs3_8
          have hdiv4 : paramInt L 48 .w64 + ((row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
              ((col : ℤ) + (j : ℤ)) + (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
              (cid.z : ℤ) * signedBits .w64 (paramInt L 88 .w64)) * 2 - (j : ℤ) * 2 =
              4 * (4 * k48 + (row : ℤ) * 4 * ks0 + ((t % 16 : ℕ) : ℤ) * 4 + (c : ℤ) +
                (cid.y : ℤ) * 4 * ks2 + (cid.z : ℤ) * 4 * ks3) := by
            rw [hk48, hks0, hks2, hks3]; dsimp [col]; ring
          simp only [Nat.cast_ofNat]; rw [hdiv4]; omega

/-! ## 8. `BoxOutputPlaces` & `BoxOneWriter` -/

theorem output_places :
    ∀ L M₀ M₁ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      summary.BoxWritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ →
      summary.BoxPreservesUnwritten L M₀ M₁ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
          ∀ idx : view.shape.Index,
            eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₁ (view.var[idx] + f_layout[idx]) =
              eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[idx] + f_layout[idx]) := by
  intro L M₀ M₁ sz s i cuts hC _ _ _ _ hpre _ _ _ _ lay hlay view hview f_layout hfl idx
  have F := extract_pre_facts hC hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rcases List.mem_cons.mp hview with rfl | hview
  · injection hfl with hfl_eq; subst hfl_eq
    rcases idx with ⟨eb, eh, ei, ⟨⟩⟩
    dsimp only [MemSpec.of, memSpec, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name,
      h_mPdP_st0_str, h_mPdP_st1_str, h_mPdP_st2_str,
      h_mPdP_st0_val, h_mPdP_st1_val, h_mPdP_st2_val,
      F.hint_96, F.hint_120, F.hint_128]
  · rcases List.mem_cons.mp hview with rfl | hview
    · injection hfl with hfl_eq; subst hfl_eq
      rcases idx with ⟨eb, eh, ei, ⟨⟩⟩
      dsimp only [MemSpec.of, memSpec, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name,
        h_mLSE2_st0_str, h_mLSE2_st1_str, h_mLSE2_st2_str,
        h_mLSE2_st0_val, h_mLSE2_st1_val, h_mLSE2_st2_val,
        F.hint_176, F.hint_200, F.hint_208]
    · rcases List.mem_cons.mp hview with rfl | hview
      · injection hfl with hfl_eq; subst hfl_eq
        rcases idx with ⟨_, _, en, _, ⟨⟩⟩
        exact absurd en.isLt (by have := F.hN_eq; omega)
      · rcases List.mem_cons.mp hview with rfl | hnil
        · injection hfl with hfl_eq; subst hfl_eq
          rcases idx with ⟨eb, eh, ei, ed, ⟨⟩⟩
          dsimp only [MemSpec.of, memSpec, TensorLayout.withBuffer, TensorLayout.of]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name,
            h_mdQa_st0_str, h_mdQa_st1_str, h_mdQa_st2_str,
            h_mdQa_st0_val, h_mdQa_st1_val, h_mdQa_st2_val,
            F.hint_216, F.hint_240, F.hint_248]
        · cases hnil

private theorem write_shape_facts {w : WriteEventSummary} (hw : w ∈ summary.writes) :
    ((w.elem.view = 0 ∧ w.span = 1 ∧ w.bytes = 4) ∨
     (w.elem.view = 1 ∧ w.span = 1 ∧ w.bytes = 4) ∨
     (w.elem.view = 3 ∧ w.span = 2 ∧ w.bytes = 8)) ∧
    w.boxElems = none ∧ w.loop = none := by
  rw [summary_eq] at hw
  rcases mem_allWrites_iff.mp hw with ⟨r, _, rfl⟩ | ⟨g, _, half, _, rfl⟩ | rfl
  · exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl, rfl⟩
  · exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl, rfl⟩

private theorem overlap_cells_span12 {a₁ a₂ : ℤ} {sp₁ sp₂ : ℕ}
    (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hsp1 : sp₁ = 1 ∨ sp₁ = 2) (hsp2 : sp₂ = 1 ∨ sp₂ = 2)
    (hmeet : a₁.toNat = a₂.toNat ∨ a₁.toNat < a₂.toNat + 4 * sp₂ ∧ a₂.toNat < a₁.toNat + 4 * sp₁) :
    ∃ k₁ < sp₁, ∃ k₂ < sp₂,
      a₁ + 4 * (k₁ : ℤ) < a₂ + 4 * (k₂ : ℤ) + 4 ∧ a₂ + 4 * (k₂ : ℤ) < a₁ + 4 * (k₁ : ℤ) + 4 := by
  by_cases h00 : a₁ < a₂ + 4 ∧ a₂ < a₁ + 4
  · exact ⟨0, by omega, 0, by omega, by omega, by omega⟩
  · by_cases h10 : a₁ + 4 ≤ a₂
    · exact ⟨1, by omega, 0, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, 1, by omega, by omega, by omega⟩

private theorem write_padding_bufferCellAt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L sz)
    (hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {lay} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay)
    {w : WriteEventSummary} (hw : w ∈ summary.writes)
    {o} (ho : lay.outputs[w.elem.view]? = some o)
    {cid : Dim3} {t iter box : ℕ} {a : ℤ}
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter)
    (hbox : InBox w.boxElems box)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard)
    (ha : evalInt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.addr = some a) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 ∧ (w.span = 1 ∨ a % 8 = 0) ∧
    (w.elem.view = 0 ∨ w.elem.view = 1 ∨ w.elem.view = 3) ∧
    ∀ k < w.span, ∃ c : List ℤ,
      o.BufferCellAt params binding L c (a + 4 * (k : ℤ)) .w32 ∧
      o.BufferCell params binding L (a + 4 * (k : ℤ)) .w32 := by
  rw [summary_ntid] at hg
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have ht_lt : t < 256 := hg.2.2.2
  rw [summary_eq] at hw
  rcases mem_allWrites_iff.mp hw with ⟨r, hr8, rfl⟩ | ⟨g, hg16, half, hh2, rfl⟩ | rfl
  · dsimp only [mkPdPsumWrite, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have ⟨_, haddr⟩ := eval_pdp_write F (M₀ := M₀) (cuts := cuts) hg hr8
    have ⟨_, hBuf, _⟩ := mPdPsum_view_facts F (M₀ := M₀) hlay ho
    have ⟨hbcAt, hbc⟩ := hBuf (cid.x * 128 + 16 * r + t / 16) cid.y cid.z (by omega) hHpos hBpos
    have ⟨hp0, hp64⟩ := ((hobuf lay hlay 0 o ho).1 _ .w32 hbc).1
    dsimp only [Width.bytes] at hp64
    have ha_eq : a = paramInt L 96 .w64 + (((cid.x * 128 + 16 * r + t / 16 : ℕ) : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4 := by
      have h1 := Option.some.inj (ha.symm.trans haddr)
      rw [Int.emod_eq_of_lt hp0 (by omega)] at h1; exact h1
    subst ha_eq
    refine ⟨hp0, hp64, Or.inl rfl, Or.inl rfl, fun k hk => ?_⟩
    dsimp only [mkPdPsumWrite] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨_, by simpa using hbcAt, by simpa using hbc⟩
  · dsimp only [mkDqaWrite, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have ⟨_, haddr⟩ := eval_dqa_write F (M₀ := M₀) (cuts := cuts) hg hg16 hh2
    have ⟨_, hBuf, _⟩ := mdQaccum_view_facts F (M₀ := M₀) hlay ho
    set flat : ℕ := cid.x * 16384 + 1024 * g + t * 4 + 2 * half
    have hflat_even : flat % 2 = 0 := by dsimp [flat]; omega
    have hflat_lt : flat + 1 < L.nctaid.x * 16384 := by dsimp [flat]; omega
    have ⟨hbcAt0, hbc0⟩ := hBuf flat cid.y cid.z (Nat.lt_of_succ_lt hflat_lt) hHpos hBpos
    have ⟨hbcAt1, hbc1⟩ := hBuf (flat + 1) cid.y cid.z hflat_lt hHpos hBpos
    have ⟨hp0, hp0_64⟩ := ((hobuf lay hlay 3 o ho).1 _ .w32 hbc0).1
    have ⟨_, hp1_64⟩ := ((hobuf lay hlay 3 o ho).1 _ .w32 hbc1).1
    dsimp only [Width.bytes] at hp0_64 hp1_64
    have ha_eq : a = paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 := by
      have h1 := Option.some.inj (ha.symm.trans haddr)
      rw [Int.emod_eq_of_lt hp0 (by clear hobuf hBuf haddr ha hbcAt0 hbc0 hbcAt1 hbc1; omega)] at h1; exact h1
    subst ha_eq
    have halign := dqa_align8 F flat cid.y cid.z hflat_even
    have ha8 : paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 + 8 ≤ 2 ^ 64 := by
      have h1 : paramInt L 216 .w64 + (((flat + 1 : ℕ) : ℤ) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 =
          paramInt L 216 .w64 + ((flat : ℤ) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 + 4 := by push_cast; ring
      rw [h1] at hp1_64
      simp only [Nat.cast_ofNat] at hp1_64
      linarith only [hp1_64]
    refine ⟨hp0, ha8, Or.inr halign, Or.inr (Or.inr rfl), fun k hk => ?_⟩
    dsimp only [mkDqaWrite] at hk
    have hfk_lt : flat + k < L.nctaid.x * 16384 := by clear hobuf hBuf haddr ha hbcAt0 hbc0 hbcAt1 hbc1; omega
    have ⟨hbcAtK, hbcK⟩ := hBuf (flat + k) cid.y cid.z hfk_lt hHpos hBpos
    have hpk : paramInt L 216 .w64 + (((flat + k : ℕ) : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 =
        paramInt L 216 .w64 + ((flat : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 + 4 * (k : ℤ) := by push_cast; ring
    rw [hpk] at hbcAtK hbcK
    exact ⟨_, hbcAtK, hbcK⟩
  · dsimp only [lseLog2Write, LoopSummary.InIteration, InBox] at hit hbox; subst hit hbox
    have hrow_lt : cid.x * 128 + t < L.nctaid.x * 128 := (eval_lseLog2Guard F hg).mp hgd
    have ⟨_, haddr⟩ := eval_lseLog2_write F (M₀ := M₀) (cuts := cuts) hg
    have ⟨_, hBuf, _⟩ := mLSElog2_view_facts F (M₀ := M₀) hlay ho
    have ⟨hbcAt, hbc⟩ := hBuf (cid.x * 128 + t) cid.y cid.z hrow_lt hHpos hBpos
    have ⟨hp0, hp64⟩ := ((hobuf lay hlay 1 o ho).1 _ .w32 hbc).1
    dsimp only [Width.bytes] at hp64
    have ha_eq : a = paramInt L 176 .w64 + (((cid.x * 128 + t : ℕ) : ℤ) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4 := by
      have h1 := Option.some.inj (ha.symm.trans haddr)
      rw [Int.emod_eq_of_lt hp0 (by omega)] at h1; exact h1
    subst ha_eq
    refine ⟨hp0, hp64, Or.inl rfl, Or.inr (Or.inl rfl), fun k hk => ?_⟩
    dsimp only [lseLog2Write] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨_, by simpa using hbcAt, by simpa using hbc⟩

-- Helper: recover exact cell address `p = a + 4 * k` without 64-bit wrap for in-shape or padding cell
private theorem exact_cell_addr {a p : ℤ} {sp k : ℕ}
    (hsp : sp = 1 ∨ sp = 2) (hk : k < sp)
    (ha0 : 0 ≤ a) (ha_align : sp = 1 ∨ a % 8 = 0) (ha_bound : a + 4 ≤ 2 ^ 64)
    (hp0 : 0 ≤ p) (hp64 : p + 4 ≤ 2 ^ 64)
    (heq : a = (p - (k : ℤ) * 4) % 2 ^ 64) :
    p = a + 4 * (k : ℤ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, sub_zero] at heq
    rw [Int.emod_eq_of_lt hp0 (by omega)] at heq; omega
  · have hk1 : k = 1 := by omega
    have hsp2 : sp = 2 := by omega
    have ha8 : a % 8 = 0 := by rcases ha_align with h1 | h8; omega; exact h8
    subst hk1
    simp only [Nat.cast_one, one_mul] at heq
    by_cases hp4 : 4 ≤ p
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at heq; omega
    · have hwrap : (p - 4) % 2 ^ 64 = 2 ^ 64 + p - 4 := by
        have hre : p - 4 = (2 ^ 64 + p - 4) + (-1) * 2 ^ 64 := by ring
        conv_lhs => rw [hre]
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hwrap] at heq; omega

theorem one_writer :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      summary.BoxWritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts →
      ∀ w₁ ∈ summary.writes, summary.BoxOneWriterWith (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w₁ := by
  intro L M₀ sz s i cuts hC hL hT hM hSpre hpre hcuts hplaced w₁ hw₁ w₂ hw₂
    cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ hmeet
  have F := extract_pre_facts hC hpre
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨hsh1, _, _⟩ := write_shape_facts hw₁
  obtain ⟨hsh2, _, _⟩ := write_shape_facts hw₂
  have hsp1_12 : w₁.span = 1 ∨ w₁.span = 2 := by rcases hsh1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  have hsp2_12 : w₂.span = 1 ∨ w₂.span = 2 := by rcases hsh2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  have hby1_eq : w₁.bytes = 4 * w₁.span := by rcases hsh1 with ⟨_, hs, hb⟩ | ⟨_, hs, hb⟩ | ⟨_, hs, hb⟩ <;> omega
  have hby2_eq : w₂.bytes = 4 * w₂.span := by rcases hsh2 with ⟨_, hs, hb⟩ | ⟨_, hs, hb⟩ | ⟨_, hs, hb⟩ <;> omega
  have hview_det : w₁.elem.view = w₂.elem.view → w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes := by
    intro hv
    rcases hsh1 with ⟨v1, s1, b1⟩ | ⟨v1, s1, b1⟩ | ⟨v1, s1, b1⟩ <;>
    rcases hsh2 with ⟨v2, s2, b2⟩ | ⟨v2, s2, b2⟩ | ⟨v2, s2, b2⟩ <;> omega
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨lay, hlay, _, _⟩ := view_forms (𝕜 := 𝕜) sz
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hi₁, s₁, hs₁, _, -, hrun₁⟩ := hland₁ iter₁ hit₁ box₁ hb₁ hg₁ lay hlay
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hi₂, s₂, hs₂, _, -, hrun₂⟩ := hland₂ iter₂ hit₂ box₂ hb₂ hg₂ lay hlay
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  rw [hby1_eq, hby2_eq] at hmeet
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · -- Case 1: Both in-shape
    -- Extract k=0 bounds & alignment for a₁ and a₂
    have ha1_props : 0 ≤ a₁ ∧ a₁ + 4 ≤ 2 ^ 64 ∧ (w₁.span = 1 ∨ a₁ % 8 = 0) := by
      obtain ⟨hsh0, he0⟩ := hrun₁ 0 (by omega)
      obtain ⟨e0, hte0⟩ := hsh0.exists_toInts
      obtain ⟨p0, tg0, wt0, hev0, hwt0, hmul0, ha0_eq, halign0⟩ := he0 e0 hte0
      have ⟨hp00, hp064⟩ := (hmem lay hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e0 p0 tg0 wt0 hev0 hwt0
      have hwt0b : wt0.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₁ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp1_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby1_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    have ha2_props : 0 ≤ a₂ ∧ a₂ + 4 ≤ 2 ^ 64 ∧ (w₂.span = 1 ∨ a₂ % 8 = 0) := by
      obtain ⟨hsh0, he0⟩ := hrun₂ 0 (by omega)
      obtain ⟨e0, hte0⟩ := hsh0.exists_toInts
      obtain ⟨p0, tg0, wt0, hev0, hwt0, hmul0, ha0_eq, halign0⟩ := he0 e0 hte0
      have ⟨hp00, hp064⟩ := (hmem lay hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e0 p0 tg0 wt0 hev0 hwt0
      have hwt0b : wt0.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₂ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp2_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby2_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    obtain ⟨k₁, hk₁, k₂, hk₂, hlt12, hlt21⟩ := overlap_cells_span12 ha1_props.1 ha2_props.1 hsp1_12 hsp2_12 hmeet
    obtain ⟨hsh_k1, he_k1⟩ := hrun₁ k₁ hk₁
    obtain ⟨hsh_k2, he_k2⟩ := hrun₂ k₂ hk₂
    obtain ⟨e₁, hte₁⟩ := hsh_k1.exists_toInts
    obtain ⟨e₂, hte₂⟩ := hsh_k2.exists_toInts
    obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hmul₁, ha1_eq, _⟩ := he_k1 e₁ hte₁
    obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hmul₂, ha2_eq, _⟩ := he_k2 e₂ hte₂
    have hcell₁ : o₁.CellAt params binding L M₀ e₁ p₁ wt₁ := ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩
    have hcell₂ : o₂.CellAt params binding L M₀ e₂ p₂ wt₂ := ⟨f₂, hf₂, tg₂, hev₂, hwt₂⟩
    have ⟨hp10, hp164⟩ := (hmem lay hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
    have ⟨hp20, hp264⟩ := (hmem lay hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
    have hwt1b : wt₁.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul₁ <;> omega
    have hwt2b : wt₂.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul₂ <;> omega
    rw [hwt1b] at ha1_eq hp164
    rw [hwt2b] at ha2_eq hp264
    have hp1_eq := exact_cell_addr hsp1_12 hk₁ ha1_props.1 ha1_props.2.2 ha1_props.2.1 hp10 hp164 (by simpa using ha1_eq)
    have hp2_eq := exact_cell_addr hsp2_12 hk₂ ha2_props.1 ha2_props.2.2 ha2_props.2.1 hp20 hp264 (by simpa using ha2_eq)
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have hdisj := (hapart lay hlay w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ hcell₁).2.1
        w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ hcell₂ (fun hv hh => hne ⟨hv, hh⟩)
      rw [hwt1b, hwt2b] at hdisj; omega
    obtain ⟨hv_eq, hheq⟩ := hone
    obtain ⟨hsp_eq, hby_eq⟩ := hview_det hv_eq
    rw [← hv_eq, ho₁, Option.some.injEq] at ho₂; subst ho₂
    rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
    have he_eq : e₁ = e₂ := eq_of_heq hheq; subst he_eq
    have hptr := Option.some.inj (hev₁.symm.trans hev₂)
    injection hptr with hp_eq _; subst hp_eq
    have hk_eq : k₁ = k₂ := by
      rcases ha1_props.2.2 with hs1 | ha1_8
      · omega
      · rcases ha2_props.2.2 with hs2 | ha2_8
        · omega
        · omega
    subst hk_eq
    have hidx_eq : idx₂ = idx₁ := bumpLast_inj (hte₂.symm.trans hte₁)
    refine ⟨by omega, hby_eq, Or.inl ⟨hsp_eq, hv_eq.symm, by rw [hi₁, hi₂, hidx_eq]⟩⟩
  · -- Case 2: w₁ in-shape, w₂ padding -> contradiction
    have ha1_props : 0 ≤ a₁ ∧ a₁ + 4 ≤ 2 ^ 64 ∧ (w₁.span = 1 ∨ a₁ % 8 = 0) := by
      obtain ⟨hsh0, he0⟩ := hrun₁ 0 (by omega)
      obtain ⟨e0, hte0⟩ := hsh0.exists_toInts
      obtain ⟨p0, tg0, wt0, hev0, hwt0, hmul0, ha0_eq, halign0⟩ := he0 e0 hte0
      have ⟨hp00, hp064⟩ := (hmem lay hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e0 p0 tg0 wt0 hev0 hwt0
      have hwt0b : wt0.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₁ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp1_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby1_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    have ha2_props : 0 ≤ a₂ ∧ a₂ + 4 ≤ 2 ^ 64 ∧ (w₂.span = 1 ∨ a₂ % 8 = 0) := by
      obtain ⟨_, p0, wt0, hbc0, hmul0, ha0_eq, halign0, _⟩ := hpad₂ 0 (by omega)
      have ⟨hp00, hp064⟩ := ((hobuf lay hlay w₂.elem.view o₂ ho₂).1 p0 wt0 hbc0).1
      have hwt0b : wt0.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₂ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp2_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby2_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    obtain ⟨k₁, hk₁, k₂, hk₂, hlt12, hlt21⟩ := overlap_cells_span12 ha1_props.1 ha2_props.1 hsp1_12 hsp2_12 hmeet
    obtain ⟨hsh_k1, he_k1⟩ := hrun₁ k₁ hk₁
    obtain ⟨e₁, hte₁⟩ := hsh_k1.exists_toInts
    obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hmul₁, ha1_eq, _⟩ := he_k1 e₁ hte₁
    have hcell₁ : o₁.CellAt params binding L M₀ e₁ p₁ wt₁ := ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩
    have ⟨hp10, hp164⟩ := (hmem lay hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
    obtain ⟨_, p₂, wt₂, hbc₂, hmul₂, ha2_eq, _, hfar⟩ := hpad₂ k₂ hk₂
    have ⟨hp20, hp264⟩ := ((hobuf lay hlay w₂.elem.view o₂ ho₂).1 p₂ wt₂ hbc₂).1
    have hwt1b : wt₁.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul₁ <;> omega
    have hwt2b : wt₂.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul₂ <;> omega
    rw [hwt1b] at ha1_eq hp164
    rw [hwt2b] at ha2_eq hp264
    have hp1_eq := exact_cell_addr hsp1_12 hk₁ ha1_props.1 ha1_props.2.2 ha1_props.2.1 hp10 hp164 (by simpa using ha1_eq)
    have hp2_eq := exact_cell_addr hsp2_12 hk₂ ha2_props.1 ha2_props.2.2 ha2_props.2.1 hp20 hp264 (by simpa using ha2_eq)
    have hdisj := hfar w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ hcell₁
    rw [hwt1b, hwt2b] at hdisj; omega
  · -- Case 3: w₁ padding, w₂ in-shape -> symmetric contradiction
    have ha1_props : 0 ≤ a₁ ∧ a₁ + 4 ≤ 2 ^ 64 ∧ (w₁.span = 1 ∨ a₁ % 8 = 0) := by
      obtain ⟨_, p0, wt0, hbc0, hmul0, ha0_eq, halign0, _⟩ := hpad₁ 0 (by omega)
      have ⟨hp00, hp064⟩ := ((hobuf lay hlay w₁.elem.view o₁ ho₁).1 p0 wt0 hbc0).1
      have hwt0b : wt0.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₁ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp1_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby1_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    have ha2_props : 0 ≤ a₂ ∧ a₂ + 4 ≤ 2 ^ 64 ∧ (w₂.span = 1 ∨ a₂ % 8 = 0) := by
      obtain ⟨hsh0, he0⟩ := hrun₂ 0 (by omega)
      obtain ⟨e0, hte0⟩ := hsh0.exists_toInts
      obtain ⟨p0, tg0, wt0, hev0, hwt0, hmul0, ha0_eq, halign0⟩ := he0 e0 hte0
      have ⟨hp00, hp064⟩ := (hmem lay hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e0 p0 tg0 wt0 hev0 hwt0
      have hwt0b : wt0.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul0 <;> omega
      simp only [Nat.cast_zero, zero_mul, sub_zero] at ha0_eq halign0
      have ha_p : a₂ = p0 := ha0_eq.trans (Int.emod_eq_of_lt hp00 (by omega))
      refine ⟨by omega, by omega, ?_⟩
      rcases hsp2_12 with h1 | h2
      · exact Or.inl h1
      · right; rcases halign0 with h1' | h8
        · omega
        · rw [hby2_eq, h2] at h8; rw [ha_p]; exact_mod_cast h8
    obtain ⟨k₁, hk₁, k₂, hk₂, hlt12, hlt21⟩ := overlap_cells_span12 ha1_props.1 ha2_props.1 hsp1_12 hsp2_12 hmeet
    obtain ⟨hsh_k2, he_k2⟩ := hrun₂ k₂ hk₂
    obtain ⟨e₂, hte₂⟩ := hsh_k2.exists_toInts
    obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hmul₂, ha2_eq, _⟩ := he_k2 e₂ hte₂
    have hcell₂ : o₂.CellAt params binding L M₀ e₂ p₂ wt₂ := ⟨f₂, hf₂, tg₂, hev₂, hwt₂⟩
    have ⟨hp20, hp264⟩ := (hmem lay hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
    obtain ⟨_, p₁, wt₁, hbc₁, hmul₁, ha1_eq, _, hfar⟩ := hpad₁ k₁ hk₁
    have ⟨hp10, hp164⟩ := ((hobuf lay hlay w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).1
    have hwt1b : wt₁.bytes = 4 := by rcases hsp1_12 with h | h <;> rw [h, hby1_eq, h] at hmul₁ <;> omega
    have hwt2b : wt₂.bytes = 4 := by rcases hsp2_12 with h | h <;> rw [h, hby2_eq, h] at hmul₂ <;> omega
    rw [hwt1b] at ha1_eq hp164
    rw [hwt2b] at ha2_eq hp264
    have hp1_eq := exact_cell_addr hsp1_12 hk₁ ha1_props.1 ha1_props.2.2 ha1_props.2.1 hp10 hp164 (by simpa using ha1_eq)
    have hp2_eq := exact_cell_addr hsp2_12 hk₂ ha2_props.1 ha2_props.2.2 ha2_props.2.1 hp20 hp264 (by simpa using ha2_eq)
    have hdisj := hfar w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ hcell₂
    rw [hwt1b, hwt2b] at hdisj; omega
  · -- Case 4: Both padding
    obtain ⟨ha1_0, ha1_64, ha1_al, hv1, hcells₁⟩ := write_padding_bufferCellAt F hobuf hlay hw₁ ho₁ hg hit₁ hb₁ hg₁ ha₁
    obtain ⟨ha2_0, ha2_64, ha2_al, hv2, hcells₂⟩ := write_padding_bufferCellAt F hobuf hlay hw₂ ho₂ hg' hit₂ hb₂ hg₂ ha₂
    obtain ⟨k₁, hk₁, k₂, hk₂, hlt12, hlt21⟩ := overlap_cells_span12 ha1_0 ha2_0 hsp1_12 hsp2_12 hmeet
    obtain ⟨c₁, hbcAt₁, hbc₁⟩ := hcells₁ k₁ hk₁
    obtain ⟨c₂, hbcAt₂, hbc₂⟩ := hcells₂ k₂ hk₂
    have ⟨ha_eq, hby_eq⟩ : a₂ = a₁ ∧ w₂.bytes = w₁.bytes := by
      by_cases hv : w₁.elem.view = w₂.elem.view
      · obtain ⟨hsp_eq, hby_eq⟩ := hview_det hv
        rw [← hv, ho₁, Option.some.injEq] at ho₂; subst ho₂
        by_cases hc : c₁ = c₂
        · subst hc
          have hpk_eq : a₁ + 4 * (k₁ : ℤ) = a₂ + 4 * (k₂ : ℤ) := by
            rcases hbcAt₁ with ⟨n₁, hb₁, b₁, tg₁, hs₁, _, d₁, hd₁, _, hp₁⟩ | ⟨_, _, _, ha₁', _⟩
            · rcases hbcAt₂ with ⟨n₂, hb₂, b₂, tg₂, hs₂, _, d₂, hd₂, _, hp₂⟩ | ⟨_, _, _, ha₂', _⟩
              · rw [hb₁, Option.some.injEq] at hb₂; subst hb₂
                rw [hs₁, Option.some.injEq] at hs₂; injection hs₂ with hb_eq _; subst hb_eq
                rw [hd₁, Option.some.injEq] at hd₂; subst hd₂
                omega
              · have hlay' := hlay
                dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
                injection hlay' with hlay_eq
                rw [← hlay_eq] at ho₁
                rcases hv1 with h0 | h1 | h3
                · rw [h0] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of] at ha₂'
                · rw [h1] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of] at ha₂'
                · rw [h3] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.of] at ha₂'
            · have hlay' := hlay
              dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
              injection hlay' with hlay_eq
              rw [← hlay_eq] at ho₁
              rcases hv1 with h0 | h1 | h3
              · rw [h0] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of] at ha₁'
              · rw [h1] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of] at ha₁'
              · rw [h3] at ho₁; injection ho₁ with ho₁_eq; subst ho₁_eq; simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.of] at ha₁'
          have hk_eq : k₁ = k₂ := by
            rcases ha1_al with hs1 | ha1_8
            · omega
            · rcases ha2_al with hs2 | ha2_8
              · omega
              · omega
          exact ⟨by omega, hby_eq⟩
        · have hdisj := (hobuf lay hlay w₁.elem.view o₁ ho₁).2 c₁ c₂ (a₁ + 4 * (k₁ : ℤ)) (a₂ + 4 * (k₂ : ℤ)) .w32 hbcAt₁ hbcAt₂ hc
          dsimp only [Width.bytes] at hdisj; omega
      · exfalso
        have hlay' := hlay
        dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay'
        injection hlay' with hlay_eq
        have hne_buf : o₂.buffer ≠ o₁.buffer := by
          rw [← hlay_eq] at ho₁ ho₂
          rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hv
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · exact absurd (h1.trans h2.symm) hv
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · rw [h1] at ho₁; rw [h2] at ho₂; injection ho₁ with e1; injection ho₂ with e2; subst e1 e2; simp [TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of]
          · exact absurd (h1.trans h2.symm) hv
        have hdisj := (((hobuf lay hlay w₁.elem.view o₁ ho₁).1 (a₁ + 4 * (k₁ : ℤ)) .w32 hbc₁).2.2 w₂.elem.view o₂ ho₂ hne_buf).2 (a₂ + 4 * (k₂ : ℤ)) .w32 hbc₂
        dsimp only [Width.bytes] at hdisj; omega
    have hrp₁ : StructuralSummary.BoxRunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₁ cid t iter₁ box₁ := by
      intro l' hl' o' ho' idx' hi' k hk
      rw [hlay, Option.some.injEq] at hl'; subst hl'
      rw [ho₁, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hi'; subst hi'
      exact (hpad₁ k hk).1
    have hrp₂ : StructuralSummary.BoxRunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₂ cid' t' iter₂ box₂ := by
      intro l' hl' o' ho' idx' hi' k hk
      rw [hlay, Option.some.injEq] at hl'; subst hl'
      rw [ho₂, Option.some.injEq] at ho'; subst ho'
      rw [hi₂, Option.some.injEq] at hi'; subst hi'
      exact (hpad₂ k hk).1
    exact ⟨congrArg Int.toNat ha_eq, hby_eq, Or.inr ⟨hrp₁, hrp₂⟩⟩

/-! ## 9. `BoxPresentElementsWritten` (Views 0, 1, 3; View 2 Absent) & `BoxPresentAllStructuralUnder` -/

private theorem eval_outIdx_div4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {idxs : List ℤ} {k : ℕ} {v : ℕ} (h : idxs[k]? = some (v : ℤ)) (hv : v < 2 ^ 31) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) idxs)
    evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex k)) (.const 4)) (.const 4)) = some (v : ℤ) := by
  intro wenv
  have ho : evalInt wenv M₀ (.var (.outIndex k)) = some (v : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal, h]
  have hm : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex k)) (.const 4)) =
      some ((v * 4 : ℕ) : ℤ) := by
    rw [evalInt_mulLo64 ho (evalInt_const _ _ 4), Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rw [evalInt_div_u64 hm (by omega) (by omega) (by decide), Option.some.injEq]; omega

theorem elements_written_0 :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[0]? = some view →
          ∀ idx : view.shape.Index,
            ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t iter box,
              w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L summary.ntid cid t ∧
              LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
              InBox w.boxElems box ∧
              HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
              runPos idx.toInts w.span < w.span ∧
              (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
                (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hC _ _ _ _ hpre _ lay hlay view hview idx
  have F := extract_pre_facts hC hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨eb, eh, ei, ⟨⟩⟩
  have hb_lt : eb.val < sz.B := eb.isLt
  have hh_lt : eh.val < sz.H := eh.isLt
  have hi_lt : ei.val < sz.seqlen_q eb := ei.isLt
  have ⟨_, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F eb
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt
  set r : ℕ := (ei.val % 128) / 16
  have hr8 : r < 8 := by dsimp [r]; omega
  set cx : ℕ := ei.val / 128
  set t : ℕ := (ei.val % 16) * 16
  have hcx_lt : cx < L.nctaid.x := by dsimp [cx]; omega
  have ht_lt : t < 256 := by dsimp [t]; omega
  have hgrid : InGrid L 256 ⟨cx, eh.val, eb.val⟩ t :=
    ⟨hcx_lt, by rw [F.h_gy]; exact hh_lt, by rw [F.h_gz]; exact hb_lt, ht_lt⟩
  refine ⟨mkPdPsumWrite r, ?_, rfl, ⟨cx, eh.val, eb.val⟩, t, 0, 0, ?_, by rw [summary_ntid]; exact hgrid, rfl, rfl, ?_, by simp [mkPdPsumWrite, runPos], ?_⟩
  · rw [summary_eq]; exact mem_allWrites_iff.mpr (Or.inl ⟨r, hr8, rfl⟩)
  · set idxs : List ℤ := [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)]
    set wenv := withCutVal cuts (atIndices (launchEnv L) idxs)
    have ht10 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 0) (v := eb.val) rfl (by omega)
    have ht13 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 1) (v := eh.val) rfl (by omega)
    have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (ei.val : ℤ) := by
      simp [wenv, idxs, withCutVal, atIndices, evalInt, SymTerm.evalVal]
    have ht11 : evalInt wenv M₀ t11 = some ((ei.val * 4 : ℕ) : ℤ) := by
      rw [t11, evalInt_mulLo64 ho2 (evalInt_const _ _ 4), Option.some.injEq]
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hsub : evalInt wenv M₀ (pdpSub r) = some (((ei.val - 16 * r) * 4 : ℕ) : ℤ) := by
      unfold pdpSub; split_ifs with h0
      · simp [h0, ht11]
      · rw [evalInt_add64 (evalInt_const _ _ _) ht11, Option.some.injEq]
        have hge : 16 * r ≤ ei.val := by dsimp [r]; omega
        have heq : -(64 * (r : ℤ)) + ((ei.val * 4 : ℕ) : ℤ) = (((ei.val - 16 * r) * 4 : ℕ) : ℤ) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdivx : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (pdpSub r) (.const 512)) = some (cx : ℤ) := by
      rw [evalInt_div_u64 hsub (by omega) (by omega) (by decide), Option.some.injEq]
      dsimp [cx, r]; omega
    have hrem : evalInt wenv M₀ (pdpRem r) = some (((ei.val % 16) * 4 : ℕ) : ℤ) := by
      rw [pdpRem, evalInt_rem_u64 hsub (by omega) (by decide) (by decide), Option.some.injEq]
      dsimp [r]; omega
    let shr2Term : SymTerm := .app2 (.shr ⟨.u, .w64⟩) (pdpRem r) (.const 2)
    have hshr2 : evalInt wenv M₀ shr2Term = some ((ei.val % 16 : ℕ) : ℤ) := by
      have h := evalInt_shr64_u (k := 2) (by decide) hrem
      simp only [Nat.cast_ofNat] at h
      exact h.trans (by rw [Option.some.injEq]; omega)
    let and15Term : SymTerm := .app2 (.ibin .and ⟨.u, .w64⟩) shr2Term (.const 15)
    have hand15 : evalInt wenv M₀ and15Term = some ((ei.val % 16 : ℕ) : ℤ) := by
      rw [show and15Term = .app2 (.ibin .and ⟨.u, .w64⟩) shr2Term (.const 15) from rfl,
          evalInt_and64_u_const hshr2 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      have h15 : ∀ n < 16, n &&& 15 = n := by decide
      exact_mod_cast h15 (ei.val % 16) (Nat.mod_lt _ (by decide))
    let shl4Term : SymTerm := .app2 (.shl ⟨.u, .w64⟩) and15Term (.const 4)
    have hshl4 : evalInt wenv M₀ shl4Term = some (t : ℤ) := by
      have h := evalInt_shl64 (bas := .u) (k := 4) (by decide) hand15
      simp only [Nat.cast_ofNat] at h
      exact h.trans (by rw [Option.some.injEq]; dsimp [t]; omega)
    let or1Term : SymTerm := .app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) shl4Term
    have hor1 : evalInt wenv M₀ or1Term = some (t : ℤ) := by
      rw [show or1Term = .app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) shl4Term from rfl,
          evalInt_or64_u (evalInt_const _ _ 0) hshl4 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
      simp
    have hwt : evalInt wenv M₀ (pdpThread r) = some (t : ℤ) := by
      rw [show pdpThread r = .app2 (.ibin .or ⟨.u, .w64⟩) or1Term (.const 0) from rfl,
          evalInt_or64_u hor1 (evalInt_const _ _ 0) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      simp
    change WriteEventSummary.boxWriterAt (mkPdPsumWrite r) L M₀ cuts idxs = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    simp only [WriteEventSummary.boxWriterAt, mkPdPsumWrite, List.lookup, BEq.beq, reduceCtorEq, ↓reduceIte]
    change (do
      let x ← (evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (pdpSub r) (.const 512))).map Int.toNat
      let y ← (evalInt wenv M₀ t13).map Int.toNat
      let z ← (evalInt wenv M₀ t10).map Int.toNat
      let th ← evalInt wenv M₀ (pdpThread r)
      pure (({ x := x, y := y, z := z } : Dim3), th.toNat, 0, 0)) = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    dsimp only [t10, t13]
    rw [hdivx, ht13, ht10, hwt]; rfl
  · have ⟨_, ht1, _⟩ := eval_core F (M₀ := M₀) (cuts := cuts) hgrid
    dsimp only [mkPdPsumWrite, cutIterBoxEnv, boxEnvAt]
    rw [holdsIn_iff_evalInt ht1]
    have : t % 16 = 0 := by dsimp [t]; omega
    simp [this]
  · have ⟨hidx, _⟩ := eval_pdp_write F (M₀ := M₀) (cuts := cuts) hgrid hr8
    dsimp only [mkPdPsumWrite, cutIterBoxEnv, boxEnvAt] at hidx ⊢
    rw [hidx]
    have hrow_eq : cx * 128 + 16 * r + t / 16 = ei.val := by dsimp [cx, r, t]; omega
    change some (bumpLast [(eb.val : ℤ), (eh.val : ℤ), ((cx * 128 + 16 * r + t / 16 : ℕ) : ℤ)] (runPos [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)] 1)) =
      some [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)]
    simp [runPos, bumpLast, hrow_eq]

theorem elements_written_1 :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[1]? = some view →
          ∀ idx : view.shape.Index,
            ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid t iter box,
              w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L summary.ntid cid t ∧
              LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
              InBox w.boxElems box ∧
              HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
              runPos idx.toInts w.span < w.span ∧
              (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
                (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hC _ _ _ _ hpre _ lay hlay view hview idx
  have F := extract_pre_facts hC hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨eb, eh, ei, ⟨⟩⟩
  have hb_lt : eb.val < sz.B := eb.isLt
  have hh_lt : eh.val < sz.H := eh.isLt
  have hi_lt : ei.val < sz.seqlen_q eb := ei.isLt
  have ⟨_, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F eb
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt
  set cx : ℕ := ei.val / 128
  set t : ℕ := ei.val % 128
  have hcx_lt : cx < L.nctaid.x := by dsimp [cx]; omega
  have ht_lt : t < 256 := by dsimp [t]; omega
  have hgrid : InGrid L 256 ⟨cx, eh.val, eb.val⟩ t :=
    ⟨hcx_lt, by rw [F.h_gy]; exact hh_lt, by rw [F.h_gz]; exact hb_lt, ht_lt⟩
  refine ⟨lseLog2Write, ?_, rfl, ⟨cx, eh.val, eb.val⟩, t, 0, 0, ?_, by rw [summary_ntid]; exact hgrid, rfl, rfl, ?_, by simp [lseLog2Write, runPos], ?_⟩
  · rw [summary_eq]; exact mem_allWrites_iff.mpr (Or.inr (Or.inr rfl))
  · set idxs : List ℤ := [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)]
    set wenv := withCutVal cuts (atIndices (launchEnv L) idxs)
    have ht10 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 0) (v := eb.val) rfl (by omega)
    have ht13 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 1) (v := eh.val) rfl (by omega)
    have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (ei.val : ℤ) := by
      simp [wenv, idxs, withCutVal, atIndices, evalInt, SymTerm.evalVal]
    have ht11 : evalInt wenv M₀ t11 = some ((ei.val * 4 : ℕ) : ℤ) := by
      rw [t11, evalInt_mulLo64 ho2 (evalInt_const _ _ 4), Option.some.injEq]
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have ht12 : evalInt wenv M₀ t12 = some (cx : ℤ) := by
      rw [t12, evalInt_div_u64 ht11 (by omega) (by omega) (by decide), Option.some.injEq]; dsimp [cx]; omega
    have ht14 : evalInt wenv M₀ t14 = some ((t * 4 : ℕ) : ℤ) := by
      rw [t14, evalInt_rem_u64 ht11 (by omega) (by decide) (by decide), Option.some.injEq]; dsimp [t]; omega
    have ht187 : evalInt wenv M₀ t187 = some (t : ℤ) := by
      rw [t187, evalInt_div_u64 ht14 (by omega) (by omega) (by decide), Option.some.injEq]; omega
    change WriteEventSummary.boxWriterAt lseLog2Write L M₀ cuts idxs = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    simp only [WriteEventSummary.boxWriterAt, lseLog2Write, List.lookup, BEq.beq, reduceCtorEq, ↓reduceIte]
    change (do
      let x ← (evalInt wenv M₀ t12).map Int.toNat
      let y ← (evalInt wenv M₀ t13).map Int.toNat
      let z ← (evalInt wenv M₀ t10).map Int.toNat
      let th ← evalInt wenv M₀ t187
      pure (({ x := x, y := y, z := z } : Dim3), th.toNat, 0, 0)) = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    dsimp only [t10, t13]
    rw [ht12, ht13, ht10, ht187]; rfl
  · dsimp only [lseLog2Write, cutIterBoxEnv, boxEnvAt]
    rw [eval_lseLog2Guard F hgrid]
    dsimp [cx, t]; omega
  · have ⟨hidx, _⟩ := eval_lseLog2_write F (M₀ := M₀) (cuts := cuts) hgrid
    dsimp only [lseLog2Write, cutIterBoxEnv, boxEnvAt] at hidx ⊢
    rw [hidx]
    have hrow_eq : cx * 128 + t = ei.val := by dsimp [cx, t]; omega
    change some (bumpLast [(eb.val : ℤ), (eh.val : ℤ), ((cx * 128 + t : ℕ) : ℤ)] (runPos [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)] 1)) =
      some [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)]
    simp [runPos, bumpLast, hrow_eq]

theorem elements_written_3 :
    ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[3]? = some view →
          ∀ idx : view.shape.Index,
            ∃ w ∈ summary.writes, w.elem.view = 3 ∧ ∃ cid t iter box,
              w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L summary.ntid cid t ∧
              LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
              InBox w.boxElems box ∧
              HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
              runPos idx.toInts w.span < w.span ∧
              (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
                (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hC _ _ _ _ hpre _ lay hlay view hview idx
  have F := extract_pre_facts hC hpre
  clear hC hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨eb, eh, ei, ed, ⟨⟩⟩
  have hb_lt : eb.val < sz.B := eb.isLt
  have hh_lt : eh.val < sz.H := eh.isLt
  have hi_lt : ei.val < sz.seqlen_q eb := ei.isLt
  have hd_lt : ed.val < 128 := F.hD_eq ▸ ed.isLt
  have ⟨_, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F eb
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  set flat : ℕ := ei.val * 128 + ed.val
  have hflat_lt : flat < L.nctaid.x * 16384 := by dsimp [flat]; omega
  set cx : ℕ := flat / 16384
  set g : ℕ := (flat % 16384) / 1024
  set t : ℕ := ((flat % 16384) % 1024) / 4
  set half : ℕ := (flat % 4) / 2
  have hcx_lt : cx < L.nctaid.x := by dsimp [cx]; omega
  have hg16 : g < 16 := by dsimp [g]; omega
  have ht_lt : t < 256 := by dsimp [t]; omega
  have hh2 : half < 2 := by dsimp [half]; omega
  have hflat_decomp : flat = cx * 16384 + 1024 * g + t * 4 + 2 * half + ed.val % 2 := by
    have h1 : flat = cx * 16384 + flat % 16384 := by dsimp [cx]; omega
    have h2 : flat % 16384 = 1024 * g + (flat % 16384) % 1024 := by dsimp [g]; omega
    have h3 : (flat % 16384) % 1024 = t * 4 + ((flat % 16384) % 1024) % 4 := by dsimp [t]; omega
    have h4 : ((flat % 16384) % 1024) % 4 = flat % 4 := by omega
    have h5 : flat % 4 = 2 * half + flat % 2 := by dsimp [half]; omega
    have h6 : flat % 2 = ed.val % 2 := by dsimp [flat]; omega
    omega
  have hgrid : InGrid L 256 ⟨cx, eh.val, eb.val⟩ t :=
    ⟨hcx_lt, by rw [F.h_gy]; exact hh_lt, by rw [F.h_gz]; exact hb_lt, ht_lt⟩
  have hrunpos : runPos [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)] 2 = ed.val % 2 := by
    change ((ed.val : ℤ) % (2 : ℕ)).toNat = ed.val % 2
    omega
  refine ⟨mkDqaWrite g half, ?_, rfl, ⟨cx, eh.val, eb.val⟩, t, 0, 0, ?_, by rw [summary_ntid]; exact hgrid, rfl, rfl, rfl, ?_, ?_⟩
  · rw [summary_eq]; exact mem_allWrites_iff.mpr (Or.inr (Or.inl ⟨g, hg16, half, hh2, rfl⟩))
  · set idxs : List ℤ := [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)]
    set wenv := withCutVal cuts (atIndices (launchEnv L) idxs)
    have ht10 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 0) (v := eb.val) rfl (by omega)
    have ht13 := eval_outIdx_div4 (L := L) (M₀ := M₀) (cuts := cuts) (idxs := idxs) (k := 1) (v := eh.val) rfl (by omega)
    have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (ei.val : ℤ) := by
      simp [wenv, idxs, withCutVal, atIndices, evalInt, SymTerm.evalVal]
    have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (ed.val : ℤ) := by
      simp [wenv, idxs, withCutVal, atIndices, evalInt, SymTerm.evalVal]
    have ht39 : evalInt wenv M₀ t39 = some (((-(4 * ((ed.val % 2 : ℕ) : ℤ)))) % 2 ^ 64) := by
      rw [t39, evalInt_mulLo64 (evalInt_zmod ho3) (evalInt_const _ _ (-4)), Option.some.injEq]
      have hmod2 : (ed.val : ℤ) % 2 = ((ed.val % 2 : ℕ) : ℤ) := by omega
      rw [hmod2]; congr 1; ring
    have ht40 : evalInt wenv M₀ t40 = some ((ei.val * 512 : ℕ) : ℤ) := by
      rw [t40, evalInt_mulLo64 ho2 (evalInt_const _ _ 512), Option.some.injEq]
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have ht41 : evalInt wenv M₀ t41 = some ((ed.val * 4 : ℕ) : ℤ) := by
      rw [t41, evalInt_mulLo64 ho3 (evalInt_const _ _ 4), Option.some.injEq]
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hflat_4 : ((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ) = (flat : ℤ) * 4 := by
      dsimp [flat]; omega
    have hsub : evalInt wenv M₀ (dqaSub g half) = some (((cx * 16384 + t * 4) * 4 : ℕ) : ℤ) := by
      unfold dqaSub; split_ifs with h0
      · rcases h0 with ⟨hg0, hh0⟩
        have ha1 := evalInt_add64 (bas := .s) ht39 ht40
        rw [evalInt_add64 ha1 ht41, Option.some.injEq]
        rw [mod_add_left]
        have hre : (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64 + ((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ) =
            (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64 + (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ)) := by ring
        rw [hre, mod_add_left]
        have heq : -(4 * ((ed.val % 2 : ℕ) : ℤ)) + (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ)) =
            (((cx * 16384 + t * 4) * 4 : ℕ) : ℤ) := by
          rw [hflat_4, hflat_decomp, hg0, hh0]; omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
      · have ha1 := evalInt_add64 (bas := .s) (evalInt_const wenv M₀ (-(4096 * (g : ℤ) + 8 * (half : ℤ)))) ht39
        have ha2 := evalInt_add64 (bas := .s) ha1 ht40
        rw [evalInt_add64 ha2 ht41, Option.some.injEq]
        rw [mod_add_left]
        have h1 : (-(4096 * (g : ℤ) + 8 * (half : ℤ)) + (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64) % 2 ^ 64 +
            ((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ) =
            (-(4096 * (g : ℤ) + 8 * (half : ℤ)) + (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64) % 2 ^ 64 +
            (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ)) := by ring
        rw [h1, mod_add_left]
        have h2 : -(4096 * (g : ℤ) + 8 * (half : ℤ)) + (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64 +
            (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ)) =
            (-(4096 * (g : ℤ) + 8 * (half : ℤ)) + (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ))) +
            (-(4 * ((ed.val % 2 : ℕ) : ℤ))) % 2 ^ 64 := by ring
        rw [h2, mod_add_right]
        have heq : -(4096 * (g : ℤ) + 8 * (half : ℤ)) + (((ei.val * 512 : ℕ) : ℤ) + ((ed.val * 4 : ℕ) : ℤ)) +
            -(4 * ((ed.val % 2 : ℕ) : ℤ)) =
            (((cx * 16384 + t * 4) * 4 : ℕ) : ℤ) := by
          rw [hflat_4, hflat_decomp]; omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdivx : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (dqaSub g half) (.const 65536)) = some (cx : ℤ) := by
      rw [evalInt_div_u64 hsub (by omega) (by omega) (by decide), Option.some.injEq]
      omega
    have hrem : evalInt wenv M₀ (dqaRem g half) = some ((t * 16 : ℕ) : ℤ) := by
      rw [dqaRem, evalInt_rem_u64 hsub (by omega) (by decide) (by decide), Option.some.injEq]
      omega
    have hwt : evalInt wenv M₀ (dqaThread g half) = some (t : ℤ) := by
      rw [dqaThread, evalInt_div_u64 hrem (by omega) (by omega) (by decide), Option.some.injEq]; omega
    change WriteEventSummary.boxWriterAt (mkDqaWrite g half) L M₀ cuts idxs = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    simp only [WriteEventSummary.boxWriterAt, mkDqaWrite, List.lookup, BEq.beq, reduceCtorEq, ↓reduceIte]
    change (do
      let x ← (evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (dqaSub g half) (.const 65536))).map Int.toNat
      let y ← (evalInt wenv M₀ t13).map Int.toNat
      let z ← (evalInt wenv M₀ t10).map Int.toNat
      let th ← evalInt wenv M₀ (dqaThread g half)
      pure (({ x := x, y := y, z := z } : Dim3), th.toNat, 0, 0)) = some (⟨cx, eh.val, eb.val⟩, t, 0, 0)
    dsimp only [t10, t13]
    rw [hdivx, ht13, ht10, hwt]; rfl
  · change runPos [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)] 2 < 2
    rw [hrunpos]; omega
  · have ⟨hidx, _⟩ := eval_dqa_write F (M₀ := M₀) (cuts := cuts) hgrid hg16 hh2
    dsimp only [mkDqaWrite, cutIterBoxEnv, boxEnvAt] at hidx ⊢
    rw [hidx]
    have hflat0 : cx * 16384 + 1024 * g + t * 4 + 2 * half = flat - ed.val % 2 := by omega
    have hdiv_eq : (cx * 16384 + 1024 * g + t * 4 + 2 * half) / 128 = ei.val := by
      rw [hflat0]; dsimp [flat]; omega
    have hrem_eq : (cx * 16384 + 1024 * g + t * 4 + 2 * half) % 128 = ed.val - ed.val % 2 := by
      rw [hflat0]; dsimp [flat]; omega
    change some (bumpLast [(eb.val : ℤ), (eh.val : ℤ),
          (((cx * 16384 + 1024 * g + t * 4 + 2 * half) / 128 : ℕ) : ℤ),
          (((cx * 16384 + 1024 * g + t * 4 + 2 * half) % 128 : ℕ) : ℤ)]
        (runPos [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)] 2)) =
      some [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)]
    rw [hrunpos, hdiv_eq, hrem_eq]
    simp only [bumpLast, Option.some.injEq, List.cons.injEq, true_and, and_true]
    omega

theorem elements_written :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ L M₀ sz s i cuts, CudaLaunchFits (memSpec (𝕜 := 𝕜)) L →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
        (memSpec (𝕜 := 𝕜)).pre L M₀ →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
        summary.CutValSatisfies L M₀ cuts →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
          ∀ view, layout.outputs[k]? = some view →
            ∀ idx : view.shape.Index,
              Spec.Lowering.absent (𝕜 := 𝕜)
                (view.tensor ⟨s, i, ((memSpec (𝕜 := 𝕜)).spec sz).f_machine s i, ((memSpec (𝕜 := 𝕜)).spec sz).f_math s i⟩)[idx] = false →
              (∃ p w_t, view.CellAt (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ idx p w_t) →
              ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter box,
                w.boxWriterAt L M₀ cuts idx.toInts = some (cid, t, iter, box) ∧ InGrid L summary.ntid cid t ∧
                LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
                InBox w.boxElems box ∧
                HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard ∧
                runPos idx.toInts w.span < w.span ∧
                (w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀).map
                  (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k _ L M₀ sz s i cuts hC hL hT hM hSpre hpre hcuts lay hlay view hview idx _ _
  have F := extract_pre_facts hC hpre
  match k with
  | 0 => exact elements_written_0 L M₀ sz s i cuts hC hL hT hM hSpre hpre hcuts lay hlay view hview idx
  | 1 => exact elements_written_1 L M₀ sz s i cuts hC hL hT hM hSpre hpre hcuts lay hlay view hview idx
  | 2 =>
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    injection hview with hv_eq; subst hv_eq
    rcases idx with ⟨_, _, en, _, ⟨⟩⟩
    exact absurd en.isLt (by have := F.hN_eq; omega)
  | 3 => exact elements_written_3 L M₀ sz s i cuts hC hL hT hM hSpre hpre hcuts lay hlay view hview idx
  | k + 4 =>
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview

theorem all_structural :
    summary.BoxPresentAllStructuralUnder (memSpec (𝕜 := 𝕜))
      (fun L _ _ => CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := fun L M₀ sz s i cuts _ hL _ hM hSpre hpre hcuts =>
    cuts_hold L M₀ sz s i cuts hL hM (fun d hd => nomatch hd) hpre hcuts
  writes_land := writes_land
  read_events_land := read_events_land
  one_writer := one_writer
  elements_written := fun k hk L M₀ sz s i cuts hS hL hT hM hSp hpre hcuts lay hlay view hview _ =>
    elements_written k hk L M₀ sz s i cuts hS hL hT hM hSp hpre hcuts lay hlay view hview

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms elements_written_0
#print axioms elements_written_1
#print axioms elements_written_3
#print axioms elements_written
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Structural
