import FA4.FlashAttentionBackwardPostprocess.sm90_134fddfa6a.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for FA-4
`FlashAttentionBackwardPostprocess` (sm90, `134fddfa6a`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess
  (FlashAttentionBackwardPostprocess_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.«134fddfa6a».Structural

/-! ## 1. Parameterized `SymTerm` Builders & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t1 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967216) (SymTerm.var (Var.param 52 (Width.w32)))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 120)
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 60 (Width.w32))))
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0))
private def t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t8 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
private def t9 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t6) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t7) (t8))
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const (-2))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)
private def t78 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 10240)))
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t6) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t7) (t78))) (SymTerm.const 2))

private def rowGuard (r : ℕ) : SymTerm :=
  let rTerm := if r = 0 then t0 else SymTerm.app2 (Fn2.ibin IBin.or ⟨.b, .w32⟩) t0 (.const (r : ℤ))
  SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ge ⟨.s, .w32⟩) rTerm t1)) t3

private def rowAddr (r : ℕ) : SymTerm :=
  let rTerm := if r = 0 then t5 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) t5 (.const (r : ℤ))
  SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.var (.param 40 .w64))
    (SymTerm.app2 (Fn2.shl ⟨.b, .w64⟩) (SymTerm.app3 (Fn3.madLo ⟨.s, .w64⟩) rTerm (.var (.param 72 .w64)) t9) (.const 1))

private def writeAddr (r c : ℕ) : SymTerm :=
  if c = 0 then rowAddr r else SymTerm.app2 (Fn2.ibin IBin.add ⟨.b, .w64⟩) (rowAddr r) (.const ((2 * c : ℕ) : ℤ))

private def rowIdx (r : ℕ) : SymTerm :=
  if r = 0 then t5 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.const (r : ℤ)) t5

private def colIdx (c : ℕ) : SymTerm :=
  if c = 0 then t8 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.const (c : ℤ)) t8

private def tSub (r : ℕ) : SymTerm :=
  if r = 0 then t11 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.const (-(2 * (r : ℤ)))) t11

private def tCol (c : ℕ) : SymTerm :=
  if c = 0 then SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) t15 t16
  else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
    (SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.const (-(2 * (c : ℤ)))) t15) t16

private def tColLo (c : ℕ) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.or ⟨.u, .w64⟩) (.const 0)
    (SymTerm.app2 (Fn2.shl ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin IBin.and ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.shr ⟨.u, .w64⟩) (tCol c) (.const 4)) (.const 15))
      (.const 0))

private def tRowRem (r : ℕ) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.rem ⟨.u, .w64⟩) (tSub r) (.const 160)

private def tRowHi (r : ℕ) : SymTerm :=
  SymTerm.app2 (Fn2.shl ⟨.u, .w64⟩)
    (SymTerm.app2 (Fn2.ibin IBin.and ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.shr ⟨.u, .w64⟩) (tRowRem r) (.const 1)) (.const 15))
    (.const 4)

private def wThread (r c : ℕ) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.or ⟨.u, .w64⟩)
    (SymTerm.app2 (Fn2.ibin IBin.or ⟨.u, .w64⟩) (tColLo c) (tRowHi r)) (.const 0)

private def wCtaX (r : ℕ) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.div ⟨.u, .w64⟩) (tSub r) (.const 160)

private def mkWrite (r c : ℕ) : WriteEventSummary :=
  let wt := wThread r c
  { site := 174 + (r / 16) * 10
    guard := rowGuard r
    addr := writeAddr r c
    bytes := 4
    span := 2
    elem := { view := 0, indices := [.var (.sreg .ctaidZ), rowIdx r, .var (.sreg .ctaidY), colIdx c] }
    loop := none
    atomic := false
    writerCta := [(.sreg .ctaidX, wCtaX r), (.sreg .ctaidY, t13), (.sreg .ctaidZ, t14)]
    writerThread := wt
    writerInst := []
    writerDomain := [
      SymTerm.app2 (Fn2.setp Cmp.lt ⟨.u, .w64⟩) wt (.const 256),
      SymTerm.app2 (Fn2.setp Cmp.eq ⟨.u, .w64⟩) (tRowRem r)
        (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
          (SymTerm.app1 (Fn1.cvt false .w32 false .w64 .w64) (SymTerm.app2 (Fn2.shr ⟨.u, .w32⟩) wt (.const 4)))
          (.const 2)),
      SymTerm.app2 (Fn2.setp Cmp.eq ⟨.u, .w64⟩) (tCol c)
        (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
          (SymTerm.app1 (Fn1.cvt false .w32 false .w64 .w64)
            (SymTerm.app2 (Fn2.ibin IBin.and ⟨.b, .w32⟩)
              (SymTerm.app2 (Fn2.shl ⟨.b, .w32⟩) wt (.const 3)) (.const 120)))
          (.const 2))] }

private def readBase (g : ℕ) : SymTerm :=
  if g = 0 then t79 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.b, .w64⟩) t79 (.const ((4096 * g : ℕ) : ℤ))

private def readAddr (g lane : ℕ) : SymTerm :=
  if lane = 0 then readBase g else SymTerm.app2 (Fn2.ibin IBin.add ⟨.u, .w64⟩) (readBase g) (.const ((4 * lane : ℕ) : ℤ))

private def readV (g lane : ℕ) : SymTerm :=
  if g = 0 ∧ lane = 0 then t78
  else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (.const ((1024 * g + lane : ℕ) : ℤ)) t78

private def rowOfV (u : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
    (SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
      (SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
        (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩) u (.const 2))
        (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
          (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
            (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 4)) (.const 4))
          (.const 2)))
      (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
        (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
          (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 512)) (.const 10))
        (.const 8)))
    (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
      (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 10240)) (.const 80))

private def colOfV (u : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
    (SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
      (SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩)
        (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
          (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
            (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 2)) (.const 2))
          (.const 8))
        (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
          (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 16)) (.const 8)))
      (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
        (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
          (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 128)) (.const 4))
        (.const 16)))
    (SymTerm.app2 (Fn2.ibin IBin.mulLo ⟨.s, .w64⟩)
      (SymTerm.app2 (Fn2.ibin IBin.rem ⟨.s, .w64⟩)
        (SymTerm.app2 (Fn2.ibin IBin.div ⟨.s, .w64⟩) u (.const 5120)) (.const 2))
      (.const 64))

private def mkRead (g lane : ℕ) : ReadEventSummary :=
  let u := readV g lane
  { site := 29 + g
    guard := .const 1
    addr := readAddr g lane
    bytes := 4
    loop := none
    lift := .elems { view := 0, indices := [.var (.sreg .ctaidZ), .var (.sreg .ctaidY), rowOfV u, colOfV u] } 1
    cells := [] }

private def allWrites : List WriteEventSummary :=
  [0, 16, 32, 48, 64].flatMap fun r => [0, 2, 4, 6].map fun c => mkWrite r c

private def allReads : List ReadEventSummary :=
  (List.range 10).flatMap fun g => (List.range 4).map fun lane => mkRead g lane

private theorem summary_eq : summary =
    { ntid := 256
      params := [(0, .w64), (24, .w64), (32, .w64), (52, .w32), (60, .w32), (40, .w64), (72, .w64), (64, .w64), (80, .w64)]
      writes := allWrites
      reads := allReads
      cutLines := []
      cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 256 := by rw [summary_eq]

private theorem mem_allWrites_iff {w : WriteEventSummary} :
    w ∈ allWrites ↔ ∃ r ∈ ([0, 16, 32, 48, 64] : List ℕ), ∃ c ∈ ([0, 2, 4, 6] : List ℕ), w = mkWrite r c := by
  simp only [allWrites, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, hr, c, hc, rfl⟩; exact ⟨r, hr, c, hc, rfl⟩
  · rintro ⟨r, hr, c, hc, rfl⟩; exact ⟨r, hr, c, hc, rfl⟩

private theorem mem_allReads_iff {rd : ReadEventSummary} :
    rd ∈ allReads ↔ ∃ g < 10, ∃ lane < 4, rd = mkRead g lane := by
  simp only [allReads, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨g, hg, lane, hl, rfl⟩; exact ⟨g, hg, lane, hl, rfl⟩
  · rintro ⟨g, hg, lane, hl, rfl⟩; exact ⟨g, hg, lane, hl, rfl⟩

/-! ## 2. CuTe Binding & `Layout.Expr.toString` Reduction Lemmas -/

private theorem h_mdQ_sh0_str : ((Layout.Expr.var "mdQ.shape").get (.lit 0)).toString = "mdQ.shape[0]" := rfl
private theorem h_mdQ_sh1_str : ((Layout.Expr.var "mdQ.shape").get (.lit 1)).toString = "mdQ.shape[1]" := rfl
private theorem h_mdQ_sh2_str : ((Layout.Expr.var "mdQ.shape").get (.lit 2)).toString = "mdQ.shape[2]" := rfl
private theorem h_mdQ_sh3_str : ((Layout.Expr.var "mdQ.shape").get (.lit 3)).toString = "mdQ.shape[3]" := rfl
private theorem h_mdQ_st0_str : ((Layout.Expr.var "mdQ.stride").get (.lit 0)).toString = "mdQ.stride[0]" := rfl
private theorem h_mdQ_st1_str : ((Layout.Expr.var "mdQ.stride").get (.lit 1)).toString = "mdQ.stride[1]" := rfl
private theorem h_mdQ_st2_str : ((Layout.Expr.var "mdQ.stride").get (.lit 2)).toString = "mdQ.stride[2]" := rfl
private theorem h_mdQ_st3_str : ((Layout.Expr.var "mdQ.stride").get (.lit 3)).toString = "mdQ.stride[3]" := rfl
private theorem h_mdQa_sh0_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 0)).toString = "mdQaccum.shape[0]" := rfl
private theorem h_mdQa_sh1_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 1)).toString = "mdQaccum.shape[1]" := rfl
private theorem h_mdQa_sh2_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 2)).toString = "mdQaccum.shape[2]" := rfl
private theorem h_mdQa_st0_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 0)).toString = "mdQaccum.stride[0]" := rfl
private theorem h_mdQa_st1_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 1)).toString = "mdQaccum.stride[1]" := rfl
private theorem h_mdQa_st2_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 2)).toString = "mdQaccum.stride[2]" := rfl

private abbrev p0Name : String :=
  "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0_param_0"
private abbrev p1Name : String :=
  "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessFlashAttentionBackwardPostprocess_object_at__tensorptrf32gmemalign16oi64div4i64div41_tensorptrbf16gmemalign16oi64div8i64div8i64div_0_param_1"

private theorem h_mdQ_sh0_val : binding "mdQ.shape[0]" = some (.param p1Name 8 (.int .w32 true)) := rfl
private theorem h_mdQ_sh1_val : binding "mdQ.shape[1]" = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mdQ_sh2_val : binding "mdQ.shape[2]" = some (.param p1Name 16 (.int .w32 true)) := rfl
private theorem h_mdQ_sh3_val : binding "mdQ.shape[3]" = some (.param p1Name 20 (.int .w32 true)) := rfl
private theorem h_mdQ_st0_val : binding "mdQ.stride[0]" = some (.param p1Name 24 (.int .w64 true)) := rfl
private theorem h_mdQ_st1_val : binding "mdQ.stride[1]" = some (.param p1Name 32 (.int .w64 true)) := rfl
private theorem h_mdQ_st2_val : binding "mdQ.stride[2]" = some (.param p1Name 40 (.int .w64 true)) := rfl
private theorem h_mdQ_st3_val : binding "mdQ.stride[3]" = some (.compileTime 1) := rfl
private theorem h_mdQa_sh0_val : binding "mdQaccum.shape[0]" = some (.param p0Name 8 (.int .w32 true)) := rfl
private theorem h_mdQa_sh1_val : binding "mdQaccum.shape[1]" = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mdQa_sh2_val : binding "mdQaccum.shape[2]" = some (.param p0Name 16 (.int .w32 true)) := rfl
private theorem h_mdQa_st0_val : binding "mdQaccum.stride[0]" = some (.param p0Name 24 (.int .w64 true)) := rfl
private theorem h_mdQa_st1_val : binding "mdQaccum.stride[1]" = some (.param p0Name 32 (.int .w64 true)) := rfl
private theorem h_mdQa_st2_val : binding "mdQaccum.stride[2]" = some (.compileTime 1) := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 3. `LaunchFits`, `ViewForms`, `CutsHold`, & `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p1 : Param := params[1]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.head _)
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mdQaccum", _, 0, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[0]", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[1]", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[1]", _, 12, .int .w32 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[3]", _, 20, .int .w32 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ", _, 0, .pointer (.float .bf16), p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[1]", _, 32, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[0]", _, 24, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[2]", _, 40, .int .w64 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨rfl, by simp [TensorLayout.withBuffer, TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, Tolerance.elementMetByEqual]; norm_num⟩
    · exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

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

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hload_0  : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0   : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_0     : 0 ≤ paramInt L 0 .w64
  h0_64    : paramInt L 0 .w64 < 2 ^ 64
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24  : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hload_32 : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32  : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hload_40 : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40  : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hload_52 : MemRead.load L.param 52 .w32 = some (.int (paramInt L 52 .w32))
  hint_52  : MemRead.intAt? L.param 52 .w32 = some (paramInt L 52 .w32)
  h52_0    : 0 ≤ paramInt L 52 .w32
  h52_32   : paramInt L 52 .w32 < 2 ^ 32
  hload_60 : MemRead.load L.param 60 .w32 = some (.int ((sz.D : ℕ) : ℤ))
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hload_72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72  : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hload_80 : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80  : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hint_8   : MemRead.intAt? L.param 8 .w32 = some ((sz.B : ℕ) : ℤ)
  hint_12  : MemRead.intAt? L.param 12 .w32 = some ((sz.H : ℕ) : ℤ)
  hint_16  : MemRead.intAt? L.param 16 .w32 = some (((L.nctaid.x * 10240 : ℕ) : ℤ))
  hB_lt    : sz.B < 2 ^ 31
  hH_lt    : sz.H < 2 ^ 31
  hA2_lt   : L.nctaid.x * 10240 < 2 ^ 31
  hD_mod8  : sz.D % 8 = 0
  hD_le    : sz.D ≤ 128
  h_seq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = signedBits .w32 (paramInt L 52 .w32)
  h_gx     : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 52 .w32) + 80 - 1).tdiv 80
  h_gy     : L.nctaid.y = sz.H
  h_gz     : L.nctaid.z = sz.B
  h_mdQ_16 : paramInt L 40 .w64 % 16 = 0
  h_s0_8   : signedBits .w64 (paramInt L 64 .w64) % 8 = 0
  h_s1_8   : signedBits .w64 (paramInt L 72 .w64) % 8 = 0
  h_s2_8   : signedBits .w64 (paramInt L 80 .w64) % 8 = 0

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

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_eq_signed32 {x y : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (hy0 : 0 ≤ y) (hy32 : y < 2 ^ 32) (h : signedBits .w32 x = signedBits .w32 y) : x = y := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  let fp0 : Param := params[0]'(by decide)
  let fp1 : Param := params[1]'(by decide)
  have hfp0 : fp0 ∈ params := List.Mem.head _
  have hfp1 : fp1 ∈ params := List.Mem.tail _ (List.Mem.head _)
  have f0  := cuda_param_facts hC (srcName := "mdQaccum") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f8  := cuda_param_facts hC (srcName := "mdQaccum.shape[0]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f12 := cuda_param_facts hC (srcName := "mdQaccum.shape[1]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f16 := cuda_param_facts hC (srcName := "mdQaccum.shape[2]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f24 := cuda_param_facts hC (srcName := "mdQaccum.stride[0]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f32 := cuda_param_facts hC (srcName := "mdQaccum.stride[1]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f40 := cuda_param_facts hC (srcName := "mdQ") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f48 := cuda_param_facts hC (srcName := "mdQ.shape[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f52 := cuda_param_facts hC (srcName := "mdQ.shape[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f56 := cuda_param_facts hC (srcName := "mdQ.shape[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f60 := cuda_param_facts hC (srcName := "mdQ.shape[3]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f64 := cuda_param_facts hC (srcName := "mdQ.stride[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f72 := cuda_param_facts hC (srcName := "mdQ.stride[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f80 := cuda_param_facts hC (srcName := "mdQ.stride[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  simp only [fp0, fp1, params, List.getElem_cons_zero, List.getElem_cons_succ, Width.bits,
    Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f0 f8 f12 f16 f24 f32 f40 f48 f52 f56 f60 f64 f72 f80
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, hD8, hDle, hSh, hAl, _, hSeq, _, _, _, hB, hH, hD, _, hGrid⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name,
    h_mdQ_sh0_str, h_mdQ_sh1_str, h_mdQ_sh2_str, h_mdQ_sh3_str,
    h_mdQ_st0_str, h_mdQ_st1_str, h_mdQ_st2_str, h_mdQ_st3_str,
    h_mdQa_sh0_str, h_mdQa_sh1_str, h_mdQa_sh2_str,
    h_mdQa_st0_str, h_mdQa_st1_str, h_mdQa_st2_str,
    h_mdQ_sh0_val, h_mdQ_sh1_val, h_mdQ_sh2_val, h_mdQ_sh3_val,
    h_mdQ_st0_val, h_mdQ_st1_val, h_mdQ_st2_val, h_mdQ_st3_val,
    h_mdQa_sh0_val, h_mdQa_sh1_val, h_mdQa_sh2_val,
    h_mdQa_st0_val, h_mdQa_st1_val, h_mdQa_st2_val,
    f0.2.1, f8.2.1, f12.2.1, f16.2.1, f24.2.1, f32.2.1,
    f40.2.1, f48.2.1, f52.2.1, f56.2.1, f60.2.1, f64.2.1, f72.2.1, f80.2.1] at hD8 hDle hSh hAl hSeq hB hH hD hGrid
  simp only [Option.isSome_some, ↓reduceIte] at hD8 hDle hSh hAl hSeq hB hH hD hGrid
  have hB_s := f48.2.2; have hH_s := f56.2.2; have hD_s := f60.2.2
  have hA0_s := f8.2.2; have hA1_s := f12.2.2; have hA2_s := f16.2.2
  have hS_s := f52.2.2
  have hD_eq : paramInt L 60 .w32 = (sz.D : ℤ) := (signed32_eq_nat f60.2.2.1 f60.2.2.2 hD.2).1
  have hB_eq : paramInt L 48 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 := signed32_eq_nat f48.2.2.1 f48.2.2.2 hB.2
  have hH_eq : paramInt L 56 .w32 = (sz.H : ℤ) ∧ sz.H < 2 ^ 31 := signed32_eq_nat f56.2.2.1 f56.2.2.2 hH.2
  obtain ⟨hSh0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hSh1, hSh⟩ := of_ite_not_zero hSh
  have hSh2 := of_ite_one_zero hSh
  have ⟨h40_dvd, _, hAl_rem⟩ : 16 ∣ paramInt L 40 .w64 ∧ 16 ∣ paramInt L 0 .w64 ∧
      ((if ¬8 ∣ signedBits .w64 (paramInt L 64 .w64) then some (SrcValue.int (𝕜 := 𝕜) 0)
        else if ¬8 ∣ signedBits .w64 (paramInt L 72 .w64) then some (.int 0)
        else if ¬8 ∣ signedBits .w64 (paramInt L 80 .w64) then some (.int 0)
        else if ¬4 ∣ signedBits .w64 (paramInt L 24 .w64) then some (.int 0)
        else some (.int (if 4 ∣ signedBits .w64 (paramInt L 32 .w64) then 1 else 0))) = some (.int 1) ∨
       ∃ x, (if ¬8 ∣ signedBits .w64 (paramInt L 64 .w64) then some (SrcValue.int (𝕜 := 𝕜) 0)
        else if ¬8 ∣ signedBits .w64 (paramInt L 72 .w64) then some (.int 0)
        else if ¬8 ∣ signedBits .w64 (paramInt L 80 .w64) then some (.int 0)
        else if ¬4 ∣ signedBits .w64 (paramInt L 24 .w64) then some (.int 0)
        else some (.int (if 4 ∣ signedBits .w64 (paramInt L 32 .w64) then 1 else 0))) = some (.real x) ∧
         x = (((1 : ℤ) : 𝕜) : ExtReal 𝕜)) := by
    rcases hAl with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨a, b, Or.inl c⟩
    · exact ⟨a, b, Or.inr c⟩
  obtain ⟨hAl2, hAl_rem⟩ := of_ite_not_zero hAl_rem
  obtain ⟨hAl3, hAl_rem⟩ := of_ite_not_zero hAl_rem
  obtain ⟨hAl4, _⟩ := of_ite_not_zero hAl_rem
  have hAl_parts :
      paramInt L 40 .w64 % 16 = 0 ∧
      signedBits .w64 (paramInt L 64 .w64) % 8 = 0 ∧
      signedBits .w64 (paramInt L 72 .w64) % 8 = 0 ∧
      signedBits .w64 (paramInt L 80 .w64) % 8 = 0 :=
    ⟨Int.emod_eq_zero_of_dvd h40_dvd, Int.emod_eq_zero_of_dvd hAl2,
     Int.emod_eq_zero_of_dvd hAl3, Int.emod_eq_zero_of_dvd hAl4⟩
  have hA0_eq : paramInt L 8 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f8.2.2.1 f8.2.2.2 f48.2.2.1 f48.2.2.2 hSh0).trans hB_eq.1
  have hA1_eq : paramInt L 12 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f12.2.2.1 f12.2.2.2 f56.2.2.1 f56.2.2.2 hSh1).trans hH_eq.1
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  have hgx : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 52 .w32) + 80 - 1).tdiv 80 := hGx
  have hgy : L.nctaid.y = sz.H := by
    have h1 := (signed32_eq_nat f56.2.2.1 f56.2.2.2 hGy.symm).1
    exact Int.ofNat.inj (h1.symm.trans hH_eq.1)
  have hgz : L.nctaid.z = sz.B := by
    have h1 := (signed32_eq_nat f48.2.2.1 f48.2.2.2 hGz.symm).1
    exact Int.ofNat.inj (h1.symm.trans hB_eq.1)
  have hA2_eq : paramInt L 16 .w32 = ((L.nctaid.x * 10240 : ℕ) : ℤ) ∧ L.nctaid.x * 10240 < 2 ^ 31 := by
    rw [← hgx] at hSh2
    have hSh2' : signedBits .w32 (paramInt L 16 .w32) = ((L.nctaid.x * 10240 : ℕ) : ℤ) := by
      push_cast; linarith
    exact signed32_eq_nat f16.2.2.1 f16.2.2.2 hSh2'
  have hD8' : sz.D % 8 = 0 := by clear hAl hAl_rem hSh hSh0 hSh1 hSh2 hGx hGy hGz hSeq; omega
  have hDle' : sz.D ≤ 128 := by clear hAl hAl_rem hSh hSh0 hSh1 hSh2 hGx hGy hGz hSeq; omega
  have hload_60 := f60.1; rw [hD_eq] at hload_60
  have hint_8 := f8.2.1; rw [hA0_eq] at hint_8
  have hint_12 := f12.2.1; rw [hA1_eq] at hint_12
  have hint_16 := f16.2.1; rw [hA2_eq.1] at hint_16
  have hSeq' : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = signedBits .w32 (paramInt L 52 .w32) := fun b => (hSeq b).2.symm
  exact ⟨f0.1, f0.2.1, f0.2.2.1, f0.2.2.2,
    f24.1, f24.2.1, f32.1, f32.2.1,
    f40.1, f40.2.1, f52.1, f52.2.1, f52.2.2.1, f52.2.2.2,
    hload_60, f64.1, f64.2.1, f72.1, f72.2.1, f80.1, f80.2.1,
    hint_8, hint_12, hint_16, hB_eq.2, hH_eq.2, hA2_eq.2,
    hD8', hDle', hSeq', hgx, hgy, hgz,
    hAl_parts.1, hAl_parts.2.1, hAl_parts.2.2.1, hAl_parts.2.2.2⟩

private theorem pre_seq_facts {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz) (b : Fin sz.B) :
    paramInt L 52 .w32 = (sz.seqlen_q b : ℤ) ∧ sz.seqlen_q b < 2 ^ 31 ∧
      L.nctaid.x = (sz.seqlen_q b + 79) / 80 := by
  have hs := F.h_seq b
  have h52_0 := F.h52_0; have h52_32 := F.h52_32
  have hgx := F.h_gx
  rw [← hs] at hgx
  have htdiv : (((sz.seqlen_q b : ℕ) : ℤ) + 80 - 1).tdiv 80 = (((sz.seqlen_q b : ℕ) : ℤ) + 79) / 80 := by
    have : (((sz.seqlen_q b : ℕ) : ℤ) + 80 - 1) = (((sz.seqlen_q b : ℕ) : ℤ) + 79) := by omega
    rw [this, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rw [htdiv] at hgx
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hs
  split_ifs at hs <;> omega

/-! ## 4. Shared Thread/Index/Address Evaluation Helpers -/

private theorem eval_write_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t) :
    let env := cutIterEnv cuts L cid t none 0
    have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
    let S := sz.seqlen_q ⟨cid.z, hBpos⟩
    evalInt env M₀ t0 = some ((t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t1 = some ((S - cid.x * 80 : ℕ) : ℤ) ∧
    evalInt env M₀ t2 = some (((t % 16) * 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t3 = some (if (t % 16) * 8 < sz.D then 1 else 0) ∧
    evalInt env M₀ t5 = some ((cid.x * 80 + t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t6 = some (cid.z : ℤ) ∧
    evalInt env M₀ t7 = some (cid.y : ℤ) ∧
    evalInt env M₀ t8 = some (((t % 16) * 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t9 = some ((paramInt L 64 .w64 * (cid.z : ℤ) +
      paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) := by
  intro env hBpos S
  have ⟨h52_eq, hS_lt, hgx_eq⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have hcx_lt : cid.x < (S + 79) / 80 := hgx_eq ▸ hg.1
  have hcy_lt : cid.y < sz.H := F.h_gy ▸ hg.2.1
  have ht_lt : t < 256 := hg.2.2.2
  have hcx_80_lt : cid.x * 80 < S := by omega
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hD_le := F.hD_le
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcx : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp52 : evalInt env M₀ (.var (.param 52 .w32)) = some (S : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal,
      F.hload_52, h52_eq, S]
  have hp60 : evalInt env M₀ (.var (.param 60 .w32)) = some (sz.D : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_60]
  have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_64]
  have hp80 : evalInt env M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_80]
  have ht0 : evalInt env M₀ t0 = some ((t / 16 : ℕ) : ℤ) := by
    exact (evalInt_shr32_u (k := 4) (by decide) htid).trans (by rw [Option.some.injEq]; omega)
  have ht1 : evalInt env M₀ t1 = some ((S - cid.x * 80 : ℕ) : ℤ) := by
    rw [t1, evalInt_madLo32 hcx (evalInt_const _ _ 4294967216) hp52, Option.some.injEq]
    have hmod : (cid.x : ℤ) * 4294967216 + (S : ℤ) = ((S - cid.x * 80 : ℕ) : ℤ) + (cid.x : ℤ) * 2 ^ 32 := by omega
    rw [hmod, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hshl3 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 3)) = some ((t * 8 : ℕ) : ℤ) := by
    exact (evalInt_shl32 (k := 3) (by decide) htid).trans (by rw [Option.some.injEq]; omega)
  have ht2 : evalInt env M₀ t2 = some (((t % 16) * 8 : ℕ) : ℤ) := by
    rw [t2, evalInt_and32_b hshl3 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    have hand : ∀ n < 256, (n * 8) &&& 120 = (n % 16) * 8 := by decide
    exact_mod_cast hand t ht_lt
  have ht3 : evalInt env M₀ t3 = some (if (t % 16) * 8 < sz.D then 1 else 0) := by
    rw [t3, evalInt_pnot (evalInt_setp_s ht2 hp60),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  have hmw : evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 80)) =
      some ((cid.x * 80 : ℕ) : ℤ) := by
    rw [evalInt_mulWide_u32 hcx (evalInt_const _ _ 80) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    push_cast; rfl
  have hcvt0 : evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t0) = some ((t / 16 : ℕ) : ℤ) := by
    rw [evalInt_cvt_u32_u64 ht0 (by omega) (by omega)]
  have ht5 : evalInt env M₀ t5 = some ((cid.x * 80 + t / 16 : ℕ) : ℤ) := by
    rw [t5, evalInt_or64_b hmw hcvt0 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    have hor := or_eq_add_of_dvd (a := cid.x * 80) (b := t / 16) 4 ⟨cid.x * 5, by ring⟩ (by omega)
    exact_mod_cast hor
  have ht6 : evalInt env M₀ t6 = some (cid.z : ℤ) := by
    rw [t6, evalInt_cvt_u32_u64 hcz (by omega) (by omega)]
  have ht7 : evalInt env M₀ t7 = some (cid.y : ℤ) := by
    rw [t7, evalInt_cvt_u32_u64 hcy (by omega) (by omega)]
  have ht8 : evalInt env M₀ t8 = some (((t % 16) * 8 : ℕ) : ℤ) := by
    rw [t8, evalInt_cvt_u32_u64 ht2 (by omega) (by omega)]
  have hmad1 := evalInt_madLo64 (bas := .s) hp80 ht7 ht8
  have ht9 : evalInt env M₀ t9 = some ((paramInt L 64 .w64 * (cid.z : ℤ) +
      paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) := by
    rw [t9, evalInt_madLo64 (bas := .s) hp64 ht6 hmad1, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
  exact ⟨ht0, ht1, ht2, ht3, ht5, ht6, ht7, ht8, ht9⟩

private theorem eval_rowGuard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t r : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t)
    (hr : r ∈ ([0, 16, 32, 48, 64] : List ℕ)) :
    HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (rowGuard r) ↔
      cid.x * 80 + t / 16 + r < sz.seqlen_q ⟨cid.z, F.h_gz ▸ hg.2.2.1⟩ ∧ (t % 16) * 8 < sz.D := by
  have ⟨ht0, ht1, _, ht3, _, _, _, _, _⟩ := eval_write_core F (M₀ := M₀) (cuts := cuts) hg
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have ⟨_, hS_lt, hgx_eq⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have ht_lt : t < 256 := hg.2.2.2
  have hcx_lt : cid.x < (sz.seqlen_q ⟨cid.z, hBpos⟩ + 79) / 80 := hgx_eq ▸ hg.1
  have hr_eval : evalInt (cutIterEnv cuts L cid t none 0) M₀
      (if r = 0 then t0 else SymTerm.app2 (Fn2.ibin IBin.or ⟨.b, .w32⟩) t0 (.const (r : ℤ))) =
      some ((t / 16 + r : ℕ) : ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hor16 : ∀ (q : ℕ), q < 16 → ∀ (k : ℕ), (q ||| k * 16) = q + k * 16 := fun q hq k => by
      have h := or_eq_add_of_dvd (a := k * 16) (b := q) 4 ⟨k, by ring⟩ hq
      rw [Nat.or_comm] at h; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simpa using ht0
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact (evalInt_or32_b ht0 (evalInt_const _ _ 16) (by omega) (by omega) (by decide) (by decide)).trans
        (by rw [Option.some.injEq]; exact_mod_cast hor16 (t / 16) (by omega) 1)
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact (evalInt_or32_b ht0 (evalInt_const _ _ 32) (by omega) (by omega) (by decide) (by decide)).trans
        (by rw [Option.some.injEq]; exact_mod_cast hor16 (t / 16) (by omega) 2)
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact (evalInt_or32_b ht0 (evalInt_const _ _ 48) (by omega) (by omega) (by decide) (by decide)).trans
        (by rw [Option.some.injEq]; exact_mod_cast hor16 (t / 16) (by omega) 3)
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact (evalInt_or32_b ht0 (evalInt_const _ _ 64) (by omega) (by omega) (by decide) (by decide)).trans
        (by rw [Option.some.injEq]; exact_mod_cast hor16 (t / 16) (by omega) 4)
  have hr_le : r ≤ 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  have hge := evalInt_setp_s (c := .ge) (w := .w32) hr_eval ht1
  have hnot := evalInt_pnot hge
  rw [rowGuard, holdsIn_pbin_and_iff hnot ht3]
  rw [toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by omega) (by simp [Width.bits]; omega)]
  simp only [Cmp.eval, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; split_ifs at h1 h2 <;> omega
  · intro ⟨h1, h2⟩; split_ifs <;> omega

private theorem eval_write_idx_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t r c : ℕ} (F : PreFacts L sz) (hg : InGrid L 256 cid t)
    (hr : r ∈ ([0, 16, 32, 48, 64] : List ℕ)) (hc : c ∈ ([0, 2, 4, 6] : List ℕ)) :
    let env := cutIterEnv cuts L cid t none 0
    let row := cid.x * 80 + t / 16 + r
    let col := (t % 16) * 8 + c
    (mkWrite r c).elem.indicesAt env M₀ = some [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)] ∧
    evalInt env M₀ (mkWrite r c).addr =
      some ((paramInt L 40 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col : ℤ)) * 2) % 2 ^ 64) := by
  intro env row col
  have ⟨_, _, _, _, ht5, _, _, ht8, ht9⟩ := eval_write_core F (M₀ := M₀) (cuts := cuts) hg
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have ⟨_, hS_lt, hgx_eq⟩ := pre_seq_facts F ⟨cid.z, hBpos⟩
  have hcx_lt : cid.x < (sz.seqlen_q ⟨cid.z, hBpos⟩ + 79) / 80 := hgx_eq ▸ hg.1
  have ht_lt : t < 256 := hg.2.2.2
  have hr_le : r ≤ 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  have hc_le : c ≤ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp40 : evalInt env M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_40]
  have hp72 : evalInt env M₀ (.var (.param 72 .w64)) = some (paramInt L 72 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_72]
  have hrow_idx : evalInt env M₀ (rowIdx r) = some (row : ℤ) := by
    unfold rowIdx; split_ifs with h0
    · subst h0; simpa [row] using ht5
    · rw [evalInt_add64 (evalInt_const _ _ _) ht5, Option.some.injEq]
      have : (r : ℤ) + ((cid.x * 80 + t / 16 : ℕ) : ℤ) = (row : ℤ) := by dsimp [row]; omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hcol_idx : evalInt env M₀ (colIdx c) = some (col : ℤ) := by
    unfold colIdx; split_ifs with h0
    · subst h0; simpa [col] using ht8
    · rw [evalInt_add64 (evalInt_const _ _ _) ht8, Option.some.injEq]
      have : (c : ℤ) + (((t % 16) * 8 : ℕ) : ℤ) = (col : ℤ) := by dsimp [col]; omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrow_a : evalInt env M₀ (if r = 0 then t5 else SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) t5 (.const (r : ℤ))) =
      some (row : ℤ) := by
    split_ifs with h0
    · subst h0; simpa [row] using ht5
    · rw [evalInt_add64 ht5 (evalInt_const _ _ _), Option.some.injEq]
      have : ((cid.x * 80 + t / 16 : ℕ) : ℤ) + (r : ℤ) = (row : ℤ) := (Nat.cast_add _ _).symm
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmad := evalInt_madLo64 (bas := .s) hrow_a hp72 ht9
  have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 1)) =
      some ((((row : ℤ) * paramInt L 72 .w64 + (paramInt L 64 .w64 * (cid.z : ℤ) +
        paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64) :=
    evalInt_shl64 (k := 1) (by decide) hmad
  have hbase : evalInt env M₀ (rowAddr r) =
      some ((paramInt L 40 .w64 + ((cid.z : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
        (cid.y : ℤ) * paramInt L 80 .w64 + (((t % 16) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [rowAddr, evalInt_add64 hp40 hshl, Option.some.injEq]
    have h1 : (((row : ℤ) * paramInt L 72 .w64 + (paramInt L 64 .w64 * (cid.z : ℤ) +
        paramInt L 80 .w64 * (cid.y : ℤ) + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64 =
        (((cid.z : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
        (cid.y : ℤ) * paramInt L 80 .w64 + (((t % 16) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [Int.mul_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
      congr 1; ring
    rw [Int.add_emod, h1, Int.emod_emod, ← Int.add_emod]
  have haddr : evalInt env M₀ (writeAddr r c) =
      some ((paramInt L 40 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col : ℤ)) * 2) % 2 ^ 64) := by
    have hmod_s : ∀ z : ℤ, signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := fun z => by
      rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z
    have hfull : (paramInt L 40 .w64 + ((cid.z : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
        (cid.y : ℤ) * paramInt L 80 .w64 + (col : ℤ)) * 2) % 2 ^ 64 =
        (paramInt L 40 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
        (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col : ℤ)) * 2) % 2 ^ 64 := by
      have hm : ∀ a b : ℤ, (a * signedBits .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := fun a b => by
        rw [Int.mul_emod, hmod_s, ← Int.mul_emod]
      have haddL : ∀ x y : ℤ, (x % 2 ^ 64 + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have haddR : ∀ x y : ℤ, (x + y % 2 ^ 64) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have hsum : ((cid.z : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
          (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (col : ℤ)) % 2 ^ 64 =
          ((cid.z : ℤ) * paramInt L 64 .w64 + (row : ℤ) * paramInt L 72 .w64 +
          (cid.y : ℤ) * paramInt L 80 .w64 + (col : ℤ)) % 2 ^ 64 := by
        conv_lhs =>
          rw [Int.add_emod (_ + _ + _) (col : ℤ),
              Int.add_emod (_ + _) ((cid.y : ℤ) * _),
              Int.add_emod ((cid.z : ℤ) * _) ((row : ℤ) * _),
              hm, hm, hm,
              ← Int.add_emod ((cid.z : ℤ) * _) ((row : ℤ) * _),
              ← Int.add_emod (_ + _) ((cid.y : ℤ) * _),
              ← Int.add_emod (_ + _ + _) (col : ℤ)]
      rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]
    unfold writeAddr; split_ifs with h0
    · subst h0; rw [hbase, Option.some.injEq, ← hfull]; rfl
    · rw [evalInt_add64 hbase (evalInt_const _ _ _), Option.some.injEq, ← hfull]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; dsimp [col]; omega
  exact ⟨by simp [mkWrite, ViewElem.indicesAt, hcz, hrow_idx, hcy, hcol_idx], haddr⟩

/-! ## 5. `WritesLand`, `ReadEventsLand`, `OneWriter`, `PresentElementsWritten` (under `CudaLaunchFits`) -/

private theorem mdQ_cell_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[0]? = some view) {f_layout} (hfl : view.f_layout = some f_layout)
    (e : view.shape.Index) :
    ∃ eb ei eh ed : ℤ, e.toInts = [eb, ei, eh, ed] ∧
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
      some (.pointer (paramInt L 40 .w64 + (eb * signedBits .w64 (paramInt L 64 .w64) +
        ei * signedBits .w64 (paramInt L 72 .w64) +
        eh * signedBits .w64 (paramInt L 80 .w64) + ed) * 2) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb, ei, eh, ed, ⟨⟩⟩
  refine ⟨eb.val, ei.val, eh.val, ed.val, rfl, ?_⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name,
    h_mdQ_st0_str, h_mdQ_st1_str, h_mdQ_st2_str, h_mdQ_st3_str,
    h_mdQ_st0_val, h_mdQ_st1_val, h_mdQ_st2_val, h_mdQ_st3_val,
    F.hint_40, F.hint_64, F.hint_72, F.hint_80]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]

private theorem writes_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  have F := extract_pre_facts hC hpre
  intro w hw cid t hg
  rw [summary_ntid] at hg
  rw [summary_eq] at hw
  obtain ⟨r, hr, c, hc, rfl⟩ := mem_allWrites_iff.mp hw
  refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  dsimp only [mkWrite, LoopSummary.InIteration] at hit; subst hit
  have hgd' := (eval_rowGuard F hg hr).mp hgd
  have ⟨hidx', haddr'⟩ := eval_write_idx_addr F (M₀ := M₀) (cuts := cuts) hg hr hc
  have hD8 := F.hD_mod8
  have hc_even : c % 2 = 0 ∧ c ≤ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
  have hlay' := hlay
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, _, hidx', _, haddr', by dsimp [mkWrite]; decide, by dsimp [mkWrite]; decide, Or.inl ?_⟩
  intro k hk
  dsimp only [mkWrite] at hk
  refine ⟨?_, fun e he => ?_⟩
  · refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp only [Int.toNat_natCast, bumpLast]
    have hseq_eq : sz.seqlen_q ⟨((cid.z : ℤ)).toNat, by omega⟩ = sz.seqlen_q ⟨cid.z, hBpos⟩ := by
      congr 1
    exact ⟨⟨by omega, by rw [hseq_eq]; have := hgd'.1; omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · obtain ⟨eb, ei, eh, ed, he_eq, heval⟩ := mdQ_cell_eval F (M₀ := M₀) hlay' rfl rfl e
    rw [he_eq] at he
    simp only [bumpLast, List.cons.injEq, and_true] at he
    obtain ⟨heb, hei, heh, hed⟩ := he
    refine ⟨paramInt L 40 .w64 + (eb * signedBits .w64 (paramInt L 64 .w64) +
        ei * signedBits .w64 (paramInt L 72 .w64) +
        eh * signedBits .w64 (paramInt L 80 .w64) + ed) * 2,
      .float .bf16, .w16, heval, rfl, by dsimp [mkWrite]; rfl, ?_, Or.inr ?_⟩
    · dsimp only [Width.bytes]; congr 1; rw [heb, hei, heh, hed]; ring
    · dsimp only [mkWrite, Width.bytes]
      push_cast
      rw [heb, hei, heh, hed]
      obtain ⟨k40, hk40⟩ := Int.dvd_of_emod_eq_zero F.h_mdQ_16
      obtain ⟨k0, hk0⟩ := Int.dvd_of_emod_eq_zero F.h_s0_8
      obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero F.h_s1_8
      obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero F.h_s2_8
      obtain ⟨kc, hkc⟩ : ∃ kc : ℕ, c = 2 * kc := ⟨c / 2, by omega⟩
      have hdiv4 : paramInt L 40 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
          ((cid.x * 80 + t / 16 + r : ℕ) : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
          ((((t % 16) * 8 + c : ℕ) : ℤ) + (k : ℤ))) * 2 - (k : ℤ) * 2 =
          4 * (4 * k40 + (cid.z : ℤ) * 4 * k0 + ((cid.x * 80 + t / 16 + r : ℕ) : ℤ) * 4 * k1 +
            (cid.y : ℤ) * 4 * k2 + ((t % 16 : ℕ) : ℤ) * 4 + (kc : ℤ)) := by
        rw [hk40, hk0, hk1, hk2, hkc]; push_cast; ring
      rw [hdiv4]; omega

/-! ## 6. `ReadEventsLand` (under `CudaLaunchFits`, via `BufferCell` + Mixed-Radix Bijection) -/

private theorem mdQaccum_buffer_facts {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[0]? = some view) :
    view.hasBuffer binding params L = true ∧
    ∀ (b h flat : ℕ), b < sz.B → h < sz.H → flat < L.nctaid.x * 10240 →
      view.BufferCell params binding L
        (paramInt L 0 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          (h : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (flat : ℤ)) * 4) .w32 := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hdims : bufferDims binding params L "mdQaccum" =
      some [(((sz.B : ℕ) : ℤ), signedBits .w64 (paramInt L 24 .w64)),
            (((sz.H : ℕ) : ℤ), signedBits .w64 (paramInt L 32 .w64)),
            (((L.nctaid.x * 10240 : ℕ) : ℤ), 1)] := by
    have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hA2_lt := F.hA2_lt
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mdQaccum.shape[0]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_sh0_val, F.hint_8]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L "mdQaccum.shape[1]" = some (.int (sz.H : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_sh1_val, F.hint_12]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L "mdQaccum.shape[2]" = some (.int ((L.nctaid.x * 10240 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_sh2_val, F.hint_16]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L "mdQaccum.stride[0]" = some (.int (signedBits .w64 (paramInt L 24 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_st0_val, F.hint_24]
    have ht1 : srcVar binding params L "mdQaccum.stride[1]" = some (.int (signedBits .w64 (paramInt L 32 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_st1_val, F.hint_32]
    have ht2 : srcVar binding params L "mdQaccum.stride[2]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, h_mdQa_st2_val]
    have hs0' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 0 ++ "]") = some (.int (sz.B : ℤ)) := hs0
    have hs1' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := hs1
    have hs2' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 2 ++ "]") = some (.int ((L.nctaid.x * 10240 : ℕ) : ℤ)) := hs2
    have ht0' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 0 ++ "]") = some (.int (signedBits .w64 (paramInt L 24 .w64))) := ht0
    have ht1' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 32 .w64))) := ht1
    have ht2' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 2 ++ "]") = some (.int 1) := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 0 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, F.hint_0]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, hdims, h_mdQa_sh0_val], ?_⟩
  intro b h flat hb hh hflat
  refine Or.inl ⟨"mdQaccum", rfl, paramInt L 0 .w64, .float .fp32, hbase, rfl, _, hdims,
    [(b : ℤ), (h : ℤ), (flat : ℤ)], ?_, ?_⟩
  · exact List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]
    ring

private theorem mdQaccum_sm90_digits (cx b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 4) (hb3 : b3 < 8)
    (hb4 : b4 < 4) (hb5 : b5 < 10) (hb6 : b6 < 2) :
    let rowV := b0 + b2 * 2 + b5 * 8 + cx * 80
    let colV := b1 * 8 + b3 + b4 * 16 + b6 * 64
    rowV / 80 * (80 * 128) +
      (colV / 64 * (80 * 64) + rowV % 80 / 8 * 512 +
       colV % 64 / 16 * 128 + colV % 8 * 16 +
       rowV % 80 % 8 / 2 * 4 + colV % 16 / 8 * 2 + rowV % 80 % 2) =
      cx * 10240 + (b0 + 2 * b1 + 4 * b2 + 16 * b3 + 128 * b4 + 512 * b5 + 5120 * b6) := by
  intro rowV colV
  have h1 : rowV / 80 = cx := by dsimp [rowV]; omega
  have h2 : rowV % 80 = b0 + b2 * 2 + b5 * 8 := by dsimp [rowV]; omega
  have h3 : rowV % 80 / 8 = b5 := by rw [h2]; omega
  have h4 : rowV % 80 % 8 / 2 = b2 := by rw [h2]; omega
  have h5 : rowV % 80 % 2 = b0 := by rw [h2]; omega
  have h6 : colV / 64 = b6 := by dsimp [colV]; omega
  have h7 : colV % 64 / 16 = b4 := by dsimp [colV]; omega
  have h8 : colV % 16 / 8 = b1 := by dsimp [colV]; omega
  have h9 : colV % 8 = b3 := by dsimp [colV]; omega
  rw [h1, h3, h4, h5, h6, h7, h8, h9]; ring

private theorem mdQaccum_sm90_r0_decomp (r0 : ℕ) (hr0 : r0 < 10240) :
    r0 % 2 + 2 * ((r0 / 2) % 2) + 4 * ((r0 / 4) % 4) + 16 * ((r0 / 16) % 8) +
      128 * ((r0 / 128) % 4) + 512 * ((r0 / 512) % 10) + 5120 * ((r0 / 5120) % 2) = r0 := by
  have e1 : r0 = r0 % 2 + 2 * (r0 / 2) := by omega
  have e2 : r0 / 2 = (r0 / 2) % 2 + 2 * (r0 / 4) := by omega
  have e3 : r0 / 4 = (r0 / 4) % 4 + 4 * (r0 / 16) := by omega
  have e4 : r0 / 16 = (r0 / 16) % 8 + 8 * (r0 / 128) := by omega
  have e5 : r0 / 128 = (r0 / 128) % 4 + 4 * (r0 / 512) := by omega
  have e6 : r0 / 512 = (r0 / 512) % 10 + 10 * (r0 / 5120) := by omega
  have e7 : r0 / 5120 = (r0 / 5120) % 2 := by omega
  omega

private theorem mdQaccum_sm90_bijection (cx r0 : ℕ) (hr0 : r0 < 10240) :
    let rowV := r0 % 2 + ((r0 / 4) % 4) * 2 + ((r0 / 512) % 10) * 8 + cx * 80
    let colV := ((r0 / 2) % 2) * 8 + (r0 / 16) % 8 + ((r0 / 128) % 4) * 16 + ((r0 / 5120) % 2) * 64
    rowV / 80 * (80 * 128) +
      (colV / 64 * (80 * 64) + rowV % 80 / 8 * 512 +
       colV % 64 / 16 * 128 + colV % 8 * 16 +
       rowV % 80 % 8 / 2 * 4 + colV % 16 / 8 * 2 + rowV % 80 % 2) = cx * 10240 + r0 := by
  have h := mdQaccum_sm90_digits cx (r0 % 2) ((r0 / 2) % 2) ((r0 / 4) % 4)
    ((r0 / 16) % 8) ((r0 / 128) % 4) ((r0 / 512) % 10) ((r0 / 5120) % 2)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))
  rw [mdQaccum_sm90_r0_decomp r0 hr0] at h
  exact h

private theorem read_events_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ rd ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts rd := by
  have F := extract_pre_facts hC hpre
  intro rd hrd
  rw [summary_eq] at hrd
  obtain ⟨g, hg10, lane, hl4, rfl⟩ := mem_allReads_iff.mp hrd
  intro cid t hg
  rw [summary_ntid] at hg
  refine ⟨trivial, fun iter hit _ layout hlay => ?_⟩
  dsimp only [mkRead, LoopSummary.InIteration] at hit; subst hit
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have ⟨hhasBuf, hBufCell⟩ := mdQaccum_buffer_facts F (hlay := rfl) (hv := rfl)
  set env := cutIterEnv cuts L cid t none 0
  have hBpos : cid.z < sz.B := F.h_gz ▸ hg.2.2.1
  have hHpos : cid.y < sz.H := F.h_gy ▸ hg.2.1
  have ht_lt : t < 256 := hg.2.2.2
  have hcx_lt : cid.x < L.nctaid.x := hg.1
  have hA2_lt := F.hA2_lt
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt
  -- Evaluate t78 and readV g lane
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcx : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hcz : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp0 : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_0]
  have hp24 : evalInt env M₀ (.var (.param 24 .w64)) = some (paramInt L 24 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_24]
  have hp32 : evalInt env M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
    simp [env, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_32]
  have hshl2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2)) = some ((t * 4 : ℕ) : ℤ) := by
    exact (evalInt_shl32 (k := 2) (by decide) htid).trans (by rw [Option.some.injEq]; omega)
  have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 10240)) =
      some ((cid.x * 10240 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 hcx (evalInt_const _ _ 10240), Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hor32 : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2))
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 10240))) =
      some ((cid.x * 10240 + t * 4 : ℕ) : ℤ) := by
    rw [evalInt_or32_b hshl2 hmul (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    have hor := or_eq_add_of_dvd (a := cid.x * 10240) (b := t * 4) 10 ⟨cid.x * 10, by ring⟩ (by omega)
    rw [Nat.or_comm] at hor; exact_mod_cast (by omega : (t * 4 ||| cid.x * 10240) = cid.x * 10240 + t * 4)
  have ht78 : evalInt env M₀ t78 = some ((cid.x * 10240 + t * 4 : ℕ) : ℤ) := by
    rw [t78, evalInt_cvt_u32_u64 hor32 (by omega) (by omega)]
  set r0 : ℕ := t * 4 + 1024 * g + lane
  have hr0_lt : r0 < 10240 := by omega
  set flat : ℕ := cid.x * 10240 + r0
  have hflat_lt : flat < L.nctaid.x * 10240 := by omega
  have hflat_31 : flat < 2 ^ 31 := by omega
  have hv : evalInt env M₀ (readV g lane) = some (flat : ℤ) := by
    unfold readV; split_ifs with h0
    · rcases h0 with ⟨rfl, rfl⟩; simpa [flat, r0] using ht78
    · rw [evalInt_add64 (evalInt_const _ _ _) ht78, Option.some.injEq]
      have : ((1024 * g + lane : ℕ) : ℤ) + ((cid.x * 10240 + t * 4 : ℕ) : ℤ) = (flat : ℤ) := by
        dsimp [flat, r0]; push_cast; ring
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  -- Evaluate rowOfV and colOfV
  set rowV : ℕ := r0 % 2 + ((r0 / 4) % 4) * 2 + ((r0 / 512) % 10) * 8 + cid.x * 80
  set colV : ℕ := ((r0 / 2) % 2) * 8 + (r0 / 16) % 8 + ((r0 / 128) % 4) * 16 + ((r0 / 5120) % 2) * 64
  have hrowV : evalInt env M₀ (rowOfV (readV g lane)) = some (rowV : ℤ) := by
    have hd4     := evalInt_div_s64 (d := 4) hv (by omega) (by omega) (by decide) (by decide)
    have hd512   := evalInt_div_s64 (d := 512) hv (by omega) (by omega) (by decide) (by decide)
    have hd10240 := evalInt_div_s64 (d := 10240) hv (by omega) (by omega) (by decide) (by decide)
    have hr2     := evalInt_rem_s64 (d := 2) hv (by omega) (by omega) (by decide) (by decide)
    have hr4     := evalInt_rem_s64 (d := 4) hd4 (by omega) (by omega) (by decide) (by decide)
    have hr10    := evalInt_rem_s64 (d := 10) hd512 (by omega) (by omega) (by decide) (by decide)
    have hm2  := evalInt_mulLo64 (bas := .s) hr4 (evalInt_const _ _ 2)
    have hm8  := evalInt_mulLo64 (bas := .s) hr10 (evalInt_const _ _ 8)
    have hm80 := evalInt_mulLo64 (bas := .s) hd10240 (evalInt_const _ _ 80)
    have ha1  := evalInt_add64 (bas := .s) hr2 hm2
    have ha2  := evalInt_add64 (bas := .s) ha1 hm8
    have ha3  := evalInt_add64 (bas := .s) ha2 hm80
    rw [rowOfV, ha3, Option.some.injEq]
    have hdiv1 : (flat : ℤ) / 10240 = (cid.x : ℤ) := by dsimp [flat]; omega
    have hdiv2 : (flat : ℤ) % 2 = (r0 % 2 : ℕ) := by dsimp [flat]; omega
    have hdiv3 : ((flat : ℤ) / 4) % 4 = ((r0 / 4) % 4 : ℕ) := by dsimp [flat]; omega
    have hdiv4 : ((flat : ℤ) / 512) % 10 = ((r0 / 512) % 10 : ℕ) := by dsimp [flat]; omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    have hm1 : (((r0 / 4) % 4 : ℕ) : ℤ) * 2 % 2 ^ 64 = (((r0 / 4) % 4 * 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hm2 : (((r0 / 512) % 10 : ℕ) : ℤ) * 8 % 2 ^ 64 = (((r0 / 512) % 10 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hm3 : (cid.x : ℤ) * 80 % 2 ^ 64 = ((cid.x * 80 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1, hm2, hm3]
    have hlt1 : (((r0 % 2 : ℕ) : ℤ) + (((r0 / 4) % 4 * 2 : ℕ) : ℤ)) % 2 ^ 64 =
        ((r0 % 2 + (r0 / 4) % 4 * 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hlt1]
    have hlt2 : (((r0 % 2 + (r0 / 4) % 4 * 2 : ℕ) : ℤ) + (((r0 / 512) % 10 * 8 : ℕ) : ℤ)) % 2 ^ 64 =
        ((r0 % 2 + (r0 / 4) % 4 * 2 + (r0 / 512) % 10 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hlt2]
    have hlt3 : (((r0 % 2 + (r0 / 4) % 4 * 2 + (r0 / 512) % 10 * 8 : ℕ) : ℤ) + ((cid.x * 80 : ℕ) : ℤ)) % 2 ^ 64 =
        (rowV : ℤ) := by
      dsimp [rowV]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact hlt3
  have hcolV : evalInt env M₀ (colOfV (readV g lane)) = some (colV : ℤ) := by
    have hd2    := evalInt_div_s64 (d := 2) hv (by omega) (by omega) (by decide) (by decide)
    have hd16   := evalInt_div_s64 (d := 16) hv (by omega) (by omega) (by decide) (by decide)
    have hd128  := evalInt_div_s64 (d := 128) hv (by omega) (by omega) (by decide) (by decide)
    have hd5120 := evalInt_div_s64 (d := 5120) hv (by omega) (by omega) (by decide) (by decide)
    have hr2    := evalInt_rem_s64 (d := 2) hd2 (by omega) (by omega) (by decide) (by decide)
    have hr8    := evalInt_rem_s64 (d := 8) hd16 (by omega) (by omega) (by decide) (by decide)
    have hr4    := evalInt_rem_s64 (d := 4) hd128 (by omega) (by omega) (by decide) (by decide)
    have hr2'   := evalInt_rem_s64 (d := 2) hd5120 (by omega) (by omega) (by decide) (by decide)
    have hm8  := evalInt_mulLo64 (bas := .s) hr2 (evalInt_const _ _ 8)
    have hm16 := evalInt_mulLo64 (bas := .s) hr4 (evalInt_const _ _ 16)
    have hm64 := evalInt_mulLo64 (bas := .s) hr2' (evalInt_const _ _ 64)
    have ha1  := evalInt_add64 (bas := .s) hm8 hr8
    have ha2  := evalInt_add64 (bas := .s) ha1 hm16
    have ha3  := evalInt_add64 (bas := .s) ha2 hm64
    rw [colOfV, ha3, Option.some.injEq]
    have hdiv1 : ((flat : ℤ) / 2) % 2 = ((r0 / 2) % 2 : ℕ) := by dsimp [flat]; omega
    have hdiv2 : ((flat : ℤ) / 16) % 8 = ((r0 / 16) % 8 : ℕ) := by dsimp [flat]; omega
    have hdiv3 : ((flat : ℤ) / 128) % 4 = ((r0 / 128) % 4 : ℕ) := by dsimp [flat]; omega
    have hdiv4 : ((flat : ℤ) / 5120) % 2 = ((r0 / 5120) % 2 : ℕ) := by dsimp [flat]; omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    have hm1 : (((r0 / 2) % 2 : ℕ) : ℤ) * 8 % 2 ^ 64 = (((r0 / 2) % 2 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hm2 : (((r0 / 128) % 4 : ℕ) : ℤ) * 16 % 2 ^ 64 = (((r0 / 128) % 4 * 16 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hm3 : (((r0 / 5120) % 2 : ℕ) : ℤ) * 64 % 2 ^ 64 = (((r0 / 5120) % 2 * 64 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm1, hm2, hm3]
    have hlt1 : ((((r0 / 2) % 2 * 8 : ℕ) : ℤ) + (((r0 / 16) % 8 : ℕ) : ℤ)) % 2 ^ 64 =
        (((r0 / 2) % 2 * 8 + (r0 / 16) % 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hlt1]
    have hlt2 : ((((r0 / 2) % 2 * 8 + (r0 / 16) % 8 : ℕ) : ℤ) + (((r0 / 128) % 4 * 16 : ℕ) : ℤ)) % 2 ^ 64 =
        (((r0 / 2) % 2 * 8 + (r0 / 16) % 8 + (r0 / 128) % 4 * 16 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hlt2]
    have hlt3 : ((((r0 / 2) % 2 * 8 + (r0 / 16) % 8 + (r0 / 128) % 4 * 16 : ℕ) : ℤ) +
        (((r0 / 5120) % 2 * 64 : ℕ) : ℤ)) % 2 ^ 64 = (colV : ℤ) := by
      dsimp [colV]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact hlt3
  -- Evaluate readAddr g lane
  have ht6 : evalInt env M₀ t6 = some (cid.z : ℤ) := by rw [t6, evalInt_cvt_u32_u64 hcz (by omega) (by omega)]
  have ht7 : evalInt env M₀ t7 = some (cid.y : ℤ) := by rw [t7, evalInt_cvt_u32_u64 hcy (by omega) (by omega)]
  have hmad1 := evalInt_madLo64 (bas := .s) hp32 ht7 ht78
  have hmad2 := evalInt_madLo64 (bas := .s) hp24 ht6 hmad1
  have hshl2_64 := evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad2
  simp only [Nat.cast_ofNat] at hshl2_64
  have ht79 : evalInt env M₀ t79 =
      some ((paramInt L 0 .w64 + ((cid.z : ℤ) * paramInt L 24 .w64 + (cid.y : ℤ) * paramInt L 32 .w64 +
        ((cid.x * 10240 + t * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [t79, evalInt_add64 hp0 hshl2_64, Option.some.injEq]
    have h1 : ((paramInt L 24 .w64 * (cid.z : ℤ) +
        (paramInt L 32 .w64 * (cid.y : ℤ) + ((cid.x * 10240 + t * 4 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
        (((cid.z : ℤ) * paramInt L 24 .w64 + (cid.y : ℤ) * paramInt L 32 .w64 +
        ((cid.x * 10240 + t * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [Int.mul_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
      congr 1; ring
    rw [Int.add_emod, h1, Int.emod_emod, ← Int.add_emod]
  have hmod_s : ∀ z : ℤ, signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := fun z => by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z
  have haddr : evalInt env M₀ (readAddr g lane) =
      some ((paramInt L 0 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (flat : ℤ)) * 4) % 2 ^ 64) := by
    have hbase_g : evalInt env M₀ (readBase g) =
        some ((paramInt L 0 .w64 + ((cid.z : ℤ) * paramInt L 24 .w64 + (cid.y : ℤ) * paramInt L 32 .w64 +
          ((cid.x * 10240 + t * 4 + 1024 * g : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
      unfold readBase; split_ifs with h0
      · subst h0; simpa using ht79
      · rw [evalInt_add64 ht79 (evalInt_const _ _ _), Option.some.injEq]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    have hfull : (paramInt L 0 .w64 + ((cid.z : ℤ) * paramInt L 24 .w64 + (cid.y : ℤ) * paramInt L 32 .w64 +
        (flat : ℤ)) * 4) % 2 ^ 64 =
        (paramInt L 0 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (flat : ℤ)) * 4) % 2 ^ 64 := by
      have hm : ∀ a b : ℤ, (a * signedBits .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := fun a b => by
        rw [Int.mul_emod, hmod_s, ← Int.mul_emod]
      have hsum : ((cid.z : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (flat : ℤ)) % 2 ^ 64 =
          ((cid.z : ℤ) * paramInt L 24 .w64 + (cid.y : ℤ) * paramInt L 32 .w64 + (flat : ℤ)) % 2 ^ 64 := by
        conv_lhs =>
          rw [Int.add_emod (_ + _) (flat : ℤ),
              Int.add_emod ((cid.z : ℤ) * _) ((cid.y : ℤ) * _),
              hm, hm,
              ← Int.add_emod ((cid.z : ℤ) * _) ((cid.y : ℤ) * _),
              ← Int.add_emod (_ + _) (flat : ℤ)]
      rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]
    unfold readAddr; split_ifs with h0
    · subst h0; rw [hbase_g, Option.some.injEq, ← hfull]; congr 1; dsimp [flat, r0]; push_cast; ring
    · rw [evalInt_add64 hbase_g (evalInt_const _ _ _), Option.some.injEq, ← hfull]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; dsimp [flat, r0]; push_cast; ring
  set p := paramInt L 0 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
    (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (flat : ℤ)) * 4
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (rowV : ℤ), (colV : ℤ)],
    by simp only [mkRead, ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind]
       change (((evalInt env M₀ _).bind fun _ => ((evalInt env M₀ _).bind fun _ => ((evalInt env M₀ _).bind fun _ => ((evalInt env M₀ _).bind fun _ => _).bind _).bind _).bind _) = _)
       rw [hcz, hcy, hrowV, hcolV]; rfl,
    p % 2 ^ 64, haddr, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  refine ⟨Or.inl ⟨hhasBuf, p, .w32, hBufCell cid.z cid.y flat hBpos hHpos hflat_lt, rfl, by simp⟩, fun e he => ?_⟩
  rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
  change [(eb.val : ℤ), (eh.val : ℤ), (ei.val : ℤ), (ed.val : ℤ)] =
    [(cid.z : ℤ), (cid.y : ℤ), (rowV : ℤ), (colV : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, heh, hei, hed⟩ := he
  refine ⟨p, .float .fp32, .w32, ?_, rfl, rfl, by simp, Or.inl rfl⟩
  dsimp only [memSpec, MemSpec.of]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name,
    h_mdQa_st0_str, h_mdQa_st1_str, h_mdQa_st0_val, h_mdQa_st1_val,
    F.hint_0, F.hint_24, F.hint_32]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, heh, hei, hed]
  -- Mixed-radix bijection: mdQaccum tile layout of (rowV, colV) = flat!
  have hbij_nat : rowV / 80 * (80 * 128) +
      (colV / 64 * (80 * 64) + rowV % 80 / 8 * 512 +
       colV % 64 / 16 * 128 + colV % 8 * 16 +
       rowV % 80 % 8 / 2 * 4 + colV % 16 / 8 * 2 + rowV % 80 % 2) = flat :=
    mdQaccum_sm90_bijection cid.x r0 hr0_lt
  have hbij : ((rowV : ℤ) / 80 * (80 * 128) +
      ((colV : ℤ) / 64 * (80 * 64) + (rowV : ℤ) % 80 / 8 * 512 +
       (colV : ℤ) % 64 / 16 * 128 + (colV : ℤ) % 8 * 16 +
       (rowV : ℤ) % 80 % 8 / 2 * 4 + (colV : ℤ) % 16 / 8 * 2 + (rowV : ℤ) % 80 % 2)) =
      (flat : ℤ) := by exact_mod_cast hbij_nat
  dsimp [p]
  simp only [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg rowV),
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg colV),
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg rowV),
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg colV),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (rowV : ℤ) (by decide : (80 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (colV : ℤ) (by decide : (64 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (colV : ℤ) (by decide : (16 : ℤ) ≠ 0)),
      Int.tmod_eq_emod_of_nonneg (Int.emod_nonneg (rowV : ℤ) (by decide : (80 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg ((rowV : ℤ) % 80) (by decide : (8 : ℤ) ≠ 0))]
  linear_combination 4 * hbij

/-! ## 7. `elements_written_0`, `one_writer`, `output_places`, & `PresentAllStructuralUnder` -/

private theorem eval_writerAt_mkWrite {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L sz) {b : Fin sz.B} {i : Fin (sz.seqlen_q b)} {h : Fin sz.H} {d : Fin sz.D} :
    let r : ℕ := ((i.val % 80) / 16) * 16
    let c : ℕ := ((d.val % 8) / 2) * 2
    let cx : ℕ := i.val / 80
    let t : ℕ := ((i.val % 80) % 16) * 16 + d.val / 8
    (mkWrite r c).writerAt L M₀ cuts [(b.val : ℤ), (i.val : ℤ), (h.val : ℤ), (d.val : ℤ)] =
      some (⟨cx, h.val, b.val⟩, t, 0) := by
  intro r c cx t
  have ⟨_, hS_lt, _⟩ := pre_seq_facts F b
  have hb_lt : b.val < 2 ^ 31 := lt_trans b.isLt F.hB_lt
  have hh_lt : h.val < 2 ^ 31 := lt_trans h.isLt F.hH_lt
  have hi_lt : i.val < 2 ^ 31 := lt_trans i.isLt hS_lt
  have hd_lt : d.val < 128 := lt_of_lt_of_le d.isLt F.hD_le
  have h15_nat : ∀ n < 16, n &&& 15 = n := by decide
  set wenv := withCutVal cuts (atIndices (launchEnv L) [(b.val : ℤ), (i.val : ℤ), (h.val : ℤ), (d.val : ℤ)])
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b.val : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (i.val : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (h.val : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (d.val : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ht11 : evalInt wenv M₀ t11 = some ((i.val * 2 : ℕ) : ℤ) := by
    rw [t11, evalInt_mulLo64 ho1 (evalInt_const _ _ 2), Option.some.injEq]; omega
  have ht13 : evalInt wenv M₀ t13 = some (h.val : ℤ) := by
    have hm : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 2)) = some ((h.val * 2 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 ho2 (evalInt_const _ _ 2), Option.some.injEq]; omega
    rw [t13, evalInt_div_u64 hm (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht14 : evalInt wenv M₀ t14 = some (b.val : ℤ) := by
    have hm : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) = some ((b.val * 2 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 ho0 (evalInt_const _ _ 2), Option.some.injEq]; omega
    rw [t14, evalInt_div_u64 hm (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have htSub : evalInt wenv M₀ (tSub r) = some (((i.val - r) * 2 : ℕ) : ℤ) := by
    unfold tSub; split_ifs with h0
    · rw [h0]; simpa using ht11
    · rw [evalInt_add64 (evalInt_const _ _ _) ht11, Option.some.injEq]
      have : -(2 * (r : ℤ)) + ((i.val * 2 : ℕ) : ℤ) = (((i.val - r) * 2 : ℕ) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hwCtaX : evalInt wenv M₀ (wCtaX r) = some (cx : ℤ) := by
    rw [wCtaX, evalInt_div_u64 htSub (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have htRowRem : evalInt wenv M₀ (tRowRem r) = some ((((i.val % 80) % 16) * 2 : ℕ) : ℤ) := by
    rw [tRowRem, evalInt_rem_u64 htSub (by omega) (by decide) (by decide), Option.some.injEq]; omega
  have htRowHi : evalInt wenv M₀ (tRowHi r) = some ((((i.val % 80) % 16) * 16 : ℕ) : ℤ) := by
    have hshr : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) (tRowRem r) (.const 1)) = some (((i.val % 80) % 16 : ℕ) : ℤ) :=
      (evalInt_shr64_u (k := 1) (by decide) htRowRem).trans (by rw [Option.some.injEq]; omega)
    have hand := evalInt_and64_u_const (m := 15) hshr (by omega) (by omega) (by decide) (by decide)
    have hand' : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) (tRowRem r) (.const 1)) (.const 15)) =
        some (((i.val % 80) % 16 : ℕ) : ℤ) := by
      rw [hand, Option.some.injEq]; exact_mod_cast h15_nat ((i.val % 80) % 16) (by omega)
    exact (evalInt_shl64 (k := 4) (by decide) hand').trans (by rw [Option.some.injEq]; omega)
  have hmod2 : evalInt wenv M₀ (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) = some ((d.val % 2 : ℕ) : ℤ) := by
    rw [evalInt_zbin_emod ho3 (evalInt_const _ _ 2), Option.some.injEq]; omega
  have ht15 : evalInt wenv M₀ t15 = some ((((d.val % 2 : ℕ) : ℤ) * (-2)) % 2 ^ 64) := by
    rw [t15, evalInt_mulLo64 hmod2 (evalInt_const _ _ (-2))]
  have ht16 : evalInt wenv M₀ t16 = some ((d.val * 2 : ℕ) : ℤ) := by
    rw [t16, evalInt_mulLo64 ho3 (evalInt_const _ _ 2), Option.some.injEq]; omega
  have htCol : evalInt wenv M₀ (tCol c) = some (((d.val / 8) * 16 : ℕ) : ℤ) := by
    unfold tCol; split_ifs with h0
    · rw [evalInt_add64 ht15 ht16, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have : ((d.val % 2 : ℕ) : ℤ) * (-2) + ((d.val * 2 : ℕ) : ℤ) = (((d.val / 8) * 16 : ℕ) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    · have ha1 := evalInt_add64 (bas := .s) (evalInt_const wenv M₀ (-(2 * (c : ℤ)))) ht15
      rw [evalInt_add64 ha1 ht16, Option.some.injEq]
      have hmod : ((-(2 * (c : ℤ)) + ((d.val % 2 : ℕ) : ℤ) * (-2) % 2 ^ 64) % 2 ^ 64 + ((d.val * 2 : ℕ) : ℤ)) % 2 ^ 64 =
          ((-(2 * (c : ℤ)) + ((d.val % 2 : ℕ) : ℤ) * (-2)) + ((d.val * 2 : ℕ) : ℤ)) % 2 ^ 64 := by
        have haddL : ∀ x y : ℤ, (x % 2 ^ 64 + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have haddR : ∀ x y : ℤ, (x + y % 2 ^ 64) % 2 ^ 64 = (x + y) % 2 ^ 64 := fun x y => by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        rw [haddL, ← haddL (-(2 * (c : ℤ)) + _), haddR, haddL]
      rw [hmod]
      have : -(2 * (c : ℤ)) + ((d.val % 2 : ℕ) : ℤ) * (-2) + ((d.val * 2 : ℕ) : ℤ) =
          (((d.val / 8) * 16 : ℕ) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have htColLo : evalInt wenv M₀ (tColLo c) = some ((d.val / 8 : ℕ) : ℤ) := by
    have hshr : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) (tCol c) (.const 4)) = some ((d.val / 8 : ℕ) : ℤ) :=
      (evalInt_shr64_u (k := 4) (by decide) htCol).trans (by rw [Option.some.injEq]; omega)
    have hand := evalInt_and64_u_const (m := 15) hshr (by omega) (by omega) (by decide) (by decide)
    have hand' : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) (tCol c) (.const 4)) (.const 15)) =
        some ((d.val / 8 : ℕ) : ℤ) := by
      rw [hand, Option.some.injEq]; exact_mod_cast h15_nat (d.val / 8) (by omega)
    have hshl0 : evalInt wenv M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const 0)) = some ((d.val / 8 : ℕ) : ℤ) :=
      (evalInt_shl64 (k := 0) (by decide) hand').trans (by rw [Option.some.injEq]; omega)
    rw [tColLo, evalInt_or64_u (evalInt_const _ _ 0) hshl0 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
    exact_mod_cast (by simp : (0 ||| d.val / 8) = d.val / 8)
  have hwThread : evalInt wenv M₀ (wThread r c) = some (t : ℤ) := by
    have hor1 : evalInt wenv M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (tColLo c) (tRowHi r)) = some (t : ℤ) := by
      rw [evalInt_or64_u htColLo htRowHi (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      have hor := or_eq_add_of_dvd (a := ((i.val % 80) % 16) * 16) (b := d.val / 8) 4 ⟨(i.val % 80) % 16, by ring⟩ (by omega)
      rw [Nat.or_comm] at hor; exact_mod_cast (by dsimp [t]; omega : (d.val / 8 ||| ((i.val % 80) % 16) * 16) = t)
    rw [wThread, evalInt_or64_u hor1 (evalInt_const _ _ 0) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    exact_mod_cast (by simp : (t ||| 0) = t)
  simp only [mkWrite, WriteEventSummary.writerAt, List.lookup, BEq.beq, decide_true, decide_false,
    reduceCtorEq, Option.bind_eq_bind, Option.bind_some]
  change (do
    let cx' ← (evalInt wenv M₀ (wCtaX r)).map Int.toNat
    let cy' ← (evalInt wenv M₀ t13).map Int.toNat
    let cz' ← (evalInt wenv M₀ t14).map Int.toNat
    let t' ← evalInt wenv M₀ (wThread r c)
    pure (({ x := cx', y := cy', z := cz' } : Dim3), t'.toNat, 0)) = some (({ x := cx, y := h.val, z := b.val } : Dim3), t, 0)
  rw [hwCtaX, ht13, ht14, hwThread]; rfl

private theorem eq_of_even_near {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (h : (a : ℤ) = (b : ℤ) ∨ (a : ℤ) = ((b + 1 : ℕ) : ℤ) ∨
      ((a + 1 : ℕ) : ℤ) = (b : ℤ) ∨ ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) : a = b := by
  omega

private theorem mul8_add_even (x c : ℕ) (hc : c % 2 = 0) : (x * 8 + c) % 2 = 0 := by omega

private theorem not_disj_of_meet_w32 {p10 p11 p20 p21 : ℤ}
    (hp10 : 0 ≤ p10) (hp20 : 0 ≤ p20)
    (hp11 : p11 = p10 + 2) (hp21 : p21 = p20 + 2)
    (hmeet : p10.toNat = p20.toNat ∨ (p10.toNat < p20.toNat + 4 ∧ p20.toNat < p10.toNat + 4))
    (h00 : p10 + 2 ≤ p20 ∨ p20 + 2 ≤ p10)
    (h01 : p10 + 2 ≤ p21 ∨ p21 + 2 ≤ p10)
    (h10 : p11 + 2 ≤ p20 ∨ p20 + 2 ≤ p11)
    (h11 : p11 + 2 ≤ p21 ∨ p21 + 2 ≤ p11) : False := by
  rcases hmeet with heq | ⟨_, _⟩ <;> omega

private theorem one_writer_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (hwp : summary.WritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts) :
    ∀ w₁ ∈ summary.writes, summary.OneWriterWith (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w₁ := by
  intro w₁ hw₁ w₂ hw₂ cid₁ cid₂ t₁ t₂ iter₁ iter₂ a₁ a₂
    hg₁ hg₂ hit₁ hit₂ hgd₁ hgd₂ ha₁ ha₂ hmeet
  have F := extract_pre_facts hC hpre
  rw [summary_ntid] at hg₁ hg₂
  rw [summary_eq] at hw₁ hw₂
  obtain ⟨r₁, hr₁, c₁, hc₁, rfl⟩ := mem_allWrites_iff.mp hw₁
  obtain ⟨r₂, hr₂, c₂, hc₂, rfl⟩ := mem_allWrites_iff.mp hw₂
  dsimp only [mkWrite, LoopSummary.InIteration] at hit₁ hit₂; subst hit₁; subst hit₂
  have hgd₁' := (eval_rowGuard F hg₁ hr₁).mp hgd₁
  have hgd₂' := (eval_rowGuard F hg₂ hr₂).mp hgd₂
  have ⟨hidx₁, haddr₁⟩ := eval_write_idx_addr F (M₀ := M₀) (cuts := cuts) hg₁ hr₁ hc₁
  have ⟨hidx₂, haddr₂⟩ := eval_write_idx_addr F (M₀ := M₀) (cuts := cuts) hg₂ hr₂ hc₂
  change evalInt (cutIterEnv cuts L cid₁ t₁ none 0) M₀ (mkWrite r₁ c₁).addr = some a₁ at ha₁
  change evalInt (cutIterEnv cuts L cid₂ t₂ none 0) M₀ (mkWrite r₂ c₂).addr = some a₂ at ha₂
  rw [haddr₁, Option.some.injEq] at ha₁
  rw [haddr₂, Option.some.injEq] at ha₂
  have hD8 := F.hD_mod8
  have hc1_e : c₁ % 2 = 0 ∧ c₁ ≤ 6 := by
    clear hwp hpre; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁; omega
  have hc2_e : c₂ % 2 = 0 ∧ c₂ ≤ 6 := by
    clear hwp hpre; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₂; omega
  have hB1 : cid₁.z < sz.B := F.h_gz ▸ hg₁.2.2.1
  have hB2 : cid₂.z < sz.B := F.h_gz ▸ hg₂.2.2.1
  have hH1 : cid₁.y < sz.H := F.h_gy ▸ hg₁.2.1
  have hH2 : cid₂.y < sz.H := F.h_gy ▸ hg₂.2.1
  let row1 : ℕ := cid₁.x * 80 + t₁ / 16 + r₁
  let row2 : ℕ := cid₂.x * 80 + t₂ / 16 + r₂
  let col1 : ℕ := (t₁ % 16) * 8 + c₁
  let col2 : ℕ := (t₂ % 16) * 8 + c₂
  have hcol1_lt : ∀ k < 2, col1 + k < sz.D := fun k hk => by clear hwp hpre; have := hgd₁'.2; dsimp [col1]; omega
  have hcol2_lt : ∀ k < 2, col2 + k < sz.D := fun k hk => by clear hwp hpre; have := hgd₂'.2; dsimp [col2]; omega
  let layout := ((FlashAttentionBackwardPostprocess_spec (𝕜 := 𝕜) sz.B sz.H sz.D sz.R sz.seqlen_q).Layout).get (by rfl)
  have hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout := rfl
  let v₀ := layout.outputs[0]'(Nat.zero_lt_succ _)
  have hv₀ : layout.outputs[0]? = some v₀ := rfl
  have hvm := (hwp.1 layout hlay).2 v₀ (List.mem_of_getElem? hv₀)
  have hapart := hwp.2.1 layout hlay 0 v₀ hv₀
  let mkIdx (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D) : v₀.shape.Index :=
    ⟨b, row, h, d, PUnit.unit⟩
  let cellP (b row h d : ℕ) : ℤ :=
    paramInt L 40 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
      (row : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
      (h : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (d : ℤ)) * 2
  have hcellAt : ∀ (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D),
      v₀.CellAt params binding L M₀ (mkIdx b row h d) (cellP b.val row.val h.val d.val) .w16 ∧
      0 ≤ cellP b.val row.val h.val d.val ∧ cellP b.val row.val h.val d.val + 2 ≤ 2 ^ 64 := by
    intro b row h d
    obtain ⟨eb, ei, eh, ed, he_s, hev⟩ := mdQ_cell_eval F (M₀ := M₀) hlay hv₀ rfl (mkIdx b row h d)
    have heq : [eb, ei, eh, ed] = [(b.val : ℤ), (row.val : ℤ), (h.val : ℤ), (d.val : ℤ)] := he_s.symm
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hc : v₀.CellAt params binding L M₀ (mkIdx b row h d) (cellP b.val row.val h.val d.val) .w16 :=
      ⟨_, rfl, .float .bf16, hev, rfl⟩
    have hm := hvm _ rfl (mkIdx b row h d) (cellP b.val row.val h.val d.val) (.float .bf16) .w16 hev rfl
    exact ⟨hc, hm.1, hm.2⟩
  let e10 := mkIdx ⟨cid₁.z, hB1⟩ ⟨row1, hgd₁'.1⟩ ⟨cid₁.y, hH1⟩ ⟨col1, hcol1_lt 0 (by decide)⟩
  let e11 := mkIdx ⟨cid₁.z, hB1⟩ ⟨row1, hgd₁'.1⟩ ⟨cid₁.y, hH1⟩ ⟨col1 + 1, hcol1_lt 1 (by decide)⟩
  let e20 := mkIdx ⟨cid₂.z, hB2⟩ ⟨row2, hgd₂'.1⟩ ⟨cid₂.y, hH2⟩ ⟨col2, hcol2_lt 0 (by decide)⟩
  let e21 := mkIdx ⟨cid₂.z, hB2⟩ ⟨row2, hgd₂'.1⟩ ⟨cid₂.y, hH2⟩ ⟨col2 + 1, hcol2_lt 1 (by decide)⟩
  set p10 := cellP cid₁.z row1 cid₁.y col1
  set p11 := cellP cid₁.z row1 cid₁.y (col1 + 1)
  set p20 := cellP cid₂.z row2 cid₂.y col2
  set p21 := cellP cid₂.z row2 cid₂.y (col2 + 1)
  obtain ⟨hc10, hp10_0, hp10_64⟩ := hcellAt ⟨cid₁.z, hB1⟩ ⟨row1, hgd₁'.1⟩ ⟨cid₁.y, hH1⟩ ⟨col1, hcol1_lt 0 (by decide)⟩
  obtain ⟨hc11, hp11_0, hp11_64⟩ := hcellAt ⟨cid₁.z, hB1⟩ ⟨row1, hgd₁'.1⟩ ⟨cid₁.y, hH1⟩ ⟨col1 + 1, hcol1_lt 1 (by decide)⟩
  obtain ⟨hc20, hp20_0, hp20_64⟩ := hcellAt ⟨cid₂.z, hB2⟩ ⟨row2, hgd₂'.1⟩ ⟨cid₂.y, hH2⟩ ⟨col2, hcol2_lt 0 (by decide)⟩
  obtain ⟨hc21, hp21_0, hp21_64⟩ := hcellAt ⟨cid₂.z, hB2⟩ ⟨row2, hgd₂'.1⟩ ⟨cid₂.y, hH2⟩ ⟨col2 + 1, hcol2_lt 1 (by decide)⟩
  have ha1_eq : a₁ = p10 := by
    rw [← ha₁]; exact Int.emod_eq_of_lt hp10_0 (by linarith)
  have ha2_eq : a₂ = p20 := by
    rw [← ha₂]; exact Int.emod_eq_of_lt hp20_0 (by linarith)
  have hp11_eq : p11 = p10 + 2 := by dsimp [p11, p10, cellP]; push_cast; ring
  have hp21_eq : p21 = p20 + 2 := by dsimp [p21, p20, cellP]; push_cast; ring
  have hsame_e : ∀ (b1 : Fin sz.B) (r1 : Fin (sz.seqlen_q b1)) (h1 : Fin sz.H) (d1 : Fin sz.D)
      (b2 : Fin sz.B) (r2 : Fin (sz.seqlen_q b2)) (h2 : Fin sz.H) (d2 : Fin sz.D) (pa pb : ℤ),
      v₀.CellAt params binding L M₀ (mkIdx b1 r1 h1 d1) pa .w16 →
      v₀.CellAt params binding L M₀ (mkIdx b2 r2 h2 d2) pb .w16 →
      ¬ (pa + 2 ≤ pb ∨ pb + 2 ≤ pa) →
      (b1.val : ℤ) = (b2.val : ℤ) ∧ (r1.val : ℤ) = (r2.val : ℤ) ∧ (h1.val : ℤ) = (h2.val : ℤ) ∧ (d1.val : ℤ) = (d2.val : ℤ) := by
    intro b1 r1 h1 d1 b2 r2 h2 d2 pa pb hca hcb hno
    have hdisj := (hapart (mkIdx b1 r1 h1 d1) pa .w16 hca).2.1 0 v₀ hv₀ (mkIdx b2 r2 h2 d2) pb .w16 hcb
    have heq : mkIdx b1 r1 h1 d1 = mkIdx b2 r2 h2 d2 := by
      by_contra hne
      exact hno (hdisj (fun _ hheq => hne (eq_of_heq hheq)))
    have hti : (mkIdx b1 r1 h1 d1).toInts = (mkIdx b2 r2 h2 d2).toInts := congrArg Spec.Shape.Index.toInts heq
    change [(b1.val : ℤ), (r1.val : ℤ), (h1.val : ℤ), (d1.val : ℤ)] =
      [(b2.val : ℤ), (r2.val : ℤ), (h2.val : ℤ), (d2.val : ℤ)] at hti
    simp only [List.cons.injEq, and_true] at hti
    exact hti
  have hpair_eq : (cid₁.z : ℤ) = (cid₂.z : ℤ) ∧ (row1 : ℤ) = (row2 : ℤ) ∧ (cid₁.y : ℤ) = (cid₂.y : ℤ) ∧
      ((col1 : ℤ) = (col2 : ℤ) ∨ (col1 : ℤ) = ((col2 + 1 : ℕ) : ℤ) ∨
       ((col1 + 1 : ℕ) : ℤ) = (col2 : ℤ) ∨ ((col1 + 1 : ℕ) : ℤ) = ((col2 + 1 : ℕ) : ℤ)) := by
    dsimp only [mkWrite] at hmeet
    by_cases h00 : ¬ (p10 + 2 ≤ p20 ∨ p20 + 2 ≤ p10)
    · have h := hsame_e _ _ _ _ _ _ _ _ p10 p20 hc10 hc20 h00
      exact ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩
    · by_cases h01 : ¬ (p10 + 2 ≤ p21 ∨ p21 + 2 ≤ p10)
      · have h := hsame_e _ _ _ _ _ _ _ _ p10 p21 hc10 hc21 h01
        exact ⟨h.1, h.2.1, h.2.2.1, Or.inr (Or.inl h.2.2.2)⟩
      · by_cases h10 : ¬ (p11 + 2 ≤ p20 ∨ p20 + 2 ≤ p11)
        · have h := hsame_e _ _ _ _ _ _ _ _ p11 p20 hc11 hc20 h10
          exact ⟨h.1, h.2.1, h.2.2.1, Or.inr (Or.inr (Or.inl h.2.2.2))⟩
        · by_cases h11 : ¬ (p11 + 2 ≤ p21 ∨ p21 + 2 ≤ p11)
          · have h := hsame_e _ _ _ _ _ _ _ _ p11 p21 hc11 hc21 h11
            exact ⟨h.1, h.2.1, h.2.2.1, Or.inr (Or.inr (Or.inr h.2.2.2))⟩
          · exfalso
            rw [ha1_eq, ha2_eq] at hmeet
            exact not_disj_of_meet_w32 hp10_0 hp20_0 hp11_eq hp21_eq hmeet
              (Classical.not_not.mp h00) (Classical.not_not.mp h01)
              (Classical.not_not.mp h10) (Classical.not_not.mp h11)
  have hcoords : cid₁.z = cid₂.z ∧ row1 = row2 ∧ cid₁.y = cid₂.y ∧ col1 = col2 := by
    rcases hpair_eq with ⟨hz, hr, hy, hd⟩
    exact ⟨Int.ofNat.inj hz, Int.ofNat.inj hr, Int.ofNat.inj hy,
      eq_of_even_near (mul8_add_even (t₁ % 16) c₁ hc1_e.1) (mul8_add_even (t₂ % 16) c₂ hc2_e.1) hd⟩
  have ha_eq : a₁ = a₂ := by
    rw [ha1_eq, ha2_eq]; dsimp [p10, p20, cellP]
    rw [hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2]
  have hidx_at_eq : (mkWrite r₂ c₂).elem.indicesAt (cutIterEnv cuts L cid₂ t₂ (mkWrite r₂ c₂).loop 0) M₀ =
      (mkWrite r₁ c₁).elem.indicesAt (cutIterEnv cuts L cid₁ t₁ (mkWrite r₁ c₁).loop 0) M₀ := by
    dsimp only [mkWrite] at hidx₁ hidx₂ ⊢
    rw [hidx₁, hidx₂]
    have ⟨hz, hr, hy, hd⟩ := hcoords
    dsimp [row1, row2, col1, col2] at hr hd
    rw [hz, hr, hy, hd]
  exact ⟨congrArg Int.toNat ha_eq.symm, rfl, Or.inl ⟨rfl, rfl, hidx_at_eq⟩⟩

theorem all_structural :
    summary.PresentAllStructuralUnder (memSpec (𝕜 := 𝕜)) (fun L _ _ => CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) where
  view_forms := view_forms
  output_places := by
    intro L M₀ M₁ sz s i cuts hC hL hM hS hpre hcuts hwp hcr hpres layout hlay view hview f_layout hfl idx
    have F := extract_pre_facts hC hpre
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases List.mem_cons.mp hview with rfl | hview
    · injection hfl with hfl_eq; subst hfl_eq
      rcases idx with ⟨eb, ei, eh, ed, ⟨⟩⟩
      dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name,
        h_mdQ_st0_str, h_mdQ_st1_str, h_mdQ_st2_str, h_mdQ_st3_str,
        h_mdQ_st0_val, h_mdQ_st1_val, h_mdQ_st2_val, h_mdQ_st3_val,
        F.hint_40, F.hint_64, F.hint_72, F.hint_80]
    · rcases List.mem_cons.mp hview with rfl | hnil
      · injection hfl with hfl_eq; subst hfl_eq
        rcases idx with ⟨eh, ⟨⟩⟩
        dsimp only [MemSpec.of, memSpec]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params]
      · cases hnil
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts hC _ _ _ hpre _ => writes_land_under hC hpre
  read_events_land := fun L M₀ sz s i cuts hC _ _ _ hpre _ => read_events_land_under hC hpre
  one_writer := fun L M₀ sz s i cuts hC _ _ _ hpre _ hwp => one_writer_under hC hpre hwp
  elements_written := by
    intro k hk L M₀ sz s i cuts hC hL hM hS hpre hcuts layout hlay view hview idx habs hcell
    dsimp only [MemSpec.of, memSpec] at sz
    have F := extract_pre_facts hC hpre
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardPostprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    match k with
    | 0 =>
      injection hview with hv_eq; subst hv_eq
      rcases idx with ⟨eb, ei, eh, ed, ⟨⟩⟩
      let r : ℕ := ((ei.val % 80) / 16) * 16
      let c : ℕ := ((ed.val % 8) / 2) * 2
      let cx : ℕ := ei.val / 80
      let t : ℕ := ((ei.val % 80) % 16) * 16 + ed.val / 8
      have ⟨_, hS_lt, hgx_eq⟩ := pre_seq_facts F eb
      have hr_mem : r ∈ ([0, 16, 32, 48, 64] : List ℕ) := by
        have : (ei.val % 80) / 16 < 5 := by omega
        dsimp [r]; interval_cases ((ei.val % 80) / 16) <;> decide
      have hc_mem : c ∈ ([0, 2, 4, 6] : List ℕ) := by
        have : (ed.val % 8) / 2 < 4 := by omega
        dsimp [c]; interval_cases ((ed.val % 8) / 2) <;> decide
      have hD_le := F.hD_le; have hD_mod8 := F.hD_mod8
      have hgy := F.h_gy; have hgz := F.h_gz
      have heb_lt := eb.isLt; have hei_lt := ei.isLt; have heh_lt := eh.isLt; have hed_lt := ed.isLt
      have hgrid : InGrid L 256 ⟨cx, eh.val, eb.val⟩ t := by
        refine ⟨by dsimp [cx]; omega, by dsimp; omega, by dsimp; omega, by dsimp [t]; omega⟩
      refine ⟨mkWrite r c, by rw [summary_eq]; exact mem_allWrites_iff.mpr ⟨r, hr_mem, c, hc_mem, rfl⟩,
        rfl, ⟨cx, eh.val, eb.val⟩, t, 0, ?_, by rw [summary_ntid]; exact hgrid, by dsimp [mkWrite]; trivial, ?_, ?_, ?_⟩
      · change (mkWrite r c).writerAt L M₀ cuts [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)] = _
        exact eval_writerAt_mkWrite F
      · change HoldsIn (cutIterEnv cuts L ⟨cx, eh.val, eb.val⟩ t none 0) M₀ (rowGuard r)
        rw [eval_rowGuard F hgrid hr_mem]
        have hrow_eq : cx * 80 + t / 16 + r = ei.val := by dsimp [cx, t, r]; omega
        have hcol_eq : (t % 16) * 8 = (ed.val / 8) * 8 := by dsimp [t]; omega
        refine ⟨by rw [hrow_eq]; exact ei.isLt, by omega⟩
      · change runPos [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)] 2 < 2
        simp [runPos]; omega
      · have ⟨hidx', _⟩ := eval_write_idx_addr F (M₀ := M₀) (cuts := cuts) hgrid hr_mem hc_mem
        change Option.map (fun x => bumpLast x (runPos [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)] 2))
            ((mkWrite r c).elem.indicesAt (cutIterEnv cuts L ⟨cx, eh.val, eb.val⟩ t none 0) M₀) =
            some [(eb.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)]
        rw [hidx']
        simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons,
          List.getLastD_nil, List.cons.injEq, and_true]
        refine ⟨trivial, by dsimp [cx, t, r]; omega, trivial, ?_⟩
        have hmod : (((ed.val : ℤ) % 2).toNat : ℤ) = (ed.val % 2 : ℕ) := by omega
        push_cast; rw [hmod]; dsimp [t, c]; omega
    | 1 =>
      -- Output 1 (`dsink`) is an unpassed optional output (`sink_tensors = .compileTime 0`, `sink_tensors.dsink` unbound).
      injection hview with hv_eq; subst hv_eq
      rcases idx with ⟨eh, ⟨⟩⟩
      obtain ⟨p, wt, f_lay, hf_lay, target, heval, _⟩ := hcell
      dsimp only [MemSpec.of, memSpec] at heval
      injection hf_lay with hf_eq; subst hf_eq
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at heval
    | k + 2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview
      cases hview

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.«134fddfa6a».Structural
