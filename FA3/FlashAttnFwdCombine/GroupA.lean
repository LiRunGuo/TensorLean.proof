import FA3.FlashAttnFwdCombine.NonVarlenDriver

/-! Parameterized `ProofCore`-only Structural proof library for all 24 Group A non-varlen
`FlashAttnFwdCombine` instantiations (`BM ∈ {16, 8}`, `BK ∈ {64, 128}`, `lseR ∈ {1, 2, 4, 8}`, `oFmt ∈ {bf16, fp16, fp32}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

namespace FA_3.FlashAttnFwdCombine.GroupA

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen FA_3.FlashAttnFwdCombine.NonVarlenDriver

section CanonicalTerms

abbrev ga_rowW (BM : ℕ) : ℕ := 256 / BM
abbrev ga_shBM (BM : ℕ) : ℤ := if BM = 16 then 4 else 3
abbrev ga_ushBM (BM : ℕ) : ℤ := if BM = 16 then 28 else 29
abbrev ga_maskBM (BM : ℕ) : ℤ := if BM = 16 then 4294967280 else 4294967288
abbrev ga_shRW (BM : ℕ) : ℤ := if BM = 16 then 4 else 5
abbrev ga_ushRW (BM : ℕ) : ℤ := if BM = 16 then 28 else 27
abbrev ga_maskRW (BM : ℕ) : ℤ := if BM = 16 then 4294967280 else 4294967264
abbrev ga_shBK (BK : ℕ) : ℤ := if BK = 64 then 6 else 7

def ga_t0 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 0 .w32)))

def ga_t1 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) (.var (.param 80 .w32))

def ga_t2 (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) ga_t1 (.const ((BM - 1 : ℕ) : ℤ))

def ga_t3 (BM : ℕ) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
    (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (ga_t2 BM)
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (ga_t2 BM) (.const 31)) (.const (ga_ushBM BM))))
      (.const (ga_shBM BM))))

def ga_t8 : SymTerm :=
  .app3 .selp
    (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0))
    (.var (.param 84 .w32))
    (.app1 (.initCell .w32)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
        (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4))))

def ga_t9 : SymTerm :=
  .app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) ga_t8 (.const 2))

def ga_t10 (BM : ℕ) : SymTerm :=
  .app2 (.pbin .and) (.app2 (.pbin .and) ga_t0 (ga_t3 BM)) ga_t9

def ga_t11 (BM : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_t10 BM)
    (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY)) (.const 0)))

def ga_tidAdjRW (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const (ga_ushRW BM)))

def ga_tidModRW (BM : ℕ) : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (ga_tidAdjRW BM) (.const (ga_maskRW BM)))

def ga_tidDivRW (BM : ℕ) : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩) (ga_tidAdjRW BM) (.const (ga_shRW BM))

def ga_tidAdjBM (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const (ga_ushBM BM)))

def ga_tidModBM (BM : ℕ) : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (ga_tidAdjBM BM) (.const (ga_maskBM BM)))

def ga_tidDivBM (BM : ℕ) : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩) (ga_tidAdjBM BM) (.const (ga_shBM BM))

def ga_t14 (BM : ℕ) : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩) (ga_tidModRW BM) (.const 0)

def ga_rowBase (BM : ℕ) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const (ga_shBM BM))

def ga_rowShift (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (ga_rowBase BM) (ga_tidDivRW BM)

def ga_rowDiv (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (ga_rowBase BM)
    (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const (ga_rowW BM : ℤ)))

def ga_seq64 : SymTerm :=
  .app1 (.cvt true .w32 true .w64 .w64) (.var (.param 176 .w32))

def ga_bIdx : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ))

def ga_bMem : SymTerm :=
  .app1 (.cvt true .w32 true .w64 .w64)
    (.app3 .selp
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0))
      (.var (.sreg .ctaidZ))
      (.app1 (.initCell .w32)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64))
          (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4)))))

def ga_hIdx (BM : ℕ) (div1Selp : Bool) : SymTerm :=
  let raw := .app2 (.zbin .ediv .int) (signedTerm (ga_rowDiv BM)) ga_seq64
  if div1Selp then
    .app1 (.cvt true .w32 false .w64 .w64)
      (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) (ga_rowDiv BM) raw)
  else
    .app1 (.cvt true .w32 false .w64 .w64) raw

def ga_iIdx (BM : ℕ) : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowDiv BM)) ga_seq64)

def ga_col4 (BM : ℕ) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (ga_tidModRW BM) (.const 2)

def ga_colBase (BK : ℕ) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const (ga_shBK BK))

def ga_t37 (BM : ℕ) : SymTerm :=
  .app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) (ga_rowShift BM) ga_t1)
    (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift BM)) ga_seq64) (.const 4294967295)

def ga_t40 (BM BK : ℕ) : SymTerm :=
  .app2 (.pbin .or)
    (.app2 (.setp .lt ⟨.s, .w32⟩) (ga_t37 BM) (.const 0))
    (.app2 (.setp .ge ⟨.s, .w32⟩) (ga_col4 BM)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) (ga_colBase BK)))

def ga_t42 (BM BK : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_t10 BM) (.app1 .pnot (ga_t40 BM BK))

def ga_oHIdx (BM : ℕ) : SymTerm :=
  let tlt := SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) (ga_rowDiv BM) ga_t1
  let h := SymTerm.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowDiv BM)) ga_seq64)
  let pNeg := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 0) (.const 1)) (.const (-1))
  let pH := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 1) (.const 0)) h
  if BM = 16 then .app2 (.ibin .add ⟨.s, .w64⟩) pNeg pH else .app2 (.ibin .add ⟨.s, .w64⟩) pH pNeg

def ga_dPart1 (BM : ℕ) : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩)
    (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const (ga_rowW BM : ℤ))))
    (.const 4)

def ga_dPart2 (BK : ℕ) : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩)
    (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
    (.const (BK : ℤ))

def ga_dIdx (BM BK : ℕ) (dOff : ℕ) : SymTerm :=
  let p1 := if BM = 16 then ga_dPart1 BM else ga_dPart2 BK
  let p2 := if BM = 16 then ga_dPart2 BK else ga_dPart1 BM
  if dOff = 0 then .app2 (.ibin .add ⟨.s, .w64⟩) p1 p2
  else .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (dOff : ℤ)) p1) p2

def ga_lse_h64 (BM : ℕ) (div1Selp : Bool) : SymTerm :=
  let raw := SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift BM)) ga_seq64
  if div1Selp then
    .app1 (.cvt true .w32 true .w64 .w64)
      (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) (ga_rowShift BM) raw)
  else
    .app1 (.cvt true .w32 true .w64 .w64) raw

def ga_lse_write_guard (BM : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_t11 BM)
    (.app1 .pnot (.app2 (.pbin .or) (ga_t14 BM) (.app2 (.setp .ge ⟨.s, .w32⟩) (ga_rowShift BM) ga_t1)))

def ga_lse_write_elem (BM : ℕ) (div1Selp : Bool := false) : ViewElem :=
  { view := 1, indices := [ga_bIdx, ga_hIdx BM div1Selp, ga_iIdx BM] }

def ga_o_write_elem (BM BK : ℕ) (dOff : ℕ) : ViewElem :=
  { view := 0, indices := [ga_bIdx, ga_iIdx BM, ga_oHIdx BM, ga_dIdx BM BK dOff] }

def ga_lse_read_rowShift (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (ga_rowBase BM) (ga_tidModBM BM)

def ga_lse_read_rowRem (BM : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (ga_rowBase BM)
    (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const (BM : ℤ)))

def ga_lse_read_split32 (BM k : ℕ) : SymTerm :=
  if k = 0 then ga_tidDivBM BM
  else .app2 (.ibin .add ⟨.s, .w32⟩) (ga_tidDivBM BM) (.const ((k * ga_rowW BM : ℕ) : ℤ))

def ga_lse_read_guard (BM k : ℕ) : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (ga_t10 BM) (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (ga_lse_read_rowShift BM) ga_t1)))
    (.app2 (.setp .lt ⟨.s, .w32⟩) (ga_lse_read_split32 BM k) ga_t8)

def ga_lse_read_splitIdx (BM k : ℕ) : SymTerm :=
  let base := SymTerm.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const (BM : ℤ)))
  if k = 0 then base
  else .app2 (.ibin .add ⟨.s, .w64⟩) (.const ((k * ga_rowW BM : ℕ) : ℤ)) base

def ga_lse_read_elem (BM k : ℕ) : ViewElem :=
  { view := 1
    indices := [ga_bIdx, ga_lse_read_splitIdx BM k,
      .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowRem BM)) ga_seq64),
      .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowRem BM)) ga_seq64)] }

def ga_ctaKey : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidZ)) (.const 140737488355328))
    (.app2 (.ibin .add ⟨.u, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidY)) (.const 2147483648))
      (.var (.sreg .ctaidX)))

def ga_mviCut (bcastSite : ℕ) : SymTerm :=
  .app2 (.cutValue bcastSite .w32) ga_ctaKey (.var .tid)

def ga_oacc_unroll_guard (BM BK s : ℕ) : SymTerm :=
  if s < 2 then ga_t42 BM BK
  else .app2 (.pbin .and) (ga_t10 BM) (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .lt ⟨.s, .w32⟩) ga_t8 (.const 3)) (ga_t40 BM BK)))

def ga_oacc_unroll_elem (BM BK s : ℕ) : ViewElem :=
  { view := 0, indices := [ga_bIdx, .const (s : ℤ), ga_hIdx BM false, ga_iIdx BM, ga_dIdx BM BK 0] }

def ga_main_entry (BM bcastSite : ℕ) : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (ga_t10 BM) (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) (ga_mviCut bcastSite) (.const 0))))
    (.app1 .pnot (.app2 (.setp .lt ⟨.u, .w32⟩) (ga_mviCut bcastSite) (.const 3)))

def ga_mvi_p1 (bcastSite : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (ga_mviCut bcastSite) (.const 1)

def ga_mvi_rem4 (bcastSite : ℕ) : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) (ga_mvi_p1 bcastSite) (.const 3)

def ga_main_t87 (bcastSite : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.s, .w64⟩)
    (.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (ga_mvi_p1 bcastSite) (ga_mvi_rem4 bcastSite))
        (.const 4294967292)))
    (.const 4)

def ga_main_trips (bcastSite : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (ga_main_t87 bcastSite) (.const 1)

def ga_main_tripsHold (bcastSite : ℕ) : SymTerm :=
  let t86 := SymTerm.app1 (.cvt true .w32 true .w64 .w64)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (ga_mvi_p1 bcastSite) (ga_mvi_rem4 bcastSite)) (.const 4294967292))
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w64⟩) t86 (.const 0))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t86 (.const 4)) (.const 0)))
    (.app2 (.setp .ge ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) t86 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) (ga_main_t87 bcastSite)))
      (.const (-2147483648)))

def ga_main_loop (BM bcastSite mainSite : ℕ) : LoopSummary :=
  { depth := 0, trips := ga_main_trips bcastSite, tripsHold := ga_main_tripsHold bcastSite,
    site := mainSite, entry := ga_main_entry BM bcastSite }

def ga_main_sp32 (off : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 4)) (.const ((3 + off : ℕ) : ℤ))

def ga_main_guard (BM BK bcastSite off : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_main_entry BM bcastSite)
    (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (ga_main_sp32 off) (ga_mviCut bcastSite)) (ga_t40 BM BK)))

def ga_main_elem (BM BK off : ℕ) : ViewElem :=
  { view := 0
    indices := [ga_bIdx,
      .app2 (.ibin .add ⟨.s, .w64⟩) (.const ((3 + off : ℕ) : ℤ))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 4)),
      ga_hIdx BM false, ga_iIdx BM, ga_dIdx BM BK 0] }

def ga_rem_entry (BM bcastSite : ℕ) : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (ga_t10 BM) (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) (ga_mviCut bcastSite) (.const 0))))
    (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (ga_mvi_rem4 bcastSite) (.const 0)))

def ga_rem_t96 (bcastSite : ℕ) : SymTerm :=
  .app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (ga_mvi_rem4 bcastSite) (.const 4294967295))

def ga_rem_loop (BM bcastSite remSite : ℕ) : LoopSummary :=
  let t96 := ga_rem_t96 bcastSite
  { depth := 0
    trips := .app2 (.ibin .add ⟨.s, .w64⟩) t96 (.const 1)
    tripsHold := .app2 (.pbin .and)
      (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w64⟩) t96 (.const 0))
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t96 (.const 1)) (.const 0)))
      (.app2 (.setp .ge ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) t96))
        (.const (-2147483648)))
    site := remSite
    entry := ga_rem_entry BM bcastSite }

def ga_rem_t95 (bcastSite : ℕ) : SymTerm :=
  let t80 := SymTerm.app2 (.setp .lt ⟨.u, .w32⟩) (ga_mviCut bcastSite) (.const 3)
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app3 .selp t80 (.const 0)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (ga_main_trips bcastSite) (.const 1)) (.const 4))
            (.const 4)))
        (.const 3)))
    (.var (.iter 0))

def ga_rem_t97 (bcastSite : ℕ) : SymTerm :=
  .app3 .selp (.app2 (.setp .lt ⟨.u, .w32⟩) (ga_mviCut bcastSite) (.const 3)) (.const 0) (.const 1)

def ga_rem_guard (BM BK bcastSite : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_rem_entry BM bcastSite)
    (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩) (.app1 (.cvt false .w64 false .w32 .w32) (ga_rem_t95 bcastSite)) (ga_mviCut bcastSite)))
      (.app1 .pnot (ga_t40 BM BK)))

inductive RemSForm where
  | it_p4_pm
  | p4_pm_it
  | pm'_p4_it
  | pm'_it_p4
  | it_pm'_p4

def ga_rem_sIdx (bcastSite : ℕ) (form : RemSForm := .it_p4_pm) : SymTerm :=
  let t97 := ga_rem_t97 bcastSite
  let t87 := ga_main_t87 bcastSite
  let p4 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) t97 (.const 4)
  let pm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t97 t87) (.const 4)
  let pm' := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t87 t97) (.const 4)
  let it := SymTerm.var (.iter 0)
  match form with
  | .it_p4_pm => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) it) p4) pm
  | .p4_pm_it => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) p4) pm) it
  | .pm'_p4_it => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) pm') p4) it
  | .pm'_it_p4 => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) pm') it) p4
  | .it_pm'_p4 => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) it) pm') p4

def ga_rem_elem (BM BK bcastSite : ℕ) (form : RemSForm := .it_p4_pm) : ViewElem :=
  { view := 0
    indices := [ga_bIdx, ga_rem_sIdx bcastSite form, ga_hIdx BM false, ga_iIdx BM, ga_dIdx BM BK 0] }

def ga_wmax_runs (BM : ℕ) : SymTerm :=
  .app2 (.pbin .and) (ga_t10 BM)
    (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (.var .tid) (.const 255)) (ga_t14 BM)))

def ga_rowLt_zcmp (BM : ℕ) : SymTerm :=
  .app1 .pnot (.app2 (.zcmp .lt)
    (.app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int) (signedTerm (.var (.sreg .ctaidX))) (.const (BM : ℤ)))
      (.app2 (.zbin .ediv .int) (.var .tid) (.const (ga_rowW BM : ℤ))))
    (signedTerm ga_t1))

def ga_mvi_rawHold (BM maxS : ℕ) (rawVal : SymTerm) : SymTerm :=
  let s := signedTerm rawVal
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) s) (.app2 (.zcmp .lt) s (.const (maxS : ℤ))))
    (.app2 (.pbin .or) (ga_rowLt_zcmp BM) (.app2 (.zcmp .lt) s (signedTerm ga_t8)))

def ga_bcast_tail (BM : ℕ) : SymTerm :=
  let cz := signedTerm (.var (.sreg .ctaidZ))
  .app2 (.pbin .or)
    (.app1 .pnot (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) cz) (.app2 (.zcmp .lt) cz (.var (.param 0 .w32)))))
    (.app2 (.pbin .or)
      (.app1 .pnot (.app2 (.zcmp .lt) (signedTerm (ga_rowShift BM)) (signedTerm ga_t1)))
      (.app2 (.zcmp .lt) (signedTerm (ga_rowShift BM))
        (.app2 (.zbin .mul .int) (.var (.param 80 .w32)) (.var (.param 88 .w32)))))

def ga_bcast_rawHold (BM maxS : ℕ) (rawVal : SymTerm) : SymTerm :=
  let s := signedTerm rawVal
  let sp1 := SymTerm.app2 (.zbin .add .int) s (.const 1)
  let rem := SymTerm.app2 (.zbin .emod .int) sp1 (.const 4)
  let nlt := SymTerm.app1 .pnot (.app2 (.zcmp .lt) (signedTerm (ga_rowShift BM)) (signedTerm ga_t1))
  let ns := signedTerm ga_t8
  .app2 (.pbin .and)
    (.app2 (.pbin .and)
      (.app2 (.pbin .and)
        (.app2 (.pbin .and)
          (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) s) (.app2 (.zcmp .lt) s (.const (maxS : ℤ))))
          (.app2 (.pbin .or) nlt (.app2 (.zcmp .lt) s ns)))
        (.app2 (.pbin .or) nlt (.app2 (.zcmp .le) rem ns)))
      (.app2 (.pbin .or) nlt (.app2 (.zcmp .le)
        (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const 4) (.app2 (.zbin .ediv .int) sp1 (.const 4))) rem) ns)))
    (ga_bcast_tail BM)

def ga_cf0 (bcastSite : ℕ) : SymTerm :=
  .app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) (ga_mviCut bcastSite))
    (.app2 (.zcmp .lt) (ga_mviCut bcastSite) (.const 4294967296))

def ga_cf1 (BM maxS bcastSite : ℕ) : SymTerm :=
  .app2 (.pbin .or) (.app1 .pnot (ga_t10 BM)) (ga_bcast_rawHold BM maxS (ga_mviCut bcastSite))

def ga_cf2 (mviSite : ℕ) : SymTerm :=
  let c := SymTerm.app2 (.cutValue mviSite .w32) ga_ctaKey (.var .tid)
  .app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) c) (.app2 (.zcmp .lt) c (.const 4294967296))

def ga_cf3 (BM maxS mviSite : ℕ) : SymTerm :=
  .app2 (.pbin .or) (.app1 .pnot (ga_t10 BM)) (ga_mvi_rawHold BM maxS (.app2 (.cutValue mviSite .w32) ga_ctaKey (.var .tid)))

def ga_cf4 (wmaxSite : ℕ) : SymTerm :=
  let c := SymTerm.app2 (.cutValue wmaxSite .w32) ga_ctaKey (.var .tid)
  .app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) c) (.app2 (.zcmp .lt) c (.const 4294967296))

def ga_cf5 (BM maxS wmaxSite : ℕ) : SymTerm :=
  .app2 (.pbin .or) (.app1 .pnot (ga_wmax_runs BM))
    (ga_mvi_rawHold BM maxS (.app2 (.cutValue wmaxSite .w32) ga_ctaKey (.var .tid)))

end CanonicalTerms

section Proofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem evalIntRV_swiz8_addr0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tMod32 tDiv32 : SymTerm} {t : Nat}
    (hmod : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ))
    (hdiv : evalIntRV rv env M tDiv32 = some ((t / 32 : ℕ) : ℤ))
    (ht : t < 256) :
    evalIntRV rv env M
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .xor ⟨.b, .w32⟩)
          (.app2 (.ibin .or ⟨.b, .w32⟩)
            (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tMod32 (.const 3)) (.const 248))
            (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv32 (.const 7)))
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tMod32 (.const 2)) (.const 7)))
        (.const 2)) = some (swiz8ChunkAddr t 0 : ℤ) := by
  have hlt32 : t % 32 < 32 := Nat.mod_lt _ (by decide)
  have hdiv32 : t / 32 < 8 := by omega
  have hshl3 : evalIntRV rv env M (.app2 (.shl ⟨.b, .w32⟩) tMod32 (.const 3)) = some (((t % 32 * 8 : ℕ) : ℤ)) := by
    have h := evalIntRV_shl32_exact (bas := .b) (k := 3) hmod (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; push_cast; ring
  have hand1 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tMod32 (.const 3)) (.const 248)) =
      some (((t % 32 * 8 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hshl3 (evalIntRV_const _ _ _ 248) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 32) * 8) &&& 248 = (n.val % 32) * 8 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hand2 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv32 (.const 7)) = some (((t / 32 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hdiv (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, (n.val / 32) &&& 7 = n.val / 32 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hor : evalIntRV rv env M
      (.app2 (.ibin .or ⟨.b, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tMod32 (.const 3)) (.const 248))
        (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv32 (.const 7))) =
      some ((((t % 32 * 8) ||| (t / 32) : ℕ) : ℤ)) := by
    have h := evalIntRV_or32 (bas := .b) hand1 hand2 (by omega) (by omega) (by omega) (by omega)
    rw [h, Option.some.injEq]; norm_cast
  have hshr2 : evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) tMod32 (.const 2)) = some ((((t % 32) / 4 : ℕ) : ℤ)) := by
    have h := evalIntRV_shr_u32 (k := 2) hmod (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hand3 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tMod32 (.const 2)) (.const 7)) =
      some ((((t % 32) / 4 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hshr2 (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 32) / 4) &&& 7 = (n.val % 32) / 4 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hor_lt : ((t % 32 * 8) ||| (t / 32)) < 256 := by
    have hd : ∀ n : Fin 256, ((n.val % 32 * 8) ||| (n.val / 32)) < 256 := by decide
    exact hd ⟨t, ht⟩
  have hxor : evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tMod32 (.const 3)) (.const 248))
          (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv32 (.const 7)))
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tMod32 (.const 2)) (.const 7))) =
      some ((swiz8 t : ℤ)) := by
    have h := evalIntRV_xor32 (bas := .b) hor hand3 (by omega) (by omega) (by omega) (by omega)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, (((n.val % 32 * 8) ||| (n.val / 32)) ^^^ ((n.val % 32) / 4)) = swiz8 n.val := by decide
    rw [Int.toNat_natCast, Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hsw_lt : swiz8 t < 256 := by
    have hd : ∀ n : Fin 256, swiz8 n.val < 256 := by decide
    exact hd ⟨t, ht⟩
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  rw [hshl2, Option.some.injEq]; dsimp only [swiz8ChunkAddr]; norm_num

private theorem ga_eval_tid_parts {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t BM : ℕ} (hBM : BM = 16 ∨ BM = 8)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ (ga_tidModRW BM) = some ((t % ga_rowW BM : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (ga_tidDivRW BM) = some ((t / ga_rowW BM : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (ga_tidModBM BM) = some ((t % BM : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (ga_tidDivBM BM) = some ((t / BM : ℕ) : ℤ) := by
  rcases hBM with rfl | rfl
  · obtain ⟨_, hm, hd⟩ := evalIntRV_nv_tid_shift_parts16 (rv := rv) (M₀ := M₀) he ht
    exact ⟨hm, hd, hm, hd⟩
  · obtain ⟨_, hm32, hd32, _, hm8, hd8⟩ := evalIntRV_nv_tid_shift_parts8 (rv := rv) (M₀ := M₀) he ht
    exact ⟨hm32, hd32, hm8, hd8⟩

private theorem ga_rowW_bounds {t BM : ℕ} (hBM : BM = 16 ∨ BM = 8) (ht : t < 256) :
    t / ga_rowW BM < BM ∧ t % ga_rowW BM < ga_rowW BM ∧
    ((BM = 16 ∧ ga_rowW BM = 16) ∨ (BM = 8 ∧ ga_rowW BM = 32)) := by
  rcases hBM with rfl | rfl
  · exact ⟨by change t / 16 < 16; omega, by change t % 16 < 16; omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨by change t / 32 < 8; omega, by change t % 32 < 32; omega, Or.inr ⟨rfl, rfl⟩⟩

private theorem ga_eval_row_terms {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBM : BM = 16 ∨ BM = 8)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (ht : t < 256) (b : Fin B)
    (hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ ga_t1 = some ((H : ℤ) * (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (ga_rowBase BM) = some ((cid.x : ℤ) * BM) ∧
    evalIntRV rv env M₀ (ga_rowShift BM) = some ((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) ∧
    evalIntRV rv env M₀ (ga_rowDiv BM) = some ((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) := by
  have hml := F.hmax_idx_lt b; have hseq := F.hseq_eq b
  have ⟨hdiv_lt, _, _⟩ := ga_rowW_bounds hBM ht
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88
  have hp80 := evalIntRV_env_param (rv := rv) he M₀ F.hload_80
  have ht1 : evalIntRV rv env M₀ ga_t1 = some ((H : ℤ) * (seqlen_q b : ℤ)) := by
    have h := evalIntRV_mulLo32_exact (bas := .s) hp88 hp80
      (by rw [F.hH_eq, ← hseq.1]; positivity) (by rw [F.hH_eq, ← hseq.1]; omega)
    dsimp only [ga_t1]; rw [h, F.hH_eq, ← hseq.1]
  have ⟨_, hdivRW, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM he ht
  rcases hBM with rfl | rfl
  · have hdiv16 : t / 16 < 16 := hdiv_lt
    have hrb : evalIntRV rv env M₀ (ga_rowBase 16) = some ((cid.x : ℤ) * 16) :=
      evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX he) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hdiv := (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) he ht).1
    exact ⟨ht1, hrb, evalIntRV_add32_exact (bas := .s) hrb hdivRW (by positivity) (by omega),
      evalIntRV_add32_exact (bas := .s) hrb hdiv (by positivity) (by omega)⟩
  · have hdiv32 : t / 32 < 8 := hdiv_lt
    have hrb : evalIntRV rv env M₀ (ga_rowBase 8) = some ((cid.x : ℤ) * 8) :=
      evalIntRV_shl32_exact (bas := .b) (k := 3) (evalIntRV_env_ctaidX he) (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    have hdiv := (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) he ht).2.2.1
    exact ⟨ht1, hrb, evalIntRV_add32_exact (bas := .s) hrb hdivRW (by positivity) (by omega),
      evalIntRV_add32_exact (bas := .s) hrb hdiv (by positivity) (by omega)⟩

private theorem ga_eval_t10_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t ntid B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) (hmaxS_lt : maxS < 2 ^ 31) (hntid : ntid = 256)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hg : InGrid L ntid cid t)
    (h10 : HoldsInRV rv env M₀ (ga_t10 BM)) :
    ∃ b : Fin B, cid.z = b ∧ 2 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ maxS ∧
      (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) ∧ 0 < (seqlen_q b : ℤ) ∧
      (cid.x : ℤ) < 2 ^ 31 ∧ (cid.y : ℤ) < 2 ^ 31 ∧ (cid.z : ℤ) < 2 ^ 31 ∧
      evalIntRV rv env M₀ ga_t8 = some (numSplits b : ℤ) ∧
      evalIntRV rv env M₀ ga_bMem = some (bMemOf L M₀ b) := by
  have hBM_pos : 0 < BM := by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hBK_pos : 0 < BK := by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨b, hb, hns2, hnsM, hcx, hsp, hx31, hy31, hz31, ht8, ht24, _⟩ :=
    evalIntRV_nv_t10_elim F hBM_pos hBK_pos hmaxS_lt he (hntid ▸ hg) h10
  exact ⟨b, hb, hns2, hnsM, hcx, hsp, hx31, hy31, hz31, ht8, ht24⟩

private theorem ga_eval_t40_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t ntid B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) (hntid : ntid = 256)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hg : InGrid L ntid cid t)
    (b : Fin B) (hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ))
    (hseq_pos : 0 < (seqlen_q b : ℤ)) (hnot40 : evalIntRV rv env M₀ (ga_t40 BM BK) ≠ some 1) :
    (cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) ∧
    (cid.y : ℤ) * BK + ((t % ga_rowW BM : ℕ) : ℤ) * 4 + 3 < (Dv : ℤ) := by
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : BM = 16 ∨ BM = 8 := by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have hml := F.hmax_idx_lt b; have hDv := F.hDv_lt
  have hcy_lt : (cid.y : ℤ) * BK < (Dv : ℤ) := by
    have h1 : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by exact_mod_cast hg.2.1
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 64 - 1) / 64 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 128 - 1) / 128 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F he ht b hcx_lt
  have ⟨hmodRW, _, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM he ht
  have hp176 := evalIntRV_env_param (rv := rv) he M₀ F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have htSeq : evalIntRV rv env M₀ ga_seq64 = some (seqlen_q b : ℤ) :=
    evalIntRV_cvt_s32_64 (ds := true) hp176 (by omega) (F.hseq_lt b)
  have htRowS : evalIntRV rv env M₀ (signedTerm (ga_rowShift BM)) = some ((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) := by
    have hs := evalIntRV_signed32_selp htRow
    rw [toSigned_w32_of_lt (by rcases hBM with rfl | rfl <;> omega)] at hs; exact hs
  have htDiv := evalIntRV_zbin_ediv htRowS htSeq
  have hcol4 : evalIntRV rv env M₀ (ga_col4 BM) = some (((t % ga_rowW BM : ℕ) : ℤ) * 4) :=
    evalIntRV_shl32_exact (bas := .b) (k := 2) hmodRW (evalIntRV_const _ _ _ 2) (by decide) (by positivity) (by omega)
  have hcolBase : evalIntRV rv env M₀ (ga_colBase BK) = some ((cid.y : ℤ) * BK) := by
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 6) (by decide) (by omega) (by omega)
    · exact evalIntRV_shl32_exact (bas := .b) (k := 7) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 7) (by decide) (by omega) (by omega)
  have hres := evalIntRV_nv_t40_elim F he b htRow ht1 htDiv hcol4 hcolBase hseq_pos (by positivity)
    (by rcases hBM with rfl | rfl <;> omega) (by positivity) (by omega) (by positivity) hcy_lt
    (by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) hnot40
  exact ⟨hres.1, hres.2.1⟩

private theorem ga_eval_t37_64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t ntid B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) (hntid : ntid = 256)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hg : InGrid L ntid cid t)
    (b : Fin B) (hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ))
    (hseq_pos : 0 < (seqlen_q b : ℤ)) (hnot40 : evalIntRV rv env M₀ (ga_t40 BM BK) ≠ some 1) :
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_t37 BM)) =
      some (((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) / (seqlen_q b : ℤ)) := by
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : BM = 16 ∨ BM = 8 := by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have ⟨hdiv_lt, hmod_lt, _⟩ := ga_rowW_bounds hBM ht
  have hml := F.hmax_idx_lt b; have hDv := F.hDv_lt
  have hcy_lt : (cid.y : ℤ) * BK < (Dv : ℤ) := by
    have h1 : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by exact_mod_cast hg.2.1
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 64 - 1) / 64 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 128 - 1) / 128 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F he ht b hcx_lt
  have ⟨hmodRW, _, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM he ht
  have hp176 := evalIntRV_env_param (rv := rv) he M₀ F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have htSeq : evalIntRV rv env M₀ ga_seq64 = some (seqlen_q b : ℤ) :=
    evalIntRV_cvt_s32_64 (ds := true) hp176 (by omega) (F.hseq_lt b)
  have htRowS : evalIntRV rv env M₀ (signedTerm (ga_rowShift BM)) = some ((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) := by
    have hs := evalIntRV_signed32_selp htRow
    rw [toSigned_w32_of_lt (by rcases hBM with rfl | rfl <;> omega)] at hs; exact hs
  have htDiv := evalIntRV_zbin_ediv htRowS htSeq
  have hcol4 : evalIntRV rv env M₀ (ga_col4 BM) = some (((t % ga_rowW BM : ℕ) : ℤ) * 4) :=
    evalIntRV_shl32_exact (bas := .b) (k := 2) hmodRW (evalIntRV_const _ _ _ 2) (by decide) (by positivity) (by omega)
  have hcolBase : evalIntRV rv env M₀ (ga_colBase BK) = some ((cid.y : ℤ) * BK) := by
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 6) (by decide) (by omega) (by omega)
    · exact evalIntRV_shl32_exact (bas := .b) (k := 7) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 7) (by decide) (by omega) (by omega)
  have hres := evalIntRV_nv_t40_elim F he b htRow ht1 htDiv hcol4 hcolBase hseq_pos (by positivity)
    (by rcases hBM with rfl | rfl <;> omega) (by positivity) (by omega) (by positivity) hcy_lt
    (by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) hnot40
  obtain ⟨hh0, hh_lt, _, _⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hres.1
  exact evalIntRV_cvt_s32_64 (ds := true) hres.2.2 hh0 (by have := F.hH_lt; omega)

private theorem ga_eval_row_o_indices {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t ntid B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) (hntid : ntid = 256)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hg : InGrid L ntid cid t)
    (b : Fin B) (hb : cid.z = b) (hseq_pos : 0 < (seqlen_q b : ℤ))
    (hrow_lt : (cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)) :
    let row : ℤ := (cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)
    evalIntRV rv env M₀ ga_bIdx = some (b : ℤ) ∧
    evalIntRV rv env M₀ (ga_hIdx BM false) = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (ga_hIdx BM true) = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (ga_iIdx BM) = some (row % (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (ga_oHIdx BM) = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (ga_dPart1 BM) = some (((t % ga_rowW BM : ℕ) : ℤ) * 4) ∧
    evalIntRV rv env M₀ (ga_dPart2 BK) = some ((cid.y : ℤ) * BK) ∧
    evalIntRV rv env M₀ (ga_dIdx BM BK 0) = some ((cid.y : ℤ) * BK + ((t % ga_rowW BM : ℕ) : ℤ) * 4) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift BM)) ga_seq64)) = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift BM)) ga_seq64)) = some (row % (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 BM)) = some (((t % ga_rowW BM : ℕ) : ℤ) * 4) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase BK)) = some ((cid.y : ℤ) * BK) := by
  intro row
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : BM = 16 ∨ BM = 8 := by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have hB := F.hB_lt; have hH := F.hH_lt; have hDv := F.hDv_lt; have hml := F.hmax_idx_lt b
  have hcy_lt : (cid.y : ℤ) * BK < (Dv : ℤ) := by
    have h1 : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by exact_mod_cast hg.2.1
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 64 - 1) / 64 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
    · have hgy' : (L.nctaid.y : ℤ) = ((Dv : ℤ) + 128 - 1) / 128 := by rw [F.hgy]; congr 1; norm_num; ring
      rw [hgy'] at h1; exact div_add_mul_lt_of_lt (by norm_num) h1
  have hZ : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he
  have hbIdx := evalIntRV_cvt_s32_64 (ds := false) hZ (by omega) (by omega)
  have ⟨ht1, _, htRowS, htRowD⟩ := ga_eval_row_terms (rv := rv) hBM F he ht b (by have := Nat.cast_nonneg (α := ℤ) (t / ga_rowW BM); omega)
  have ⟨_, hdivD, _, hdivDu, hmodDu⟩ := evalIntRV_nv_divmod_u64 F he b htRowD hseq_pos (by positivity) hrow_lt
  have ⟨_, hdivS, hmodS, _, _⟩ := evalIntRV_nv_divmod_u64 F he b htRowS hseq_pos (by positivity) hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  have hHIdx1 : evalIntRV rv env M₀ (ga_hIdx BM true) = some (row / (seqlen_q b : ℤ)) := by
    have hp176 := evalIntRV_env_param (rv := rv) he M₀ F.hload_176
    rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
    have heq := evalIntRV_setp_s32 (c := .eq) hp176 (evalIntRV_const _ _ _ 1)
    rw [toSigned_w32_of_lt (F.hseq_lt b), toSigned_w32_of_lt (by norm_num)] at heq
    have hsel : evalIntRV rv env M₀
        (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1))
          (ga_rowDiv BM) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowDiv BM)) ga_seq64)) =
        some (row / (seqlen_q b : ℤ)) := by
      by_cases h1 : (seqlen_q b : ℤ) = 1
      · have h1' : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) = some 1 := by
          simpa [Cmp.eval, h1] using heq
        rw [evalIntRV, evalRunVal_selp_true h1', ← evalIntRV, htRowD, h1, Int.ediv_one]
      · have h0' : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) = some 0 := by
          simpa [Cmp.eval, h1] using heq
        rw [evalIntRV, evalRunVal_selp_false h0' (by decide), ← evalIntRV]; exact hdivD
    exact evalIntRV_cvt_s32_64 (ds := false) hsel hh0 (by dsimp only [row]; omega)
  have hOH : evalIntRV rv env M₀ (ga_oHIdx BM) = some (row / (seqlen_q b : ℤ)) := by
    have hlr := evalIntRV_nv_hidx_lr htRowD ht1 hdivDu hrow_lt (by omega) hml hh0 (by omega)
    rcases hBM with rfl | rfl
    · exact hlr.1
    · exact hlr.2
  have hrem := evalIntRV_rem_s32 (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ (ga_rowW BM : ℤ))
    (by omega) (by omega) (by omega) (by omega)
  have hrem' : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const (ga_rowW BM : ℤ))) = some ((t % ga_rowW BM : ℕ) : ℤ) := by
    rw [hrem, Option.some.injEq]; exact_mod_cast (Int.natCast_emod t (ga_rowW BM)).symm
  have hd1 := evalIntRV_mulLo64_exact (bas := .s)
    (evalIntRV_cvt_s32_64 (ds := false) hrem' (by positivity) (by omega))
    (evalIntRV_const _ _ _ 4) (by positivity) (by omega)
  have hd2 := evalIntRV_mulLo64_exact (bas := .s)
    (evalIntRV_cvt_s32_64 (ds := false) (evalIntRV_env_ctaidY (rv := rv) (M₀ := M₀) he) (by omega) (by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega))
    (evalIntRV_const _ _ _ (BK : ℤ)) (by positivity) (by rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  have hd0 : evalIntRV rv env M₀ (ga_dIdx BM BK 0) = some ((cid.y : ℤ) * BK + ((t % ga_rowW BM : ℕ) : ℤ) * 4) := by
    rcases hBM with rfl | rfl
    · dsimp only [ga_dIdx, ga_dPart1, ga_dPart2]; simp only [↓reduceIte]
      have h := evalIntRV_add64_exact (bas := .s) hd1 hd2 (by positivity) (by omega)
      rw [h, Option.some.injEq]; ring
    · dsimp only [ga_dIdx, ga_dPart1, ga_dPart2]; simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
      exact evalIntRV_add64_exact (bas := .s) hd2 hd1 (by positivity) (by omega)
  have ⟨hmodRW, _, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM he ht
  have hcol4 := evalIntRV_shl32_exact (bas := .b) (k := 2) hmodRW (evalIntRV_const _ _ _ 2) (by decide) (by positivity) (by omega)
  have hcolBase : evalIntRV rv env M₀ (ga_colBase BK) = some ((cid.y : ℤ) * BK) := by
    rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 6) (by decide) (by omega) (by omega)
    · exact evalIntRV_shl32_exact (bas := .b) (k := 7) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 7) (by decide) (by omega) (by omega)
  exact ⟨hbIdx, hdivDu, hHIdx1, hmodDu, hOH, hd1, hd2, hd0,
    evalIntRV_cvt_s32_64 (ds := true) hdivS hh0 (by dsimp only [row]; omega),
    evalIntRV_cvt_s32_64 (ds := true) hmodS hi0 (by have := F.hseq_lt b; dsimp only [row]; omega),
    evalIntRV_cvt_s32_64 (ds := true) hcol4 (by positivity) (by omega),
    evalIntRV_cvt_s32_64 (ds := true) hcolBase (by positivity) (by omega)⟩

private theorem ga_eval_mvi_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t B H Dv BM BK maxS bcastSite : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {summary : StructuralSummary}
    (hBM : BM = 16 ∨ BM = 8) (hmaxS_lt : maxS < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hcf0 : ga_cf0 bcastSite ∈ summary.cutFacts)
    (hcf1 : ga_cf1 BM maxS bcastSite ∈ summary.cutFacts)
    (b : Fin B) (hb : cid.z = b) (h10 : HoldsInRV rv env M₀ (ga_t10 BM))
    (hrow_lt : (cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ))
    (ht8 : evalIntRV rv env M₀ ga_t8 = some (numSplits b : ℤ)) :
    let v := rv.cuts bcastSite (ctaKeyVal cid) t
    0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < maxS ∧
    toSigned .w32 v < (numSplits b : ℤ) ∧
    evalIntRV rv env M₀ (ga_mviCut bcastSite) = some v := by
  intro v
  have hte := envAgrees_threadEnv L cid t
  have hnt : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM hnt
  have hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) := by
    have := Nat.cast_nonneg (α := ℤ) (t / ga_rowW BM); omega
  have h10_te : evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 BM) = some 1 := by
    obtain ⟨h4, h9⟩ := holdsInRV_pbin_and_elim h10
    obtain ⟨h0, h3⟩ := holdsInRV_pbin_and_elim h4
    have h0_te : evalIntRV rv (threadEnv L cid t) M₀ ga_t0 = some 1 := by
      have h := evalIntRV_nv_t0 (rv := rv) F hte hg.2.2.1; simp only [hb, b.isLt, ↓reduceIte] at h; exact h
    have ht1_e := (ga_eval_row_terms (rv := rv) hBM F he hnt b hcx_lt).1
    have ht1_te := (ga_eval_row_terms (rv := rv) hBM F hte hnt b hcx_lt).1
    have h3_te : evalIntRV rv (threadEnv L cid t) M₀ (ga_t3 BM) = some 1 := by
      have hv2 : ∃ w, evalIntRV rv env M₀ (ga_t2 BM) = some w := ⟨_, evalIntRV_add32 (bas := .s) ht1_e (evalIntRV_const _ _ _ _)⟩
      rcases hv2 with ⟨v2, hv2⟩
      have hv2_te : evalIntRV rv (threadEnv L cid t) M₀ (ga_t2 BM) = some v2 := by
        dsimp only [ga_t2] at hv2 ⊢; rw [evalIntRV_add32 (bas := .s) ht1_te (evalIntRV_const _ _ _ _),
          ← evalIntRV_add32 (bas := .s) ht1_e (evalIntRV_const _ _ _ _)]; exact hv2
      have hs1 := evalIntRV_shr hv2 (evalIntRV_const _ _ _ 31) (t := ⟨.s, .w32⟩)
      have hs1_te := evalIntRV_shr hv2_te (evalIntRV_const _ _ _ 31) (t := ⟨.s, .w32⟩)
      have hs2 := evalIntRV_shr hs1 (evalIntRV_const _ _ _ (ga_ushBM BM)) (t := ⟨.u, .w32⟩)
      have hs2_te := evalIntRV_shr hs1_te (evalIntRV_const _ _ _ (ga_ushBM BM)) (t := ⟨.u, .w32⟩)
      have ha := evalIntRV_add32 (bas := .s) hv2 hs2
      have ha_te := evalIntRV_add32 (bas := .s) hv2_te hs2_te
      have hs4 := evalIntRV_shr ha (evalIntRV_const _ _ _ (ga_shBM BM)) (t := ⟨.s, .w32⟩)
      have hs4_te := evalIntRV_shr ha_te (evalIntRV_const _ _ _ (ga_shBM BM)) (t := ⟨.s, .w32⟩)
      have hge := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX he) hs4
      have hge_te := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX hte) hs4_te
      have heq : evalIntRV rv (threadEnv L cid t) M₀ (ga_t3 BM) = evalIntRV rv env M₀ (ga_t3 BM) := by
        dsimp only [ga_t3]; rw [evalIntRV_pnot hge_te, evalIntRV_pnot hge]
      rw [heq]; unfold HoldsInRV at h3; rw [evalIntRV, h3]
    have hZ_te : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
      simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte
    have ht8_te : evalIntRV rv (threadEnv L cid t) M₀ ga_t8 = some (numSplits b : ℤ) := evalIntRV_nv_ns F hte b hZ_te
    have h9_te : evalIntRV rv (threadEnv L cid t) M₀ ga_t9 = some 1 := by
      have hlt := evalIntRV_setp_s32 (c := .lt) ht8_te (evalIntRV_const _ _ _ 2)
      have hlt0 := evalIntRV_setp_s32 (c := .lt) ht8 (evalIntRV_const _ _ _ 2)
      dsimp only [ga_t9]; rw [evalIntRV_pnot hlt]; unfold ga_t9 HoldsInRV at h9; rw [← evalIntRV_pnot hlt0, evalIntRV, h9]
    dsimp only [ga_t10]; rw [evalIntRV_pbin_and (evalIntRV_pbin_and h0_te h3_te) h9_te]; rfl
  have hcf0_h := hcuts _ hcf0 cid t hg
  have hcf1_h := hcuts _ hcf1 cid t hg
  have hcv : evalIntRV rv env M₀ (ga_mviCut bcastSite) = some v :=
    evalIntRV_cutValue (evalIntRV_cta_id_nv he) (evalIntRV_env_tid he)
  have hcv_te : evalIntRV rv (threadEnv L cid t) M₀ (ga_mviCut bcastSite) = some v :=
    evalIntRV_cutValue (evalIntRV_cta_id_nv hte) (evalIntRV_env_tid hte)
  have ⟨hc0a, hc0b⟩ := holdsInRV_pbin_and_elim hcf0_h
  have hv0 : 0 ≤ v := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcv_te
    rw [holdsInRV_iff_evalIntRV h] at hc0a; simp only [Cmp.eval, decide_eq_true_eq] at hc0a; split_ifs at hc0a <;> omega
  have hv32 : v < 2 ^ 32 := by
    have h := evalIntRV_zcmp (c := .lt) hcv_te (evalIntRV_const _ _ _ 4294967296)
    rw [holdsInRV_iff_evalIntRV h] at hc0b; simp only [Cmp.eval, decide_eq_true_eq] at hc0b; split_ifs at hc0b <;> omega
  have hbody := holdsInRV_pbin_or_right_of_zero hcf1_h (by rw [evalIntRV_pnot h10_te]; rfl)
  have hleft3 := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hbody).1).1).1
  have ⟨h12, hns_or⟩ := holdsInRV_pbin_and_elim hleft3
  have ⟨hm1, hmax⟩ := holdsInRV_pbin_and_elim h12
  have hs := evalIntRV_signed32_selp hcv_te
  have hrm1 : -1 ≤ toSigned .w32 v := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs
    rw [holdsInRV_iff_evalIntRV h] at hm1; simp only [Cmp.eval, decide_eq_true_eq] at hm1; split_ifs at hm1 <;> omega
  have hrmax : toSigned .w32 v < maxS := by
    have h := evalIntRV_zcmp (c := .lt) hs (evalIntRV_const _ _ _ (maxS : ℤ))
    rw [holdsInRV_iff_evalIntRV h] at hmax; simp only [Cmp.eval, decide_eq_true_eq] at hmax; split_ifs at hmax <;> omega
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte hnt b hcx_lt
  have hrowS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm (ga_rowShift BM)) = some ((cid.x : ℤ) * BM + ((t / ga_rowW BM : ℕ) : ℤ)) := by
    have h := evalIntRV_signed32_selp htRow; rw [toSigned_w32_of_lt (by have := F.hmax_idx_lt b; omega)] at h; exact h
  have ht1S : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t1) = some ((H : ℤ) * (seqlen_q b : ℤ)) := by
    have h := evalIntRV_signed32_selp ht1; rw [toSigned_w32_of_lt (F.hmax_idx_lt b)] at h; exact h
  have hnlt0 : evalIntRV rv (threadEnv L cid t) M₀ (.app1 .pnot (.app2 (.zcmp .lt) (signedTerm (ga_rowShift BM)) (signedTerm ga_t1))) = some 0 := by
    have h := evalIntRV_zcmp (c := .lt) hrowS ht1S
    simp only [Cmp.eval, hrow_lt, decide_true, ↓reduceIte] at h
    rw [evalIntRV_pnot h]; rfl
  have hZ_te : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte
  have hnsS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t8) = some (numSplits b : ℤ) := by
    have h := evalIntRV_signed32_selp (evalIntRV_nv_ns F hte b hZ_te); rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at h; exact h
  have hns_lt_h := holdsInRV_pbin_or_right_of_zero hns_or hnlt0
  have hrns : toSigned .w32 v < (numSplits b : ℤ) := by
    have h := evalIntRV_zcmp (c := .lt) hs hnsS
    rw [holdsInRV_iff_evalIntRV h] at hns_lt_h; simp only [Cmp.eval, decide_eq_true_eq] at hns_lt_h; split_ifs at hns_lt_h <;> omega
  exact ⟨hv0, hv32, hrm1, hrmax, hrns, hcv⟩

theorem ga_lse_write_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {w : WriteEventSummary} {div1Selp : Bool}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31)
    (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (hguard : w.guard = ga_lse_write_guard cfg.kBlockM)
    (helem : w.elem = ga_lse_write_elem cfg.kBlockM div1Selp)
    (haddr : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_h64 cfg.kBlockM div1Selp) = some (h_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ w.addr =
        some ((paramInt L 152 .w64 + ((h_f : ℤ) * paramInt L 160 .w64 + bMemOf L M₀ b * paramInt L 168 .w64 + (i_f : ℤ)) * 4) % 2 ^ 64)) :
    summary.WriteEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv w := by
  intro cid t hg
  rw [hloop]; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢
  rw [hguard] at hgd
  obtain ⟨h11, hrest⟩ := holdsInRV_pbin_and_elim hgd
  obtain ⟨h10, _⟩ := holdsInRV_pbin_and_elim h11
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, _, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt
  have ⟨_, hnotge⟩ := holdsInRV_pnot_or_elim hrest
  have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have hge := evalIntRV_setp_s32 (c := .ge) htRow ht1
    by_contra hnot
    rw [toSigned_w32_of_lt (by have := F.hmax_idx_lt b; rcases hBM with hbm | hbm <;> rw [hbm] at hcx_lt hdiv_lt ⊢ <;> omega : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (F.hmax_idx_lt b)] at hge
    simp only [Cmp.eval, show (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) ≥ (H_f sz : ℤ) * (seq_f sz b : ℤ) by omega, decide_true, ↓reduceIte] at hge
    exact hnotge hge
  have ⟨hbIdx, hH0, hH1, hiIdx, _, _, _, _, ht21, ht26, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  refine finish_lse_write_nv cfg F hlay (by rw [helem]; rfl) hbytes hspan b h_f i_f ?_ ?_
  · have hrearr : bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64) =
        (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64) + bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) := by ring
    rw [hrearr, ← mod64_eq_of_signed2 (s1 := paramInt L 160 .w64) (s2 := paramInt L 168 .w64)]
    have hlseH : evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_h64 cfg.kBlockM div1Selp) = some (h_f : ℤ) := by
      cases div1Selp
      · rw [← hhf] at ht21; exact ht21
      · dsimp only [ga_lse_h64]; simp only [↓reduceIte]
        have hp176 := evalIntRV_env_param (rv := rv) hte M₀ F.hload_176
        rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
        have heq := evalIntRV_setp_s32 (c := .eq) hp176 (evalIntRV_const _ _ _ 1)
        rw [toSigned_w32_of_lt (F.hseq_lt b), toSigned_w32_of_lt (by norm_num)] at heq
        have ⟨_, hdivS, _, _, _⟩ := evalIntRV_nv_divmod_u64 F hte b htRow hseq_pos (by positivity) hrow_lt
        have hsel : evalIntRV rv (threadEnv L cid t) M₀
            (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1))
              (ga_rowShift cfg.kBlockM) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) =
            some (h_f : ℤ) := by
          by_cases h1 : (seq_f sz b : ℤ) = 1
          · have h1' : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) = some 1 := by
              simpa [Cmp.eval, h1] using heq
            rw [evalIntRV, evalRunVal_selp_true h1', ← evalIntRV, htRow, Option.some.injEq, hhf, h1, Int.ediv_one]
          · have h0' : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1)) = some 0 := by
              simpa [Cmp.eval, h1] using heq
            rw [evalIntRV, evalRunVal_selp_false h0' (by decide), ← evalIntRV]
            dsimp only [ga_seq64]; rw [hdivS, Option.some.injEq, hhf]
        exact evalIntRV_cvt_s32_64 (ds := true) hsel (by positivity) (by have := F.hH_lt; omega)
    rw [← hif] at ht26
    exact haddr cid t b h_f i_f hg hb ht24 hlseH ht26
  · rw [helem]; cases div1Selp
    · simp only [ga_lse_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hH0, hiIdx, hhf, hif,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
    · simp only [ga_lse_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hH1, hiIdx, hhf, hif,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]

private theorem ga_eval_dIdx {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {BM BK dOff : ℕ} {v1 v2 : ℤ} (hBM : BM = 16 ∨ BM = 8)
    (hd1 : evalIntRV rv env M₀ (ga_dPart1 BM) = some v1)
    (hd2 : evalIntRV rv env M₀ (ga_dPart2 BK) = some v2)
    (hd0 : evalIntRV rv env M₀ (ga_dIdx BM BK 0) = some (v2 + v1))
    (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) (hdOff : (dOff : ℤ) ≤ 4) (hsum : v2 + v1 + (dOff : ℤ) < 2 ^ 63) :
    evalIntRV rv env M₀ (ga_dIdx BM BK dOff) = some (v2 + v1 + (dOff : ℤ)) := by
  by_cases h0 : dOff = 0
  · subst h0; simp only [Nat.cast_zero, add_zero]; exact hd0
  · rcases hBM with rfl | rfl
    · dsimp only [ga_dIdx]; simp only [h0, ↓reduceIte]
      have ha := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) hd1 (by omega) (by omega)
      have hb := evalIntRV_add64_exact (bas := .s) ha hd2 (by omega) (by omega)
      rw [hb, Option.some.injEq]; ring
    · dsimp only [ga_dIdx]; simp only [show (8 : ℕ) ≠ 16 by decide, h0, ↓reduceIte]
      have ha := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) hd2 (by omega) (by omega)
      have hb := evalIntRV_add64_exact (bas := .s) ha hd1 (by omega) (by omega)
      rw [hb, Option.some.injEq]; ring

theorem ga_o_write_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {w : WriteEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (dOff span : ℕ) (elemBytes : ℤ) (hdOff : dOff + span ≤ 4) (hspan_pos : 0 < span)
    (hfmt : (span = 2 ∧ cfg.oFmt.regWidth? = some .w16 ∧ elemBytes = 2 ∧ dOff % 2 = 0) ∨
            (span = 1 ∧ cfg.oFmt.regWidth? = some .w32 ∧ elemBytes = 4))
    (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = span)
    (hguard : w.guard = ga_t42 cfg.kBlockM cfg.kBlockK)
    (helem : w.elem = ga_o_write_elem cfg.kBlockM cfg.kBlockK dOff)
    (haddr : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_t37 cfg.kBlockM)) = some (h_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM)) = some (((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK)) = some ((cid.y : ℤ) * cfg.kBlockK) →
      evalIntRV rv (threadEnv L cid t) M₀ w.addr =
        some ((paramInt L 120 .w64 + (bMemOf L M₀ b * paramInt L 144 .w64 + (i_f : ℤ) * paramInt L 128 .w64 +
          (h_f : ℤ) * paramInt L 136 .w64 + ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ))) * elemBytes) % 2 ^ 64)) :
    summary.WriteEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv w := by
  intro cid t hg
  rw [hloop]; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢
  rw [hguard] at hgd
  obtain ⟨h10, h41⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, _, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have hnot40 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t40 cfg.kBlockM cfg.kBlockK) ≠ some 1 :=
    fun h1 => by rw [holdsInRV_pnot_iff h1] at h41; omega
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
  have ht37_64 := ga_eval_t37_64 hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
  have ⟨hbIdx, _, _, hiIdx, hOH, hd1, hd2, hd0, _, ht26, hcol4, hcolBase⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (ga_dIdx cfg.kBlockM cfg.kBlockK dOff) =
      some ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)) :=
    ga_eval_dIdx hBM hd1 hd2 hd0 (by positivity) (by positivity) (by omega) (by have := F.hDv_lt; omega)
  rcases hfmt with ⟨rfl, hoW, hfb, hd2⟩ | ⟨rfl, hoW, hfb⟩
  · refine finish_o_write_f16_nv cfg hoW F hlay (by rw [helem]; rfl) hbytes hspan b i_f h_f
      (d0 := (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) (lane := (dOff : ℤ))
      ⟨(cid.y : ℤ) * (cfg.kBlockK / 2 : ℕ) + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 2 + (dOff / 2 : ℕ),
        by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega⟩
      (by positivity) (by omega) ?_ ?_
    · rw [← mod64_eq_of_signed3 (s1 := paramInt L 144 .w64) (s2 := paramInt L 128 .w64) (s3 := paramInt L 136 .w64)]
      rw [← hhf] at ht37_64; rw [← hif] at ht26
      have ha := haddr cid t b h_f i_f hg hb ht24 ht37_64 ht26 hcol4 hcolBase
      rw [hfb] at ha; exact ha
    · rw [helem]
      simp only [ga_o_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hiIdx, hOH, hd_ev, hhf, hif,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
  · let d_f : Fin (Dv_f sz) := ⟨(((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ))).toNat,
      by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hd_lt ⊢ <;> omega⟩
    have hdf : (d_f : ℤ) = (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ) := by
      dsimp only [d_f]; rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
    refine finish_o_write_fp32_nv cfg hoW F hlay (by rw [helem]; rfl) hbytes hspan b i_f h_f d_f ?_ ?_
    · rw [← mod64_eq_of_signed3 (s1 := paramInt L 144 .w64) (s2 := paramInt L 128 .w64) (s3 := paramInt L 136 .w64)]
      rw [← hhf] at ht37_64; rw [← hif] at ht26
      have ha := haddr cid t b h_f i_f hg hb ht24 ht37_64 ht26 hcol4 hcolBase
      rw [hfb, ← hdf] at ha; exact ha
    · rw [helem]
      simp only [ga_o_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hiIdx, hOH, hd_ev, hhf, hif, hdf,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]

theorem ga_noPadding_lse {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {div1Selp : Bool}
    {layout} {o} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hloop : w.loop = none) (hspan : w.span = 1)
    (hguard : w.guard = ga_lse_write_guard cfg.kBlockM)
    (helem : w.elem = ga_lse_write_elem cfg.kBlockM div1Selp)
    (hlay : (FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)).Layout = some layout)
    (ho : layout.outputs[w.elem.view]? = some o)
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd
  obtain ⟨h11, hrest⟩ := holdsInRV_pbin_and_elim hgd
  obtain ⟨h10, _⟩ := holdsInRV_pbin_and_elim h11
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, _, _⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt
  have ⟨_, hnotge⟩ := holdsInRV_pnot_or_elim hrest
  have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have hge := evalIntRV_setp_s32 (c := .ge) htRow ht1
    by_contra hnot
    rw [toSigned_w32_of_lt (by have := F.hmax_idx_lt b; rcases hBM with hbm | hbm <;> rw [hbm] at hcx_lt hdiv_lt ⊢ <;> omega : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (F.hmax_idx_lt b)] at hge
    simp only [Cmp.eval, show (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) ≥ (H_f sz : ℤ) * (seq_f sz b : ℤ) by omega, decide_true, ↓reduceIte] at hge
    exact hnotge hge
  have ⟨hbIdx, hH0, hH1, hiIdx, _, _, _, _, _, _, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  rw [helem] at ho hidx
  have hidx_eq : idx = [(b : ℤ), ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ),
      ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)] := by
    cases div1Selp
    · simp only [ga_lse_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hH0, hiIdx,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Option.some.injEq] at hidx
      exact hidx.symm
    · simp only [ga_lse_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hH1, hiIdx,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Option.some.injEq] at hidx
      exact hidx.symm
  obtain ⟨v1, hv1, _, _, hinSh, _⟩ := eval_lse_view_nv cfg F hlay
  have hveq : o = v1 := Option.some.inj (ho.symm.trans hv1); subst hveq
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  refine ⟨0, by omega, ?_⟩
  rw [hidx_eq]; exact hinSh b h_f i_f _ (by
    simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, true_and, and_true]; dsimp only [h_f, i_f]; constructor <;> omega)

theorem ga_noPadding_o {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {layout} {o} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    {oW : Width} (hoW : cfg.oFmt.regWidth? = some oW)
    (dOff span : ℕ) (hdOff : dOff + span ≤ 4) (hspan_pos : 0 < span)
    (hloop : w.loop = none) (hspan : w.span = span)
    (hguard : w.guard = ga_t42 cfg.kBlockM cfg.kBlockK)
    (helem : w.elem = ga_o_write_elem cfg.kBlockM cfg.kBlockK dOff)
    (hlay : (FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)).Layout = some layout)
    (ho : layout.outputs[w.elem.view]? = some o)
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd
  obtain ⟨h10, h41⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, _, _⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have hnot40 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t40 cfg.kBlockM cfg.kBlockK) ≠ some 1 :=
    fun h1 => by rw [holdsInRV_pnot_iff h1] at h41; omega
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
  have ⟨hbIdx, _, _, hiIdx, hOH, hd1, hd2, hd0, _, _, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (ga_dIdx cfg.kBlockM cfg.kBlockK dOff) =
      some ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)) :=
    ga_eval_dIdx hBM hd1 hd2 hd0 (by positivity) (by positivity) (by omega) (by have := F.hDv_lt; omega)
  rw [helem] at ho hidx
  have hidx_eq : idx = [(b : ℤ), ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ),
      ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ),
      (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)] := by
    simp only [ga_o_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hiIdx, hOH, hd_ev,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Option.some.injEq] at hidx
    exact hidx.symm
  obtain ⟨v0, hv0, _, _, hinSh, _⟩ := eval_o_view_nv cfg (oW := oW) hoW F hlay
  have hveq : o = v0 := Option.some.inj (ho.symm.trans hv0); subst hveq
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  let d_f : Fin (Dv_f sz) := ⟨((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)).toNat, by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hd_lt ⊢ <;> omega⟩
  refine ⟨0, by omega, ?_⟩
  rw [hidx_eq]; exact hinSh b i_f h_f d_f _ (by
    simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, true_and, and_true]; dsimp only [h_f, i_f, d_f]; refine ⟨by omega, by omega, by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega⟩)

theorem ga_lse_read_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (k : ℕ) (hk : k < 16)
    (hloop : r.loop = none) (hbytes : r.bytes = 4)
    (hguard : r.guard = ga_lse_read_guard cfg.kBlockM k)
    (hlift : r.lift = .elems (ga_lse_read_elem cfg.kBlockM k) 1)
    (haddr : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)) (s_f : Fin (ns_f sz b)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_lse_read_split32 cfg.kBlockM k)) = some (s_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64)) = some (h_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ r.addr =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * paramInt L 96 .w64 + (h_f : ℤ) * paramInt L 104 .w64 +
          bMemOf L M₀ b * paramInt L 112 .w64 + (i_f : ℤ)) * 4) % 2 ^ 64)) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  dsimp only [StructuralSummary.ReadEventLandsRV]; rw [hloop, hlift]; intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢
  rw [hguard] at hgd
  obtain ⟨h64, hlt⟩ := holdsInRV_pbin_and_elim hgd
  obtain ⟨h10, hrow_g⟩ := holdsInRV_pbin_and_elim h64
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, ht8, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  have hml := F.hmax_idx_lt b; have hns_le := F.hns_lt b
  have ⟨ht1, hrb, _, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt
  have ⟨_, _, hmodBM, hdivBM⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hte ht
  have hmodBM_lt : t % cfg.kBlockM < cfg.kBlockM := Nat.mod_lt _ (by rcases hBM with h1 | h1 <;> omega)
  have hdivBM_lt : t / cfg.kBlockM < ga_rowW cfg.kBlockM := by dsimp only [ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have hrow31 : (cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ) < 2 ^ 31 := by
    rcases hBM with h1 | h1 <;> rw [h1] at hcx_lt hmodBM_lt ⊢ <;> omega
  have hrowS : evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_read_rowShift cfg.kBlockM) =
      some ((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) hrb hmodBM (by positivity) (by omega)
  have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have hge := evalIntRV_setp_s32 (c := .ge) hrowS ht1
    rw [toSigned_w32_of_lt hrow31, toSigned_w32_of_lt hml] at hge
    rw [holdsInRV_pnot_iff hge] at hrow_g
    simp only [Cmp.eval, decide_eq_true_eq] at hrow_g; split_ifs at hrow_g <;> omega
  have hsp_lt_1024 : t / cfg.kBlockM + k * ga_rowW cfg.kBlockM < 1024 := by rcases hrw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hdivBM_lt ⊢ <;> omega
  have hsp32 : evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_read_split32 cfg.kBlockM k) =
      some (((t / cfg.kBlockM + k * ga_rowW cfg.kBlockM : ℕ) : ℤ)) := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.zero_mul, add_zero]; exact hdivBM
    · dsimp only [ga_lse_read_split32]; simp only [hk0, ↓reduceIte]
      have h := evalIntRV_add32_exact (bas := .s) hdivBM (evalIntRV_const _ _ _ ((k * ga_rowW cfg.kBlockM : ℕ) : ℤ)) (by positivity) (by omega)
      rw [h, Option.some.injEq]; push_cast; ring
  have hs_lt : ((t / cfg.kBlockM + k * ga_rowW cfg.kBlockM : ℕ) : ℤ) < (ns_f sz b : ℤ) := by
    have h := evalIntRV_setp_s32 (c := .lt) hsp32 ht8
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)] at h
    rw [holdsInRV_iff_evalIntRV h] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt; split_ifs at hlt <;> omega
  have hZ : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte
  have hbIdx := evalIntRV_cvt_s32_64 (ds := false) hZ (by omega) (by have := F.hB_lt; omega)
  have hdiv_tid : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const (cfg.kBlockM : ℤ))) = some ((t / cfg.kBlockM : ℕ) : ℤ) := by
    rcases hBM with hbm | hbm
    · rw [hbm]; exact (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) hte ht).1
    · rw [hbm]; exact (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) hte ht).2.2.2.2.1
  have hrem_tid : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const (cfg.kBlockM : ℤ))) = some ((t % cfg.kBlockM : ℕ) : ℤ) := by
    rcases hBM with hbm | hbm
    · rw [hbm]; exact (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) hte ht).2.1
    · rw [hbm]; exact (evalIntRV_nv_tid_rowcol (rv := rv) (M₀ := M₀) hte ht).2.2.2.2.2
  have hspBase := evalIntRV_cvt_s32_64 (ds := false) hdiv_tid (by positivity) (by omega)
  have hspIdx : evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_read_splitIdx cfg.kBlockM k) =
      some (((t / cfg.kBlockM + k * ga_rowW cfg.kBlockM : ℕ) : ℤ)) := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.zero_mul, add_zero]; exact hspBase
    · dsimp only [ga_lse_read_splitIdx]; simp only [hk0, ↓reduceIte]
      have h := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ ((k * ga_rowW cfg.kBlockM : ℕ) : ℤ)) hspBase (by positivity) (by omega)
      rw [h, Option.some.injEq]; push_cast; ring
  have hrowR : evalIntRV rv (threadEnv L cid t) M₀ (ga_lse_read_rowRem cfg.kBlockM) =
      some ((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) hrb hrem_tid (by positivity) (by omega)
  have ⟨_, _, _, hHIdx, hIIdx⟩ := evalIntRV_nv_divmod_u64 F hte b hrowR hseq_pos (by positivity) hrow_lt
  have ⟨_, hdivS, hmodS, _, _⟩ := evalIntRV_nv_divmod_u64 F hte b hrowS hseq_pos (by positivity) hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let s_f : Fin (ns_f sz b) := ⟨t / cfg.kBlockM + k * ga_rowW cfg.kBlockM, by omega⟩
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t % cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  refine finish_lseaccum_read_nv (r := r) (elem := ga_lse_read_elem cfg.kBlockM k) cfg F hlay rfl hbytes b s_f h_f i_f ?_ ?_
  · have hrearr : (s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) +
        bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64) =
        (s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64) + (i_f : ℤ) := by ring
    rw [hrearr, ← mod64_eq_of_signed3 (s1 := paramInt L 96 .w64) (s2 := paramInt L 104 .w64) (s3 := paramInt L 112 .w64)]
    have hsp_c := evalIntRV_cvt_s32_64 (ds := true) hsp32 (by positivity) (by omega)
    have hdiv_c := evalIntRV_cvt_s32_64 (ds := true) hdivS hh0 (by have := F.hH_lt; omega)
    have hmod_c := evalIntRV_cvt_s32_64 (ds := true) hmodS hi0 (by have := F.hseq_lt b; omega)
    rw [← hhf] at hdiv_c; rw [← hif] at hmod_c
    exact haddr cid t b s_f h_f i_f hg hb ht24 hsp_c hdiv_c hmod_c
  · change evalIntRV rv (threadEnv L cid t) M₀ ga_bIdx = some (b : ℤ) at hbIdx
    change evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowRem cfg.kBlockM)) ga_seq64)) = some _ at hHIdx
    change evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowRem cfg.kBlockM)) ga_seq64)) = some _ at hIIdx
    simp only [ga_lse_read_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hspIdx, hHIdx, hIIdx, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]; rfl

theorem ga_oaccum_unroll_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (s : ℕ) (hs : s < 3)
    (hloop : r.loop = none) (hbytes : r.bytes = 16)
    (hguard : r.guard = ga_oacc_unroll_guard cfg.kBlockM cfg.kBlockK s)
    (hlift : r.lift = .elems (ga_oacc_unroll_elem cfg.kBlockM cfg.kBlockK s) 4)
    (haddr : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (h_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM)) = some (((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK)) = some ((cid.y : ℤ) * cfg.kBlockK) →
      evalIntRV rv (threadEnv L cid t) M₀ r.addr =
        some ((paramInt L 8 .w64 + ((s : ℤ) * paramInt L 48 .w64 + bMemOf L M₀ b * paramInt L 64 .w64 +
          (i_f : ℤ) * paramInt L 40 .w64 + (h_f : ℤ) * paramInt L 56 .w64 +
          ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)) * 4) % 2 ^ 64)) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  dsimp only [StructuralSummary.ReadEventLandsRV]; rw [hloop, hlift]; intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢
  rw [hguard] at hgd
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hte := envAgrees_threadEnv L cid t
  have hcore : ∃ b : Fin (B_f sz), cid.z = b ∧ s < ns_f sz b ∧
      (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) ∧
      (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + 3 < (Dv_f sz : ℤ) ∧
      0 < (seq_f sz b : ℤ) ∧ evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) := by
    by_cases hs2 : s < 2
    · dsimp only [ga_oacc_unroll_guard] at hgd; simp only [hs2, ↓reduceIte] at hgd
      obtain ⟨h10, h41⟩ := holdsInRV_pbin_and_elim hgd
      obtain ⟨b, hb, hns2, _, hcx_lt, hseq_pos, _, _, _, _, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
      have hnot40 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t40 cfg.kBlockM cfg.kBlockK) ≠ some 1 :=
        fun h1 => by rw [holdsInRV_pnot_iff h1] at h41; omega
      obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
      exact ⟨b, hb, by omega, hrow_lt, hd_lt, hseq_pos, ht24⟩
    · dsimp only [ga_oacc_unroll_guard] at hgd; simp only [hs2, ↓reduceIte] at hgd
      obtain ⟨h10, hrest⟩ := holdsInRV_pbin_and_elim hgd
      obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, ht8, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
      have ⟨hnotlt3, hnot40⟩ := holdsInRV_pnot_or_elim hrest
      have hns3 : 3 ≤ (ns_f sz b : ℤ) := by
        have h := evalIntRV_setp_s32 (c := .lt) ht8 (evalIntRV_const _ _ _ 3)
        by_contra hnot
        exact hnotlt3 (by simpa [toSigned_w32_of_lt (by have := F.hns_lt b; omega : (ns_f sz b : ℤ) < 2 ^ 31),
          toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, show (ns_f sz b : ℤ) < 3 by omega] using h)
      obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
      exact ⟨b, hb, by omega, hrow_lt, hd_lt, hseq_pos, ht24⟩
  obtain ⟨b, hb, hs_lt, hrow_lt, hd_lt, hseq_pos, ht24⟩ := hcore
  have ⟨hbIdx, hH0, _, hiIdx, _, _, _, hd0, ht21, ht26, hcol4, hcolBase⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let s_f : Fin (ns_f sz b) := ⟨s, hs_lt⟩
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  refine finish_oaccum_read_nv (r := r) (elem := ga_oacc_unroll_elem cfg.kBlockM cfg.kBlockK s) cfg F hlay rfl hbytes b s_f h_f i_f
    (col := (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)
    ⟨(cid.y : ℤ) * (cfg.kBlockK / 4 : ℕ) + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ), by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num <;> ring⟩
    (by positivity) hd_lt ?_ ?_
  · rw [← mod64_eq_of_signed4 (s1 := paramInt L 48 .w64) (s2 := paramInt L 64 .w64) (s3 := paramInt L 40 .w64) (s4 := paramInt L 56 .w64)]
    rw [← hhf] at ht21; rw [← hif] at ht26
    exact haddr cid t b h_f i_f hg hb ht24 ht21 ht26 hcol4 hcolBase
  · simp only [ga_oacc_unroll_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, evalIntRV_const, hH0, hiIdx, hd0, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]; rfl

theorem ga_oaccum_main_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 29) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (bcastSite mainSite off : ℕ) (hoff : off < 4)
    (hcf0 : ga_cf0 bcastSite ∈ summary.cutFacts)
    (hcf1 : ga_cf1 cfg.kBlockM cfg.kMaxSplits bcastSite ∈ summary.cutFacts)
    (hloop : r.loop = some (ga_main_loop cfg.kBlockM bcastSite mainSite))
    (hbytes : r.bytes = 16)
    (hguard : r.guard = ga_main_guard cfg.kBlockM cfg.kBlockK bcastSite off)
    (hlift : r.lift = .elems (ga_main_elem cfg.kBlockM cfg.kBlockK off) 4)
    (haddr : ∀ (cid : Dim3) (t iter : ℕ) (b : Fin (B_f sz)) (s_f : Fin (ns_f sz b)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      let env := LoopSummary.envAt (some (ga_main_loop cfg.kBlockM bcastSite mainSite)) (threadEnv L cid t) iter
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv env M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_main_sp32 off)) = some (s_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (h_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM)) = some (((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK)) = some ((cid.y : ℤ) * cfg.kBlockK) →
      evalIntRV rv env M₀ r.addr =
        some ((paramInt L 8 .w64 + ((s_f : ℤ) * paramInt L 48 .w64 + bMemOf L M₀ b * paramInt L 64 .w64 +
          (i_f : ℤ) * paramInt L 40 .w64 + (h_f : ℤ) * paramInt L 56 .w64 +
          ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)) * 4) % 2 ^ 64)) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  dsimp only [StructuralSummary.ReadEventLandsRV]; rw [hloop, hlift]; intro cid t hg
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have htrips : LoopSummary.TripsCountedRV rv (some (ga_main_loop cfg.kBlockM bcastSite mainSite)) (threadEnv L cid t) M₀ := by
    intro h81
    obtain ⟨h79, hnot80⟩ := holdsInRV_pbin_and_elim h81
    obtain ⟨h10, hge0⟩ := holdsInRV_pbin_and_elim h79
    have hte := envAgrees_threadEnv L cid t
    have hcv : evalIntRV rv (threadEnv L cid t) M₀ (ga_mviCut bcastSite) = some (rv.cuts bcastSite (ctaKeyVal cid) t) :=
      evalIntRV_cutValue (evalIntRV_cta_id_nv hte) (evalIntRV_env_tid hte)
    have hcf0_h := hcuts _ hcf0 cid t hg
    have hcf1_h := hcuts _ hcf1 cid t hg
    have ⟨hc0a, hc0b⟩ := holdsInRV_pbin_and_elim hcf0_h
    have hv0 : 0 ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
      have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcv
      rw [holdsInRV_iff_evalIntRV h] at hc0a; simp only [Cmp.eval, decide_eq_true_eq] at hc0a; split_ifs at hc0a <;> omega
    have hv32 : rv.cuts bcastSite (ctaKeyVal cid) t < 2 ^ 32 := by
      have h := evalIntRV_zcmp (c := .lt) hcv (evalIntRV_const _ _ _ 4294967296)
      rw [holdsInRV_iff_evalIntRV h] at hc0b; simp only [Cmp.eval, decide_eq_true_eq] at hc0b; split_ifs at hc0b <;> omega
    have h10_1 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 := by unfold HoldsInRV at h10; rw [evalIntRV, h10]
    have hbody := holdsInRV_pbin_or_right_of_zero hcf1_h (by rw [evalIntRV_pnot h10_1]; rfl)
    have hltM := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hbody).1).1).1).1).2
    have hmaxM : toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) < cfg.kMaxSplits := by
      have h := evalIntRV_zcmp (c := .lt) (evalIntRV_signed32_selp hcv) (evalIntRV_const _ _ _ (cfg.kMaxSplits : ℤ))
      rw [holdsInRV_iff_evalIntRV h] at hltM; simp only [Cmp.eval, decide_eq_true_eq] at hltM; split_ifs at hltM <;> omega
    have hge0_v : 0 ≤ toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
      have h := evalIntRV_setp_s32 (c := .lt) hcv (evalIntRV_const _ _ _ 0)
      rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hge0
      simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hge0; split_ifs at hge0 <;> omega
    have hmvi_eq : rv.cuts bcastSite (ctaKeyVal cid) t = toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
      unfold toSigned at hge0_v ⊢; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hge0_v ⊢; split_ifs at hge0_v ⊢ <;> omega
    have hge3_v : 3 ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
      have h := evalIntRV_setp_u32 (c := .lt) hcv (evalIntRV_const _ _ _ 3)
      rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hnot80
      simp only [Cmp.eval, decide_eq_true_eq] at hnot80; split_ifs at hnot80 <;> omega
    exact (eval_nv_mainloop_setup hcv hge3_v (by omega)).2.2.2.2
  refine ⟨htrips, fun iter hit hgd layout hlay => ?_⟩
  rw [hguard] at hgd
  obtain ⟨h81, hrest⟩ := holdsInRV_pbin_and_elim hgd
  obtain ⟨h79, hnot80⟩ := holdsInRV_pbin_and_elim h81
  obtain ⟨h10, hge0⟩ := holdsInRV_pbin_and_elim h79
  let lp := ga_main_loop cfg.kBlockM bcastSite mainSite
  have he := envAgrees_envAt L cid t (some lp) iter
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, ht8, ht24⟩ := ga_eval_t10_elim hBMBK (by omega) hntid F he hg h10
  have ⟨hnotgt, hnot40⟩ := holdsInRV_pnot_or_elim hrest
  obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F he hg b hcx_lt hseq_pos hnot40
  obtain ⟨hv0, hv32, hm1, hmaxM, hnsM, hcv⟩ :=
    ga_eval_mvi_bounds hBM (by omega) hntid F he hg hcuts hcf0 hcf1 b hb h10 hrow_lt ht8
  have hge0_v : 0 ≤ toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
    have h := evalIntRV_setp_s32 (c := .lt) hcv (evalIntRV_const _ _ _ 0)
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hge0
    simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hge0; split_ifs at hge0 <;> omega
  have hmvi_eq : rv.cuts bcastSite (ctaKeyVal cid) t = toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
    unfold toSigned at hge0_v ⊢; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hge0_v ⊢; split_ifs at hge0_v ⊢ <;> omega
  have hge3_v : 3 ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
    have h := evalIntRV_setp_u32 (c := .lt) hcv (evalIntRV_const _ _ _ 3)
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hnot80
    simp only [Cmp.eval, decide_eq_true_eq] at hnot80; split_ifs at hnot80 <;> omega
  have hsetup := eval_nv_mainloop_setup (env := threadEnv L cid t)
    (evalIntRV_cutValue (s := bcastSite) (w := .w32)
      (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) (envAgrees_threadEnv L cid t))
      (evalIntRV_env_tid (envAgrees_threadEnv L cid t)))
    hge3_v (by omega)
  rcases hit with ⟨tr, htr_eq, hiter_lt⟩
  have htr_val : tr = (rv.cuts bcastSite (ctaKeyVal cid) t + 1) / 4 := Option.some.inj (htr_eq.symm.trans hsetup.2.2.2.1)
  subst htr_val
  have hiter_ev : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (.var (.iter 0)) = some (iter : ℤ) :=
    evalIntRV_iter_envAt
  have hmul4 := evalIntRV_mulLo32_exact (bas := .s) hiter_ev (evalIntRV_const _ _ _ 4) (by omega) (by omega)
  have hsp32 : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_main_sp32 off) =
      some ((iter : ℤ) * 4 + ((3 + off : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) hmul4 (evalIntRV_const _ _ _ _) (by omega) (by omega)
  have hs_le : (iter : ℤ) * 4 + (3 + off : ℕ) ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
    have hgt := evalIntRV_setp_s32 (c := .gt) hsp32 hcv
    by_contra hnot
    rw [toSigned_w32_of_lt (by omega : (iter : ℤ) * 4 + ((3 + off : ℕ) : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by omega : rv.cuts bcastSite (ctaKeyVal cid) t < 2 ^ 31)] at hgt
    simp only [Cmp.eval, show (iter : ℤ) * 4 + ((3 + off : ℕ) : ℤ) > rv.cuts bcastSite (ctaKeyVal cid) t by omega,
      decide_true, ↓reduceIte] at hgt
    exact hnotgt hgt
  have ⟨hbIdx, hH0, _, hiIdx, _, _, _, hd0, ht21, ht26, hcol4, hcolBase⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F he hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let s_f : Fin (ns_f sz b) := ⟨3 + off + iter * 4, by omega⟩
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have hmul64 := evalIntRV_mulLo64_exact (bas := .s)
    (evalIntRV_cvt_s32_64 (ds := false) hiter_ev (by omega) (by omega)) (evalIntRV_const _ _ _ 4) (by omega) (by omega)
  have hs_idx : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.const ((3 + off : ℕ) : ℤ))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 4))) = some (s_f : ℤ) := by
    have h := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ ((3 + off : ℕ) : ℤ)) hmul64 (by omega) (by omega)
    rw [h, Option.some.injEq]; dsimp only [s_f]; push_cast; ring
  refine finish_oaccum_read_nv (r := r) (elem := ga_main_elem cfg.kBlockM cfg.kBlockK off) cfg F hlay rfl hbytes b s_f h_f i_f
    (col := (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)
    ⟨(cid.y : ℤ) * (cfg.kBlockK / 4 : ℕ) + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ), by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num <;> ring⟩
    (by positivity) hd_lt ?_ ?_
  · rw [← mod64_eq_of_signed4 (s1 := paramInt L 48 .w64) (s2 := paramInt L 64 .w64) (s3 := paramInt L 40 .w64) (s4 := paramInt L 56 .w64)]
    have hsp' : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_main_sp32 off) = some (s_f : ℤ) := by
      rw [hsp32, Option.some.injEq]; dsimp only [s_f]; push_cast; ring
    have hsp_c := evalIntRV_cvt_s32_64 (ds := true) hsp' (by omega) (by omega)
    rw [← hhf] at ht21; rw [← hif] at ht26
    exact haddr cid t iter b s_f h_f i_f hg hb ht24 hsp_c ht21 ht26 hcol4 hcolBase
  · dsimp only [lp] at hbIdx hs_idx hH0 hiIdx hd0
    simp only [ga_main_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hs_idx, hH0, hiIdx, hd0, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]

theorem ga_oaccum_rem_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 29) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (bcastSite remSite : ℕ) (remForm : RemSForm := .it_p4_pm)
    (hcf0 : ga_cf0 bcastSite ∈ summary.cutFacts)
    (hcf1 : ga_cf1 cfg.kBlockM cfg.kMaxSplits bcastSite ∈ summary.cutFacts)
    (hloop : r.loop = some (ga_rem_loop cfg.kBlockM bcastSite remSite))
    (hbytes : r.bytes = 16)
    (hguard : r.guard = ga_rem_guard cfg.kBlockM cfg.kBlockK bcastSite)
    (hlift : r.lift = .elems (ga_rem_elem cfg.kBlockM cfg.kBlockK bcastSite remForm) 4)
    (haddr : ∀ (cid : Dim3) (t iter : ℕ) (b : Fin (B_f sz)) (s_f : Fin (ns_f sz b)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)),
      let env := LoopSummary.envAt (some (ga_rem_loop cfg.kBlockM bcastSite remSite)) (threadEnv L cid t) iter
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv env M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv env M₀ (ga_rem_t95 bcastSite) = some (s_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (h_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64)) = some (i_f : ℤ) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM)) = some (((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) →
      evalIntRV rv env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK)) = some ((cid.y : ℤ) * cfg.kBlockK) →
      evalIntRV rv env M₀ r.addr =
        some ((paramInt L 8 .w64 + ((s_f : ℤ) * paramInt L 48 .w64 + bMemOf L M₀ b * paramInt L 64 .w64 +
          (i_f : ℤ) * paramInt L 40 .w64 + (h_f : ℤ) * paramInt L 56 .w64 +
          ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)) * 4) % 2 ^ 64)) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  dsimp only [StructuralSummary.ReadEventLandsRV]; rw [hloop, hlift]; intro cid t hg
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have htrips : LoopSummary.TripsCountedRV rv (some (ga_rem_loop cfg.kBlockM bcastSite remSite)) (threadEnv L cid t) M₀ := by
    intro h94
    obtain ⟨h79, hrem_nz⟩ := holdsInRV_pbin_and_elim h94
    obtain ⟨h10, hge0⟩ := holdsInRV_pbin_and_elim h79
    have hte := envAgrees_threadEnv L cid t
    have hcv : evalIntRV rv (threadEnv L cid t) M₀ (ga_mviCut bcastSite) = some (rv.cuts bcastSite (ctaKeyVal cid) t) :=
      evalIntRV_cutValue (evalIntRV_cta_id_nv hte) (evalIntRV_env_tid hte)
    have hcf0_h := hcuts _ hcf0 cid t hg
    have hcf1_h := hcuts _ hcf1 cid t hg
    have ⟨hc0a, hc0b⟩ := holdsInRV_pbin_and_elim hcf0_h
    have hv0 : 0 ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
      have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcv
      rw [holdsInRV_iff_evalIntRV h] at hc0a; simp only [Cmp.eval, decide_eq_true_eq] at hc0a; split_ifs at hc0a <;> omega
    have hv32 : rv.cuts bcastSite (ctaKeyVal cid) t < 2 ^ 32 := by
      have h := evalIntRV_zcmp (c := .lt) hcv (evalIntRV_const _ _ _ 4294967296)
      rw [holdsInRV_iff_evalIntRV h] at hc0b; simp only [Cmp.eval, decide_eq_true_eq] at hc0b; split_ifs at hc0b <;> omega
    have h10_1 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 := by unfold HoldsInRV at h10; rw [evalIntRV, h10]
    have hbody := holdsInRV_pbin_or_right_of_zero hcf1_h (by rw [evalIntRV_pnot h10_1]; rfl)
    have hltM := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hbody).1).1).1).1).2
    have hmaxM : toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) < cfg.kMaxSplits := by
      have h := evalIntRV_zcmp (c := .lt) (evalIntRV_signed32_selp hcv) (evalIntRV_const _ _ _ (cfg.kMaxSplits : ℤ))
      rw [holdsInRV_iff_evalIntRV h] at hltM; simp only [Cmp.eval, decide_eq_true_eq] at hltM; split_ifs at hltM <;> omega
    have hge0_v : 0 ≤ toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
      have h := evalIntRV_setp_s32 (c := .lt) hcv (evalIntRV_const _ _ _ 0)
      rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hge0
      simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hge0; split_ifs at hge0 <;> omega
    have hmvi_eq : rv.cuts bcastSite (ctaKeyVal cid) t = toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
      unfold toSigned at hge0_v ⊢; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hge0_v ⊢; split_ifs at hge0_v ⊢ <;> omega
    have h85 : evalIntRV rv (threadEnv L cid t) M₀ (ga_mvi_rem4 bcastSite) = some ((rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4) := by
      dsimp only [ga_mvi_rem4, ga_mvi_p1]
      have h84 := evalIntRV_add32_exact (bas := .s) hcv (evalIntRV_const _ _ _ 1) (by omega) (by omega)
      have h := evalIntRV_and32 (bas := .b) h84 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [h, Option.some.injEq]
      have h3 : (3 : ℤ).toNat = 2 ^ 2 - 1 := rfl
      rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hnz : (rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4 ≠ 0 := by
      have h := evalIntRV_setp_s32 (c := .eq) h85 (evalIntRV_const _ _ _ 0)
      rw [holdsInRV_pnot_iff h] at hrem_nz
      simp only [toSigned_w32_of_lt (by omega : (rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4 < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hrem_nz
      split_ifs at hrem_nz <;> omega
    exact (eval_nv_remloop_setup hcv (by omega) (by omega) hnz).2.2.2
  refine ⟨htrips, fun iter hit hgd layout hlay => ?_⟩
  rw [hguard] at hgd
  obtain ⟨h94, hrest⟩ := holdsInRV_pbin_and_elim hgd
  obtain ⟨hnotgt, h41⟩ := holdsInRV_pbin_and_elim hrest
  obtain ⟨h79, hrem_nz⟩ := holdsInRV_pbin_and_elim h94
  obtain ⟨h10, hge0⟩ := holdsInRV_pbin_and_elim h79
  let lp := ga_rem_loop cfg.kBlockM bcastSite remSite
  have he := envAgrees_envAt L cid t (some lp) iter
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, ht8, ht24⟩ := ga_eval_t10_elim hBMBK (by omega) hntid F he hg h10
  have hnot40 : evalIntRV rv _ M₀ (ga_t40 cfg.kBlockM cfg.kBlockK) ≠ some 1 :=
    fun h1 => by rw [holdsInRV_pnot_iff h1] at h41; omega
  obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F he hg b hcx_lt hseq_pos hnot40
  obtain ⟨hv0, hv32, hm1, hmaxM, hnsM, hcv⟩ :=
    ga_eval_mvi_bounds hBM (by omega) hntid F he hg hcuts hcf0 hcf1 b hb h10 hrow_lt ht8
  have hge0_v : 0 ≤ toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
    have h := evalIntRV_setp_s32 (c := .lt) hcv (evalIntRV_const _ _ _ 0)
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot h)] at hge0
    simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hge0; split_ifs at hge0 <;> omega
  have hmvi_eq : rv.cuts bcastSite (ctaKeyVal cid) t = toSigned .w32 (rv.cuts bcastSite (ctaKeyVal cid) t) := by
    unfold toSigned at hge0_v ⊢; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hge0_v ⊢; split_ifs at hge0_v ⊢ <;> omega
  have h85 : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_mvi_rem4 bcastSite) =
      some ((rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4) := by
    dsimp only [ga_mvi_rem4, ga_mvi_p1]
    have h84 := evalIntRV_add32_exact (bas := .s) hcv (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    have h := evalIntRV_and32 (bas := .b) h84 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have h3 : (3 : ℤ).toNat = 2 ^ 2 - 1 := rfl
    rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hnz : (rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4 ≠ 0 := by
    have h := evalIntRV_setp_s32 (c := .eq) h85 (evalIntRV_const _ _ _ 0)
    rw [holdsInRV_pnot_iff h] at hrem_nz
    simp only [toSigned_w32_of_lt (by omega : (rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4 < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hrem_nz
    split_ifs at hrem_nz <;> omega
  have hsetup := eval_nv_remloop_setup (env := threadEnv L cid t)
    (evalIntRV_cutValue (s := bcastSite) (w := .w32)
      (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) (envAgrees_threadEnv L cid t))
      (evalIntRV_env_tid (envAgrees_threadEnv L cid t)))
    (by omega) (by omega) hnz
  rcases hit with ⟨tr, htr_eq, hiter_lt⟩
  have htr_val : tr = (rv.cuts bcastSite (ctaKeyVal cid) t + 1) % 4 := Option.some.inj (htr_eq.symm.trans hsetup.2.2.1)
  subst htr_val
  have hiter_ev : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (.var (.iter 0)) = some (iter : ℤ) :=
    evalIntRV_iter_envAt
  have ⟨ht95, ht95_32, ht97, ht87_ge3⟩ := evalIntRV_nv_rem_split hcv hiter_ev (by omega) (by omega) (by omega) (by omega)
  set sval : ℤ := if rv.cuts bcastSite (ctaKeyVal cid) t < 3 then 3 + (iter : ℤ) else 4 * ((rv.cuts bcastSite (ctaKeyVal cid) t + 1) / 4) + 3 + (iter : ℤ)
  have hs_le : sval ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
    have hgt := evalIntRV_setp_s32 (c := .gt) ht95_32 hcv
    dsimp only [ga_rem_t95, ga_main_trips, ga_main_t87, ga_mvi_rem4, ga_mvi_p1] at hnotgt
    rw [holdsInRV_pnot_iff hgt] at hnotgt
    simp only [toSigned_w32_of_lt (by dsimp only [sval]; split_ifs <;> omega : sval < 2 ^ 31),
      toSigned_w32_of_lt (by omega : rv.cuts bcastSite (ctaKeyVal cid) t < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hnotgt
    split_ifs at hnotgt <;> omega
  have hge3 : 3 ≤ rv.cuts bcastSite (ctaKeyVal cid) t := by
    by_contra hlt3; dsimp only [sval] at hs_le
    simp only [show rv.cuts bcastSite (ctaKeyVal cid) t < 3 by omega, ↓reduceIte] at hs_le; omega
  have hsval_eq : sval = 4 * ((rv.cuts bcastSite (ctaKeyVal cid) t + 1) / 4) + 3 + (iter : ℤ) := by
    dsimp only [sval]; simp only [show ¬(rv.cuts bcastSite (ctaKeyVal cid) t < 3) by omega, ↓reduceIte]
  have ht97_1 : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_rem_t97 bcastSite) = some 1 := by
    dsimp only [ga_rem_t97]; simpa [show ¬(rv.cuts bcastSite (ctaKeyVal cid) t < 3) by omega] using ht97
  have ht87 : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_main_t87 bcastSite) =
      some ((rv.cuts bcastSite (ctaKeyVal cid) t + 1) / 4 - 1) := ht87_ge3 hge3
  have ⟨hbIdx, hH0, _, hiIdx, _, _, _, hd0, ht21, ht26, hcol4, hcolBase⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F he hg b hb hseq_pos hrow_lt
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
  let s_f : Fin (ns_f sz b) := ⟨sval.toNat, by omega⟩
  let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hsf : (s_f : ℤ) = sval := by dsimp only [s_f]; omega
  have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  refine finish_oaccum_read_nv (r := r) (elem := ga_rem_elem cfg.kBlockM cfg.kBlockK bcastSite remForm) cfg F hlay rfl hbytes b s_f h_f i_f
    (col := (cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4)
    ⟨(cid.y : ℤ) * (cfg.kBlockK / 4 : ℕ) + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ), by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num <;> ring⟩
    (by positivity) hd_lt ?_ ?_
  · rw [← mod64_eq_of_signed4 (s1 := paramInt L 48 .w64) (s2 := paramInt L 64 .w64) (s3 := paramInt L 40 .w64) (s4 := paramInt L 56 .w64)]
    rw [← hsf] at ht95; rw [← hhf] at ht21; rw [← hif] at ht26
    exact haddr cid t iter b s_f h_f i_f hg hb ht24 ht95 ht21 ht26 hcol4 hcolBase
  · have hm1 := evalIntRV_mulLo64_exact (bas := .s) ht97_1 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ht97_1 ht87 (by omega) (by omega)
    have hm2' := evalIntRV_mulLo64_exact (bas := .s) ht87 ht97_1 (by omega) (by omega)
    have hm3 := evalIntRV_mulLo64_exact (bas := .s) hm2 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hm3' := evalIntRV_mulLo64_exact (bas := .s) hm2' (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hs_idx : evalIntRV rv (LoopSummary.envAt (some lp) (threadEnv L cid t) iter) M₀ (ga_rem_sIdx bcastSite remForm) = some (s_f : ℤ) := by
      cases remForm <;> dsimp only [ga_rem_sIdx]
      · have ha1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hiter_ev (by omega) (by omega)
        have ha2 := evalIntRV_add64_exact (bas := .s) ha1 hm1 (by omega) (by omega)
        have ha3 := evalIntRV_add64_exact (bas := .s) ha2 hm3 (by omega) (by omega)
        rw [ha3, Option.some.injEq]; omega
      · have ha1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hm1 (by omega) (by omega)
        have ha2 := evalIntRV_add64_exact (bas := .s) ha1 hm3 (by omega) (by omega)
        have ha3 := evalIntRV_add64_exact (bas := .s) ha2 hiter_ev (by omega) (by omega)
        rw [ha3, Option.some.injEq]; omega
      · have ha1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hm3' (by omega) (by omega)
        have ha2 := evalIntRV_add64_exact (bas := .s) ha1 hm1 (by omega) (by omega)
        have ha3 := evalIntRV_add64_exact (bas := .s) ha2 hiter_ev (by omega) (by omega)
        rw [ha3, Option.some.injEq]; omega
      · have ha1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hm3' (by omega) (by omega)
        have ha2 := evalIntRV_add64_exact (bas := .s) ha1 hiter_ev (by omega) (by omega)
        have ha3 := evalIntRV_add64_exact (bas := .s) ha2 hm1 (by omega) (by omega)
        rw [ha3, Option.some.injEq]; omega
      · have ha1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hiter_ev (by omega) (by omega)
        have ha2 := evalIntRV_add64_exact (bas := .s) ha1 hm3' (by omega) (by omega)
        have ha3 := evalIntRV_add64_exact (bas := .s) ha2 hm1 (by omega) (by omega)
        rw [ha3, Option.some.injEq]; omega
    dsimp only [lp] at hs_idx hbIdx hH0 hiIdx hd0
    simp only [ga_rem_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hs_idx, hH0, hiIdx, hd0, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]

private theorem ga_t10_same_cta {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t t' B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (hBM : BM = 16 ∨ BM = 8)
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (ht : t < 256) (ht' : t' < 256) (hgz : cid.z < L.nctaid.z)
    (b : Fin B) (hb : cid.z = b) (hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ))
    (ht8 : evalIntRV rv (threadEnv L cid t) M₀ ga_t8 = some (numSplits b : ℤ))
    (h10 : HoldsInRV rv (threadEnv L cid t) M₀ (ga_t10 BM)) :
    evalIntRV rv (threadEnv L cid t') M₀ (ga_t10 BM) = some 1 := by
  have hte := envAgrees_threadEnv L cid t
  have hte' := envAgrees_threadEnv L cid t'
  obtain ⟨h4, h9⟩ := holdsInRV_pbin_and_elim h10
  obtain ⟨h0, h3⟩ := holdsInRV_pbin_and_elim h4
  have h0' : evalIntRV rv (threadEnv L cid t') M₀ ga_t0 = some 1 := by
    have h := evalIntRV_nv_t0 (rv := rv) F hte' hgz; simp only [hb, b.isLt, ↓reduceIte] at h; exact h
  have ht1_0 := (ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt).1
  have ht1' := (ga_eval_row_terms (rv := rv) hBM F hte' ht' b hcx_lt).1
  have h3' : evalIntRV rv (threadEnv L cid t') M₀ (ga_t3 BM) = some 1 := by
    have hv2 : ∃ v, evalIntRV rv (threadEnv L cid t) M₀ (ga_t2 BM) = some v :=
      ⟨_, evalIntRV_add32 (bas := .s) ht1_0 (evalIntRV_const _ _ _ _)⟩
    rcases hv2 with ⟨v2, hv2⟩
    have hv2' : evalIntRV rv (threadEnv L cid t') M₀ (ga_t2 BM) = some v2 := by
      dsimp only [ga_t2] at hv2 ⊢
      rw [evalIntRV_add32 (bas := .s) ht1' (evalIntRV_const _ _ _ _),
        ← evalIntRV_add32 (bas := .s) ht1_0 (evalIntRV_const _ _ _ _)]; exact hv2
    have hs1 := evalIntRV_shr hv2 (evalIntRV_const _ _ _ 31) (t := ⟨.s, .w32⟩)
    have hs1' := evalIntRV_shr hv2' (evalIntRV_const _ _ _ 31) (t := ⟨.s, .w32⟩)
    have hs2 := evalIntRV_shr hs1 (evalIntRV_const _ _ _ (ga_ushBM BM)) (t := ⟨.u, .w32⟩)
    have hs2' := evalIntRV_shr hs1' (evalIntRV_const _ _ _ (ga_ushBM BM)) (t := ⟨.u, .w32⟩)
    have ha := evalIntRV_add32 (bas := .s) hv2 hs2
    have ha' := evalIntRV_add32 (bas := .s) hv2' hs2'
    have hs4 := evalIntRV_shr ha (evalIntRV_const _ _ _ (ga_shBM BM)) (t := ⟨.s, .w32⟩)
    have hs4' := evalIntRV_shr ha' (evalIntRV_const _ _ _ (ga_shBM BM)) (t := ⟨.s, .w32⟩)
    have hge := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX hte) hs4
    have hge' := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX hte') hs4'
    have heq : evalIntRV rv (threadEnv L cid t') M₀ (ga_t3 BM) = evalIntRV rv (threadEnv L cid t) M₀ (ga_t3 BM) := by
      dsimp only [ga_t3]; rw [evalIntRV_pnot hge', evalIntRV_pnot hge]
    rw [heq]; unfold HoldsInRV at h3; rw [evalIntRV, h3]
  have hZ' : evalIntRV rv (threadEnv L cid t') M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte'
  have ht8' : evalIntRV rv (threadEnv L cid t') M₀ ga_t8 = some (numSplits b : ℤ) := evalIntRV_nv_ns F hte' b hZ'
  have h9' : evalIntRV rv (threadEnv L cid t') M₀ ga_t9 = some 1 := by
    have hlt := evalIntRV_setp_s32 (c := .lt) ht8' (evalIntRV_const _ _ _ 2)
    have hlt0 := evalIntRV_setp_s32 (c := .lt) ht8 (evalIntRV_const _ _ _ 2)
    dsimp only [ga_t9]; rw [evalIntRV_pnot hlt]; unfold ga_t9 HoldsInRV at h9; rw [← evalIntRV_pnot hlt0, evalIntRV, h9]
  dsimp only [ga_t10]; rw [evalIntRV_pbin_and (evalIntRV_pbin_and h0' h3') h9']; rfl

theorem ga_mvi_cut_holds {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {cl : CutLineSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (rawVal : SymTerm)
    (hloopAt : summary.loopAt cl.site = none) (hwidth : cl.width = .w32)
    (hruns : cl.runs = ga_t10 cfg.kBlockM)
    (hvals : cl.rawVals = [rawVal])
    (hholds : cl.rawHolds = [ga_mvi_rawHold cfg.kBlockM cfg.kMaxSplits rawVal])
    (heval : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 →
      (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t1 = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_rowBase cfg.kBlockM) = some ((cid.x : ℤ) * cfg.kBlockM) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t8 = some (ns_f sz b : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_seq64 = some (seq_f sz b : ℤ) →
      EvalModRV 64 rv (threadEnv L cid t) M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) ga_bMem)
        (bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_tidModRW cfg.kBlockM) = some ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_tidDivRW cfg.kBlockM) = some ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) →
      (∀ s : ℕ, (s : ℤ) < (ns_f sz b : ℤ) →
        let p := paramInt L 72 .w64 +
          ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
           (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
           (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)) +
           bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
        0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)) →
      ∃ v, evalIntRV rv (threadEnv L cid t) M₀ rawVal = some v ∧
        0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < cfg.kMaxSplits ∧ toSigned .w32 v < (ns_f sz b : ℤ)) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hrun iter hit
  dsimp only [StructuralSummary.CutLineHoldsAtRV, StructuralSummary.CutLineBodyHoldsRV] at *; rw [hloopAt] at hit ⊢; subst hit; dsimp only [LoopSummary.envAt]
  rw [hruns] at hrun
  obtain ⟨_, hEven, hViewsInMem, _⟩ := hSafe
  have hte := envAgrees_threadEnv L cid t
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, ht8, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg hrun
  have ⟨ht1, hrb, _, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt
  have ⟨hmodRW, hdivRW, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hte ht
  have hp176 := evalIntRV_env_param (rv := rv) hte M₀ F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have htSeq : evalIntRV rv (threadEnv L cid t) M₀ ga_seq64 = some (seq_f sz b : ℤ) :=
    evalIntRV_cvt_s32_64 (ds := true) hp176 (by omega) (F.hseq_lt b)
  have hbmem : EvalModRV 64 rv (threadEnv L cid t) M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) ga_bMem)
      (bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) := by
    unfold EvalModRV
    have hp112 := evalIntRV_env_param (rv := rv) hte M₀ F.hload_112
    have hm := evalIntRV_mulLo64 (bas := .s) hp112 ht24
    rw [hm, Option.some.injEq]
    set s112 := signedBits .w64 (paramInt L 112 .w64)
    obtain ⟨k112, hk112⟩ := signedBits_w64_exists (paramInt L 112 .w64)
    change paramInt L 112 .w64 = s112 + k112 * 2 ^ 64 at hk112
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k112 * bMemOf L M₀ b, ?_⟩)
    rw [hk112]; ring
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % cfg.kBlockM = 0 := by
    have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    rcases hBM with h1 | h1 <;> rw [h1] at hev hcx_lt ⊢ <;> dsimp only [ga_rowW] <;> omega
  have h10_1 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 := by unfold HoldsInRV at hrun; rw [evalIntRV, hrun]
  have hLSE : ∀ s : ℕ, (s : ℤ) < (ns_f sz b : ℤ) →
      let p := paramInt L 72 .w64 +
        ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
         (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)) +
         bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
      0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
    intro s hs
    obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos (by positivity) hrow_lt
    let s_f : Fin (ns_f sz b) := ⟨s, by omega⟩
    let h_f : Fin (H_f sz) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)).toNat, by omega⟩
    let i_f : Fin (seq_f sz b) := ⟨(((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)).toNat, by omega⟩
    have hhf : (h_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
    have hif : (i_f : ℤ) = ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
    have hlb := eval_lseaccum_load_bounds_nv cfg F hViewsInMem b s_f h_f i_f
    simpa [s_f, hhf, hif] using hlb
  obtain ⟨v, hv, h0, h32, hm1, hmx, hns⟩ := heval cid t b hg hb h10_1 hrow_lt ht1 hrb ht8 htSeq hbmem hmodRW hdivRW hLSE
  rw [hwidth, hvals, hholds]
  refine ⟨fun _ raw hr => ?_, fun h hm => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨v, hv, h0, h32⟩
  · simp only [List.mem_singleton] at hm; subst hm
    have hrowLt0 : evalIntRV rv (threadEnv L cid t) M₀ (ga_rowLt_zcmp cfg.kBlockM) = some 0 := by
      have ht1S : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t1) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
        have hs := evalIntRV_signed32_selp ht1; rw [toSigned_w32_of_lt (F.hmax_idx_lt b)] at hs; exact hs
      have hcxS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
        have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hte)
        rw [toSigned_w32_of_lt (by have := F.hmax_idx_lt b; rcases hBM with h1 | h1 <;> rw [h1] at hcx_lt <;> omega)] at hs; exact hs
      have hadd := evalIntRV_zbin_add (evalIntRV_zbin_mul hcxS (evalIntRV_const _ _ _ (cfg.kBlockM : ℤ)))
        (evalIntRV_zbin_ediv (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ (ga_rowW cfg.kBlockM : ℤ)))
      have hlt := evalIntRV_zcmp (c := .lt) hadd ht1S
      have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + (t : ℤ) / (ga_rowW cfg.kBlockM : ℤ) =
          (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) := by
        rcases hBM with h1 | h1 <;> rw [h1] <;> dsimp only [ga_rowW] <;> omega
      rw [hrow_eq] at hlt; simp only [Cmp.eval, hrow_lt, decide_true, ↓reduceIte] at hlt
      dsimp only [ga_rowLt_zcmp]; rw [evalIntRV_pnot hlt]; rfl
    have hnsS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t8) = some (ns_f sz b : ℤ) := by
      have hs := evalIntRV_signed32_selp ht8; rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
    exact holdsInRV_mvi_cut_body hv (Or.inl hrowLt0) hnsS hm1 hmx (fun _ => hns)

theorem ga_mvi_cut_holds8 {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {cl : CutLineSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (rawVal : SymTerm)
    (hloopAt : summary.loopAt cl.site = none) (hwidth : cl.width = .w32)
    (hruns : cl.runs = ga_t10 cfg.kBlockM)
    (hvals : cl.rawVals = [rawVal])
    (hholds : cl.rawHolds = [ga_mvi_rawHold cfg.kBlockM cfg.kMaxSplits rawVal])
    (heval : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)),
      InGrid L summary.ntid cid t → cid.z = b →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 →
      (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t1 = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_rowBase cfg.kBlockM) = some ((cid.x : ℤ) * cfg.kBlockM) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t8 = some (ns_f sz b : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_seq64 = some (seq_f sz b : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_bMem = some (bMemOf L M₀ b) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_tidModRW cfg.kBlockM) = some ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_tidDivRW cfg.kBlockM) = some ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) →
      (∀ s : ℕ, (s : ℤ) < (ns_f sz b : ℤ) →
        let p := paramInt L 72 .w64 +
          ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
           (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) / (seq_f sz b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
           (((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) % (seq_f sz b : ℤ)) +
           bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
        0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)) →
      ∃ v, evalIntRV rv (threadEnv L cid t) M₀ rawVal = some v ∧
        0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < cfg.kMaxSplits ∧ toSigned .w32 v < (ns_f sz b : ℤ)) :
    summary.CutLineHoldsAtRV L M₀ rv cl :=
  ga_mvi_cut_holds cfg hBMBK hmaxS_lt hntid F hSafe rawVal hloopAt hwidth hruns hvals hholds
    (fun cid t b hg hb h10 hrow_lt ht1 hrb ht8 htSeq _ hmodRW hdivRW hLSE => by
      have hte := envAgrees_threadEnv L cid t
      have h10H : HoldsInRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) := (holdsInRV_iff_evalIntRV h10).mpr (by decide)
      obtain ⟨b', hb', _, _, _, _, _, _, _, _, ht24⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10H
      have hbb : b' = b := Fin.ext (by omega)
      rw [hbb] at ht24
      exact heval cid t b hg hb h10 hrow_lt ht1 hrb ht8 htSeq ht24 hmodRW hdivRW hLSE)

theorem ga_wmax_cut_holds {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {cl : CutLineSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (mviSite : ℕ) (rawVal : SymTerm)
    (hcf2 : ga_cf2 mviSite ∈ summary.cutFacts)
    (hcf3 : ga_cf3 cfg.kBlockM cfg.kMaxSplits mviSite ∈ summary.cutFacts)
    (hloopAt : summary.loopAt cl.site = none) (hwidth : cl.width = .w32)
    (hruns : cl.runs = ga_wmax_runs cfg.kBlockM)
    (hvals : cl.rawVals = [rawVal])
    (hholds : cl.rawHolds = [ga_mvi_rawHold cfg.kBlockM cfg.kMaxSplits rawVal])
    (heval : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)),
      t < 256 →
      evalIntRV rv (threadEnv L cid t) M₀ (.var .tid) = some (t : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_ctaKey = some (ctaKeyVal cid) →
      (∀ t' : ℕ, t' < 256 → t' / ga_rowW cfg.kBlockM = t / ga_rowW cfg.kBlockM →
        0 ≤ rv.cuts mviSite (ctaKeyVal cid) t' ∧ rv.cuts mviSite (ctaKeyVal cid) t' < 2 ^ 32 ∧
        -1 ≤ toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') ∧
        toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') < min (cfg.kMaxSplits : ℤ) (ns_f sz b : ℤ)) →
      ∃ v, evalIntRV rv (threadEnv L cid t) M₀ rawVal = some v ∧
        0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < min (cfg.kMaxSplits : ℤ) (ns_f sz b : ℤ)) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hrun iter hit
  dsimp only [StructuralSummary.CutLineHoldsAtRV, StructuralSummary.CutLineBodyHoldsRV] at *; rw [hloopAt] at hit ⊢; subst hit; dsimp only [LoopSummary.envAt]
  rw [hruns] at hrun
  obtain ⟨_, hEven, _, _⟩ := hSafe
  have hte := envAgrees_threadEnv L cid t
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨h10, _⟩ := holdsInRV_pbin_and_elim hrun
  obtain ⟨b, hb, _, _, hcx_lt, _, _, _, _, ht8, _⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have hml := F.hmax_idx_lt b
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % cfg.kBlockM = 0 := by
    have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have hlane : ∀ t' : ℕ, t' < 256 → t' / ga_rowW cfg.kBlockM = t / ga_rowW cfg.kBlockM →
      0 ≤ rv.cuts mviSite (ctaKeyVal cid) t' ∧ rv.cuts mviSite (ctaKeyVal cid) t' < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') ∧
      toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') < min (cfg.kMaxSplits : ℤ) (ns_f sz b : ℤ) := by
    intro t' ht' hdiv'
    have hg' : InGrid L summary.ntid cid t' := ⟨hg.1, hg.2.1, hg.2.2.1, hntid.symm ▸ ht'⟩
    have hte' := envAgrees_threadEnv L cid t'
    have h10' := ga_t10_same_cta hBM F ht ht' hg.2.2.1 b hb hcx_lt ht8 h10
    have hcf2_h := hcuts _ hcf2 cid t' hg'
    have hcf3_h := hcuts _ hcf3 cid t' hg'
    have hcv' : evalIntRV rv (threadEnv L cid t') M₀ (.app2 (.cutValue mviSite .w32) ga_ctaKey (.var .tid)) =
        some (rv.cuts mviSite (ctaKeyVal cid) t') := evalIntRV_cutValue (evalIntRV_cta_id_nv hte') (evalIntRV_env_tid hte')
    have ⟨hc2a, hc2b⟩ := holdsInRV_pbin_and_elim hcf2_h
    have h0' : 0 ≤ rv.cuts mviSite (ctaKeyVal cid) t' := by
      have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcv'
      rw [holdsInRV_iff_evalIntRV h] at hc2a; simp only [Cmp.eval, decide_eq_true_eq] at hc2a; split_ifs at hc2a <;> omega
    have h32' : rv.cuts mviSite (ctaKeyVal cid) t' < 2 ^ 32 := by
      have h := evalIntRV_zcmp (c := .lt) hcv' (evalIntRV_const _ _ _ 4294967296)
      rw [holdsInRV_iff_evalIntRV h] at hc2b; simp only [Cmp.eval, decide_eq_true_eq] at hc2b; split_ifs at hc2b <;> omega
    have hbody := holdsInRV_pbin_or_right_of_zero hcf3_h (by rw [evalIntRV_pnot h10']; rfl)
    have ⟨h12, hns_or⟩ := holdsInRV_pbin_and_elim hbody
    have ⟨hm1, hmax⟩ := holdsInRV_pbin_and_elim h12
    have hs' := evalIntRV_signed32_selp hcv'
    have hrm1 : -1 ≤ toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') := by
      have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs'
      rw [holdsInRV_iff_evalIntRV h] at hm1; simp only [Cmp.eval, decide_eq_true_eq] at hm1; split_ifs at hm1 <;> omega
    have hrmax : toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') < cfg.kMaxSplits := by
      have h := evalIntRV_zcmp (c := .lt) hs' (evalIntRV_const _ _ _ (cfg.kMaxSplits : ℤ))
      rw [holdsInRV_iff_evalIntRV h] at hmax; simp only [Cmp.eval, decide_eq_true_eq] at hmax; split_ifs at hmax <;> omega
    have hrow_lt' : (cid.x : ℤ) * cfg.kBlockM + ((t' / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
      rcases hBM with h1 | h1 <;> rw [h1] at hev hcx_lt ⊢ <;> dsimp only [ga_rowW] <;> omega
    have hrowLt0' : evalIntRV rv (threadEnv L cid t') M₀ (ga_rowLt_zcmp cfg.kBlockM) = some 0 := by
      have ht1' := (ga_eval_row_terms (rv := rv) hBM F hte' ht' b hcx_lt).1
      have ht1S' : evalIntRV rv (threadEnv L cid t') M₀ (signedTerm ga_t1) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
        have hs := evalIntRV_signed32_selp ht1'; rw [toSigned_w32_of_lt hml] at hs; exact hs
      have hcxS' : evalIntRV rv (threadEnv L cid t') M₀ (signedTerm (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
        have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hte')
        rw [toSigned_w32_of_lt (by rcases hBM with h1 | h1 <;> rw [h1] at hcx_lt <;> omega)] at hs; exact hs
      have hadd := evalIntRV_zbin_add (evalIntRV_zbin_mul hcxS' (evalIntRV_const _ _ _ (cfg.kBlockM : ℤ)))
        (evalIntRV_zbin_ediv (evalIntRV_env_tid hte') (evalIntRV_const _ _ _ (ga_rowW cfg.kBlockM : ℤ)))
      have hlt := evalIntRV_zcmp (c := .lt) hadd ht1S'
      have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + (t' : ℤ) / (ga_rowW cfg.kBlockM : ℤ) =
          (cid.x : ℤ) * cfg.kBlockM + ((t' / ga_rowW cfg.kBlockM : ℕ) : ℤ) := by
        rcases hBM with h1 | h1 <;> rw [h1] <;> dsimp only [ga_rowW] <;> omega
      rw [hrow_eq] at hlt; simp only [Cmp.eval, hrow_lt', decide_true, ↓reduceIte] at hlt
      dsimp only [ga_rowLt_zcmp]; rw [evalIntRV_pnot hlt]; rfl
    have hZ' : evalIntRV rv (threadEnv L cid t') M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
      simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte'
    have hnsS' : evalIntRV rv (threadEnv L cid t') M₀ (signedTerm ga_t8) = some (ns_f sz b : ℤ) := by
      have hs := evalIntRV_signed32_selp (evalIntRV_nv_ns F hte' b hZ')
      rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
    have hrns : toSigned .w32 (rv.cuts mviSite (ctaKeyVal cid) t') < (ns_f sz b : ℤ) := by
      have hlt := holdsInRV_pbin_or_right_of_zero hns_or hrowLt0'
      have h := evalIntRV_zcmp (c := .lt) hs' hnsS'
      rw [holdsInRV_iff_evalIntRV h] at hlt; simp only [Cmp.eval, decide_eq_true_eq] at hlt; split_ifs at hlt <;> omega
    exact ⟨h0', h32', hrm1, lt_min hrmax hrns⟩
  obtain ⟨v, hv, h0, h32, hm1, hmin⟩ := heval cid t b ht (evalIntRV_env_tid hte) hcta hlane
  rw [hwidth, hvals, hholds]
  refine ⟨fun _ raw hr => ?_, fun h hm => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨v, hv, h0, h32⟩
  · simp only [List.mem_singleton] at hm; subst hm
    have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
      rcases hBM with h1 | h1 <;> rw [h1] at hev hcx_lt ⊢ <;> dsimp only [ga_rowW] <;> omega
    have hrowLt0 : evalIntRV rv (threadEnv L cid t) M₀ (ga_rowLt_zcmp cfg.kBlockM) = some 0 := by
      have ht1 := (ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt).1
      have ht1S : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t1) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
        have hs := evalIntRV_signed32_selp ht1; rw [toSigned_w32_of_lt hml] at hs; exact hs
      have hcxS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
        have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hte)
        rw [toSigned_w32_of_lt (by rcases hBM with h1 | h1 <;> rw [h1] at hcx_lt <;> omega)] at hs; exact hs
      have hadd := evalIntRV_zbin_add (evalIntRV_zbin_mul hcxS (evalIntRV_const _ _ _ (cfg.kBlockM : ℤ)))
        (evalIntRV_zbin_ediv (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ (ga_rowW cfg.kBlockM : ℤ)))
      have hlt := evalIntRV_zcmp (c := .lt) hadd ht1S
      have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + (t : ℤ) / (ga_rowW cfg.kBlockM : ℤ) =
          (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) := by
        rcases hBM with h1 | h1 <;> rw [h1] <;> dsimp only [ga_rowW] <;> omega
      rw [hrow_eq] at hlt; simp only [Cmp.eval, hrow_lt, decide_true, ↓reduceIte] at hlt
      dsimp only [ga_rowLt_zcmp]; rw [evalIntRV_pnot hlt]; rfl
    have hnsS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t8) = some (ns_f sz b : ℤ) := by
      have hs := evalIntRV_signed32_selp ht8; rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
    exact holdsInRV_mvi_cut_body hv (Or.inl hrowLt0) hnsS hm1 (lt_min_iff.mp hmin).1 (fun _ => (lt_min_iff.mp hmin).2)

theorem ga_bcast_cut_holds {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {cl : CutLineSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128)) (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (wmaxSite off : ℕ) (hoff : off % (if cfg.kBlockM = 16 then 64 else 32) = 0) (hoff_lt : off + 64 < 2 ^ 31)
    (rawVal : SymTerm)
    (hcf4 : ga_cf4 wmaxSite ∈ summary.cutFacts)
    (hcf5 : ga_cf5 cfg.kBlockM cfg.kMaxSplits wmaxSite ∈ summary.cutFacts)
    (hloopAt : summary.loopAt cl.site = none) (hwidth : cl.width = .w32)
    (hruns : cl.runs = ga_t10 cfg.kBlockM)
    (hvals : cl.rawVals = [rawVal])
    (hholds : cl.rawHolds = [ga_bcast_rawHold cfg.kBlockM cfg.kMaxSplits rawVal])
    (hrawVal : ∀ (cid : Dim3) (t : ℕ), t < 256 →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_tidDivRW cfg.kBlockM) = some ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t0 = some 1 →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_t3 cfg.kBlockM) = some 1 →
      evalIntRV rv (threadEnv L cid t) M₀ ga_t9 = some 1 →
      evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 →
      evalIntRV rv (threadEnv L cid t) M₀ ga_ctaKey = some (ctaKeyVal cid) →
      evalIntRV rv (threadEnv L cid t) M₀ rawVal = some (rv.cuts wmaxSite (ctaKeyVal cid) ((t / ga_rowW cfg.kBlockM) * ga_rowW cfg.kBlockM))) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg h10 iter hit
  dsimp only [StructuralSummary.CutLineHoldsAtRV, StructuralSummary.CutLineBodyHoldsRV] at *; rw [hloopAt] at hit ⊢; subst hit; dsimp only [LoopSummary.envAt]
  rw [hruns] at h10
  obtain ⟨_, hEven, _, _⟩ := hSafe
  have hte := envAgrees_threadEnv L cid t
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨h4, h9⟩ := holdsInRV_pbin_and_elim h10
  obtain ⟨h0, h3⟩ := holdsInRV_pbin_and_elim h4
  obtain ⟨b, hb, _, _, hcx_lt, _, _, _, _, ht8, _⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % cfg.kBlockM = 0 := by
    have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have ⟨_, hdivRW, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hte ht
  have h0_1 : evalIntRV rv (threadEnv L cid t) M₀ ga_t0 = some 1 := by unfold HoldsInRV at h0; rw [evalIntRV, h0]
  have h3_1 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t3 cfg.kBlockM) = some 1 := by unfold HoldsInRV at h3; rw [evalIntRV, h3]
  have h9_1 : evalIntRV rv (threadEnv L cid t) M₀ ga_t9 = some 1 := by unfold HoldsInRV at h9; rw [evalIntRV, h9]
  have h10_1 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t10 cfg.kBlockM) = some 1 := by unfold HoldsInRV at h10; rw [evalIntRV, h10]
  have hraw := hrawVal cid t ht hdivRW h0_1 h3_1 h9_1 h10_1 hcta
  set L0 : ℕ := (t / ga_rowW cfg.kBlockM) * ga_rowW cfg.kBlockM
  have hL0_lt : L0 < 256 := by dsimp only [L0, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have hgL : InGrid L summary.ntid cid L0 := ⟨hg.1, hg.2.1, hg.2.2.1, hntid.symm ▸ hL0_lt⟩
  have hteL := envAgrees_threadEnv L cid L0
  have hcf4_h := hcuts _ hcf4 cid L0 hgL
  have hcf5_h := hcuts _ hcf5 cid L0 hgL
  have hcvL : evalIntRV rv (threadEnv L cid L0) M₀ (.app2 (.cutValue wmaxSite .w32) ga_ctaKey (.var .tid)) =
      some (rv.cuts wmaxSite (ctaKeyVal cid) L0) := evalIntRV_cutValue (evalIntRV_cta_id_nv hteL) (evalIntRV_env_tid hteL)
  have ⟨hc4a, hc4b⟩ := holdsInRV_pbin_and_elim hcf4_h
  have h0L : 0 ≤ rv.cuts wmaxSite (ctaKeyVal cid) L0 := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcvL
    rw [holdsInRV_iff_evalIntRV h] at hc4a; simp only [Cmp.eval, decide_eq_true_eq] at hc4a; split_ifs at hc4a <;> omega
  have h32L : rv.cuts wmaxSite (ctaKeyVal cid) L0 < 2 ^ 32 := by
    have h := evalIntRV_zcmp (c := .lt) hcvL (evalIntRV_const _ _ _ 4294967296)
    rw [holdsInRV_iff_evalIntRV h] at hc4b; simp only [Cmp.eval, decide_eq_true_eq] at hc4b; split_ifs at hc4b <;> omega
  have h10L := ga_t10_same_cta hBM F ht hL0_lt hg.2.2.1 b hb hcx_lt ht8 h10
  have hrunL : evalIntRV rv (threadEnv L cid L0) M₀ (ga_wmax_runs cfg.kBlockM) = some 1 := by
    have hgt0 : evalIntRV rv (threadEnv L cid L0) M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var .tid) (.const 255)) = some 0 := by
      have h := evalIntRV_setp_s32 (c := .gt) (evalIntRV_env_tid (rv := rv) (M₀ := M₀) hteL) (evalIntRV_const rv _ M₀ 255)
      simpa [toSigned_w32_of_lt (by omega : (L0 : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (255 : ℤ) < 2 ^ 31), Cmp.eval, show ¬((L0 : ℤ) > 255) by omega] using h
    have hmodL := (ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hteL hL0_lt).1
    have hmod0 : L0 % ga_rowW cfg.kBlockM = 0 := by dsimp only [L0, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
    rw [hmod0] at hmodL
    have ht14L : evalIntRV rv (threadEnv L cid L0) M₀ (ga_t14 cfg.kBlockM) = some 0 := by
      have h := evalIntRV_setp_s32 (c := .ne) hmodL (evalIntRV_const _ _ _ 0)
      dsimp only [ga_t14]; simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
    dsimp only [ga_wmax_runs]; rw [evalIntRV_pbin_and h10L (by rw [evalIntRV_pnot (evalIntRV_pbin_or hgt0 ht14L)])]; rfl
  have hbody := holdsInRV_pbin_or_right_of_zero hcf5_h (by rw [evalIntRV_pnot hrunL]; rfl)
  have ⟨h12, hns_or⟩ := holdsInRV_pbin_and_elim hbody
  have ⟨hm1, hmax⟩ := holdsInRV_pbin_and_elim h12
  have hsL := evalIntRV_signed32_selp hcvL
  have hrm1 : -1 ≤ toSigned .w32 (rv.cuts wmaxSite (ctaKeyVal cid) L0) := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hsL
    rw [holdsInRV_iff_evalIntRV h] at hm1; simp only [Cmp.eval, decide_eq_true_eq] at hm1; split_ifs at hm1 <;> omega
  have hrmax : toSigned .w32 (rv.cuts wmaxSite (ctaKeyVal cid) L0) < cfg.kMaxSplits := by
    have h := evalIntRV_zcmp (c := .lt) hsL (evalIntRV_const _ _ _ (cfg.kMaxSplits : ℤ))
    rw [holdsInRV_iff_evalIntRV h] at hmax; simp only [Cmp.eval, decide_eq_true_eq] at hmax; split_ifs at hmax <;> omega
  have hrow_ltL : (cid.x : ℤ) * cfg.kBlockM + ((L0 / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    dsimp only [L0, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] at hev hcx_lt ⊢ <;> omega
  have hml := F.hmax_idx_lt b
  have hrowLt0L : evalIntRV rv (threadEnv L cid L0) M₀ (ga_rowLt_zcmp cfg.kBlockM) = some 0 := by
    have ht1L := (ga_eval_row_terms (rv := rv) hBM F hteL hL0_lt b hcx_lt).1
    have ht1SL : evalIntRV rv (threadEnv L cid L0) M₀ (signedTerm ga_t1) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
      have hs := evalIntRV_signed32_selp ht1L; rw [toSigned_w32_of_lt hml] at hs; exact hs
    have hcxSL : evalIntRV rv (threadEnv L cid L0) M₀ (signedTerm (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
      have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hteL)
      rw [toSigned_w32_of_lt (by rcases hBM with h1 | h1 <;> rw [h1] at hcx_lt <;> omega)] at hs; exact hs
    have hadd := evalIntRV_zbin_add (evalIntRV_zbin_mul hcxSL (evalIntRV_const _ _ _ (cfg.kBlockM : ℤ)))
      (evalIntRV_zbin_ediv (evalIntRV_env_tid hteL) (evalIntRV_const _ _ _ (ga_rowW cfg.kBlockM : ℤ)))
    have hlt := evalIntRV_zcmp (c := .lt) hadd ht1SL
    have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + (L0 : ℤ) / (ga_rowW cfg.kBlockM : ℤ) =
        (cid.x : ℤ) * cfg.kBlockM + ((L0 / ga_rowW cfg.kBlockM : ℕ) : ℤ) := by
      rcases hBM with h1 | h1 <;> rw [h1] <;> dsimp only [L0, ga_rowW] <;> omega
    rw [hrow_eq] at hlt; simp only [Cmp.eval, hrow_ltL, decide_true, ↓reduceIte] at hlt
    dsimp only [ga_rowLt_zcmp]; rw [evalIntRV_pnot hlt]; rfl
  have hZL : evalIntRV rv (threadEnv L cid L0) M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hteL
  have hnsSL : evalIntRV rv (threadEnv L cid L0) M₀ (signedTerm ga_t8) = some (ns_f sz b : ℤ) := by
    have hs := evalIntRV_signed32_selp (evalIntRV_nv_ns F hteL b hZL)
    rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
  have hrns : toSigned .w32 (rv.cuts wmaxSite (ctaKeyVal cid) L0) < (ns_f sz b : ℤ) := by
    have hlt := holdsInRV_pbin_or_right_of_zero hns_or hrowLt0L
    have h := evalIntRV_zcmp (c := .lt) hsL hnsSL
    rw [holdsInRV_iff_evalIntRV h] at hlt; simp only [Cmp.eval, decide_eq_true_eq] at hlt; split_ifs at hlt <;> omega
  rw [hwidth, hvals, hholds]
  refine ⟨fun _ raw hr => ?_, fun h hm => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hraw, h0L, h32L⟩
  · simp only [List.mem_singleton] at hm; subst hm
    have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte ht b hcx_lt
    have hrow_lt : (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
      rcases hBM with h1 | h1 <;> rw [h1] at hev hcx_lt ⊢ <;> dsimp only [ga_rowW] <;> omega
    have hrowS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm (ga_rowShift cfg.kBlockM)) =
        some ((cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ)) := by
      have hs := evalIntRV_signed32_selp htRow; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
    have ht1S : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t1) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
      have hs := evalIntRV_signed32_selp ht1; rw [toSigned_w32_of_lt hml] at hs; exact hs
    have hnlt0 : evalIntRV rv (threadEnv L cid t) M₀ (.app1 .pnot (.app2 (.zcmp .lt) (signedTerm (ga_rowShift cfg.kBlockM)) (signedTerm ga_t1))) = some 0 := by
      have hlt := evalIntRV_zcmp (c := .lt) hrowS ht1S
      simp only [Cmp.eval, hrow_lt, decide_true, ↓reduceIte] at hlt; rw [evalIntRV_pnot hlt]; rfl
    have hnsS : evalIntRV rv (threadEnv L cid t) M₀ (signedTerm ga_t8) = some (ns_f sz b : ℤ) := by
      have hs := evalIntRV_signed32_selp ht8; rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
    have htail : evalIntRV rv (threadEnv L cid t) M₀ (ga_bcast_tail cfg.kBlockM) = some 1 := by
      dsimp only [ga_bcast_tail]; exact eval_nv_bcast_tail_active F hte b hb hrowS ht1S (by positivity) (by omega)
    exact holdsInRV_bcast_cut_body hraw (Or.inl hnlt0) hnsS htail hrm1 hrmax (fun _ => hrns)

private theorem ga_writerAtRV_zxy {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {w : WriteEventSummary}
    {idx : List ℤ} {tx ty tz : SymTerm} {cx cy cz tw : ℕ}
    (hloop : w.loop = none)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = some ty)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (hx : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tx = some cx)
    (hy : evalIntRV rv (atIndices (launchEnv L) idx) M₀ ty = some cy)
    (hz : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tz = some cz)
    (ht : evalIntRV rv (atIndices (launchEnv L) idx) M₀ w.writerThread = some tw) :
    w.writerAtRV L M₀ rv idx = some (⟨cx, cy, cz⟩, tw, 0) := by
  simp [WriteEventSummary.writerAtRV, hloop, hcx, hcy, hcz, hx, hy, hz, ht]

private theorem ga_writerAtRV_zx {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {w : WriteEventSummary}
    {idx : List ℤ} {tx tz : SymTerm} {cx cz tw : ℕ}
    (hloop : w.loop = none)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = none)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (hx : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tx = some cx)
    (hz : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tz = some cz)
    (ht : evalIntRV rv (atIndices (launchEnv L) idx) M₀ w.writerThread = some tw) :
    w.writerAtRV L M₀ rv idx = some (⟨cx, 0, cz⟩, tw, 0) := by
  simp [WriteEventSummary.writerAtRV, hloop, hcx, hcy, hcz, hx, hz, ht]

theorem ga_elements_written_lse {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w0 : WriteEventSummary} {div1Selp : Bool}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hw0_mem : w0 ∈ summary.writes) (hw0_loop : w0.loop = none) (hw0_span : w0.span = 1)
    (hw0_guard : w0.guard = ga_lse_write_guard cfg.kBlockM)
    (hw0_elem : w0.elem = ga_lse_write_elem cfg.kBlockM div1Selp)
    (hw0_cz : w0.writerCta.lookup (.sreg .ctaidZ) = some (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)))
    (hw0_cy : w0.writerCta.lookup (.sreg .ctaidY) = none)
    (hw0_cx : w0.writerCta.lookup (.sreg .ctaidX) = some (.app2 (.ibin .div ⟨.u, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.var (.param 176 .w32))) (.const 4)))
      (.const (if cfg.kBlockM = 16 then 64 else 32))))
    (hw0_thr : w0.writerThread =
      let t34 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.var (.param 176 .w32))) (.const 4))
      let t35 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t34 (.const (if cfg.kBlockM = 16 then 64 else 32))
      .app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t35 (.const 2))
            (.const (if cfg.kBlockM = 16 then 15 else 7))) (.const (if cfg.kBlockM = 16 then 4 else 5)))) (.const 0))
    (b : Fin (B_f sz)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)) :
    let idx : List ℤ := [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid t iter,
      w.writerAtRV L M₀ rv idx = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map (bumpLast · (runPos idx w.span)) = some idx := by
  intro idx
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨⟨hMS, hDv_pos⟩, _, _, _⟩ := hSafe
  obtain ⟨hns_gt1, hmlBM⟩ := hMS b
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt
  set row : ℕ := (h_f : ℕ) * seq_f sz b + (i_f : ℕ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by have := i_f.isLt; omega
  have hrow_lt : (row : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have ⟨_, hlt⟩ := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt)
      (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; exact hlt
  set cx : ℕ := row / cfg.kBlockM
  set tid : ℕ := (row % cfg.kBlockM) * ga_rowW cfg.kBlockM
  let cid : Dim3 := ⟨cx, 0, b.val⟩
  have htid_lt : tid < 256 := by dsimp only [tid, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have hgrid : InGrid L summary.ntid cid tid := by
    have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
    refine ⟨?_, ?_, by rw [F.hgz]; exact b.isLt, hntid.symm ▸ htid_lt⟩
    · have hx := cta_row_lt_grid (BM := cfg.kBlockM) (by rcases hBM with h1 | h1 <;> omega) hseq_pos
        (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
      have : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by rw [hgx]; dsimp only [cid, cx, row]; push_cast; rcases hBM with h1 | h1 <;> rw [h1] at hx ⊢ <;> omega
      exact_mod_cast this
    · have hy := cta_col_lt_grid (BK := cfg.kBlockK) (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega) (le_refl 0) (by omega : (0 : ℤ) < (Dv_f sz : ℤ))
      have : (0 : ℤ) < (L.nctaid.y : ℤ) := by rw [F.hgy]; rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hy ⊢ <;> omega
      exact_mod_cast this
  have hte := envAgrees_threadEnv L cid tid
  have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + ((tid / ga_rowW cfg.kBlockM : ℕ) : ℤ) = (row : ℤ) := by
    dsimp only [cid, cx, tid, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM htid_lt
  have hcx_lt : (cid.x : ℤ) * cfg.kBlockM < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by dsimp only [cid, cx]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have h10_1 : evalIntRV rv (threadEnv L cid tid) M₀ (ga_t10 cfg.kBlockM) = some 1 := by
    have h := evalIntRV_nv_t10_intro (rv := rv) F hte b rfl hBM hns_gt1 hmaxS_lt hcx_lt hmlBM
    rcases hBM with h1 | h1 <;> simp only [h1] at h ⊢ <;> exact h
  have hcy0 : evalIntRV rv (threadEnv L cid tid) M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY)) (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s32 (rv := rv) (M := M₀) (c := .ne) (evalIntRV_env_ctaidY hte) (evalIntRV_const _ _ _ 0)
    simpa [cid, toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
  have h11_1 : evalIntRV rv (threadEnv L cid tid) M₀ (ga_t11 cfg.kBlockM) = some 1 := by
    dsimp only [ga_t11]; rw [evalIntRV_pbin_and h10_1 (by rw [evalIntRV_pnot hcy0])]; rfl
  have ⟨hmodRW, _, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hte htid_lt
  have hmod0 : tid % ga_rowW cfg.kBlockM = 0 := by dsimp only [tid, ga_rowW]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  rw [hmod0] at hmodRW
  have h14_0 : evalIntRV rv (threadEnv L cid tid) M₀ (ga_t14 cfg.kBlockM) = some 0 := by
    dsimp only [ga_t14]; have h := evalIntRV_setp_s32 (c := .ne) hmodRW (evalIntRV_const _ _ _ 0)
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte htid_lt b (by omega)
  have hge_0 : evalIntRV rv (threadEnv L cid tid) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) (ga_rowShift cfg.kBlockM) ga_t1) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ge) htRow ht1
    rw [hrow_eq] at h
    simpa [toSigned_w32_of_lt (by omega : (row : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (F.hmax_idx_lt b), Cmp.eval, show ¬((row : ℤ) ≥ (H_f sz : ℤ) * (seq_f sz b : ℤ)) by omega] using h
  have hgd : HoldsInRV rv (threadEnv L cid tid) M₀ (ga_lse_write_guard cfg.kBlockM) := by
    dsimp only [ga_lse_write_guard]
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and h11_1 (by rw [evalIntRV_pnot (evalIntRV_pbin_or h14_0 hge_0)]))]; rfl
  have ⟨hbIdx, hH0, hH1, hiIdx, _, _, _, _, _, _, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hgrid b rfl hseq_pos (by omega)
  have hdiv_row : (row : ℤ) / (seq_f sz b : ℤ) = (h_f : ℤ) := by
    dsimp only [row]; push_cast
    rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hseq_pos),
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt), zero_add]
  have hrem_row : (row : ℤ) % (seq_f sz b : ℤ) = (i_f : ℤ) := by
    dsimp only [row]; push_cast
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)]
  rw [hrow_eq, hdiv_row] at hH0 hH1; rw [hrow_eq, hrem_row] at hiIdx
  have ⟨hwz, hwx, hwt⟩ := eval_nv_lse_writer (rv := rv) F b h_f i_f hBM
  have hwt' : evalIntRV rv (atIndices (launchEnv L) idx) M₀ w0.writerThread = some (tid : ℤ) := by
    rw [hw0_thr]; dsimp only [tid, ga_rowW]; rcases hBM with h1 | h1 <;> simp only [h1] at hwt ⊢ <;> exact hwt
  refine ⟨w0, hw0_mem, by rw [hw0_elem]; rfl, cid, tid, 0,
    ga_writerAtRV_zx hw0_loop hw0_cx hw0_cy hw0_cz hwx hwz hwt', hgrid,
    by rw [hw0_loop]; rfl, by rw [hw0_loop, hw0_guard]; exact hgd,
    by rw [hw0_span]; change ((i_f : ℤ) % 1).toNat < 1; omega, ?_⟩
  rw [hw0_loop, hw0_elem, hw0_span]
  cases div1Selp
  · simp only [ga_lse_write_elem, LoopSummary.envAt, ViewElem.indicesAtRV, List.mapM, List.mapM.loop,
      hbIdx, hH0, hiIdx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
      bumpLast, runPos, List.getLastD, List.getLast?, Option.getD, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.cast_one, Int.emod_one, Int.toNat_zero, Int.ofNat_zero, add_zero]
    rfl
  · simp only [ga_lse_write_elem, LoopSummary.envAt, ViewElem.indicesAtRV, List.mapM, List.mapM.loop,
      hbIdx, hH1, hiIdx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
      bumpLast, runPos, List.getLastD, List.getLast?, Option.getD, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.cast_one, Int.emod_one, Int.toNat_zero, Int.ofNat_zero, add_zero]
    rfl

theorem ga_elements_written_o_k {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {wk : WriteEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV cfg.kBlockM params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (dOff span : ℕ) (hspan_pos : 0 < span)
    (b : Fin (B_f sz)) (i_f : Fin (seq_f sz b)) (h_f : Fin (H_f sz)) (d_f : Fin (Dv_f sz))
    (hd_match : (d_f : ℕ) % 4 = dOff + (d_f : ℕ) % span)
    (hwk_mem : wk ∈ summary.writes) (hwk_loop : wk.loop = none) (hwk_span : wk.span = span)
    (hwk_guard : wk.guard = ga_t42 cfg.kBlockM cfg.kBlockK)
    (hwk_elem : wk.elem = ga_o_write_elem cfg.kBlockM cfg.kBlockK dOff)
    (hwk_at : wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) / cfg.kBlockM, (d_f : ℕ) / cfg.kBlockK, b.val⟩,
            (((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) % cfg.kBlockM) * ga_rowW cfg.kBlockM + ((d_f : ℕ) % cfg.kBlockK) / 4, 0)) :
    let idx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t iter,
      w.writerAtRV L M₀ rv idx = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map (bumpLast · (runPos idx w.span)) = some idx := by
  intro idx
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨⟨hMS, _⟩, _, _, _⟩ := hSafe
  obtain ⟨hns_gt1, hmlBM⟩ := hMS b
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt
  set row : ℕ := (h_f : ℕ) * seq_f sz b + (i_f : ℕ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by have := i_f.isLt; omega
  have hrow_lt : (row : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have ⟨_, hlt⟩ := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt)
      (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; exact hlt
  set cx : ℕ := row / cfg.kBlockM
  set cy : ℕ := (d_f : ℕ) / cfg.kBlockK
  set tid : ℕ := (row % cfg.kBlockM) * ga_rowW cfg.kBlockM + ((d_f : ℕ) % cfg.kBlockK) / 4
  let cid : Dim3 := ⟨cx, cy, b.val⟩
  have htid_lt : tid < 256 := by dsimp only [tid, ga_rowW]; rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have hgrid : InGrid L summary.ntid cid tid := by
    have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
    refine ⟨?_, ?_, by rw [F.hgz]; exact b.isLt, hntid.symm ▸ htid_lt⟩
    · have hx := cta_row_lt_grid (BM := cfg.kBlockM) (by rcases hBM with h1 | h1 <;> omega) hseq_pos
        (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
      have : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by rw [hgx]; dsimp only [cid, cx, row]; push_cast; rcases hBM with h1 | h1 <;> rw [h1] at hx ⊢ <;> omega
      exact_mod_cast this
    · have hy := cta_col_lt_grid (BK := cfg.kBlockK) (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
        (Nat.cast_nonneg _) (Nat.cast_lt.mpr d_f.isLt)
      have : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by rw [F.hgy]; dsimp only [cid, cy]; push_cast; rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hy ⊢ <;> omega
      exact_mod_cast this
  have hte := envAgrees_threadEnv L cid tid
  have hrow_eq : (cid.x : ℤ) * cfg.kBlockM + ((tid / ga_rowW cfg.kBlockM : ℕ) : ℤ) = (row : ℤ) := by
    dsimp only [cid, cx, tid, ga_rowW]; rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have htid_mod : tid % ga_rowW cfg.kBlockM = ((d_f : ℕ) % cfg.kBlockK) / 4 := by
    dsimp only [tid, ga_rowW]; rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM htid_lt
  have hcx_lt : (cid.x : ℤ) * cfg.kBlockM < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by dsimp only [cid, cx]; rcases hBM with h1 | h1 <;> rw [h1] <;> omega
  have h10_1 : evalIntRV rv (threadEnv L cid tid) M₀ (ga_t10 cfg.kBlockM) = some 1 := by
    have h := evalIntRV_nv_t10_intro (rv := rv) F hte b rfl hBM hns_gt1 hmaxS_lt hcx_lt hmlBM
    rcases hBM with h1 | h1 <;> simp only [h1] at h ⊢ <;> exact h
  have ⟨ht1, _, htRow, _⟩ := ga_eval_row_terms (rv := rv) hBM F hte htid_lt b (by omega)
  have ⟨hmodRW, _, _, _⟩ := ga_eval_tid_parts (rv := rv) (M₀ := M₀) hBM hte htid_lt
  have hp176 := evalIntRV_env_param (rv := rv) hte M₀ F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have htSeq := evalIntRV_cvt_s32_64 (ds := true) hp176 (by omega) hseq_lt
  have htRowS : evalIntRV rv (threadEnv L cid tid) M₀ (signedTerm (ga_rowShift cfg.kBlockM)) =
      some ((cid.x : ℤ) * cfg.kBlockM + ((tid / ga_rowW cfg.kBlockM : ℕ) : ℤ)) := by
    have hs := evalIntRV_signed32_selp htRow; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have htDiv := evalIntRV_zbin_ediv htRowS htSeq
  have hcol4 : evalIntRV rv (threadEnv L cid tid) M₀ (ga_col4 cfg.kBlockM) = some (((tid % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4) :=
    evalIntRV_shl32_exact (bas := .b) (k := 2) hmodRW (evalIntRV_const _ _ _ 2) (by decide)
      (by omega) (by omega)
  have hcolBase : evalIntRV rv (threadEnv L cid tid) M₀ (ga_colBase cfg.kBlockK) = some ((cid.y : ℤ) * cfg.kBlockK) := by
    rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · exact evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY hte) (evalIntRV_const _ _ _ 6) (by decide)
        (by have := d_f.isLt; dsimp only [cid, cy]; rw [h2]; omega) (by have := d_f.isLt; dsimp only [cid, cy]; rw [h2]; omega)
    · exact evalIntRV_shl32_exact (bas := .b) (k := 7) (evalIntRV_env_ctaidY hte) (evalIntRV_const _ _ _ 7) (by decide)
        (by have := d_f.isLt; dsimp only [cid, cy]; rw [h2]; omega) (by have := d_f.isLt; dsimp only [cid, cy]; rw [h2]; omega)
  have h41_1 : evalIntRV rv (threadEnv L cid tid) M₀ (.app1 .pnot (ga_t40 cfg.kBlockM cfg.kBlockK)) = some 1 :=
    evalIntRV_nv_t40_intro (rv := rv) F hte b htRow ht1 htDiv hcol4 hcolBase hseq_pos (by omega) (by omega)
      (by omega) (by omega)
      (by positivity) (by have := d_f.isLt; rw [htid_mod]; dsimp only [cid, cy]; rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega)
  have h42 : HoldsInRV rv (threadEnv L cid tid) M₀ (ga_t42 cfg.kBlockM cfg.kBlockK) := by
    dsimp only [ga_t42]; rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and h10_1 h41_1)]; rfl
  have ⟨hbIdx, _, _, hiIdx, hOH, hd1, hd2, hd0, _, _, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hgrid b rfl hseq_pos (by omega)
  have hdiv_row : (row : ℤ) / (seq_f sz b : ℤ) = (h_f : ℤ) := by
    dsimp only [row]; push_cast
    rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hseq_pos),
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt), zero_add]
  have hrem_row : (row : ℤ) % (seq_f sz b : ℤ) = (i_f : ℤ) := by
    dsimp only [row]; push_cast
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)]
  rw [hrow_eq, hrem_row] at hiIdx; rw [hrow_eq, hdiv_row] at hOH
  have hd_ev : evalIntRV rv (threadEnv L cid tid) M₀ (ga_dIdx cfg.kBlockM cfg.kBlockK dOff) =
      some ((cid.y : ℤ) * cfg.kBlockK + ((tid % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)) := by
    have hcy : (cid.y : ℤ) * cfg.kBlockK ≤ (d_f : ℤ) := by
      dsimp only [cid, cy]; rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
    have hdlt := d_f.isLt
    have hmod32 : tid % ga_rowW cfg.kBlockM < 32 :=
      lt_of_lt_of_le hmod_lt (by rcases hrw with ⟨_, hrw1⟩ | ⟨_, hrw1⟩ <;> omega)
    exact ga_eval_dIdx hBM hd1 hd2 hd0 (by positivity) (by positivity) (by omega) (by omega)
  refine ⟨wk, hwk_mem, by rw [hwk_elem]; rfl, cid, tid, 0, hwk_at, hgrid,
    by rw [hwk_loop]; rfl, by rw [hwk_loop, hwk_guard]; exact h42,
    by rw [hwk_span]; change ((d_f : ℤ) % (span : ℤ)).toNat < span; have := Int.emod_lt_of_pos (d_f : ℤ) (by omega : (0 : ℤ) < span); omega, ?_⟩
  rw [hwk_loop, hwk_elem, hwk_span]
  simp only [ga_o_write_elem, LoopSummary.envAt, ViewElem.indicesAtRV, List.mapM, List.mapM.loop,
    hbIdx, hiIdx, hOH, hd_ev, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    bumpLast, runPos, List.getLastD, List.getLast?, Option.getD,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq]
  change [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (cid.y : ℤ) * cfg.kBlockK + ((tid % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ) + ((d_f : ℤ) % (span : ℤ)).toNat] =
    [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  simp only [List.cons.injEq, true_and, and_true]
  rw [htid_mod]; dsimp only [cid, cy]
  rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega

def ga_o_f16_cz : SymTerm :=
  .app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0))
    (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) (.const 2))
    (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4))

def ga_o_f16_col : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) (.const (-2)))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 2))

def ga_o_f16_row : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.var (.param 176 .w32))) (.const 2))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.const 2))

def ga_o_f16_cy (BK : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) ga_o_f16_col (.const ((BK * 2 : ℕ) : ℤ))

def ga_o_f16_cx (BM : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) ga_o_f16_row (.const ((BM * 2 : ℕ) : ℤ))

def ga_o_f16_thr (BM BK : ℕ) : SymTerm :=
  let rc := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_f16_col (.const ((BK * 2 : ℕ) : ℤ))
  let rr := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_f16_row (.const ((BM * 2 : ℕ) : ℤ))
  .app2 (.ibin .or ⟨.u, .w64⟩)
    (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rc (.const 3)) (.const ((ga_rowW BM - 1 : ℕ) : ℤ))) (.const 0)))
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rr (.const 1)) (.const ((BM - 1 : ℕ) : ℤ))) (.const (ga_shRW BM))))
    (.const 0)

def ga_o_fp32_cz : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)

def ga_o_fp32_col : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 4)

def ga_o_fp32_row : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.var (.param 176 .w32))) (.const 4))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.const 4))

def ga_o_fp32_cy (BK : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) ga_o_fp32_col (.const ((BK * 4 : ℕ) : ℤ))

def ga_o_fp32_cx (BM : ℕ) : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) ga_o_fp32_row (.const ((BM * 4 : ℕ) : ℤ))

def ga_o_fp32_thr (BM BK : ℕ) : SymTerm :=
  let rc := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_col (.const ((BK * 4 : ℕ) : ℤ))
  let rr := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_row (.const ((BM * 4 : ℕ) : ℤ))
  .app2 (.ibin .or ⟨.u, .w64⟩)
    (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rc (.const 4)) (.const ((ga_rowW BM - 1 : ℕ) : ℤ))) (.const 0)))
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rr (.const 2)) (.const ((BM - 1 : ℕ) : ℤ))) (.const (ga_shRW BM))))
    (.const 0)

theorem ga_writerAtRV_o_f16 {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {wk : WriteEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (b : Fin (B_f sz)) (i_f : Fin (seq_f sz b)) (h_f : Fin (H_f sz)) (d_f : Fin (Dv_f sz))
    (hloop : wk.loop = none)
    (hcx : wk.writerCta.lookup (.sreg .ctaidX) = some (ga_o_f16_cx cfg.kBlockM))
    (hcy : wk.writerCta.lookup (.sreg .ctaidY) = some (ga_o_f16_cy cfg.kBlockK))
    (hcz : wk.writerCta.lookup (.sreg .ctaidZ) = some ga_o_f16_cz)
    (hthr : wk.writerThread = ga_o_f16_thr cfg.kBlockM cfg.kBlockK) :
    wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) / cfg.kBlockM, (d_f : ℕ) / cfg.kBlockK, b.val⟩,
            (((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) % cfg.kBlockM) * ga_rowW cfg.kBlockM + ((d_f : ℕ) % cfg.kBlockK) / 4, 0) := by
  have ⟨hz, hy, hx, ht⟩ := eval_nv_o_writer_f16 (rv := rv) F b i_f h_f d_f hBMBK
  refine ga_writerAtRV_zxy hloop hcx hcy hcz ?_ ?_ ?_ ?_
  · rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ga_o_f16_cx, ga_o_f16_row] at hx ⊢ <;> exact hx
  · rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ga_o_f16_cy, ga_o_f16_col] at hy ⊢ <;> exact hy
  · exact hz
  · rw [hthr]; rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ga_o_f16_thr, ga_o_f16_col, ga_o_f16_row, ga_rowW, ga_shRW] at ht ⊢ <;> exact ht

theorem ga_writerAtRV_o_fp32 {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {wk : WriteEventSummary}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (b : Fin (B_f sz)) (i_f : Fin (seq_f sz b)) (h_f : Fin (H_f sz)) (d_f : Fin (Dv_f sz))
    (hloop : wk.loop = none)
    (hcx : wk.writerCta.lookup (.sreg .ctaidX) = some (ga_o_fp32_cx cfg.kBlockM))
    (hcy : wk.writerCta.lookup (.sreg .ctaidY) = some (ga_o_fp32_cy cfg.kBlockK))
    (hcz : wk.writerCta.lookup (.sreg .ctaidZ) = some ga_o_fp32_cz)
    (hthr : wk.writerThread = ga_o_fp32_thr cfg.kBlockM cfg.kBlockK) :
    wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) / cfg.kBlockM, (d_f : ℕ) / cfg.kBlockK, b.val⟩,
            (((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) % cfg.kBlockM) * ga_rowW cfg.kBlockM + ((d_f : ℕ) % cfg.kBlockK) / 4, 0) := by
  let idx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  let env := atIndices (launchEnv L) idx
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt
  have hml := F.hmax_idx_lt b
  set row : ℕ := (h_f : ℕ) * seq_f sz b + (i_f : ℕ)
  have hrow_lt : (row : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have hseq_pos : 0 < (seq_f sz b : ℤ) := by have := i_f.isLt; omega
    have h1 := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; omega
  have ho0 : evalIntRV rv env M₀ (.var (.outIndex 0)) = some (b : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho1 : evalIntRV rv env M₀ (.var (.outIndex 1)) = some (i_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho2 : evalIntRV rv env M₀ (.var (.outIndex 2)) = some (h_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho3 : evalIntRV rv env M₀ (.var (.outIndex 3)) = some (d_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have hp176 : evalIntRV rv env M₀ (.var (.param 176 .w32)) = some (seq_f sz b : ℤ) := by
    have h := F.hload_176; rw [F.h176_of_b b, ← (F.hseq_eq b).1] at h
    simp [env, evalIntRV, evalRunVal, withRunVal, atIndices, launchEnv, threadEnv, h]
  have hz_ev : evalIntRV rv env M₀ ga_o_fp32_cz = some (b : ℤ) := by
    dsimp only [ga_o_fp32_cz]
    have h := evalIntRV_div_u64 (evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega))
      (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have hcol_ev : evalIntRV rv env M₀ ga_o_fp32_col = some ((d_f : ℤ) * 4) := by
    dsimp only [ga_o_fp32_col]
    exact evalIntRV_mulLo64_exact (bas := .s) ho3 (evalIntRV_const _ _ _ 4) (by omega) (by have := d_f.isLt; omega)
  have hrow_ev : evalIntRV rv env M₀ ga_o_fp32_row = some ((row : ℤ) * 4) := by
    dsimp only [ga_o_fp32_row]
    have hhs_le : (h_f : ℤ) * (seq_f sz b : ℤ) ≤ (row : ℤ) := by dsimp only [row]; push_cast; omega
    have hhs := evalIntRV_mulLo64_exact (bas := .s) ho2 hp176 (by positivity) (by omega)
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) hhs (evalIntRV_const _ _ _ 4) (by positivity) (by omega)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho1 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm1 hm2 (by positivity) (by dsimp only [row] at hrow_lt; push_cast at hrow_lt; omega)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  have hy_ev : evalIntRV rv env M₀ (ga_o_fp32_cy cfg.kBlockK) = some (((d_f : ℕ) / cfg.kBlockK : ℕ) : ℤ) := by
    dsimp only [ga_o_fp32_cy]
    have h := evalIntRV_div_u64 hcol_ev (evalIntRV_const _ _ _ ((cfg.kBlockK * 4 : ℕ) : ℤ))
      (by omega) (by have := d_f.isLt; omega) (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num)
    rw [h, Option.some.injEq]; rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
  have hx_ev : evalIntRV rv env M₀ (ga_o_fp32_cx cfg.kBlockM) = some ((row / cfg.kBlockM : ℕ) : ℤ) := by
    dsimp only [ga_o_fp32_cx]
    have h := evalIntRV_div_u64 hrow_ev (evalIntRV_const _ _ _ ((cfg.kBlockM * 4 : ℕ) : ℤ))
      (by omega) (by omega) (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num)
    rw [h, Option.some.injEq]; rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  have ht_ev : evalIntRV rv env M₀ (ga_o_fp32_thr cfg.kBlockM cfg.kBlockK) =
      some ((((row % cfg.kBlockM) * ga_rowW cfg.kBlockM + ((d_f : ℕ) % cfg.kBlockK) / 4 : ℕ) : ℤ)) := by
    dsimp only [ga_o_fp32_thr]
    have hrc := evalIntRV_rem_u64 hcol_ev (evalIntRV_const _ _ _ ((cfg.kBlockK * 4 : ℕ) : ℤ))
      (by omega) (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num)
      (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num)
    have hrr := evalIntRV_rem_u64 hrow_ev (evalIntRV_const _ _ _ ((cfg.kBlockM * 4 : ℕ) : ℤ))
      (by omega) (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num)
      (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num)
    have hrc_eq : (d_f : ℤ) * 4 % ((cfg.kBlockK * 4 : ℕ) : ℤ) = ((((d_f : ℕ) % cfg.kBlockK) * 4 : ℕ) : ℤ) := by
      rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
    have hrr_eq : (row : ℤ) * 4 % ((cfg.kBlockM * 4 : ℕ) : ℤ) = (((row % cfg.kBlockM) * 4 : ℕ) : ℤ) := by
      rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    rw [hrc_eq] at hrc; rw [hrr_eq] at hrr
    have hshrC := evalIntRV_shr_u64 (k := 4) hrc (evalIntRV_const _ _ _ 4) (by decide) (by omega)
      (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega)
    have hshrR := evalIntRV_shr_u64 (k := 2) hrr (evalIntRV_const _ _ _ 2) (by decide) (by omega)
      (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega)
    have hshrC_eq : ((((d_f : ℕ) % cfg.kBlockK) * 4 : ℕ) : ℤ) / 2 ^ 4 = ((((d_f : ℕ) % cfg.kBlockK) / 4 : ℕ) : ℤ) := by
      rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
    have hshrR_eq : (((row % cfg.kBlockM) * 4 : ℕ) : ℤ) / 2 ^ 2 = ((row % cfg.kBlockM : ℕ) : ℤ) := by
      rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    rw [hshrC_eq] at hshrC; rw [hshrR_eq] at hshrR
    have handC := evalIntRV_and64 (bas := .u) hshrC (evalIntRV_const _ _ _ ((ga_rowW cfg.kBlockM - 1 : ℕ) : ℤ)) (by omega)
      (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega) (by omega) (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> dsimp only [ga_rowW] <;> norm_num)
    have handR := evalIntRV_and64 (bas := .u) hshrR (evalIntRV_const _ _ _ ((cfg.kBlockM - 1 : ℕ) : ℤ)) (by omega)
      (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega) (by omega) (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num)
    have handC_eq : (((((d_f : ℕ) % cfg.kBlockK) / 4 : ℕ) : ℤ).toNat &&& ((ga_rowW cfg.kBlockM - 1 : ℕ) : ℤ).toNat : ℕ) = ((d_f : ℕ) % cfg.kBlockK) / 4 := by
      rw [Int.toNat_natCast, Int.toNat_natCast]
      rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; dsimp only [ga_rowW]; change ((d_f : ℕ) % 64 / 4) &&& (2 ^ 4 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      · rw [h1, h2]; dsimp only [ga_rowW]; change ((d_f : ℕ) % 128 / 4) &&& (2 ^ 5 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    have handR_eq : (((row % cfg.kBlockM : ℕ) : ℤ).toNat &&& ((cfg.kBlockM - 1 : ℕ) : ℤ).toNat : ℕ) = row % cfg.kBlockM := by
      rw [Int.toNat_natCast, Int.toNat_natCast]
      rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; change (row % 16) &&& (2 ^ 4 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      · rw [h1]; change (row % 8) &&& (2 ^ 3 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [handC_eq] at handC; rw [handR_eq] at handR
    have hshlC : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩)
        (.app2 (.shr ⟨.u, .w64⟩) (.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_col (.const ((cfg.kBlockK * 4 : ℕ) : ℤ))) (.const 4))
        (.const ((ga_rowW cfg.kBlockM - 1 : ℕ) : ℤ))) (.const 0)) =
        some ((((d_f : ℕ) % cfg.kBlockK) / 4 : ℕ) : ℤ) := by
      have h := evalIntRV_shl64 (bas := .u) (k := 0) handC (evalIntRV_const _ _ _ 0) (by decide)
      rw [h, Option.some.injEq]; norm_num
      exact Int.emod_eq_of_lt (by omega) (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega)
    have hshlR : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩)
        (.app2 (.shr ⟨.u, .w64⟩) (.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_row (.const ((cfg.kBlockM * 4 : ℕ) : ℤ))) (.const 2))
        (.const ((cfg.kBlockM - 1 : ℕ) : ℤ))) (.const (ga_shRW cfg.kBlockM))) =
        some (((row % cfg.kBlockM * ga_rowW cfg.kBlockM : ℕ) : ℤ)) := by
      rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at handR ⊢; simp only [ga_shRW, ga_rowW, ↓reduceIte]
        have h := evalIntRV_shl64 (bas := .u) (k := 4) handR (evalIntRV_const _ _ _ 4) (by decide)
        rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
      · rw [h1] at handR ⊢; simp only [ga_shRW, ga_rowW, show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
        have h := evalIntRV_shl64 (bas := .u) (k := 5) handR (evalIntRV_const _ _ _ 5) (by decide)
        rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
    have hor1 := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hshlC (by norm_num) (by norm_num) (by omega)
      (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega)
    have hor1' : evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩)
          (.app2 (.shr ⟨.u, .w64⟩) (.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_col (.const ((cfg.kBlockK * 4 : ℕ) : ℤ))) (.const 4))
          (.const ((ga_rowW cfg.kBlockM - 1 : ℕ) : ℤ))) (.const 0))) =
        some ((((d_f : ℕ) % cfg.kBlockK) / 4 : ℕ) : ℤ) := by
      rw [hor1, Option.some.injEq, Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, Nat.zero_or]
    have hor2 := evalIntRV_or64 (bas := .u) hor1' hshlR (by omega)
      (by rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega) (by omega)
      (by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> dsimp only [ga_rowW] <;> omega)
    have hor2_eq : ((((d_f : ℕ) % cfg.kBlockK / 4 : ℕ) : ℤ).toNat ||| ((row % cfg.kBlockM * ga_rowW cfg.kBlockM : ℕ) : ℤ).toNat : ℕ) =
        row % cfg.kBlockM * ga_rowW cfg.kBlockM + (d_f : ℕ) % cfg.kBlockK / 4 := by
      rw [Int.toNat_natCast, Int.toNat_natCast]
      rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; dsimp only [ga_rowW]
        have hd : ∀ a : Fin 16, ∀ c : Fin 16, (c.val ||| (a.val * 16)) = a.val * 16 + c.val := by decide
        exact hd ⟨row % 16, by omega⟩ ⟨(d_f : ℕ) % 64 / 4, by omega⟩
      · rw [h1, h2]; dsimp only [ga_rowW]
        have hd : ∀ a : Fin 8, ∀ c : Fin 32, (c.val ||| (a.val * 32)) = a.val * 32 + c.val := by decide
        exact hd ⟨row % 8, by omega⟩ ⟨(d_f : ℕ) % 128 / 4, by omega⟩
    rw [hor2_eq] at hor2
    have hor3 := evalIntRV_or64 (bas := .u) hor2 (evalIntRV_const _ _ _ 0) (by omega)
      (by rcases hBMBK with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> dsimp only [ga_rowW] <;> omega) (by norm_num) (by norm_num)
    rw [hor3, Option.some.injEq, Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, Nat.or_zero]
  exact ga_writerAtRV_zxy hloop hcx hcy hcz hx_ev hy_ev hz_ev (by rw [hthr]; exact ht_ev)

theorem ga_oneWriter_o_aligned {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    (cfg : NonVarlenCfg params binding)
    (hBMBK : (cfg.kBlockM = 16 ∧ cfg.kBlockK = 64) ∨ (cfg.kBlockM = 8 ∧ cfg.kBlockK = 128))
    (hmaxS_lt : cfg.kMaxSplits < 2 ^ 31) (hntid : summary.ntid = 256)
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (dOff : ℕ) (hdOff2 : dOff % 2 = 0) (hdOff_le : dOff ≤ 2)
    (hloop : w.loop = none) (hspan : w.span = 2)
    (hguard : w.guard = ga_t42 cfg.kBlockM cfg.kBlockK)
    (helem : w.elem = ga_o_write_elem cfg.kBlockM cfg.kBlockK dOff)
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    idx ≠ [] ∧ (w.span : ℤ) ∣ idx.getLastD 0 := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd
  obtain ⟨h10, h41⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  have hBM : cfg.kBlockM = 16 ∨ cfg.kBlockM = 8 := by rcases hBMBK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  obtain ⟨b, hb, _, _, hcx_lt, hseq_pos, _, _, _, _, _⟩ := ga_eval_t10_elim hBMBK hmaxS_lt hntid F hte hg h10
  have hnot40 : evalIntRV rv (threadEnv L cid t) M₀ (ga_t40 cfg.kBlockM cfg.kBlockK) ≠ some 1 :=
    fun h1 => by rw [holdsInRV_pnot_iff h1] at h41; omega
  have ht : t < 256 := hntid ▸ hg.2.2.2
  have ⟨hdiv_lt, hmod_lt, hrw⟩ := ga_rowW_bounds hBM ht
  obtain ⟨hrow_lt, hd_lt⟩ := ga_eval_t40_elim hBMBK hntid F hte hg b hcx_lt hseq_pos hnot40
  have ⟨hbIdx, _, _, hiIdx, hOH, hd1, hd2, hd0, _, _, _, _⟩ :=
    ga_eval_row_o_indices (rv := rv) hBMBK hntid F hte hg b hb hseq_pos hrow_lt
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (ga_dIdx cfg.kBlockM cfg.kBlockK dOff) =
      some ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ)) :=
    ga_eval_dIdx hBM hd1 hd2 hd0 (by positivity) (by positivity) (by omega) (by have := F.hDv_lt; omega)
  rw [helem] at hidx
  simp only [ga_o_write_elem, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hbIdx, hiIdx, hOH, hd_ev,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.some.injEq] at hidx
  subst hidx; rw [hspan]
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  change (2 : ℤ) ∣ ((cid.y : ℤ) * cfg.kBlockK + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 4 + (dOff : ℤ))
  refine ⟨(cid.y : ℤ) * (cfg.kBlockK / 2 : ℕ) + ((t % ga_rowW cfg.kBlockM : ℕ) : ℤ) * 2 + (dOff / 2 : ℕ), ?_⟩
  rcases hBMBK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega

end Proofs

end FA_3.FlashAttnFwdCombine.GroupA
