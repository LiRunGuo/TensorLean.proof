import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdSm90` (`e671f468a0`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnBwdSm90` (`hdim=128, bf16, GQA=0, Causal=1, LPT=1, Deterministic=1,
TileShape_MNK=(64,128,128), SingleTileBwdLPTScheduler<false, 128, true>`) directly via
`sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering both warp-uniform `shfl.sync.idx` broadcasts (`11`, `37`), all 20 producer TMA loads
(12 top-level + 8 inside loop `1879`), all 6 `bulkReduce` writes to `dQaccum` (2 pre-loop odd-tile
writes + 4 inside loop `2250`), all 3 `red.global.add.s32` writes to `dq_semaphore` (1 pre-loop +
2 inside loop `2250`), all 16 causal `store_zero` `stv.global.b64` writes to `dK` and `dV`, and
all 4 epilogue 4D TMA stores to `dK` (`1216`) and `dV` (`1408`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.e671f468a0.Concrete

/-! ## 1. Compiled PTX, Loop Hints, and Structural Certificate Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def shflSites : List Nat := [11, 37]

private def dqOffInvTerm : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384)

private def mBlkInvTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.var (.iter 10))
    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2))

private def loopHints : List FpLoopHintExt :=
  [{ site := 1879, iterVar := 0, invModified := [] },
   { site := 2250, iterVar := 1,
     invModified := [((3, 6301), dqOffInvTerm), ((3, 6302), mBlkInvTerm)] }]

private def isSecTerm : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 1744 .w32)) (.const 1))
      (.var (.sreg .ctaidX))
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) (.var (.param 1748 .w32)))
        (.var (.param 1752 .w32))) => true
  | _ => false

private def isRemTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1744 .w32)) s) => isSecTerm s
  | _ => false

private def isSecLtQTerm : SymTerm → Bool
  | .app2 (.setp .lt { basic := .s, width := .w32 }) s (.var (.param 1768 .w32)) => isSecTerm s
  | _ => false

private def isQMinorTerm : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 1732 .w32)) (.const 1))
      r1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) r2 (.var (.param 1736 .w32)))
        (.var (.param 1740 .w32))) => isRemTerm r1 && isRemTerm r2
  | _ => false

private def isQResidTerm : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 1756 .w32)) (.const 1))
      r1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) r2 (.var (.param 1760 .w32)))
        (.var (.param 1764 .w32))) => isRemTerm r1 && isRemTerm r2
  | _ => false

private def isNbRawTerm : SymTerm → Bool
  | .app3 .selp c q1 q2 => isSecLtQTerm c && isQMinorTerm q1 && isQResidTerm q2
  | _ => false

private def isDMulNbRawTerm : SymTerm → Bool
  | .app3 .selp c
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1732 .w32)) q1)
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1756 .w32)) q2) =>
    isSecLtQTerm c && isQMinorTerm q1 && isQResidTerm q2
  | _ => false

private def isRemModDTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) r dm => isRemTerm r && isDMulNbRawTerm dm
  | _ => false

private def isBhTerm : SymTerm → Bool
  | .app3 (.madLo { basic := .s, width := .w32 }) (.var (.param 1732 .w32)) s rm =>
    isSecTerm s && isRemModDTerm rm
  | _ => false

private def isBidbTerm : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 1720 .w32)) (.const 1))
      bh1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) bh2 (.var (.param 1724 .w32)))
        (.var (.param 1728 .w32))) => isBhTerm bh1 && isBhTerm bh2
  | _ => false

private def isBidhTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      bh (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1720 .w32)) b) =>
    isBhTerm bh && isBidbTerm b
  | _ => false

private def isNRevTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.param 1708 .w32))
      (.app1 (.iun .not { basic := .b, width := .w32 }) nb) => isNbRawTerm nb
  | _ => false

private def isNmNumTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 63) => true
  | _ => false

private def isNmTerm : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        n1
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) n2 (.const 31))
          (.const 26)))
      (.const 6) => isNmNumTerm n1 && isNmNumTerm n2
  | _ => false

private def isMMinNumTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.var (.param 0 .w32))
          (.app2 (.shl { basic := .b, width := .w32 }) nr (.const 7)))
        (.var (.param 16 .w32)))
      (.var (.param 972 .w32)) => isNRevTerm nr
  | _ => false

private def isMMinTerm : SymTerm → Bool
  | .app2 (.ibin .max { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          m1
          (.app2 (.shr { basic := .u, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) m2 (.const 31))
            (.const 26)))
        (.const 6))
      (.const 0) => isMMinNumTerm m1 && isMMinNumTerm m2
  | _ => false

private def isNmLeMMinPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm) =>
    isNmTerm nm && isMMinTerm mm
  | _ => false

private def isNmEqMMin1Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) nm
      (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1))) =>
    isNmTerm nm && isMMinTerm mm
  | _ => false

private def isEvenPc : SymTerm → Bool
  | .app1 .pnot
      (.app2 (.pbin .xor)
        (.app2 (.setp .eq { basic := .b, width := .w32 })
          (.app2 (.ibin .and { basic := .b, width := .w32 })
            (.app2 (.ibin .sub { basic := .s, width := .w32 }) nm mm)
            (.const 1))
          (.const 1))
        (.const 0)) => isNmTerm nm && isMMinTerm mm
  | _ => false

private def isMStartTerm : SymTerm → Bool
  | .app3 .selp c m1 (.app2 (.ibin .add { basic := .s, width := .w32 }) m2 (.const 1)) =>
    isEvenPc c && isMMinTerm m1 && isMMinTerm m2
  | _ => false

private def isTidSub128 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 4294967168) => true
  | _ => false

private def isTidBias16 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      t1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) t2 (.const 31))
        (.const 28)) => isTidSub128 t1 && isTidSub128 t2
  | _ => false

private def isSzRowBase : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 }) tb (.const 4) => isTidBias16 tb
  | _ => false

private def isSzColRaw : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        t1
        (.app2 (.ibin .and { basic := .b, width := .w32 }) tb (.const 536870896)))
      (.const 3) => isTidSub128 t1 && isTidBias16 tb
  | _ => false

private def isSzColGuardTerm : SymTerm → Bool
  | .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) c) => isSzColRaw c
  | c => isSzColRaw c

private def isNotWg0Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0)) => true
  | _ => false

private def isSzRowLim : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.var (.param 1096 .w32))
      (.app2 (.shl { basic := .b, width := .w32 }) nr (.const 7)) => isNRevTerm nr
  | _ => false

private def szRowStep? : SymTerm → Option ℤ
  | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const step) =>
    if isSzRowBase r && (step == 16 || step == 32 || step == 48 || step == 64 || step == 80 || step == 96 || step == 112)
    then some step else none
  | r => if isSzRowBase r then some 0 else none

private def szAddrRowStep? : SymTerm → Option ℤ
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.mulWide { basic := .s, width := .w32 }) nr (.const 128))
        (.app1 (.cvt true .w32 true .w64 .w64) r))
      (.const step) =>
    if isNRevTerm nr && isSzRowBase r && (step == 16 || step == 32 || step == 48 || step == 64 || step == 80 || step == 96 || step == 112)
    then some step else none
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.mulWide { basic := .s, width := .w32 }) nr (.const 128))
      (.app1 (.cvt true .w32 true .w64 .w64) r) =>
    if isNRevTerm nr && isSzRowBase r then some 0 else none
  | _ => none

private def checkSzGuardAndAddr (isV : Bool) (pc0 : SymTerm) (addr : SymTerm) : Bool :=
  match pc0, addr with
  | .app1 .pnot
      (.app2 (.pbin .or)
        (.app2 (.setp .ge { basic := .s, width := .w32 }) colG (.var (.param dOff .w32)))
        (.app2 (.setp .ge { basic := .s, width := .w32 }) rowG lim)),
    .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param pOff .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.var (.param shOff .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h))
              (.app1 (.cvt true .w32 true .w64 .w64) colA))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.var (.param sbOff .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b)))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) rowA (.var (.param srOff .w64))))
        (.const 1)) =>
    let dimOff := if isV then 1148 else 1100
    let ptrOff := if isV then 1136 else 1088
    let s0Off  := if isV then 1160 else 1112
    let s1Off  := if isV then 1168 else 1120
    let s2Off  := if isV then 1176 else 1128
    dOff == dimOff && pOff == ptrOff && srOff == s0Off && shOff == s1Off && sbOff == s2Off &&
    isSzColGuardTerm colG && isSzColRaw colA && isSzRowLim lim &&
    isBidhTerm h && isBidbTerm b &&
    match szRowStep? rowG, szAddrRowStep? rowA with
    | some sg, some sa => sg == sa
    | _, _ => false
  | _, _ => false

private def isHbSumBH : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h)) =>
    isBidbTerm b && isBidhTerm h
  | _ => false

private def isHbSumHB : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b)) =>
    isBidhTerm h && isBidbTerm b
  | _ => false

private def isPreDqIdx : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 }) mm (.const 13) => isMMinTerm mm
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.shl { basic := .b, width := .w32 }) mm (.const 13)) (.const 4096) => isMMinTerm mm
  | _ => false

private def isPreDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isHbSumBH hb && isPreDqIdx idx
  | _ => false

private def isSemHB : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 8 .w32)) (.var (.param 992 .w32)) => true
  | _ => false

private def isSemBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) h)
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 8 .w32)) b)) =>
    isBidhTerm h && isBidbTerm b
  | _ => false

private def isPreSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mm)))
        (.const 2)) => isSemBase sb && isSemHB hbm && isMMinTerm mm
  | _ => false

private def isLoopMBlk : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.iter 10))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2)) => true
  | _ => false

private def isLoopDqBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.var (.param 64 .w64))
          (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
        (.const 16384))
      (.app2 (.mulWide { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13))
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384)))
        (.const 4)) => isHbSumHB hb && isMStartTerm ms
  | _ => false

private def isLoopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 13))))
        (.const 2)) => isHbSumBH hb && isLoopMBlk mb
  | .app2 (.ibin .add { basic := .s, width := .w64 }) base (.const 16384) => isLoopDqBase base
  | .app2 (.ibin .add { basic := .s, width := .w64 }) base (.const 32768) => isLoopDqBase base
  | base => isLoopDqBase base

private def isLoopSemOff : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mb => isSemHB hbm && isLoopMBlk mb
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm1 mb)
      hbm2 => isSemHB hbm1 && isLoopMBlk mb && isSemHB hbm2
  | _ => false

private def isLoopSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb (.app1 (.cvt true .w32 true .w64 .w64) off))
        (.const 2)) => isSemBase sb && isLoopSemOff off
  | _ => false

private def checkShfl : SymShflVC → Bool
  | ⟨11, 0, [], .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5)⟩ => true
  | ⟨37, 1, [], .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)⟩ => true
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .store _ _ (.const 1216) cs _ => cs.length == 4
  | .store _ _ (.const 1408) cs _ => cs.length == 4
  | .memStore _ (_ :: _ :: pc2 :: _ :: _) addr .w32 4096 =>
    isNmLeMMinPc pc2 && isPreDqAddr addr
  | .memStore _ (_ :: _ :: pc2 :: _ :: _) addr .w32 1 =>
    isNmLeMMinPc pc2 && isPreSemAddr addr
  | .memStore _ [pc0, _, _, pc3] addr .w64 2 =>
    isNotWg0Pc pc3 && (checkSzGuardAndAddr false pc0 addr || checkSzGuardAndAddr true pc0 addr)
  | _ => false

private def checkL1879 : SymLoopVCExt → Bool
  | .mk 1879 0 [] _ _ [] _ _ false bOps [] [] => bOps.all checkLoadOnly
  | _ => false

private def checkL2250Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 4096 => isLoopDqAddr addr
  | .memStore _ _ addr .w32 1 => isLoopSemAddr addr
  | _ => false

private def checkL2250Cond : SymTerm → Bool
  | .app2 (.setp .lt { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) mb (.const 2))
      nm => isLoopMBlk mb && isNmTerm nm
  | _ => false

private def checkL2250 : SymLoopVCExt → Bool
  | .mk 2250 1 [] (epc0 :: epc1 :: _) er [((3, 6301), inv1), ((3, 6302), inv2)] br cond false bOps [] [] =>
    isNmEqMMin1Pc epc0 && isNmLeMMinPc epc1 &&
    (match inv1 with
     | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384) => true
     | _ => false) &&
    isLoopMBlk inv2 &&
    (match er.get (.bits .w32) 6301 with | .const 0 => true | _ => false) &&
    isMStartTerm (er.get (.bits .w32) 6302) &&
    (match br.get (.bits .w32) 6301 with
     | .app2 (.ibin .add { basic := .s, width := .w32 })
         (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384))
         (.const 16384) => true
     | _ => false) &&
    (match br.get (.bits .w32) 6302 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) mb (.const 2) => isLoopMBlk mb
     | _ => false) &&
    checkL2250Cond cond &&
    bOps.all checkL2250Op
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] shflSites .empty [] 0 body with
  | none => false
  | some out =>
    out.exited &&
    out.roLoads.isEmpty &&
    out.shfls.all checkShfl &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1879 vc0 && checkL2250 vc1
    | _ => false

private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1879_elim {vc : SymLoopVCExt} (h : checkL1879 vc = true) :
    ∃ epc er br cond bOps,
      vc = .mk 1879 0 [] epc er [] br cond false bOps [] [] ∧
      ∀ op ∈ bOps, checkLoadOnly op = true := by
  unfold checkL1879 at h
  split at h
  · next epc er br cond bOps =>
    exact ⟨epc, er, br, cond, bOps, rfl, List.all_eq_true.mp h⟩
  · cases h

private theorem checkL2250_elim {vc : SymLoopVCExt} (h : checkL2250 vc = true) :
    ∃ epc0 epc1 epcTail er inv1 inv2 br cond bOps,
      vc = .mk 2250 1 [] (epc0 :: epc1 :: epcTail) er [((3, 6301), inv1), ((3, 6302), inv2)] br cond false bOps [] [] ∧
      isNmEqMMin1Pc epc0 = true ∧ isNmLeMMinPc epc1 = true ∧
      inv1 = dqOffInvTerm ∧
      isLoopMBlk inv2 = true ∧
      er.get (.bits .w32) 6301 = .const 0 ∧
      isMStartTerm (er.get (.bits .w32) 6302) = true ∧
      br.get (.bits .w32) 6301 =
        .app2 (.ibin .add { basic := .s, width := .w32 }) dqOffInvTerm (.const 16384) ∧
      (∃ mb, br.get (.bits .w32) 6302 =
        .app2 (.ibin .add { basic := .s, width := .w32 }) mb (.const 2) ∧ isLoopMBlk mb = true) ∧
      checkL2250Cond cond = true ∧
      ∀ op ∈ bOps, checkL2250Op op = true := by
  unfold checkL2250 at h
  split at h
  · next epc0 epc1 epcTail er inv1 inv2 br cond bOps =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    have hinv1 : inv1 = dqOffInvTerm := by
      split at h2
      · rfl
      · cases h2
    have he6301 : er.get (.bits .w32) 6301 = .const 0 := by
      split at h4
      · assumption
      · cases h4
    have hb6301 : br.get (.bits .w32) 6301 =
        .app2 (.ibin .add { basic := .s, width := .w32 }) dqOffInvTerm (.const 16384) := by
      split at h6
      · assumption
      · cases h6
    have hb6302 : ∃ mb, br.get (.bits .w32) 6302 =
        .app2 (.ibin .add { basic := .s, width := .w32 }) mb (.const 2) ∧ isLoopMBlk mb = true := by
      split at h7
      · next mb hmb => exact ⟨mb, hmb, h7⟩
      · cases h7
    exact ⟨epc0, epc1, epcTail, er, inv1, inv2, br, cond, bOps, rfl,
      h0, h1, hinv1, h3, he6301, h5, hb6301, hb6302, h8, h9⟩
  · cases h

/-! ## 2. Arithmetic, LPT Scheduler, and 4D TMA Place Helpers -/

private theorem place_fst_eq_4d {m : TensorMap} {d0 d1 d2 d3 s0 s1 s2 b0 b1 b2 b3 : Nat}
    {x0 x1 x2 x3 : Int} {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1, d2, d3]) (hstr : m.strides = [s0, s1, s2])
    (hbox : m.box = [b0, b1, b2, b3])
    (hpl : (m.place [x0, x1, x2, x3] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    0 ≤ x2 + (i / b0 / b1 % b2 : Nat) ∧ x2 + (i / b0 / b1 % b2 : Nat) < d2 ∧
    0 ≤ x3 + (i / b0 / b1 / b2 % b3 : Nat) ∧ x3 + (i / b0 / b1 / b2 % b3 : Nat) < d3 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        ((x1 + (i / b0 % b1 : Nat)).toNat * s0 +
         (x2 + (i / b0 / b1 % b2 : Nat)).toNat * s1 +
         (x3 + (i / b0 / b1 / b2 % b3 : Nat)).toNat * s2) := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  rcases hcond with ⟨_, ⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩
  exact ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha.symm⟩

private theorem tma4_addr_even (base c0 c1 c2 c3 s0 s1 s2 : Nat)
    (hb : base % 16 = 0) (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0) :
    (base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2)) % 2 = 0 := by
  have hb2 : base % 2 = 0 := by omega
  have h0 : s0 % 2 = 0 := by omega
  have h1 : s1 % 2 = 0 := by omega
  have h2 : s2 % 2 = 0 := by omega
  have hm0 : (c1 * s0) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
  have hm1 : (c2 * s1) % 2 = 0 := by rw [Nat.mul_mod, h1]; simp
  have hm2 : (c3 * s2) % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
  omega

private theorem mod64_signed64_stride_local (elemBytes p64 p88 p96 h b lin : ℤ) :
    (p64 + (h * signedBits .w64 p88 + b * signedBits .w64 p96 + lin) * elemBytes) % 2 ^ 64 =
    (p64 + (b * p96 + h * p88 + lin) * elemBytes) % 2 ^ 64 := by
  have h88 : signedBits .w64 p88 = p88 ∨ signedBits .w64 p88 = p88 - 2 ^ 64 := by
    unfold signedBits; split_ifs <;> [left; right] <;> simp [Width.bits]
  have h96 : signedBits .w64 p96 = p96 ∨ signedBits .w64 p96 = p96 - 2 ^ 64 := by
    unfold signedBits; split_ifs <;> [left; right] <;> simp [Width.bits]
  rcases h88 with h88 | h88 <;> rcases h96 with h96 | h96 <;> rw [h88, h96]
  · congr 1; ring
  · rw [show p64 + (h * p88 + b * (p96 - 2 ^ 64) + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-b * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]
  · rw [show p64 + (h * (p88 - 2 ^ 64) + b * p96 + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-h * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]
  · rw [show p64 + (h * (p88 - 2 ^ 64) + b * (p96 - 2 ^ 64) + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-(h + b) * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]

private theorem mod64_signed64_stride3_local (p s0 s1 s2 r h b col : ℤ) :
    (p + (b * signedBits .w64 s2 + r * signedBits .w64 s0 + h * signedBits .w64 s1 + col) * 2) % 2 ^ 64 =
    (p + (s1 * h + col + s2 * b + r * s0) * 2) % 2 ^ 64 := by
  have h2 : ∀ x : ℤ, signedBits .w64 x = x ∨ signedBits .w64 x = x - 2 ^ 64 := fun x => by
    unfold signedBits; split_ifs <;> [left; right] <;> simp [Width.bits]
  have heq : ∃ k : ℤ,
      p + (b * signedBits .w64 s2 + r * signedBits .w64 s0 + h * signedBits .w64 s1 + col) * 2 =
      (p + (s1 * h + col + s2 * b + r * s0) * 2) + k * 2 ^ 64 := by
    rcases h2 s0 with h0 | h0 <;> rcases h2 s1 with h1 | h1 <;> rcases h2 s2 with h2' | h2' <;>
      rw [h0, h1, h2']
    · exact ⟨0, by ring⟩
    · exact ⟨-2 * b, by ring⟩
    · exact ⟨-2 * h, by ring⟩
    · exact ⟨-2 * (h + b), by ring⟩
    · exact ⟨-2 * r, by ring⟩
    · exact ⟨-2 * (r + b), by ring⟩
    · exact ⟨-2 * (r + h), by ring⟩
    · exact ⟨-2 * (r + h + b), by ring⟩
  obtain ⟨k, hk⟩ := heq
  rw [hk, Int.add_mul_emod_self_right]

private theorem toSigned_w32_eq {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  unfold toSigned
  split_ifs with h
  · simp [Width.bits] at h; omega
  · rfl

private theorem toSigned_w32_neg {x : ℤ} (hlo : -2 ^ 31 ≤ x) (hhi : x < 0) :
    toSigned .w32 (x + 2 ^ 32) = x := by
  unfold toSigned
  split_ifs with h
  · simp only [Width.bits]; omega
  · simp only [Width.bits] at h; omega

private theorem toSigned_w32_emod (x : ℤ) : toSigned .w32 x % 2 ^ 32 = x % 2 ^ 32 := by
  have h : toSigned .w32 x = x ∨ toSigned .w32 x = x - 2 ^ 32 := by
    unfold toSigned; split_ifs
    · right; simp [Width.bits]
    · left; rfl
  rcases h with h | h
  · rw [h]
  · rw [h, show x - 2 ^ 32 = x + (-1) * 2 ^ 32 by ring, Int.add_mul_emod_self_right]

private theorem toSigned_w64_cases (x : ℤ) :
    toSigned .w64 x = x ∨ toSigned .w64 x = x - 2 ^ 64 := by
  unfold toSigned
  split_ifs
  · right; simp [Width.bits]
  · left; rfl

private theorem toSigned_w64_emod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  rcases toSigned_w64_cases x with h | h
  · rw [h]
  · rw [h, show x - 2 ^ 64 = x + (-1) * 2 ^ 64 by ring, Int.add_mul_emod_self_right]

private theorem bitsOf_w32_and_one {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    ((bitsOf .w32 x &&& bitsOf .w32 1 : ℕ) : ℤ) = x % 2 := by
  have hx : bitsOf .w32 x = x.toNat := by
    unfold bitsOf; simp only [Width.bits]
    rw [Int.emod_eq_of_lt h0 hlt]
  have h1 : bitsOf .w32 1 = 1 := by decide
  rw [hx, h1, Nat.and_one_is_mod]
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  omega

private theorem nat_and_536870896 {t : ℕ} (ht : t < 256) :
    t &&& 536870896 = (t / 16) * 16 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (t / 16) * 16 = (t >>> 4) <<< 4 by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h4 : i < 4
  · have hmask : (536870896 : ℕ).testBit i = false := by
      rcases i with _ | _ | _ | _ | k <;> first | decide | omega
    simp [hmask, show ¬ (4 ≤ i) by omega]
  · by_cases h8 : i < 8
    · have hmask : (536870896 : ℕ).testBit i = true := by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | decide | omega
      simp [hmask, show 4 ≤ i by omega, show 4 + (i - 4) = i by omega]
    · have ht0 : t.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show t < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 8 ≤ i)))
      have ht1 : t.testBit (4 + (i - 4)) = false := by rw [show 4 + (i - 4) = i by omega]; exact ht0
      simp [ht0, ht1]

private theorem bitsOf_w32_and_536870896 {t : ℤ} (h0 : 0 ≤ t) (hlt : t < 256) :
    ((bitsOf .w32 t &&& bitsOf .w32 536870896 : ℕ) : ℤ) = (t / 16) * 16 := by
  have hx : bitsOf .w32 t = t.toNat := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt h0 (by omega)]
  have hm : bitsOf .w32 536870896 = 536870896 := by decide
  rw [hx, hm, nat_and_536870896 (by omega)]
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg h0
  omega

private theorem lpt_scheduler_bounds {B H NN L2m L2M q L2r x : ℤ}
    (hB : 0 < B) (hH : 0 < H) (hNN : 0 < NN) (hL2m : 1 ≤ L2m)
    (hL2M : L2M = L2m * NN) (hq : q = (H * B) / L2m)
    (hL2r : L2r = if (H * B) % L2m = 0 then 1 else (H * B) % L2m)
    (hx0 : 0 ≤ x) (hx_lt : x < NN * H * B) :
    let sec := x / L2M
    let rem := x % L2M
    let d := if sec < q then L2m else L2r
    let nb := rem / d
    let bh := sec * L2m + rem % d
    0 ≤ sec ∧ sec ≤ q ∧
    0 ≤ rem ∧ rem < L2M ∧
    1 ≤ d ∧ d ≤ L2m ∧
    0 ≤ nb ∧ nb < NN ∧
    0 ≤ bh ∧ bh < H * B ∧
    0 ≤ bh / H ∧ bh / H < B ∧
    0 ≤ bh % H ∧ bh % H < H ∧
    (sec < q → rem < NN * L2m) ∧
    (¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d) := by
  intro sec rem d nb bh
  have hL2M_pos : 0 < L2M := by rw [hL2M]; nlinarith only [hL2m, hNN]
  have hsec_nn : 0 ≤ sec := Int.ediv_nonneg hx0 (by omega)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg x (by omega)
  have hrem_lt : rem < L2M := Int.emod_lt_of_pos x hL2M_pos
  have hx_eq : x = L2M * sec + rem := (Int.mul_ediv_add_emod x L2M).symm
  have hHB_eq : H * B = L2m * q + (H * B) % L2m := by rw [hq]; exact (Int.mul_ediv_add_emod (H * B) L2m).symm
  have hHB_mod_nn : 0 ≤ (H * B) % L2m := Int.emod_nonneg _ (by omega)
  have hHB_mod_lt : (H * B) % L2m < L2m := Int.emod_lt_of_pos _ (by omega)
  have hNNHB : NN * H * B = L2M * q + NN * ((H * B) % L2m) := by
    have h1 : NN * (H * B) = NN * (L2m * q + (H * B) % L2m) := congrArg (NN * ·) hHB_eq
    rw [hL2M]; linarith only [h1]
  have hsec_le : sec ≤ q := by
    by_contra hgt
    have h1 : q + 1 ≤ sec := by omega
    have h2 : L2M * (q + 1) ≤ L2M * sec := mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : NN * ((H * B) % L2m) < L2M := by rw [hL2M]; nlinarith only [hNN, hHB_mod_lt]
    linarith only [hx_lt, hx_eq, hrem_nn, hNNHB, h2, h3]
  have hcase_not : ¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d := by
    intro hnot
    have hsq : sec = q := by omega
    have hrem_lt_r : rem < NN * ((H * B) % L2m) := by
      rw [hsq] at hx_eq; linarith only [hx_lt, hx_eq, hNNHB]
    have hmod_pos : 0 < (H * B) % L2m := by
      by_contra h0
      have h0' : (H * B) % L2m = 0 := by omega
      rw [h0', mul_zero] at hrem_lt_r; omega
    have hd_eq : d = (H * B) % L2m := by
      simp only [d, hnot, ite_false, hL2r, show ¬ ((H * B) % L2m = 0) by omega]
    exact ⟨hsq, hmod_pos, hd_eq, by rw [hd_eq]; exact hrem_lt_r⟩
  have hd_bounds : 1 ≤ d ∧ d ≤ L2m := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; omega
    · obtain ⟨_, hmp, hdeq, _⟩ := hcase_not hlt
      rw [hdeq]; omega
  have hrem_lt_NNd : rem < NN * d := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; rw [hL2M] at hrem_lt; linarith only [hrem_lt]
    · exact (hcase_not hlt).2.2.2
  have hnb_nn : 0 ≤ nb := Int.ediv_nonneg hrem_nn (by omega)
  have hnb_lt : nb < NN := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < d)]; linarith only [hrem_lt_NNd]
  have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
  have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
  have hbh_nn : 0 ≤ bh := by
    have : 0 ≤ sec * L2m := mul_nonneg hsec_nn (by omega)
    omega
  have hbh_lt : bh < H * B := by
    by_cases hlt : sec < q
    · have h1 : sec * L2m + L2m ≤ q * L2m := by nlinarith only [hlt, hL2m]
      have h2 : d = L2m := by simp [d, hlt]
      have h3 : rem % d < L2m := by linarith only [hrm_lt, h2]
      linarith only [hHB_eq, hHB_mod_nn, h1, h3]
    · obtain ⟨hsq, _, hdeq, _⟩ := hcase_not hlt
      have h1 : sec * L2m = L2m * q := by rw [hsq]; ring
      have h3 : rem % d < (H * B) % L2m := by linarith only [hrm_lt, hdeq]
      linarith only [hHB_eq, h1, h3]
  have hb_nn : 0 ≤ bh / H := Int.ediv_nonneg hbh_nn (by omega)
  have hb_lt : bh / H < B := by rw [Int.ediv_lt_iff_lt_mul hH]; linarith only [hbh_lt]
  have hh_nn : 0 ≤ bh % H := Int.emod_nonneg _ (by omega)
  have hh_lt : bh % H < H := Int.emod_lt_of_pos _ hH
  exact ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_bounds.1, hd_bounds.2, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt,
    fun _ => by rw [hL2M] at hrem_lt; linarith only [hrem_lt], hcase_not⟩

private theorem eval_fastDivmod_w32 {env : Var → Option ℤ} {tn td tm ts : SymTerm} {n d m s : ℤ}
    (htn : tn.eval env = some n) (htd : td.eval env = some d)
    (htm : tm.eval env = some m) (hts : ts.eval env = some s)
    (hn0 : 0 ≤ n) (hn31 : n < 2 ^ 31)
    (hd1 : 1 ≤ d) (hd31 : d < 2 ^ 31)
    (hm0 : 0 ≤ m) (hm32 : m < 2 ^ 32)
    (hs0 : 0 ≤ s) (hsh : 1 < d → s ≤ 32)
    (hfd : (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d) :
    (SymTerm.app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) td (.const 1))
      tn
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) tn tm)
        ts)).eval env = some (n / d) := by
  have hprod_lo : 0 ≤ n * m := mul_nonneg hn0 hm0
  have hprod_hi : n * m < 2 ^ 31 * 2 ^ 32 := by nlinarith only [hn0, hn31, hm0, hm32]
  have hhi_lo : 0 ≤ n * m / 2 ^ 32 := Int.ediv_nonneg hprod_lo (by norm_num)
  have hhi_hi : n * m / 2 ^ 32 < 2 ^ 31 := Int.ediv_lt_of_lt_mul (by norm_num) hprod_hi
  have hhi_m : (n * m / 2 ^ Width.w32.bits) % 2 ^ Width.w32.bits = n * m / 2 ^ 32 :=
    Int.emod_eq_of_lt hhi_lo (by simp [Width.bits]; omega)
  by_cases hd_eq1 : d = 1
  · simp only [hd_eq1, ↓reduceIte, Int.ediv_one] at hfd ⊢
    simp only [SymTerm.eval, htn, htd, htm, hts, hd_eq1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, Fn3.eval, Cmp.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, decide_true,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega)]
  · have hd_gt1 : 1 < d := by omega
    have hs_le : s ≤ 32 := hsh hd_gt1
    have hmin : min s.toNat Width.w32.bits = s.toNat := by simp only [Width.bits]; omega
    simp only [hd_eq1, ↓reduceIte] at hfd
    simp only [SymTerm.eval, htn, htd, htm, hts, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, Fn3.eval, Cmp.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ d) hd31,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega),
      hd_eq1, decide_false, zero_ne_one, hhi_m, hmin, hfd]
    apply congrArg some
    have hq_lo : 0 ≤ n / d := Int.ediv_nonneg hn0 (by omega)
    have hq_hi : n / d ≤ n := Int.ediv_le_self d hn0
    exact Int.emod_eq_of_lt hq_lo (by simp [Width.bits]; omega)

private theorem sdiv64_nonneg_exact {x : ℤ} (hx0 : 0 ≤ x) (hx30 : x < 2 ^ 30) :
    ((Fn2.eval (.shr { basic := .s, width := .w32 }) x 31).bind fun v1 =>
      (Fn2.eval (.shr { basic := .u, width := .w32 }) v1 26).bind fun v2 =>
        (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) x v2).bind fun v3 =>
          Fn2.eval (.shr { basic := .s, width := .w32 }) v3 6) =
    some (x / 64) := by
  have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
  have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
  have hsh6  : (2 : ℤ) ^ min (Int.toNat 6) Width.w32.bits = 64 := by decide
  have hdiv31 : x / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt hx0 (by omega)
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some,
    ↓reduceIte, reduceCtorEq, toSigned_w32_eq hx0 (by omega), hsh31, hdiv31, Int.zero_emod,
    hsh26, Int.zero_ediv, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), add_zero,
    Int.emod_eq_of_lt hx0 (by simp [Width.bits]; omega : x < 2 ^ Width.w32.bits), hsh6]
  apply congrArg some
  exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)

private theorem sdiv64_max0_exact {x : ℤ} (hlo : -2 ^ 30 ≤ x) (hhi : x < 2 ^ 30) :
    ((Fn2.eval (.shr { basic := .s, width := .w32 }) (x % 2 ^ 32) 31).bind fun v1 =>
      (Fn2.eval (.shr { basic := .u, width := .w32 }) v1 26).bind fun v2 =>
        (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) (x % 2 ^ 32) v2).bind fun v3 =>
          (Fn2.eval (.shr { basic := .s, width := .w32 }) v3 6).bind fun v4 =>
            Fn2.eval (.ibin .max { basic := .s, width := .w32 }) v4 0) =
    some (max 0 (x / 64)) := by
  by_cases hx0 : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx0 (by omega : x < 2 ^ 32)]
    have hstep := sdiv64_nonneg_exact hx0 hhi
    cases hv1 : Fn2.eval (.shr { basic := .s, width := .w32 }) x 31 with
    | none => rw [hv1] at hstep; cases hstep
    | some v1 =>
      simp only [hv1, Option.bind_eq_bind, Option.bind_some] at hstep ⊢
      cases hv2 : Fn2.eval (.shr { basic := .u, width := .w32 }) v1 26 with
      | none => rw [hv2] at hstep; cases hstep
      | some v2 =>
        simp only [hv2, Option.bind_eq_bind, Option.bind_some] at hstep ⊢
        cases hv3 : Fn2.eval (.ibin .add { basic := .s, width := .w32 }) x v2 with
        | none => rw [hv3] at hstep; cases hstep
        | some v3 =>
          simp only [hv3, Option.bind_eq_bind, Option.bind_some] at hstep ⊢
          rw [hstep]
          simp only [Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Option.map_some, ↓reduceIte,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ x / 64) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
          apply congrArg some
          rw [show max (x / 64) 0 = max 0 (x / 64) by omega]
          exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · have hx_neg : x < 0 := by omega
    have hx_mod : x % 2 ^ 32 = x + 2 ^ 32 := by
      have h1 : (x + 2 ^ 32) % 2 ^ 32 = x + 2 ^ 32 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [show x + 2 ^ 32 = x + 1 * 2 ^ 32 by ring, Int.add_mul_emod_self_right] at h1
      exact h1
    have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
    have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
    have hsh6  : (2 : ℤ) ^ min (Int.toNat 6) Width.w32.bits = 64 := by decide
    have hdiv31 : x / 2 ^ 31 = -1 := by omega
    have hm1 : (-1 : ℤ) % 2 ^ Width.w32.bits = 2 ^ 32 - 1 := by decide
    have hdiv26 : ((2 ^ 32 - 1 : ℤ) / 2 ^ 26) % 2 ^ Width.w32.bits = 63 := by decide
    have hmax_rhs : max 0 (x / 64) = 0 := by omega
    rw [hx_mod, hmax_rhs]
    simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      ↓reduceIte, reduceCtorEq, toSigned_w32_neg (by omega) hx_neg, hsh31, hdiv31, hm1, hsh26, hdiv26,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 63) (by omega), hsh6]
    by_cases h63 : -63 ≤ x
    · have hadd : (x + 63) % 2 ^ Width.w32.bits = x + 63 :=
        Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      have hq0 : (x + 63) / 64 = 0 := by omega
      rw [hadd, toSigned_w32_eq (by omega : (0 : ℤ) ≤ x + 63) (by omega), hq0, Int.zero_emod,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
      simp
    · have hx63_neg : x + 63 < 0 := by omega
      have hadd : (x + 63) % 2 ^ Width.w32.bits = (x + 63) + 2 ^ 32 := by
        simp only [Width.bits]
        have h1 : (x + 63 + 2 ^ 32) % 2 ^ 32 = x + 63 + 2 ^ 32 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [show x + 63 + 2 ^ 32 = (x + 63) + 1 * 2 ^ 32 by ring, Int.add_mul_emod_self_right] at h1
        exact h1
      have hq_neg : (x + 63) / 64 < 0 := by omega
      have hqm : ((x + 63) / 64) % 2 ^ Width.w32.bits = (x + 63) / 64 + 2 ^ 32 := by
        simp only [Width.bits]
        have h1 : ((x + 63) / 64 + 2 ^ 32) % 2 ^ 32 = (x + 63) / 64 + 2 ^ 32 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [show (x + 63) / 64 + 2 ^ 32 = (x + 63) / 64 + 1 * 2 ^ 32 by ring, Int.add_mul_emod_self_right] at h1
        exact h1
      rw [hadd, toSigned_w32_neg (by omega) hx63_neg, hqm,
        toSigned_w32_neg (by omega) hq_neg,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
        show max ((x + 63) / 64) 0 = 0 by omega, Int.zero_emod]

private theorem sem_idx_lt {cy cz Hk B mBlock NM : ℤ}
    (hcy : 0 ≤ cy ∧ cy < Hk) (hcz : 0 ≤ cz ∧ cz < B) (hm : 0 ≤ mBlock ∧ mBlock < NM) :
    0 ≤ cy + Hk * cz + (Hk * B) * mBlock ∧ cy + Hk * cz + (Hk * B) * mBlock < NM * B * Hk := by
  have hHB_pos : 0 < Hk * B := mul_pos (by omega) (by omega)
  have h1 : cy + Hk * cz < Hk * B := by nlinarith only [hcy.2, hcz.2, hcy.1, hcz.1]
  have h2 : (Hk * B) * (mBlock + 1) ≤ (Hk * B) * NM :=
    mul_le_mul_of_nonneg_left (by omega) (le_of_lt hHB_pos)
  have h0 : 0 ≤ (Hk * B) * mBlock := mul_nonneg (le_of_lt hHB_pos) hm.1
  exact ⟨by nlinarith only [hcy.1, hcz.1, h0, hcy.2], by linarith only [h1, h2]⟩

private theorem mul_add_mod64_signed (a b c d : ℤ) :
    (toSigned .w64 (toSigned .w64 a * toSigned .w64 (b % 2 ^ 64) % 2 ^ 64) +
     toSigned .w64 (toSigned .w64 c * toSigned .w64 (d % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 =
    (b * a + d * c) % 2 ^ 64 := by
  have hm : ∀ x y : ℤ, (toSigned .w64 x * toSigned .w64 (y % 2 ^ 64)) % 2 ^ 64 = (y * x) % 2 ^ 64 := fun x y => by
    rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm, hm, ← Int.add_emod]

private theorem add_shl2_mod64 (p64 hb lin : ℤ)
    (hp64 : 0 ≤ p64 ∧ p64 < 2 ^ 64) (hlin : 0 ≤ lin ∧ lin < 2 ^ 31) :
    ((Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (hb % 2 ^ 64) (lin % 2 ^ 64)).bind fun v =>
      (Fn2.eval (.shl { basic := .b, width := .w64 }) v 2).bind fun vs =>
        Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs) =
    some ((p64 + (hb + lin) * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

private theorem add_shl2_c_mw_mod64 (p64 hb c mw : ℤ) :
    ((((Fn2.eval (.shl { basic := .b, width := .w64 }) (hb % 2 ^ 64) 2).bind fun vs =>
      Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs).bind fun va =>
        Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
          Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb (mw % 2 ^ 64)) =
    some ((p64 + hb * 4 + c + mw) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

/-! ## 3. Concrete Precondition Extraction & Output Cell Bridges -/

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem hp0_ne : params ≠ [] := by simp [params]
private abbrev ptxParam0 : Param := params.head hp0_ne
private theorem hp0_mem : ptxParam0 ∈ params := List.head_mem hp0_ne
private theorem hp0_find : params.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : params with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
private theorem hp0_off : ptxParam0.offset = 0 := rfl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param ptxParam0.name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hbind ptxParam0 hp0_mem rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hpw
    have hoff : ptxParam0.offset + off = off := Nat.zero_add off
    rw [hoff] at hc
    have hload : MemRead.load L.param off w = some (.int z) := by unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by simp [MemRead.intAt?, hload]
    have hp : paramInt L off w = z := by simp [paramInt, Mem.intAt?, hint]
    rw [← hp] at hload hint h0 hlt
    exact ⟨hload, hint, h0, hlt⟩

private theorem eval_tmap_dim {L : Launch 𝕜} {M₀ : Mem 𝕜} {name full : String} {off : Nat} {k : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var (name ++ ".dim")) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name off (.dim k) (.int .w32 false))) :
    eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit k)) =
      (m.dims[k]?).map (fun x : ℕ => SrcValue.int (x : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit (k : ℤ))) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.dims[k]? <;> rfl

private theorem eval_tmap_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (hb : binding name = some (.tensorMap ptxParam0.name off .base (.pointer (.float .bf16)))) :
    eval binding params L M₀ (Layout.Expr.var name) = some (.pointer (m.base : ℤ) (.float .bf16)) := by
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm,
    Option.bind_eq_bind, Option.bind_some]

private theorem eval_tmap_stride {L : Launch 𝕜} {M₀ : Mem 𝕜} {varName full : String} {off : Nat} {k : Nat} {idx : ℤ}
    {m : TensorMap} {s : Nat}
    (hm : L.tmaps off = some m) (helem : m.elem = .w16) (hs : m.strides[k]? = some s)
    (hfull : (Layout.Expr.get (Layout.Expr.var varName) (Layout.Expr.lit idx)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name off (.stride k 2) (.int .w64 true))) :
    eval binding params L M₀ ((Layout.Expr.var varName).get (Layout.Expr.lit idx)) =
      some (.int ((s : ℤ) / 2)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var varName).get (Layout.Expr.lit idx)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, hs, helem, Width.bytes,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Int.natCast_ediv]
  rfl

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hB_pos      : 0 < sz.B
  hHk_pos     : 0 < sz.Hk
  hG_eq1      : sz.G = 1
  hD_le       : sz.D ≤ 128
  hDv_le      : sz.Dv ≤ 128
  hD_mod8     : sz.D % 8 = 0
  hDv_mod8    : sz.Dv % 8 = 0
  hNM_B_H_le  : sz.NM * sz.B * (sz.Hk * sz.G) ≤ 2 ^ 31
  hNN_B_Hk_le : sz.NN * sz.B * sz.Hk ≤ 2 ^ 31
  hgx         : L.nctaid.x = sz.NN * sz.Hk * sz.B
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hload_0     : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8     : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_16    : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_64    : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88    : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96    : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_972   : MemRead.load L.param 972 .w32 = some (.int (paramInt L 972 .w32))
  hload_992   : MemRead.load L.param 992 .w32 = some (.int (paramInt L 992 .w32))
  hload_1000  : MemRead.load L.param 1000 .w64 = some (.int (paramInt L 1000 .w64))
  hload_1088  : MemRead.load L.param 1088 .w64 = some (.int (paramInt L 1088 .w64))
  hload_1096  : MemRead.load L.param 1096 .w32 = some (.int (paramInt L 1096 .w32))
  hload_1100  : MemRead.load L.param 1100 .w32 = some (.int (paramInt L 1100 .w32))
  hload_1112  : MemRead.load L.param 1112 .w64 = some (.int (paramInt L 1112 .w64))
  hload_1120  : MemRead.load L.param 1120 .w64 = some (.int (paramInt L 1120 .w64))
  hload_1128  : MemRead.load L.param 1128 .w64 = some (.int (paramInt L 1128 .w64))
  hload_1136  : MemRead.load L.param 1136 .w64 = some (.int (paramInt L 1136 .w64))
  hload_1148  : MemRead.load L.param 1148 .w32 = some (.int (paramInt L 1148 .w32))
  hload_1160  : MemRead.load L.param 1160 .w64 = some (.int (paramInt L 1160 .w64))
  hload_1168  : MemRead.load L.param 1168 .w64 = some (.int (paramInt L 1168 .w64))
  hload_1176  : MemRead.load L.param 1176 .w64 = some (.int (paramInt L 1176 .w64))
  hload_1708  : MemRead.load L.param 1708 .w32 = some (.int (paramInt L 1708 .w32))
  hload_1720  : MemRead.load L.param 1720 .w32 = some (.int (paramInt L 1720 .w32))
  hload_1724  : MemRead.load L.param 1724 .w32 = some (.int (paramInt L 1724 .w32))
  hload_1728  : MemRead.load L.param 1728 .w32 = some (.int (paramInt L 1728 .w32))
  hload_1732  : MemRead.load L.param 1732 .w32 = some (.int (paramInt L 1732 .w32))
  hload_1736  : MemRead.load L.param 1736 .w32 = some (.int (paramInt L 1736 .w32))
  hload_1740  : MemRead.load L.param 1740 .w32 = some (.int (paramInt L 1740 .w32))
  hload_1744  : MemRead.load L.param 1744 .w32 = some (.int (paramInt L 1744 .w32))
  hload_1748  : MemRead.load L.param 1748 .w32 = some (.int (paramInt L 1748 .w32))
  hload_1752  : MemRead.load L.param 1752 .w32 = some (.int (paramInt L 1752 .w32))
  hload_1756  : MemRead.load L.param 1756 .w32 = some (.int (paramInt L 1756 .w32))
  hload_1760  : MemRead.load L.param 1760 .w32 = some (.int (paramInt L 1760 .w32))
  hload_1764  : MemRead.load L.param 1764 .w32 = some (.int (paramInt L 1764 .w32))
  hload_1768  : MemRead.load L.param 1768 .w32 = some (.int (paramInt L 1768 .w32))
  hint_64     : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88     : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96     : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_1000   : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  hp64_rng    : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hp88_rng    : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hp96_rng    : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ Width.w64.bits
  hp1000_rng  : 0 ≤ paramInt L 1000 .w64 ∧ paramInt L 1000 .w64 < 2 ^ Width.w64.bits
  hp1088_rng  : 0 ≤ paramInt L 1088 .w64 ∧ paramInt L 1088 .w64 < 2 ^ Width.w64.bits
  hp1112_rng  : 0 ≤ paramInt L 1112 .w64 ∧ paramInt L 1112 .w64 < 2 ^ Width.w64.bits
  hp1120_rng  : 0 ≤ paramInt L 1120 .w64 ∧ paramInt L 1120 .w64 < 2 ^ Width.w64.bits
  hp1128_rng  : 0 ≤ paramInt L 1128 .w64 ∧ paramInt L 1128 .w64 < 2 ^ Width.w64.bits
  hp1136_rng  : 0 ≤ paramInt L 1136 .w64 ∧ paramInt L 1136 .w64 < 2 ^ Width.w64.bits
  hp1160_rng  : 0 ≤ paramInt L 1160 .w64 ∧ paramInt L 1160 .w64 < 2 ^ Width.w64.bits
  hp1168_rng  : 0 ≤ paramInt L 1168 .w64 ∧ paramInt L 1168 .w64 < 2 ^ Width.w64.bits
  hp1176_rng  : 0 ≤ paramInt L 1176 .w64 ∧ paramInt L 1176 .w64 < 2 ^ Width.w64.bits
  hp8_eq      : paramInt L 8 .w32 = (sz.Hk : ℤ)
  hp16_eq     : paramInt L 16 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp972_eq    : paramInt L 972 .w32 = 0
  hp992_eq    : paramInt L 992 .w32 = (sz.B : ℤ)
  hp1096_eq   : paramInt L 1096 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp1100_eq   : paramInt L 1100 .w32 = (sz.D : ℤ)
  hp1148_eq   : paramInt L 1148 .w32 = (sz.Dv : ℤ)
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos   : 0 < paramInt L 0 .w32
  hseqq_le    : paramInt L 0 .w32 ≤ 1048576
  hseqk_eq    : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hseqk_pos   : 0 < sz.seqlen_k ⟨0, hB_pos⟩
  hseqk_le    : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq      : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64
  hNN_eq      : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hp1708_eq   : paramInt L 1708 .w32 = (sz.NN : ℤ)
  hp1720_eq   : paramInt L 1720 .w32 = (sz.Hk : ℤ)
  hH_lt31     : (sz.Hk : ℤ) < 2 ^ 31
  hB_lt31     : (sz.B : ℤ) < 2 ^ 31
  hp1732_pos  : 1 ≤ paramInt L 1732 .w32
  hp1732_lt31 : paramInt L 1732 .w32 < 2 ^ 31
  hp1744_eq   : paramInt L 1744 .w32 = paramInt L 1732 .w32 * (sz.NN : ℤ)
  hp1744_lt31 : paramInt L 1744 .w32 < 2 ^ 31
  hp1768_eq   : paramInt L 1768 .w32 = ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32
  hp1756_eq   : paramInt L 1756 .w32 =
    if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
    else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32
  hp1724_rng  : 0 ≤ paramInt L 1724 .w32 ∧ paramInt L 1724 .w32 < 2 ^ Width.w32.bits
  hp1728_rng  : 0 ≤ paramInt L 1728 .w32 ∧ paramInt L 1728 .w32 < 2 ^ Width.w32.bits
  hfd_head_s  : 1 < (sz.Hk : ℤ) → paramInt L 1728 .w32 ≤ 32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.Hk : ℤ) →
    (if (sz.Hk : ℤ) = 1 then n else (n * paramInt L 1724 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1728 .w32).toNat) = n / (sz.Hk : ℤ)
  hp1736_rng  : 0 ≤ paramInt L 1736 .w32 ∧ paramInt L 1736 .w32 < 2 ^ Width.w32.bits
  hp1740_rng  : 0 ≤ paramInt L 1740 .w32 ∧ paramInt L 1740 .w32 < 2 ^ Width.w32.bits
  hfd_l2m_s   : 1 < paramInt L 1732 .w32 → paramInt L 1740 .w32 ≤ 32
  hfd_l2m     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1732 .w32 →
    (if paramInt L 1732 .w32 = 1 then n else (n * paramInt L 1736 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1740 .w32).toNat) = n / paramInt L 1732 .w32
  hp1748_rng  : 0 ≤ paramInt L 1748 .w32 ∧ paramInt L 1748 .w32 < 2 ^ Width.w32.bits
  hp1752_rng  : 0 ≤ paramInt L 1752 .w32 ∧ paramInt L 1752 .w32 < 2 ^ Width.w32.bits
  hfd_l2M_s   : 1 < paramInt L 1744 .w32 → paramInt L 1752 .w32 ≤ 32
  hfd_l2M     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1744 .w32 →
    (if paramInt L 1744 .w32 = 1 then n else (n * paramInt L 1748 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1752 .w32).toNat) = n / paramInt L 1744 .w32
  hp1760_rng  : 0 ≤ paramInt L 1760 .w32 ∧ paramInt L 1760 .w32 < 2 ^ Width.w32.bits
  hp1764_rng  : 0 ≤ paramInt L 1764 .w32 ∧ paramInt L 1764 .w32 < 2 ^ Width.w32.bits
  hfd_l2r_s   : 1 < paramInt L 1756 .w32 → paramInt L 1764 .w32 ≤ 32
  hfd_l2r     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1756 .w32 →
    (if paramInt L 1756 .w32 = 1 then n else (n * paramInt L 1760 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1764 .w32).toNat) = n / paramInt L 1756 .w32
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) ∧
                (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  htmdK       : ∃ m s0 s1 s2,
                TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                m.box = [64, 128, 1, 1] ∧
                (m.base : ℤ) = paramInt L 1088 .w64 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64)
  htmdV       : ∃ m s0 s1 s2,
                TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                m.box = [64, 128, 1, 1] ∧
                (m.base : ℤ) = paramInt L 1136 .w64 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64)

private theorem fastDivmod_quotient_pure {d m s n : ℤ}
    (hd1 : 1 < d) (hs0 : 0 ≤ s)
    (hd_le : d ≤ 2 ^ (s.toNat + 1))
    (hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d)
    (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 31) :
    (n * m / 2 ^ 32) / 2 ^ s.toNat = n / d := by
  set sn := s.toNat
  have hp32 : (0 : ℤ) < 2 ^ 32 := by positivity
  have hps : (0 : ℤ) < 2 ^ sn := by positivity
  have hp32s : (2 : ℤ) ^ 32 * 2 ^ sn = 2 ^ (32 + sn) := by rw [← pow_add]
  have hdiv_nest : (n * m / 2 ^ 32) / 2 ^ sn = n * m / 2 ^ (32 + sn) := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), hp32s]
  rw [hdiv_nest]
  have hrem_m := Int.emod_add_mul_ediv (2 ^ (32 + sn) + d - 1) d
  have hrm0 := Int.emod_nonneg (2 ^ (32 + sn) + d - 1) (by omega : d ≠ 0)
  have hrm1 := Int.emod_lt_of_pos (2 ^ (32 + sn) + d - 1) (by omega : 0 < d)
  have hdm_lo : (2 : ℤ) ^ (32 + sn) ≤ d * m := by rw [hm_eq]; linarith
  have hdm_hi : d * m ≤ 2 ^ (32 + sn) + (d - 1) := by rw [hm_eq]; linarith
  have hm0 : 0 ≤ m := by nlinarith
  have hrem_n := Int.emod_add_mul_ediv n d
  have hrn0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrn1 := Int.emod_lt_of_pos n (by omega : 0 < d)
  have hq0 : 0 ≤ n / d := Int.ediv_nonneg hn0 (by omega)
  have hlo : (n / d) * 2 ^ (32 + sn) ≤ n * m := by
    have h1 : (n / d) * 2 ^ (32 + sn) ≤ (n / d) * (d * m) :=
      mul_le_mul_of_nonneg_left hdm_lo hq0
    have h2 : (n / d) * (d * m) ≤ (d * (n / d) + n % d) * m := by nlinarith
    rw [show d * (n / d) + n % d = n by linarith] at h2
    linarith
  have hhi : n * m < (n / d + 1) * 2 ^ (32 + sn) := by
    have hp_split : (2 : ℤ) ^ 31 * 2 ^ (sn + 1) = 2 ^ (32 + sn) := by
      rw [← pow_add]; congr 1; omega
    have hnd : n * (d - 1) < 2 ^ (32 + sn) := by
      have h1 : n * (d - 1) ≤ n * (2 ^ (sn + 1) - 1) := mul_le_mul_of_nonneg_left (by omega) hn0
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hmul : d * (n * m) < d * ((n / d + 1) * 2 ^ (32 + sn)) := by
      have h1 : d * (n * m) = n * (d * m) := by ring
      have h2 : n * (d * m) ≤ n * (2 ^ (32 + sn) + (d - 1)) := mul_le_mul_of_nonneg_left hdm_hi hn0
      have h3 : n * 2 ^ (32 + sn) = (n / d) * d * 2 ^ (32 + sn) + (n % d) * 2 ^ (32 + sn) := by
        have : n = (n / d) * d + n % d := by linarith
        conv_lhs => rw [this]
        rw [add_mul]
      have h4 : (n % d) * 2 ^ (32 + sn) ≤ (d - 1) * 2 ^ (32 + sn) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (by omega : (0 : ℤ) ≤ d)
  have hrem_res := Int.emod_add_mul_ediv (n * m) (2 ^ (32 + sn))
  have hrr0 := Int.emod_nonneg (n * m) (by positivity : (2 : ℤ) ^ (32 + sn) ≠ 0)
  have hrr1 := Int.emod_lt_of_pos (n * m) (by positivity : (0 : ℤ) < 2 ^ (32 + sn))
  nlinarith

private theorem loweredEvalNz_ite_nz {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Layout.Expr}
    (hc : LoweredEvalNz b ps L M c)
    (h : LoweredEvalNz b ps L M (c.ite e1 e2)) :
    LoweredEvalNz b ps L M e1 := by
  obtain ⟨vc, hvc, zc, hzc, hznz⟩ := hc
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  rw [Spec.Lowering.eval, hvc] at hv
  cases vc with
  | str _ => simp [SrcValue.toInt] at hzc
  | _ =>
    simp only [hzc, Option.bind_eq_bind, Option.bind_some, hznz, ne_eq, not_false_eq_true, ite_true] at hv
    exact ⟨v, hv, z, hzv, hnz⟩

private theorem loweredEvalNz_fastDivmod {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : LoweredEvalNz b ps L M (Spec.Layout.Expr.fastDivmod (.var x))) :
    (1 < d → s ≤ 32) ∧
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  have hgt1 : 1 < d → s ≤ 32 ∧ d ≤ 2 ^ (s.toNat + 1) ∧ m = (2 ^ (32 + s.toNat) + d - 1) / d := by
    intro hd1
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvm : srcVar b ps L (x ++ ".multiplier") = some (.int m) := hm
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 0) := by
      have : ¬ (d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvd, this]
    obtain ⟨v, hv, z, hzv, hnz⟩ := h
    dsimp only [Spec.Layout.Expr.fastDivmod] at hv
    rw [Spec.Lowering.eval, hle0] at hv
    simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq,
      not_true_eq_false, ite_false] at hv
    obtain ⟨hbounds, hmeq⟩ := loweredEvalNz_and ⟨v, hv, z, hzv, hnz⟩
    obtain ⟨hgt_pow, hdle⟩ := loweredEvalNz_and hbounds
    have hpow_s : eval b ps L M (.pow 2 (.var (x ++ ".shift_right"))) = some (.int (2 ^ s.toNat)) := by
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvs, hs0]
    have hpow_s1 : eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1)) =
        some (.int (2 ^ (s.toNat + 1))) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt, hvs, hs1, hnat]
    have h2s_lt : (2 : ℤ) ^ s.toNat < d := loweredEvalNz_lt_int hgt_pow hpow_s hd
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) := loweredEvalNz_le_int hdle hd hpow_s1
    have hs_le32 : s ≤ 32 := by
      by_contra hgt
      have h32 : 32 ≤ s.toNat := by omega
      have hpow_ge : (2 : ℤ) ^ 32 ≤ 2 ^ s.toNat := pow_le_pow_right₀ (by norm_num) h32
      omega
    have hm_rhs : eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor"))) =
        some (.int ((2 ^ (32 + s.toNat) + d - 1) / d)) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.toInt,
        hvs, hvd, hs32, hnat, hdnz, htdiv]
    have hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d := by
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hmeq
      rw [hm] at hva; rcases Option.some.inj hva with rfl
      rw [hm_rhs] at hvb; rcases Option.some.inj hvb with rfl
      simp only [Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hza hzb
      omega
    exact ⟨hs_le32, hd_le_pow, hm_eq⟩
  refine ⟨fun hd1 => (hgt1 hd1).1, ?_⟩
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    obtain ⟨_, hd_le, hm_eq⟩ := hgt1 (by omega)
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le hm_eq hn0 hn1

set_option maxHeartbeats 16000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    ConcretePreFacts L sz := by
  have p0    := cuda_param_facts hC "mainloop.shape_Q[0]" 0 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p8    := cuda_param_facts hC "mainloop.shape_Q[2]" 8 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p16   := cuda_param_facts hC "mainloop.shape_K[0]" 16 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p64   := cuda_param_facts hC "mainloop.mdQaccum" 64 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p88   := cuda_param_facts hC "mainloop.stride_dQaccum[1]" 88 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p96   := cuda_param_facts hC "mainloop.stride_dQaccum[2]" 96 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p104  := cuda_param_facts hC "mainloop.qhead_per_khead_divmod.divisor" 104 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p972  := cuda_param_facts hC "mainloop.window_size_right" 972 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p992  := cuda_param_facts hC "mainloop.num_batch" 992 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1000 := cuda_param_facts hC "mainloop.dq_semaphore" 1000 (.pointer (.int .w32 true)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1088 := cuda_param_facts hC "epilogue.ptr_dK" 1088 (.pointer (.float .bf16)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1096 := cuda_param_facts hC "epilogue.shape_dK[0]" 1096 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1100 := cuda_param_facts hC "epilogue.shape_dK[1]" 1100 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1112 := cuda_param_facts hC "epilogue.stride_dK[0]" 1112 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1120 := cuda_param_facts hC "epilogue.stride_dK[2]" 1120 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1128 := cuda_param_facts hC "epilogue.stride_dK[3]" 1128 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1136 := cuda_param_facts hC "epilogue.ptr_dV" 1136 (.pointer (.float .bf16)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1148 := cuda_param_facts hC "epilogue.shape_dV[1]" 1148 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1160 := cuda_param_facts hC "epilogue.stride_dV[0]" 1160 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1168 := cuda_param_facts hC "epilogue.stride_dV[2]" 1168 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1176 := cuda_param_facts hC "epilogue.stride_dV[3]" 1176 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1708 := cuda_param_facts hC "scheduler.block_divmod.divisor" 1708 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1720 := cuda_param_facts hC "scheduler.head_divmod.divisor" 1720 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1724 := cuda_param_facts hC "scheduler.head_divmod.multiplier" 1724 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1728 := cuda_param_facts hC "scheduler.head_divmod.shift_right" 1728 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1732 := cuda_param_facts hC "scheduler.l2_minor_divmod.divisor" 1732 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1736 := cuda_param_facts hC "scheduler.l2_minor_divmod.multiplier" 1736 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1740 := cuda_param_facts hC "scheduler.l2_minor_divmod.shift_right" 1740 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1744 := cuda_param_facts hC "scheduler.l2_major_divmod.divisor" 1744 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1748 := cuda_param_facts hC "scheduler.l2_major_divmod.multiplier" 1748 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1752 := cuda_param_facts hC "scheduler.l2_major_divmod.shift_right" 1752 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1756 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.divisor" 1756 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1760 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.multiplier" 1760 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1764 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.shift_right" 1764 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1768 := cuda_param_facts hC "scheduler.num_hb_quotient" 1768 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  rcases hpre.1 with ⟨_, hD_mod8, hDv_mod8, hNM_B_H_le, hNN_B_Hk_le, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, hv_causal,
    hv_B, hv_Hk, hv_G, hv_D, hv_Dv, hv_NM, hv_NN,
    hv_shapes, _hv_dkvacc_sh, hv_dkv_sh, hv_epout, _hv_align, hv_tma_dkv, _hv_tma_in, hv_dle,
    _hv_fdm1, _hfdm2, _hv_fdm3, _hhw, hv_sched, hv_fdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hv_dkvacc_sh _hv_align _hv_tma_in
    _hv_fdm1 _hfdm2 _hv_fdm3 _hhw _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_causal hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv hv_sched hv_fdm4
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_causal hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv hv_sched hv_fdm4
  simp only [expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
    Option.isSome_some, ite_true, ite_false, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.add_zero, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
    Spec.Lowering.SrcValue.int.injEq, Spec.Lowering.SrcValue.toInt,
    Spec.Lowering.intOp, Spec.Lowering.cmpOp,
    Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
    reduceCtorEq, false_and, or_false, exists_false, ne_eq, not_true_eq_false,
    PtxSem.Semantics.Launch.sreg, Spec.Lowering.ite_one_zero_eq_one,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceEq, Int.reduceLT, Int.reduceLE, Int.reduceToNat,
    p0.2.1, p8.2.1, p16.2.1, p104.2.1, p992.2.1]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_g
  have hB_s : signedBits .w32 (paramInt L 992 .w32) = (sz.B : ℤ) := hv_B
  obtain ⟨hB_lt31', hp992_eq⟩ := signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hB_s
  have hB_lt31 : (sz.B : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hB_lt31'; omega
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  obtain ⟨r4, hr4, hs4⟩ := opt_map_signed_eq_int hv_D
  obtain ⟨r36, hr36, hs36⟩ := opt_map_signed_eq_int hv_Dv
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  simp only [ite_true] at hv_pos hv_dle hv_shapes hv_causal hv_sched hv_fdm4 hv_epout
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  structural_split_ands hv_dle => [hdle0, hdle1]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_lit1 : eval binding params L M₀ (Layout.Expr.lit 1) = some (.int 1) := rfl
  have ev_tile2 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (Layout.Expr.lit 2)) = some (.int 128) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, String.reduceAppend, ite_true]
  have ev_Q0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 0 .w32))) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some]
  have ev_Q1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 1)) =
      some (.int (sz.D : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr4, Option.map_some, hs4]
  have ev_V1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_V").get (Layout.Expr.lit 1)) =
      some (.int (sz.Dv : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr36, Option.map_some, hs36]
  have ev_K2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr24, Option.map_some, hs24]
  have ev_B : eval binding params L M₀ (Layout.Expr.var "mainloop.num_batch") = some (.int (sz.B : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p992.2.1, Option.map_some, hB_s]
  have hseqq_s_pos : 0 < signedBits .w32 (paramInt L 0 .w32) := loweredEvalNz_lt_int hpos0 ev_lit0 ev_Q0_raw
  have hseqq_eq_raw : signedBits .w32 (paramInt L 0 .w32) = paramInt L 0 .w32 := by
    unfold signedBits at hseqq_s_pos ⊢; split_ifs at hseqq_s_pos ⊢ <;> omega
  have hseqq_pos : 0 < paramInt L 0 .w32 := by omega
  have hD_le : sz.D ≤ 128 := by have := loweredEvalNz_le_int hdle0 ev_Q1 ev_tile2; omega
  have hDv_le : sz.Dv ≤ 128 := by have := loweredEvalNz_le_int hdle1 ev_V1 ev_tile2; omega
  have hHk_pos : 0 < sz.Hk := by have := loweredEvalNz_lt_int hpos3 ev_lit0 ev_K2; omega
  have ⟨r12, hr12, hr12_pos⟩ : ∃ r12, MemRead.intAt? L.param 12 .w32 = some r12 ∧ 0 < signedBits .w32 r12 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos1
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h12 : MemRead.intAt? L.param 12 .w32 with
    | none => simp [h12] at hv
    | some r12 =>
      simp only [h12, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r12, rfl, hlt⟩
      · omega
  have hr16_pos : 0 < signedBits .w32 (paramInt L 16 .w32) := by
    have ev_K0_r : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
        some (.int (signedBits .w32 (paramInt L 16 .w32))) := by
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p16.2.1, Option.map_some]
    exact loweredEvalNz_lt_int hpos2 ev_lit0 ev_K0_r
  have hseqk_eq_raw : signedBits .w32 (paramInt L 16 .w32) = paramInt L 16 .w32 := by
    unfold signedBits at hr16_pos ⊢; split_ifs at hr16_pos ⊢ <;> omega
  have hNM_eq : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64 := by
    rw [hseqq_eq_raw] at hv_NM
    have htd : (paramInt L 0 .w32 + 64 - 1).tdiv 64 = (paramInt L 0 .w32 + 63) / 64 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hNN_eq_raw : (sz.NN : ℤ) = (paramInt L 16 .w32 + 127) / 128 := by
    rw [hseqk_eq_raw] at hv_NN
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (paramInt L 16 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp972_eq : paramInt L 972 .w32 = 0 := by
    have hcc := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_causal
    obtain ⟨_, hwr0⟩ := loweredHolds_and_nz hcc
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hwr0 ev_lit0
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p972.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p972.2.2.1 p972.2.2.2 (le_refl 0) hza).2
  obtain ⟨hep1, _⟩ := loweredHolds_and_nz hv_epout
  have hp1088_nz : paramInt L 1088 .w64 ≠ 0 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hep1
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1088.2.1, Option.map_some, SrcValue.toInt] at hv
    split_ifs at hv with hp
    · exact hp
    · rcases Option.some.inj hv with rfl; simp [SrcValue.toInt] at hzv; omega
  have hdkv_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dK") :=
    ⟨.pointer (paramInt L 1088 .w64) (.float .bf16), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, p1088.2.1, Option.map_some],
      paramInt L 1088 .w64, rfl, hp1088_nz⟩
  have hvarlen_zero : eval binding params L M₀ (Layout.Expr.var "Varlen") = some (.int 0) := by
    simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt]
  have hv_dkv_sh' := loweredHolds_ite_nz hdkv_cond hv_dkv_sh
  have hv_tma_dkv' := loweredHolds_ite_zero hvarlen_zero (loweredHolds_ite_nz hdkv_cond hv_tma_dkv)
  clear hv_dkv_sh hv_tma_dkv hv_epout
  simp only [ite_true] at hv_dkv_sh' hv_tma_dkv'
  structural_split_ands hv_dkv_sh' => [hQ2_eq_K2, hshdK0, hshdK1, hshdK2, hshdK3, hshdV0, hshdV1, hshdV2, hshdV3]
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, _, _, _, _, _,
    _, _, _, _, hshLSE0, _, _, hshQacc0, hshQacc1, hshQacc2, _, _]
  have hs8 : signedBits .w32 (paramInt L 8 .w32) = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ2_eq_K2 ev_K2
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p8.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; exact hza
  have hp8_eq : paramInt L 8 .w32 = (sz.Hk : ℤ) :=
    (signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg _) hs8).2
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p8.2.1, Option.map_some, hs8]
  have hG_eq1 : sz.G = 1 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hQ2_mul
    rw [ev_Q2] at hva; rcases Option.some.inj hva with rfl
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr24, p104.2.1, Option.map_some, hs24, hG_s] at hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have hmul : sz.Hk * 1 = sz.Hk * sz.G := by
      have h1 : (sz.Hk : ℤ) = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [← hza] at hzb; exact hzb.symm
      have h2 : (sz.Hk : ℤ) * 1 = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [mul_one]; exact h1
      exact_mod_cast h2
    exact (Nat.mul_left_cancel hHk_pos hmul).symm
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  -- LPT scheduler equations
  obtain ⟨_, hv_sched_c⟩ := loweredHolds_and_nz hv_sched
  have hv_sched_c' := loweredEvalNz_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_sched_c
  obtain ⟨hs_tot, hv_sched_c1⟩ := loweredEvalNz_and hv_sched_c'
  obtain ⟨hs_blk, hv_sched_c2⟩ := loweredEvalNz_and hv_sched_c1
  obtain ⟨hs_head, hv_sched_c3⟩ := loweredEvalNz_and hv_sched_c2
  obtain ⟨hs_l2m_pos, hv_sched_c4⟩ := loweredEvalNz_and hv_sched_c3
  obtain ⟨hs_l2M, hv_sched_c5⟩ := loweredEvalNz_and hv_sched_c4
  obtain ⟨hs_q, hs_l2r⟩ := loweredEvalNz_and hv_sched_c5
  have htot_eq : ∃ r1704, MemRead.intAt? L.param 1704 .w32 = some r1704 ∧
      signedBits .w32 r1704 = (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_tot
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p16.2.1, p8.2.1, p992.2.1, Option.map_some, hseqk_eq_raw, hs8, hB_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb, htd]⟩
  obtain ⟨r1704, hr1704, hs1704⟩ := htot_eq
  have hgx : L.nctaid.x = sz.NN * sz.Hk * sz.B := by
    have hgx' := hv_g.1
    simp only [not_false_eq_true, ite_true, hr1704, hs1704, Option.map_some, Option.bind_some, Option.some.injEq,
      SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq,
      not_true_eq_false, ite_false, Spec.Lowering.ite_one_zero_eq_one] at hgx'
    exact_mod_cast (show (L.nctaid.x : ℤ) = ((sz.NN * sz.Hk * sz.B : ℕ) : ℤ) by push_cast at hgx' ⊢; exact hgx')
  have hgy : L.nctaid.y = 1 := by
    have hgy' := hv_g.2.1
    simp only [not_false_eq_true, ite_true, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hgy'
    omega
  have hgz : L.nctaid.z = 1 := by
    have hgz' := hv_g.2.2
    simp only [not_false_eq_true, ite_true, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hgz'
    omega
  have hp1708_s : signedBits .w32 (paramInt L 1708 .w32) = (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_blk
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p1708.2.1, p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp1708_eq : paramInt L 1708 .w32 = (sz.NN : ℤ) :=
    (signedBits_eq_of_nonneg p1708.2.2.1 p1708.2.2.2 (Nat.cast_nonneg _) hp1708_s).2
  have hp1720_s : signedBits .w32 (paramInt L 1720 .w32) = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hs_head ev_Q2
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1720.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; exact hza
  obtain ⟨hH_lt31', hp1720_eq⟩ := signedBits_eq_of_nonneg p1720.2.2.1 p1720.2.2.2 (Nat.cast_nonneg _) hp1720_s
  have hH_lt31 : (sz.Hk : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hH_lt31'; omega
  have ev_l2m_raw : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 1732 .w32))) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1732.2.1, Option.map_some]
  have hp1732_s_pos : 1 ≤ signedBits .w32 (paramInt L 1732 .w32) := loweredEvalNz_le_int hs_l2m_pos ev_lit1 ev_l2m_raw
  have hp1732_s_eq : signedBits .w32 (paramInt L 1732 .w32) = paramInt L 1732 .w32 := by
    unfold signedBits at hp1732_s_pos ⊢; split_ifs at hp1732_s_pos ⊢ <;> omega
  have hp1732_pos : 1 ≤ paramInt L 1732 .w32 := by omega
  have hp1732_lt31 : paramInt L 1732 .w32 < 2 ^ 31 := by
    have hlt32 := p1732.2.2.2
    unfold signedBits at hp1732_s_pos; simp only [Width.bits] at hp1732_s_pos hlt32
    split_ifs at hp1732_s_pos <;> omega
  have hp1744_s : signedBits .w32 (paramInt L 1744 .w32) = paramInt L 1732 .w32 * (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2M
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1744.2.1, p1732.2.1, p1708.2.1, Option.map_some,
      hp1732_s_eq, hp1708_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; rw [hza, ← hzb]
  obtain ⟨hp1744_lt31', hp1744_eq⟩ := signedBits_eq_of_nonneg p1744.2.2.1 p1744.2.2.2 (mul_nonneg p1732.2.2.1 (Nat.cast_nonneg _)) hp1744_s
  have hp1744_lt31 : paramInt L 1744 .w32 < 2 ^ 31 := by simp only [Width.bits] at hp1744_lt31'; omega
  have hp1768_eq : paramInt L 1768 .w32 = ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_q
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1768.2.1, p8.2.1, p992.2.1, p1732.2.1,
      Option.map_some, hs8, hB_s, hp1732_s_eq, show paramInt L 1732 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva; subst hvb
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : ((sz.Hk : ℤ) * (sz.B : ℤ)).tdiv (paramInt L 1732 .w32) =
        ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 :=
      Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hnn : 0 ≤ ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 :=
      Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by omega)
    exact (signedBits_eq_of_nonneg p1768.2.2.1 p1768.2.2.2 hnn (by rw [hza, ← hzb, htd])).2
  have hp1756_s : signedBits .w32 (paramInt L 1756 .w32) =
      if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2r
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.cmpOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1756.2.1, p8.2.1, p992.2.1, p1732.2.1,
      Option.map_some, hs8, hB_s, hp1732_s_eq, show paramInt L 1732 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva
    simp only [SrcValue.toInt, Option.some.injEq] at hza
    have htm : ((sz.Hk : ℤ) * (sz.B : ℤ)).tmod (paramInt L 1732 .w32) =
        ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 :=
      Int.tmod_eq_emod_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [htm] at hvb
    by_cases hm0 : ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0
    · simp only [hm0, ite_true] at hvb ⊢
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb; omega
    · simp only [hm0, ite_false, ne_eq, not_true_eq_false, Option.some.injEq] at hvb ⊢
      subst hvb; simp only [SrcValue.toInt, Option.some.injEq] at hzb; rw [hza, ← hzb]
  have hp1756_nn : 0 ≤ (if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32) := by
    split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1756_eq : paramInt L 1756 .w32 =
      if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 :=
    (signedBits_eq_of_nonneg p1756.2.2.1 p1756.2.2.2 hp1756_nn hp1756_s).2
  -- Extract 4 scheduler fastDivmods
  have hv_fdm4' := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_fdm4
  structural_split_ands hv_fdm4' => [_hfd_blk, hfd_head_raw, hfd_l2m_raw, hfd_l2M_raw, hfd_l2r_raw]
  have ev_hd_d : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int (sz.Hk : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1720.2.1, Option.map_some, hp1720_s]
  have ev_hd_m : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") = some (.int (paramInt L 1724 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1724.2.1, Option.map_some]
  have ev_hd_s : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") = some (.int (paramInt L 1728 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1728.2.1, Option.map_some]
  have ev_l2m_d : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") = some (.int (paramInt L 1732 .w32)) := by
    rw [ev_l2m_raw, hp1732_s_eq]
  have ev_l2m_m : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.multiplier") = some (.int (paramInt L 1736 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1736.2.1, Option.map_some]
  have ev_l2m_s : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.shift_right") = some (.int (paramInt L 1740 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1740.2.1, Option.map_some]
  have ev_l2M_d : eval binding params L M₀ (.var "scheduler.l2_major_divmod.divisor") = some (.int (paramInt L 1744 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1744.2.1, Option.map_some, hp1744_s, ← hp1744_eq]
  have ev_l2M_m : eval binding params L M₀ (.var "scheduler.l2_major_divmod.multiplier") = some (.int (paramInt L 1748 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1748.2.1, Option.map_some]
  have ev_l2M_s : eval binding params L M₀ (.var "scheduler.l2_major_divmod.shift_right") = some (.int (paramInt L 1752 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1752.2.1, Option.map_some]
  have ev_l2r_d : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.divisor") = some (.int (paramInt L 1756 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1756.2.1, Option.map_some, hp1756_s, ← hp1756_eq]
  have ev_l2r_m : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.multiplier") = some (.int (paramInt L 1760 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1760.2.1, Option.map_some]
  have ev_l2r_s : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.shift_right") = some (.int (paramInt L 1764 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1764.2.1, Option.map_some]
  obtain ⟨hfd_head_s, hfd_head⟩ := loweredEvalNz_fastDivmod ev_hd_d ev_hd_m ev_hd_s p1728.2.2.1 (by omega) hfd_head_raw
  obtain ⟨hfd_l2m_s, hfd_l2m⟩ := loweredEvalNz_fastDivmod ev_l2m_d ev_l2m_m ev_l2m_s p1740.2.2.1 (by omega) hfd_l2m_raw
  obtain ⟨hfd_l2M_s, hfd_l2M⟩ := loweredEvalNz_fastDivmod ev_l2M_d ev_l2M_m ev_l2M_s p1752.2.2.1 (by omega) hfd_l2M_raw
  have hp1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
    rw [hp1756_eq]; split_ifs
    · omega
    · have : ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 < paramInt L 1732 .w32 :=
        Int.emod_lt_of_pos _ (by omega)
      omega
  obtain ⟨hfd_l2r_s, hfd_l2r⟩ := loweredEvalNz_fastDivmod ev_l2r_d ev_l2r_m ev_l2r_s p1764.2.2.1 (by omega) hfd_l2r_raw
  -- seqlen_q / seqlen_k
  have hseqq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32 := by
    intro b; have hb := hv_seqq ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_Q0_raw, hseqq_eq_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have ev_K0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (paramInt L 16 .w32)) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p16.2.1, Option.map_some, hseqk_eq_raw]
  have hseqk_r16 : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = paramInt L 16 .w32 := by
    intro b; have hb := hv_seqk ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_K0_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have hseqk0_eq : (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) = paramInt L 16 .w32 := hseqk_r16 ⟨0, hB_pos⟩
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have hseqk_pos : 0 < sz.seqlen_k ⟨0, hB_pos⟩ := by omega
  have hseqk_le : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576 := (hsk_bound ⟨0, hB_pos⟩).2
  have ev_K0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_K0_raw, ← hseqk0_eq]
  -- Epilogue dK/dV shape params (1096, 1100, 1148)
  have hp1096_eq : paramInt L 1096 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdK0 ev_K0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1096.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1096.2.2.1 p1096.2.2.2 (Nat.cast_nonneg _) hza).2
  have hp1100_eq : paramInt L 1100 .w32 = (sz.D : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdK1 ev_Q1
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1100.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1100.2.2.1 p1100.2.2.2 (Nat.cast_nonneg _) hza).2
  have hp1148_eq : paramInt L 1148 .w32 = (sz.Dv : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdV1 ev_V1
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1148.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1148.2.2.1 p1148.2.2.2 (Nat.cast_nonneg _) hza).2
  -- dQaccum shapes
  obtain ⟨r904, hr904, hs904⟩ : ∃ r904, MemRead.intAt? L.param 904 .w32 = some r904 ∧
      signedBits .w32 r904 = (sz.NM : ℤ) * 64 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshLSE0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some, hseqq_eq_raw] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 0 .w32 + 64 - 1).tdiv 64 = (paramInt L 0 .w32 + 63) / 64 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshQacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr904, Option.map_some, hs904] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc2_eq : (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  -- Epilogue dK / dV TMA descriptors + base/stride bridges
  have desc_of : ∀ (name : String) (off : Nat) (box : List Nat),
      (∃ td, (name, td) ∈ tensorDescs ∧ td.box = box) →
      ∀ ptxName, ptxName = ptxParam0.name → binding name = some (.tensorMap ptxName off .base (.pointer (.float .bf16))) →
      ∃ m, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.box = box := by
    intro name off box ⟨td, hmem, htd⟩ ptxName hpn hbind
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs (name, td) hmem ptxName off (.float .bf16) hbind ptxParam0 hp0_mem hpn.symm
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd⟩
  structural_split_ands hv_tma_dkv' => [tdKb, tdKs1, tdKs2, tdKs3, tdVb, tdVs1, tdVs2, tdVs3,
    tdK0, tdK1, tdK2, tdK3, tdV0, tdV1, tdV2, tdV3]
  have htmdK : ∃ m s0 s1 s2,
      TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
      m.box = [64, 128, 1, 1] ∧
      (m.base : ℤ) = paramInt L 1088 .w64 ∧
      ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) ∧
      ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) ∧
      ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64) := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dK" 1216 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdK0 hshdK1 ev0 ev_Q1) (tmap_dim_of_eq2 tdK1 hshdK0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdK2 hshdK2 ev2 ev_Q2) (tmap_dim_of_eq2 tdK3 hshdK3 ev3 ev_B)
    have hbase_eq : (m.base : ℤ) = paramInt L 1088 .w64 := by
      have evb := eval_tmap_base (M₀ := M₀) (name := "epilogue.tma_store_dK") hm (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKb
      rw [evb] at hva; rcases Option.some.inj hva with rfl
      simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1088.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs0_eq : ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 1)
        (full := "epilogue.tma_store_dK.stride[1]") (k := 0) (s := s0) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs1
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1112.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs1_eq : ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 2)
        (full := "epilogue.tma_store_dK.stride[2]") (k := 1) (s := s1) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs2
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1120.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs2_eq : ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 3)
        (full := "epilogue.tma_store_dK.stride[3]") (k := 2) (s := s2) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs3
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1128.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    exact ⟨m, s0, s1, s2, htf, hbox, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩
  have htmdV : ∃ m s0 s1 s2,
      TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
      m.box = [64, 128, 1, 1] ∧
      (m.base : ℤ) = paramInt L 1136 .w64 ∧
      ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) ∧
      ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) ∧
      ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64) := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dV" 1408 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdV0 hshdV1 ev0 ev_V1) (tmap_dim_of_eq2 tdV1 hshdV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdV2 hshdV2 ev2 ev_Q2) (tmap_dim_of_eq2 tdV3 hshdV3 ev3 ev_B)
    have hbase_eq : (m.base : ℤ) = paramInt L 1136 .w64 := by
      have evb := eval_tmap_base (M₀ := M₀) (name := "epilogue.tma_store_dV") hm (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVb
      rw [evb] at hva; rcases Option.some.inj hva with rfl
      simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1136.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs0_eq : ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 1)
        (full := "epilogue.tma_store_dV.stride[1]") (k := 0) (s := s0) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs1
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1160.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs1_eq : ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 2)
        (full := "epilogue.tma_store_dV.stride[2]") (k := 1) (s := s1) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs2
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1168.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs2_eq : ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 3)
        (full := "epilogue.tma_store_dV.stride[3]") (k := 2) (s := s2) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs3
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1176.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    exact ⟨m, s0, s1, s2, htf, hbox, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩
  exact {
    hB_pos, hHk_pos, hG_eq1, hD_le, hDv_le, hD_mod8, hDv_mod8, hNM_B_H_le, hNN_B_Hk_le, hgx, hgy, hgz
    hload_0 := p0.1, hload_8 := p8.1, hload_16 := p16.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_972 := p972.1, hload_992 := p992.1, hload_1000 := p1000.1
    hload_1088 := p1088.1, hload_1096 := p1096.1, hload_1100 := p1100.1
    hload_1112 := p1112.1, hload_1120 := p1120.1, hload_1128 := p1128.1
    hload_1136 := p1136.1, hload_1148 := p1148.1
    hload_1160 := p1160.1, hload_1168 := p1168.1, hload_1176 := p1176.1
    hload_1708 := p1708.1, hload_1720 := p1720.1, hload_1724 := p1724.1, hload_1728 := p1728.1
    hload_1732 := p1732.1, hload_1736 := p1736.1, hload_1740 := p1740.1
    hload_1744 := p1744.1, hload_1748 := p1748.1, hload_1752 := p1752.1
    hload_1756 := p1756.1, hload_1760 := p1760.1, hload_1764 := p1764.1, hload_1768 := p1768.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1, hint_1000 := p1000.2.1
    hp64_rng := p64.2.2, hp88_rng := p88.2.2, hp96_rng := p96.2.2, hp1000_rng := p1000.2.2
    hp1088_rng := p1088.2.2, hp1112_rng := p1112.2.2, hp1120_rng := p1120.2.2, hp1128_rng := p1128.2.2
    hp1136_rng := p1136.2.2, hp1160_rng := p1160.2.2, hp1168_rng := p1168.2.2, hp1176_rng := p1176.2.2
    hp8_eq, hp16_eq := hseqk0_eq.symm
    hp972_eq, hp992_eq, hp1096_eq, hp1100_eq, hp1148_eq
    hseqq_eq, hseqq_pos, hseqq_le
    hseqk_eq := fun b => by rw [hseqk_r16 b, ← hseqk0_eq]
    hseqk_pos, hseqk_le
    hNM_eq, hNN_eq := by rw [hNN_eq_raw, ← hseqk0_eq]
    hp1708_eq, hp1720_eq, hH_lt31, hB_lt31
    hp1732_pos, hp1732_lt31, hp1744_eq, hp1744_lt31, hp1768_eq, hp1756_eq
    hp1724_rng := p1724.2.2, hp1728_rng := p1728.2.2, hfd_head_s, hfd_head
    hp1736_rng := p1736.2.2, hp1740_rng := p1740.2.2, hfd_l2m_s, hfd_l2m
    hp1748_rng := p1748.2.2, hp1752_rng := p1752.2.2, hfd_l2M_s, hfd_l2M
    hp1760_rng := p1760.2.2, hp1764_rng := p1764.2.2, hfd_l2r_s, hfd_l2r
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    htmdK, htmdV
  }

private theorem dq_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 64 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 88 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 96 .w64))] := by
  obtain ⟨r72, hr72, hs72⟩ := Option.map_eq_some_iff.mp F.hshQacc.1
  obtain ⟨r76, hr76, hs76⟩ := Option.map_eq_some_iff.mp F.hshQacc.2.1
  obtain ⟨r80, hr80, hs80⟩ := Option.map_eq_some_iff.mp F.hshQacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mainloop.mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr72, hr76, hr80, hs72, hs76, hs80, F.hint_88, F.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dq_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem outputBufferCell_dq_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 8192)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
        b * signedBits .w64 (paramInt L 96 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.head _, Or.inl ?_⟩
  refine ⟨"mainloop.mdQaccum", rfl, paramInt L 64 .w64, .float .fp32, dq_accum_srcVar F, rfl,
    _, dq_accum_buffer_dims F, [lin, h, b],
    List.Forall₂.cons ⟨hlin.1, by omega⟩
      (List.Forall₂.cons ⟨hh.1, hh.2⟩
      (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
  simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
  ring

private theorem outputBufferCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hobp : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {p : ℤ} {w : Width}
    (hbc : OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hbc with ⟨layout, hlay, view, hv, hcell⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ((hobp layout hlay k layout.outputs[k] (List.getElem?_eq_getElem hk_lt)).1 p w hcell).1

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvm : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {p : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  obtain ⟨lay, hlay, view, hv, fl, hfl, e, tgt, hev, htw⟩ := hoc
  exact (hvm lay hlay).2 view hv fl hfl e p tgt w hev htw

private theorem outputCell_dK {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, F.hB_pos⟩) sz.Hk sz.B m s0 s1 s2)
    {b j g d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hg : g < sz.Hk) (hd : d < sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + ((b : ℤ) * ((s2 : ℤ) / 2) + (j : ℤ) * ((s0 : ℤ) / 2) +
        (g : ℤ) * ((s1 : ℤ) / 2) + (d : ℤ)) * 2) .w16 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨g, hg⟩, ⟨d, hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    htf.htmap, htf.hstr, List.getElem?_cons_zero, List.getElem?_cons_succ, htf.helem,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt,
    Width.bytes, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16,
    Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, Option.some.injEq, SrcValue.pointer.injEq, and_true,
    Int.natCast_ediv]

private theorem outputCell_dV {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, F.hB_pos⟩) sz.Hk sz.B m s0 s1 s2)
    {b j g d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hg : g < sz.Hk) (hd : d < sz.Dv) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + ((b : ℤ) * ((s2 : ℤ) / 2) + (j : ℤ) * ((s0 : ℤ) / 2) +
        (g : ℤ) * ((s1 : ℤ) / 2) + (d : ℤ)) * 2) .w16 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨g, hg⟩, ⟨d, hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    htf.htmap, htf.hstr, List.getElem?_cons_zero, List.getElem?_cons_succ, htf.helem,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt,
    Width.bytes, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16,
    Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, Option.some.injEq, SrcValue.pointer.injEq, and_true,
    Int.natCast_ediv]

private theorem outputCell_dq_sem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {k : Nat} (hk : k < sz.NM * sz.B * sz.Hk) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 1000 .w64 + (k : ℤ) * 4) .w32 := by
  have hk' : k < sz.NM * sz.B * (sz.Hk * sz.G) := by rw [F.hG_eq1, Nat.mul_one]; exact hk
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
    _, rfl, ⟨⟨k, hk'⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
    Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, F.hint_1000,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_false]

/-- Global write predicate: every global store targets either a 16-bit `dK`/`dV` output cell,
a 32-bit `dQaccum` output buffer cell / `dq_semaphore` output cell, or a 64-bit `store_zero`
chunk covering four contiguous 16-bit `dK`/`dV` output cells. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  (w = .w16 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w16) ∨
  (w = .w32 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w32 ∨
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (a : ℤ) .w32) ∨
  (w = .w64 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    ∀ k : Nat, k < 4 →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((a + 2 * k : Nat) : ℤ) .w16)

/-! ## 4. LPT Scheduler & Symbolic Term Evaluation Lemmas -/

private structure LptEnvFacts (L : Launch 𝕜) (sz : Sizes) (F : ConcretePreFacts L sz)
    (env : Var → Option ℤ) (cx tid : Nat) : Type where
  sec      : ℤ
  rem      : ℤ
  d        : ℤ
  nbRaw    : ℤ
  nRev     : ℤ
  bh       : ℤ
  b        : ℤ
  h        : ℤ
  mMin     : ℤ
  mStart   : ℤ
  hcx_lt31 : (cx : ℤ) < 2 ^ 31
  htid_lt  : tid < 384
  hNN_pos  : 0 < (sz.NN : ℤ)
  hNM_pos  : 1 ≤ (sz.NM : ℤ)
  hNM_le   : (sz.NM : ℤ) ≤ 16384
  hNN_le   : (sz.NN : ℤ) ≤ 8192
  hHB_lt31 : (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31
  hNMBH_le : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31
  hsec_eq  : sec = (cx : ℤ) / paramInt L 1744 .w32
  hrem_eq  : rem = (cx : ℤ) % paramInt L 1744 .w32
  hd_eq    : d = if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
  hnbRaw_eq : nbRaw = rem / d
  hnRev_eq : nRev = (sz.NN : ℤ) - 1 - nbRaw
  hbh_eq   : bh = sec * paramInt L 1732 .w32 + rem % d
  hb_eq    : b = bh / (sz.Hk : ℤ)
  hh_eq    : h = bh % (sz.Hk : ℤ)
  hmMin_eq : mMin = max 0 ((paramInt L 0 .w32 + nRev * 128 - (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ)) / 64)
  hmStart_eq : mStart = if ((sz.NM : ℤ) - mMin) % 2 = 0 then mMin else mMin + 1
  hsec_rng : 0 ≤ sec ∧ sec ≤ paramInt L 1768 .w32
  hrem_rng : 0 ≤ rem ∧ rem < paramInt L 1744 .w32
  hd_rng   : 1 ≤ d ∧ d ≤ paramInt L 1732 .w32
  hnbRaw_rng : 0 ≤ nbRaw ∧ nbRaw < (sz.NN : ℤ)
  hnRev_rng : 0 ≤ nRev ∧ nRev < (sz.NN : ℤ)
  hbh_rng  : 0 ≤ bh ∧ bh < (sz.Hk : ℤ) * (sz.B : ℤ)
  hb_rng   : 0 ≤ b ∧ b < (sz.B : ℤ)
  hh_rng   : 0 ≤ h ∧ h < (sz.Hk : ℤ)
  hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16
  hcx_env  : env (.sreg .ctaidX) = some (cx : ℤ)
  htid_env : env (.sreg .tidX) = some (tid : ℤ)
  hit10_env : env (.iter 10) = some mStart
  hp0      : env (.param 0 .w32) = some (paramInt L 0 .w32)
  hp8      : env (.param 8 .w32) = some (sz.Hk : ℤ)
  hp16     : env (.param 16 .w32) = some (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ)
  hp64     : env (.param 64 .w64) = some (paramInt L 64 .w64)
  hp88     : env (.param 88 .w64) = some (paramInt L 88 .w64)
  hp96     : env (.param 96 .w64) = some (paramInt L 96 .w64)
  hp972    : env (.param 972 .w32) = some 0
  hp992    : env (.param 992 .w32) = some (sz.B : ℤ)
  hp1000   : env (.param 1000 .w64) = some (paramInt L 1000 .w64)
  hp1088   : env (.param 1088 .w64) = some (paramInt L 1088 .w64)
  hp1096   : env (.param 1096 .w32) = some (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ)
  hp1100   : env (.param 1100 .w32) = some (sz.D : ℤ)
  hp1112   : env (.param 1112 .w64) = some (paramInt L 1112 .w64)
  hp1120   : env (.param 1120 .w64) = some (paramInt L 1120 .w64)
  hp1128   : env (.param 1128 .w64) = some (paramInt L 1128 .w64)
  hp1136   : env (.param 1136 .w64) = some (paramInt L 1136 .w64)
  hp1148   : env (.param 1148 .w32) = some (sz.Dv : ℤ)
  hp1160   : env (.param 1160 .w64) = some (paramInt L 1160 .w64)
  hp1168   : env (.param 1168 .w64) = some (paramInt L 1168 .w64)
  hp1176   : env (.param 1176 .w64) = some (paramInt L 1176 .w64)
  hp1708   : env (.param 1708 .w32) = some (sz.NN : ℤ)
  hp1720   : env (.param 1720 .w32) = some (sz.Hk : ℤ)
  hp1724   : env (.param 1724 .w32) = some (paramInt L 1724 .w32)
  hp1728   : env (.param 1728 .w32) = some (paramInt L 1728 .w32)
  hp1732   : env (.param 1732 .w32) = some (paramInt L 1732 .w32)
  hp1736   : env (.param 1736 .w32) = some (paramInt L 1736 .w32)
  hp1740   : env (.param 1740 .w32) = some (paramInt L 1740 .w32)
  hp1744   : env (.param 1744 .w32) = some (paramInt L 1744 .w32)
  hp1748   : env (.param 1748 .w32) = some (paramInt L 1748 .w32)
  hp1752   : env (.param 1752 .w32) = some (paramInt L 1752 .w32)
  hp1756   : env (.param 1756 .w32) = some (paramInt L 1756 .w32)
  hp1760   : env (.param 1760 .w32) = some (paramInt L 1760 .w32)
  hp1764   : env (.param 1764 .w32) = some (paramInt L 1764 .w32)
  hp1768   : env (.param 1768 .w32) = some (paramInt L 1768 .w32)

private def LptEnvFacts.updIter1 {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (k : ℤ) :
    LptEnvFacts L sz F (updEnv env (.iter 1) (some k)) cx tid := {
  sec := E.sec, rem := E.rem, d := E.d, nbRaw := E.nbRaw, nRev := E.nRev
  bh := E.bh, b := E.b, h := E.h, mMin := E.mMin, mStart := E.mStart
  hcx_lt31 := E.hcx_lt31, htid_lt := E.htid_lt
  hNN_pos := E.hNN_pos, hNM_pos := E.hNM_pos, hNM_le := E.hNM_le, hNN_le := E.hNN_le
  hHB_lt31 := E.hHB_lt31, hNMBH_le := E.hNMBH_le
  hsec_eq := E.hsec_eq, hrem_eq := E.hrem_eq, hd_eq := E.hd_eq
  hnbRaw_eq := E.hnbRaw_eq, hnRev_eq := E.hnRev_eq, hbh_eq := E.hbh_eq
  hb_eq := E.hb_eq, hh_eq := E.hh_eq, hmMin_eq := E.hmMin_eq, hmStart_eq := E.hmStart_eq
  hsec_rng := E.hsec_rng, hrem_rng := E.hrem_rng, hd_rng := E.hd_rng
  hnbRaw_rng := E.hnbRaw_rng, hnRev_rng := E.hnRev_rng, hbh_rng := E.hbh_rng
  hb_rng := E.hb_rng, hh_rng := E.hh_rng, hmMin_rng := E.hmMin_rng
  hcx_env := by simp [updEnv, E.hcx_env]
  htid_env := by simp [updEnv, E.htid_env]
  hit10_env := by simp [updEnv, E.hit10_env]
  hp0 := by simp [updEnv, E.hp0], hp8 := by simp [updEnv, E.hp8], hp16 := by simp [updEnv, E.hp16]
  hp64 := by simp [updEnv, E.hp64], hp88 := by simp [updEnv, E.hp88], hp96 := by simp [updEnv, E.hp96]
  hp972 := by simp [updEnv, E.hp972], hp992 := by simp [updEnv, E.hp992], hp1000 := by simp [updEnv, E.hp1000]
  hp1088 := by simp [updEnv, E.hp1088], hp1096 := by simp [updEnv, E.hp1096], hp1100 := by simp [updEnv, E.hp1100]
  hp1112 := by simp [updEnv, E.hp1112], hp1120 := by simp [updEnv, E.hp1120], hp1128 := by simp [updEnv, E.hp1128]
  hp1136 := by simp [updEnv, E.hp1136], hp1148 := by simp [updEnv, E.hp1148]
  hp1160 := by simp [updEnv, E.hp1160], hp1168 := by simp [updEnv, E.hp1168], hp1176 := by simp [updEnv, E.hp1176]
  hp1708 := by simp [updEnv, E.hp1708], hp1720 := by simp [updEnv, E.hp1720]
  hp1724 := by simp [updEnv, E.hp1724], hp1728 := by simp [updEnv, E.hp1728]
  hp1732 := by simp [updEnv, E.hp1732], hp1736 := by simp [updEnv, E.hp1736], hp1740 := by simp [updEnv, E.hp1740]
  hp1744 := by simp [updEnv, E.hp1744], hp1748 := by simp [updEnv, E.hp1748], hp1752 := by simp [updEnv, E.hp1752]
  hp1756 := by simp [updEnv, E.hp1756], hp1760 := by simp [updEnv, E.hp1760], hp1764 := by simp [updEnv, E.hp1764]
  hp1768 := by simp [updEnv, E.hp1768]
}

private theorem eval_isSecTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isSecTerm t = true) :
    t.eval env = some E.sec := by
  unfold isSecTerm at ht; split at ht
  · have hL2M_pos : 1 ≤ paramInt L 1744 .w32 := by
      rw [F.hp1744_eq]; nlinarith only [F.hp1732_pos, E.hNN_pos]
    rw [E.hsec_eq]
    exact eval_fastDivmod_w32 E.hcx_env E.hp1744 E.hp1748 E.hp1752
      (Int.natCast_nonneg _) E.hcx_lt31 hL2M_pos F.hp1744_lt31
      F.hp1748_rng.1 (by simpa [Width.bits] using F.hp1748_rng.2)
      F.hp1752_rng.1 F.hfd_l2M_s (F.hfd_l2M (cx : ℤ) (Int.natCast_nonneg _) E.hcx_lt31 (by omega))
  · cases ht

private theorem eval_isRemTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isRemTerm t = true) :
    t.eval env = some E.rem := by
  unfold isRemTerm at ht; split at ht
  · next s =>
    have hs := eval_isSecTerm E ht
    have hL2M_pos : 0 < paramInt L 1744 .w32 := by
      rw [F.hp1744_eq]; nlinarith only [F.hp1732_pos, E.hNN_pos]
    have hmul_eq : paramInt L 1744 .w32 * E.sec = (cx : ℤ) - E.rem := by
      have hdiv := Int.mul_ediv_add_emod (cx : ℤ) (paramInt L 1744 .w32)
      rw [← E.hsec_eq, ← E.hrem_eq] at hdiv; omega
    have hsec_lt31 : E.sec < 2 ^ 31 := by
      have : E.sec ≤ (cx : ℤ) := by rw [E.hsec_eq]; exact Int.ediv_le_self _ (Int.natCast_nonneg _)
      have := E.hcx_lt31; omega
    have hmul_nn : 0 ≤ paramInt L 1744 .w32 * E.sec := mul_nonneg (by omega) E.hsec_rng.1
    have hmul_lt31 : paramInt L 1744 .w32 * E.sec < 2 ^ 31 := by
      have := E.hcx_lt31; have := E.hrem_rng.1; omega
    have hmul_m : (paramInt L 1744 .w32 * E.sec) % 2 ^ Width.w32.bits = paramInt L 1744 .w32 * E.sec :=
      Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hcx_env, E.hp1744, hs, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (Int.natCast_nonneg cx) E.hcx_lt31,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1744 .w32) F.hp1744_lt31,
      toSigned_w32_eq E.hsec_rng.1 hsec_lt31,
      hmul_m, toSigned_w32_eq hmul_nn hmul_lt31]
    apply congrArg some
    rw [show (cx : ℤ) - paramInt L 1744 .w32 * E.sec = E.rem by omega]
    exact Int.emod_eq_of_lt E.hrem_rng.1 (by simp [Width.bits]; have := F.hp1744_lt31; have := E.hrem_rng.2; omega)
  · cases ht

private theorem eval_isSecLtQTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isSecLtQTerm t = true) :
    t.eval env = some (if E.sec < paramInt L 1768 .w32 then 1 else 0) := by
  unfold isSecLtQTerm at ht; split at ht
  · next s =>
    have hs := eval_isSecTerm E ht
    have hq_nn : 0 ≤ paramInt L 1768 .w32 := by
      rw [F.hp1768_eq]; exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by have := F.hp1732_pos; omega)
    have hq_lt31 : paramInt L 1768 .w32 < 2 ^ 31 := by
      rw [F.hp1768_eq]
      have := Int.ediv_le_self (paramInt L 1732 .w32) (mul_nonneg (Int.natCast_nonneg sz.Hk) (Int.natCast_nonneg sz.B))
      have := E.hHB_lt31; omega
    have hsec_lt31 : E.sec < 2 ^ 31 := by have := E.hsec_rng.2; omega
    simp only [SymTerm.eval, hs, E.hp1768, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, Cmp.eval, ↓reduceIte,
      toSigned_w32_eq E.hsec_rng.1 hsec_lt31, toSigned_w32_eq hq_nn hq_lt31, decide_eq_true_eq]
  · cases ht

private theorem eval_isQMinorTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isQMinorTerm t = true) :
    t.eval env = some (E.rem / paramInt L 1732 .w32) := by
  unfold isQMinorTerm at ht; split at ht
  · next r1 r2 =>
    simp only [Bool.and_eq_true] at ht
    have hr1 := eval_isRemTerm E ht.1
    have hr2 := eval_isRemTerm E ht.2
    have hrem_lt31 : E.rem < 2 ^ 31 := by have := E.hrem_rng.2; have := F.hp1744_lt31; omega
    have hr_eq : r1.eval env = r2.eval env := hr1.trans hr2.symm
    have hstep := eval_fastDivmod_w32 (td := .var (.param 1732 .w32)) (tm := .var (.param 1736 .w32))
      (ts := .var (.param 1740 .w32)) hr1 E.hp1732 E.hp1736 E.hp1740
      E.hrem_rng.1 hrem_lt31 F.hp1732_pos F.hp1732_lt31
      F.hp1736_rng.1 (by simpa [Width.bits] using F.hp1736_rng.2)
      F.hp1740_rng.1 F.hfd_l2m_s (F.hfd_l2m E.rem E.hrem_rng.1 hrem_lt31 (by have := F.hp1732_pos; omega))
    simpa only [SymTerm.eval, hr1, hr2] using hstep
  · cases ht

private theorem eval_isQResidTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isQResidTerm t = true) :
    t.eval env = some (E.rem / paramInt L 1756 .w32) := by
  unfold isQResidTerm at ht; split at ht
  · next r1 r2 =>
    simp only [Bool.and_eq_true] at ht
    have hr1 := eval_isRemTerm E ht.1
    have hr2 := eval_isRemTerm E ht.2
    have hrem_lt31 : E.rem < 2 ^ 31 := by have := E.hrem_rng.2; have := F.hp1744_lt31; omega
    have h1756_pos : 1 ≤ paramInt L 1756 .w32 := by
      rw [F.hp1756_eq]; split_ifs with h0
      · omega
      · have := Int.emod_nonneg ((sz.Hk : ℤ) * (sz.B : ℤ)) (show paramInt L 1732 .w32 ≠ 0 by have := F.hp1732_pos; omega)
        omega
    have h1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
      rw [F.hp1756_eq]; split_ifs
      · omega
      · have := Int.emod_lt_of_pos ((sz.Hk : ℤ) * (sz.B : ℤ)) (show 0 < paramInt L 1732 .w32 by have := F.hp1732_pos; omega)
        have := F.hp1732_lt31; omega
    have hstep := eval_fastDivmod_w32 (td := .var (.param 1756 .w32)) (tm := .var (.param 1760 .w32))
      (ts := .var (.param 1764 .w32)) hr1 E.hp1756 E.hp1760 E.hp1764
      E.hrem_rng.1 hrem_lt31 h1756_pos h1756_lt31
      F.hp1760_rng.1 (by simpa [Width.bits] using F.hp1760_rng.2)
      F.hp1764_rng.1 F.hfd_l2r_s (F.hfd_l2r E.rem E.hrem_rng.1 hrem_lt31 (by omega))
    simpa only [SymTerm.eval, hr1, hr2] using hstep
  · cases ht

private theorem eval_isNbRawTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isNbRawTerm t = true) :
    t.eval env = some E.nbRaw := by
  unfold isNbRawTerm at ht; split at ht
  · next c q1 q2 =>
    simp only [Bool.and_eq_true] at ht
    have hc := eval_isSecLtQTerm E ht.1.1
    have hq1 := eval_isQMinorTerm E ht.1.2
    have hq2 := eval_isQResidTerm E ht.2
    rw [E.hnbRaw_eq, E.hd_eq]
    by_cases hlt : E.sec < paramInt L 1768 .w32
    · simp only [SymTerm.eval, hc, hq1, hq2, hlt, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Fn3.eval]
    · simp only [SymTerm.eval, hc, hq1, hq2, hlt, ↓reduceIte, zero_ne_one, Option.bind_eq_bind, Option.bind_some, Fn3.eval]
  · cases ht

private theorem eval_isDMulNbRawTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isDMulNbRawTerm t = true) :
    t.eval env = some (E.d * E.nbRaw) := by
  unfold isDMulNbRawTerm at ht; split at ht
  · next c q1 q2 =>
    simp only [Bool.and_eq_true] at ht
    have hc := eval_isSecLtQTerm E ht.1.1
    have hq1 := eval_isQMinorTerm E ht.1.2
    have hq2 := eval_isQResidTerm E ht.2
    have hrem_lt31 : E.rem < 2 ^ 31 := by have := E.hrem_rng.2; have := F.hp1744_lt31; omega
    have h1756_pos : 1 ≤ paramInt L 1756 .w32 := by
      rw [F.hp1756_eq]; split_ifs with h0
      · omega
      · have := Int.emod_nonneg ((sz.Hk : ℤ) * (sz.B : ℤ)) (show paramInt L 1732 .w32 ≠ 0 by have := F.hp1732_pos; omega)
        omega
    have h1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
      rw [F.hp1756_eq]; split_ifs
      · omega
      · have := Int.emod_lt_of_pos ((sz.Hk : ℤ) * (sz.B : ℤ)) (show 0 < paramInt L 1732 .w32 by have := F.hp1732_pos; omega)
        have := F.hp1732_lt31; omega
    have hq1_nn : 0 ≤ E.rem / paramInt L 1732 .w32 := Int.ediv_nonneg E.hrem_rng.1 (by have := F.hp1732_pos; omega)
    have hq1_lt31 : E.rem / paramInt L 1732 .w32 < 2 ^ 31 := by
      have := Int.ediv_le_self (paramInt L 1732 .w32) E.hrem_rng.1; omega
    have hq2_nn : 0 ≤ E.rem / paramInt L 1756 .w32 := Int.ediv_nonneg E.hrem_rng.1 (by omega)
    have hq2_lt31 : E.rem / paramInt L 1756 .w32 < 2 ^ 31 := by
      have := Int.ediv_le_self (paramInt L 1756 .w32) E.hrem_rng.1; omega
    simp only [SymTerm.eval, hc, E.hp1732, E.hp1756, hq1, hq2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, Fn3.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (by have := F.hp1732_pos; omega : (0 : ℤ) ≤ paramInt L 1732 .w32) F.hp1732_lt31,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1756 .w32) h1756_lt31,
      toSigned_w32_eq hq1_nn hq1_lt31, toSigned_w32_eq hq2_nn hq2_lt31]
    rw [E.hnbRaw_eq, E.hd_eq]
    by_cases hlt : E.sec < paramInt L 1768 .w32
    · simp only [hlt, ↓reduceIte]
      apply congrArg some
      have hdm_le : paramInt L 1732 .w32 * (E.rem / paramInt L 1732 .w32) ≤ E.rem := by
        have h1 := Int.mul_ediv_add_emod E.rem (paramInt L 1732 .w32)
        have h2 := Int.emod_nonneg E.rem (show paramInt L 1732 .w32 ≠ 0 by have := F.hp1732_pos; omega)
        omega
      exact Int.emod_eq_of_lt (mul_nonneg (by have := F.hp1732_pos; omega) hq1_nn) (by simp [Width.bits]; omega)
    · simp only [hlt, ↓reduceIte, zero_ne_one]
      apply congrArg some
      have hdm_le : paramInt L 1756 .w32 * (E.rem / paramInt L 1756 .w32) ≤ E.rem := by
        have h1 := Int.mul_ediv_add_emod E.rem (paramInt L 1756 .w32)
        have h2 := Int.emod_nonneg E.rem (show paramInt L 1756 .w32 ≠ 0 by omega)
        omega
      exact Int.emod_eq_of_lt (mul_nonneg (by omega) hq2_nn) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_isRemModDTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isRemModDTerm t = true) :
    t.eval env = some (E.rem % E.d) := by
  unfold isRemModDTerm at ht; split at ht
  · next r dm =>
    simp only [Bool.and_eq_true] at ht
    have hr := eval_isRemTerm E ht.1
    have hdm := eval_isDMulNbRawTerm E ht.2
    have hrem_lt31 : E.rem < 2 ^ 31 := by have := E.hrem_rng.2; have := F.hp1744_lt31; omega
    have hdiv := Int.mul_ediv_add_emod E.rem E.d
    rw [← E.hnbRaw_eq] at hdiv
    have hrm_nn : 0 ≤ E.rem % E.d := Int.emod_nonneg E.rem (by have := E.hd_rng.1; omega)
    have hrm_lt : E.rem % E.d < E.d := Int.emod_lt_of_pos E.rem (by have := E.hd_rng.1; omega)
    have hdm_nn : 0 ≤ E.d * E.nbRaw := mul_nonneg (by have := E.hd_rng.1; omega) E.hnbRaw_rng.1
    have hdm_lt31 : E.d * E.nbRaw < 2 ^ 31 := by omega
    simp only [SymTerm.eval, hr, hdm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq E.hrem_rng.1 hrem_lt31, toSigned_w32_eq hdm_nn hdm_lt31]
    apply congrArg some
    rw [show E.rem - E.d * E.nbRaw = E.rem % E.d by omega]
    exact Int.emod_eq_of_lt hrm_nn (by simp [Width.bits]; have := E.hd_rng.2; have := F.hp1732_lt31; omega)
  · cases ht

private theorem eval_isBhTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isBhTerm t = true) :
    t.eval env = some E.bh := by
  unfold isBhTerm at ht; split at ht
  · next s rm =>
    simp only [Bool.and_eq_true] at ht
    have hs := eval_isSecTerm E ht.1
    have hrm := eval_isRemModDTerm E ht.2
    simp only [SymTerm.eval, E.hp1732, hs, hrm, Option.bind_eq_bind, Option.bind_some, Fn3.eval]
    apply congrArg some
    rw [show paramInt L 1732 .w32 * E.sec + E.rem % E.d = E.bh by rw [E.hbh_eq]; ring]
    exact Int.emod_eq_of_lt E.hbh_rng.1 (by simp [Width.bits]; have := E.hbh_rng.2; have := E.hHB_lt31; omega)
  · cases ht

private theorem eval_isBidbTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isBidbTerm t = true) :
    t.eval env = some E.b := by
  unfold isBidbTerm at ht; split at ht
  · next bh1 bh2 =>
    simp only [Bool.and_eq_true] at ht
    have h1 := eval_isBhTerm E ht.1
    have h2 := eval_isBhTerm E ht.2
    have hbh_lt31 : E.bh < 2 ^ 31 := by have := E.hbh_rng.2; have := E.hHB_lt31; omega
    have hHk_pos : 1 ≤ (sz.Hk : ℤ) := by have := F.hHk_pos; omega
    rw [E.hb_eq]
    have hstep := eval_fastDivmod_w32 (td := .var (.param 1720 .w32)) (tm := .var (.param 1724 .w32))
      (ts := .var (.param 1728 .w32)) h1 E.hp1720 E.hp1724 E.hp1728
      E.hbh_rng.1 hbh_lt31 hHk_pos F.hH_lt31
      F.hp1724_rng.1 (by simpa [Width.bits] using F.hp1724_rng.2)
      F.hp1728_rng.1 F.hfd_head_s (F.hfd_head E.bh E.hbh_rng.1 hbh_lt31 (by omega))
    simpa only [SymTerm.eval, h1, h2] using hstep
  · cases ht

private theorem eval_isBidhTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isBidhTerm t = true) :
    t.eval env = some E.h := by
  unfold isBidhTerm at ht; split at ht
  · next bh b =>
    simp only [Bool.and_eq_true] at ht
    have hbh := eval_isBhTerm E ht.1
    have hb := eval_isBidbTerm E ht.2
    have hbh_lt31 : E.bh < 2 ^ 31 := by have := E.hbh_rng.2; have := E.hHB_lt31; omega
    have hb_lt31 : E.b < 2 ^ 31 := by have := E.hb_rng.2; have := F.hB_lt31; omega
    have hdiv := Int.mul_ediv_add_emod E.bh (sz.Hk : ℤ)
    rw [← E.hb_eq, ← E.hh_eq] at hdiv
    have hmul_nn : 0 ≤ (sz.Hk : ℤ) * E.b := mul_nonneg (Int.natCast_nonneg _) E.hb_rng.1
    have hmul_lt31 : (sz.Hk : ℤ) * E.b < 2 ^ 31 := by have := E.hh_rng.1; omega
    have hmul_m : ((sz.Hk : ℤ) * E.b) % 2 ^ Width.w32.bits = (sz.Hk : ℤ) * E.b :=
      Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, hbh, E.hp1720, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq E.hbh_rng.1 hbh_lt31,
      toSigned_w32_eq (Int.natCast_nonneg sz.Hk) F.hH_lt31,
      toSigned_w32_eq E.hb_rng.1 hb_lt31,
      hmul_m, toSigned_w32_eq hmul_nn hmul_lt31]
    apply congrArg some
    rw [show E.bh - (sz.Hk : ℤ) * E.b = E.h by omega]
    exact Int.emod_eq_of_lt E.hh_rng.1 (by simp [Width.bits]; have := E.hh_rng.2; have := F.hH_lt31; omega)
  · cases ht

private theorem eval_isNRevTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isNRevTerm t = true) :
    t.eval env = some E.nRev := by
  unfold isNRevTerm at ht; split at ht
  · next nb =>
    have hnb := eval_isNbRawTerm E ht
    have hnb_rng := E.hnbRaw_rng
    have hNN_le := E.hNN_le
    have hnot_m : (-E.nbRaw - 1) % 2 ^ Width.w32.bits = 2 ^ 32 - 1 - E.nbRaw := by
      simp only [Width.bits]
      have h1 : (2 ^ 32 - 1 - E.nbRaw) % 2 ^ 32 = 2 ^ 32 - 1 - E.nbRaw :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [show (2 ^ 32 - 1 - E.nbRaw : ℤ) = (-E.nbRaw - 1) + 1 * 2 ^ 32 by ring, Int.add_mul_emod_self_right] at h1
      omega
    have hnot_s : toSigned .w32 (2 ^ 32 - 1 - E.nbRaw) = -E.nbRaw - 1 := by
      rw [show (2 ^ 32 - 1 - E.nbRaw : ℤ) = (-E.nbRaw - 1) + 2 ^ 32 by ring]
      exact toSigned_w32_neg (by omega) (by omega)
    simp only [SymTerm.eval, E.hp1708, hnb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      hnot_m, hnot_s, toSigned_w32_eq (Int.natCast_nonneg sz.NN) (by omega)]
    apply congrArg some
    rw [show (sz.NN : ℤ) + (-E.nbRaw - 1) = E.nRev by rw [E.hnRev_eq]; ring]
    exact Int.emod_eq_of_lt E.hnRev_rng.1 (by simp [Width.bits]; have := E.hnRev_rng.2; omega)
  · cases ht

private theorem eval_isNmNumTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isNmNumTerm t = true) :
    t.eval env = some (paramInt L 0 .w32 + 63) := by
  unfold isNmNumTerm at ht; split at ht
  · have hp0_pos := F.hseqq_pos; have hp0_le := F.hseqq_le
    have h63 : (paramInt L 0 .w32 + 63) % 2 ^ Width.w32.bits = paramInt L 0 .w32 + 63 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 63) (by omega), h63]
  · cases ht

private theorem eval_isNmTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isNmTerm t = true) :
    t.eval env = some (sz.NM : ℤ) := by
  unfold isNmTerm at ht; split at ht
  · next n1 n2 =>
    simp only [Bool.and_eq_true] at ht
    have hn1 := eval_isNmNumTerm E ht.1
    have hn2 := eval_isNmNumTerm E ht.2
    have hp0_pos := F.hseqq_pos; have hp0_le := F.hseqq_le
    have hstep := sdiv64_nonneg_exact (x := paramInt L 0 .w32 + 63) (by omega) (by omega)
    rw [← F.hNM_eq] at hstep
    simp only [SymTerm.eval, hn1, hn2, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc] at hstep ⊢
    exact hstep
  · cases ht

private theorem eval_isMMinNumTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isMMinNumTerm t = true) :
    t.eval env = some ((paramInt L 0 .w32 + E.nRev * 128 - (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ)) % 2 ^ 32) := by
  unfold isMMinNumTerm at ht; split at ht
  · next nr =>
    have hnr := eval_isNRevTerm E ht
    have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le
    have hp0_pos := F.hseqq_pos; have hp0_le := F.hseqq_le
    have hsk_pos := F.hseqk_pos; have hsk_le := F.hseqk_le
    have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
    have h128 : (E.nRev * 128) % 2 ^ Width.w32.bits = E.nRev * 128 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hadd : (paramInt L 0 .w32 + E.nRev * 128) % 2 ^ Width.w32.bits = paramInt L 0 .w32 + E.nRev * 128 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp0, E.hp16, E.hp972, hnr, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hsh7, h128,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.nRev * 128) (by omega),
      hadd,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32 + E.nRev * 128) (by omega),
      toSigned_w32_eq (Int.natCast_nonneg _) (by omega : (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) < 2 ^ 31),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), sub_zero]
    apply congrArg some
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    rw [hw32, toSigned_w32_emod, Int.emod_emod]
  · cases ht

private theorem eval_isMMinTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isMMinTerm t = true) :
    t.eval env = some E.mMin := by
  unfold isMMinTerm at ht; split at ht
  · next m1 m2 =>
    simp only [Bool.and_eq_true] at ht
    have hm1 := eval_isMMinNumTerm E ht.1
    have hm2 := eval_isMMinNumTerm E ht.2
    have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le
    have hp0_pos := F.hseqq_pos; have hp0_le := F.hseqq_le
    have hsk_pos := F.hseqk_pos; have hsk_le := F.hseqk_le
    have hstep := sdiv64_max0_exact (x := paramInt L 0 .w32 + E.nRev * 128 - (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ))
      (by omega) (by omega)
    rw [← E.hmMin_eq] at hstep
    simp only [SymTerm.eval, hm1, hm2, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc] at hstep ⊢
    exact hstep
  · cases ht

private theorem eval_isEvenPc {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isEvenPc t = true) :
    t.eval env = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 0 then 1 else 0) := by
  unfold isEvenPc at ht; split at ht
  · next nm mm =>
    simp only [Bool.and_eq_true] at ht
    have hnm := eval_isNmTerm E ht.1
    have hmm := eval_isMMinTerm E ht.2
    have hnm_r : 0 ≤ (sz.NM : ℤ) ∧ (sz.NM : ℤ) < 2 ^ 31 := ⟨Int.natCast_nonneg _, by have := E.hNM_le; omega⟩
    have hmm_r := E.hmMin_rng
    have hdiff_mod : ((sz.NM : ℤ) - E.mMin) % 2 ^ Width.w32.bits % 2 = ((sz.NM : ℤ) - E.mMin) % 2 := by
      simp only [Width.bits]; omega
    have hdiff_nn : 0 ≤ ((sz.NM : ℤ) - E.mMin) % 2 ^ Width.w32.bits :=
      Int.emod_nonneg _ (by simp [Width.bits])
    have hdiff_lt : ((sz.NM : ℤ) - E.mMin) % 2 ^ Width.w32.bits < 2 ^ 32 :=
      Int.emod_lt_of_pos _ (by simp [Width.bits])
    simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte, reduceCtorEq,
      toSigned_w32_eq hnm_r.1 hnm_r.2, toSigned_w32_eq hmm_r.1 (by omega),
      bitsOf_w32_and_one hdiff_nn hdiff_lt, hdiff_mod]
    have hmod_m : (((sz.NM : ℤ) - E.mMin) % 2) % 2 ^ Width.w32.bits = ((sz.NM : ℤ) - E.mMin) % 2 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hmod_m]
    by_cases hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0
    · simp [hev]
    · have h1 : ((sz.NM : ℤ) - E.mMin) % 2 = 1 := by omega
      simp [hev, h1]
  · cases ht

private theorem eval_isMStartTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isMStartTerm t = true) :
    t.eval env = some E.mStart := by
  unfold isMStartTerm at ht; split at ht
  · next c m1 m2 =>
    simp only [Bool.and_eq_true] at ht
    have hc := eval_isEvenPc E ht.1.1
    have hm1 := eval_isMMinTerm E ht.1.2
    have hm2 := eval_isMMinTerm E ht.2
    have hmm_r := E.hmMin_rng
    have hadd_m : (E.mMin + 1) % 2 ^ Width.w32.bits = E.mMin + 1 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [E.hmStart_eq]
    by_cases hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0
    · simp only [SymTerm.eval, hc, hm1, hm2, hev, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Fn3.eval, IBin.eval, ITy.read, toSigned_w32_eq hmm_r.1 (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega), hadd_m]
    · simp only [SymTerm.eval, hc, hm1, hm2, hev, ↓reduceIte, zero_ne_one, Option.bind_eq_bind, Option.bind_some,
        Option.map_some, Fn2.eval, Fn3.eval, IBin.eval, ITy.read, toSigned_w32_eq hmm_r.1 (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega), hadd_m]
  · cases ht

private theorem eval_isNmLeMMinPc {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {pc : SymTerm} (hpc_chk : isNmLeMMinPc pc = true)
    (hholds : pc.eval env ≠ some 0) :
    E.mMin < (sz.NM : ℤ) := by
  unfold isNmLeMMinPc at hpc_chk; split at hpc_chk
  · next nm mm =>
    simp only [Bool.and_eq_true] at hpc_chk
    have hnm := eval_isNmTerm E hpc_chk.1
    have hmm := eval_isMMinTerm E hpc_chk.2
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm)).eval env =
        some (if (sz.NM : ℤ) ≤ E.mMin then 0 else 1) := by
      simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, ↓reduceIte,
        toSigned_w32_eq (Int.natCast_nonneg sz.NM) (by have := E.hNM_le; omega),
        toSigned_w32_eq E.hmMin_rng.1 (by have := E.hmMin_rng.2; omega)]
      by_cases hle : (sz.NM : ℤ) ≤ E.mMin <;> simp [hle]
    rw [hev] at hholds
    by_cases hle : (sz.NM : ℤ) ≤ E.mMin
    · simp [hle] at hholds
    · omega
  · cases hpc_chk

private theorem eval_isNmEqMMin1Pc {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {pc : SymTerm} (hpc_chk : isNmEqMMin1Pc pc = true)
    (hholds : pc.eval env ≠ some 0) :
    (sz.NM : ℤ) ≠ E.mMin + 1 := by
  unfold isNmEqMMin1Pc at hpc_chk; split at hpc_chk
  · next nm mm =>
    simp only [Bool.and_eq_true] at hpc_chk
    have hnm := eval_isNmTerm E hpc_chk.1
    have hmm := eval_isMMinTerm E hpc_chk.2
    have hadd_m : (E.mMin + 1) % 2 ^ Width.w32.bits = E.mMin + 1 :=
      Int.emod_eq_of_lt (by have := E.hmMin_rng.1; omega) (by simp [Width.bits]; have := E.hmMin_rng.2; omega)
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) nm
        (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1)))).eval env =
        some (if (sz.NM : ℤ) = E.mMin + 1 then 0 else 1) := by
      simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (Int.natCast_nonneg sz.NM) (by have := E.hNM_le; omega),
        toSigned_w32_eq E.hmMin_rng.1 (by have := E.hmMin_rng.2; omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega), hadd_m,
        toSigned_w32_eq (by have := E.hmMin_rng.1; omega : (0 : ℤ) ≤ E.mMin + 1) (by have := E.hmMin_rng.2; omega)]
      by_cases heq : (sz.NM : ℤ) = E.mMin + 1 <;> simp [heq]
    rw [hev] at hholds
    by_cases heq : (sz.NM : ℤ) = E.mMin + 1
    · simp [heq] at hholds
    · exact heq
  · cases hpc_chk

private theorem eval_isNotWg0Pc {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {pc : SymTerm} (hpc_chk : isNotWg0Pc pc = true)
    (hholds : pc.eval env ≠ some 0) :
    128 ≤ tid := by
  unfold isNotWg0Pc at hpc_chk; split at hpc_chk
  · have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
    have hdiv_m : ((tid : ℤ) / 128) % 2 ^ Width.w32.bits = (tid : ℤ) / 128 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := E.htid_lt; omega)
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0))).eval env =
        some (if (tid : ℤ) / 128 = 0 then 0 else 1) := by
      simp only [SymTerm.eval, E.htid_env, Option.bind_eq_bind, Option.bind_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, ITy.read, ↓reduceIte, reduceCtorEq, hsh7, hdiv_m,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ (tid : ℤ) / 128) (by have := E.htid_lt; omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
      by_cases h0 : (tid : ℤ) / 128 = 0 <;> simp [h0]
    rw [hev] at hholds
    by_cases h0 : (tid : ℤ) / 128 = 0
    · simp [h0] at hholds
    · omega
  · cases hpc_chk

private theorem eval_isTidSub128 {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} (ht : isTidSub128 t = true) :
    t.eval env = some ((tid : ℤ) - 128) := by
  unfold isTidSub128 at ht; split at ht
  · have h429 : toSigned .w32 4294967168 = -128 := by decide
    simp only [SymTerm.eval, E.htid_env, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (Int.natCast_nonneg tid) (by have := E.htid_lt; omega), h429]
    apply congrArg some
    rw [show (tid : ℤ) + -128 = (tid : ℤ) - 128 by ring]
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := E.htid_lt; omega)
  · cases ht

private theorem eval_isTidBias16 {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} (ht : isTidBias16 t = true) :
    t.eval env = some ((tid : ℤ) - 128) := by
  unfold isTidBias16 at ht; split at ht
  · next t1 t2 =>
    simp only [Bool.and_eq_true] at ht
    have h1 := eval_isTidSub128 E hge ht.1
    have h2 := eval_isTidSub128 E hge ht.2
    have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
    have hsh28 : (2 : ℤ) ^ min (Int.toNat 28) Width.w32.bits = 2 ^ 28 := by decide
    have hdiv31 : ((tid : ℤ) - 128) / 2 ^ 31 = 0 := by have := E.htid_lt; omega
    simp only [SymTerm.eval, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ (tid : ℤ) - 128) (by have := E.htid_lt; omega),
      hsh31, hdiv31, Int.zero_emod, hsh28, Int.zero_ediv,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), add_zero]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := E.htid_lt; omega)
  · cases ht

private theorem eval_isSzRowBase {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} (ht : isSzRowBase t = true) :
    t.eval env = some (((tid : ℤ) - 128) / 16) := by
  unfold isSzRowBase at ht; split at ht
  · next tb =>
    have htb := eval_isTidBias16 E hge ht
    have hsh4 : (2 : ℤ) ^ min (Int.toNat 4) Width.w32.bits = 16 := by decide
    simp only [SymTerm.eval, htb, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ (tid : ℤ) - 128) (by have := E.htid_lt; omega), hsh4]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := E.htid_lt; omega)
  · cases ht

private theorem eval_isSzColRaw {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} (ht : isSzColRaw t = true) :
    t.eval env = some ((((tid : ℤ) - 128) % 16) * 8) := by
  unfold isSzColRaw at ht; split at ht
  · next t1 tb =>
    simp only [Bool.and_eq_true] at ht
    have h1 := eval_isTidSub128 E hge ht.1
    have htb := eval_isTidBias16 E hge ht.2
    have ht_lt : (tid : ℤ) - 128 < 256 := by have := E.htid_lt; omega
    have hand_m : (((tid : ℤ) - 128) / 16 * 16) % 2 ^ Width.w32.bits = ((tid : ℤ) - 128) / 16 * 16 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hsub_eq : ((tid : ℤ) - 128) - ((tid : ℤ) - 128) / 16 * 16 = ((tid : ℤ) - 128) % 16 := by omega
    have hsub_m : (((tid : ℤ) - 128) % 16) % 2 ^ Width.w32.bits = ((tid : ℤ) - 128) % 16 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hsh3 : (2 : ℤ) ^ min (Int.toNat 3) Width.w32.bits = 8 := by decide
    simp only [SymTerm.eval, h1, htb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq,
      bitsOf_w32_and_536870896 (by omega : (0 : ℤ) ≤ (tid : ℤ) - 128) ht_lt, hand_m,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ (tid : ℤ) - 128) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((tid : ℤ) - 128) / 16 * 16) (by omega),
      hsub_eq, hsub_m, hsh3]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_isSzColGuardTerm {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} (ht : isSzColGuardTerm t = true) :
    t.eval env = some ((((tid : ℤ) - 128) % 16) * 8) := by
  unfold isSzColGuardTerm at ht; split at ht
  · next c =>
    have hc := eval_isSzColRaw E hge ht
    have hcol_rng : 0 ≤ (((tid : ℤ) - 128) % 16) * 8 ∧ (((tid : ℤ) - 128) % 16) * 8 < 128 := by omega
    simp only [SymTerm.eval, hc, Option.bind_eq_bind, Option.bind_some,
      Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true,
      Int.emod_eq_of_lt hcol_rng.1 (by simp [Width.bits]; omega : (((tid : ℤ) - 128) % 16) * 8 < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hcol_rng.1 (by simp [Width.bits]; omega : (((tid : ℤ) - 128) % 16) * 8 < 2 ^ Width.w64.bits),
      toSigned_w32_eq hcol_rng.1 (by omega)]
  · exact eval_isSzColRaw E hge ht

private theorem eval_isSzRowLim {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isSzRowLim t = true) :
    t.eval env = some ((sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) - E.nRev * 128) := by
  unfold isSzRowLim at ht; split at ht
  · next nr =>
    have hnr := eval_isNRevTerm E ht
    have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le
    have hsk_le := F.hseqk_le; have hNN_eq := F.hNN_eq
    have hsk_ge : E.nRev * 128 < (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) := by omega
    have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
    have h128 : (E.nRev * 128) % 2 ^ Width.w32.bits = E.nRev * 128 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp1096, hnr, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hsh7, h128,
      toSigned_w32_eq (Int.natCast_nonneg _) (by omega : (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) < 2 ^ 31),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.nRev * 128) (by omega)]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_szRowStep {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} {step : ℤ} (ht : szRowStep? t = some step) :
    0 ≤ step ∧ step ≤ 112 ∧ t.eval env = some ((((tid : ℤ) - 128) / 16) + step) := by
  unfold szRowStep? at ht; split at ht
  · next r s =>
    split_ifs at ht with hcond
    injection ht with hs; subst s
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    have hr := eval_isSzRowBase E hge hcond.1
    have hs_rng : 0 ≤ step ∧ step ≤ 112 := by
      rcases hcond.2 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega
    refine ⟨hs_rng.1, hs_rng.2, ?_⟩
    simp only [SymTerm.eval, hr, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((tid : ℤ) - 128) / 16) (by have := E.htid_lt; omega),
      toSigned_w32_eq hs_rng.1 (by omega)]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := E.htid_lt; omega)
  · next r =>
    split_ifs at ht with hcond
    injection ht with hs; subst hs
    have hr := eval_isSzRowBase E hge hcond
    refine ⟨le_refl 0, by omega, ?_⟩
    simpa only [add_zero] using hr

private theorem eval_szAddrRowStep {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) (hge : 128 ≤ tid)
    {t : SymTerm} {step : ℤ} (ht : szAddrRowStep? t = some step) :
    t.eval env = some (E.nRev * 128 + ((tid : ℤ) - 128) / 16 + step) := by
  have eval_base : ∀ nr r, isNRevTerm nr = true → isSzRowBase r = true →
      (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.mulWide { basic := .s, width := .w32 }) nr (.const 128))
        (.app1 (.cvt true .w32 true .w64 .w64) r)).eval env =
      some (E.nRev * 128 + ((tid : ℤ) - 128) / 16) := by
    intro nr r hnr hr
    have hnr_ev := eval_isNRevTerm E hnr
    have hr_ev := eval_isSzRowBase E hge hr
    have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le; have htid_lt := E.htid_lt
    have hmw : (E.nRev * 128) % 2 ^ Width.w32.dbl.bits = E.nRev * 128 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.dbl, Width.bits]; omega)
    have hr32 : (((tid : ℤ) - 128) / 16) % 2 ^ Width.w32.bits = ((tid : ℤ) - 128) / 16 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hr64 : (((tid : ℤ) - 128) / 16) % 2 ^ Width.w64.bits = ((tid : ℤ) - 128) / 16 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hmw64 : toSigned .w64 (E.nRev * 128) = E.nRev * 128 := by
      unfold toSigned; split_ifs with h
      · simp [Width.bits] at h; omega
      · rfl
    have hr_s64 : toSigned .w64 (((tid : ℤ) - 128) / 16) = ((tid : ℤ) - 128) / 16 := by
      unfold toSigned; split_ifs with h
      · simp [Width.bits] at h; omega
      · rfl
    simp only [SymTerm.eval, hnr_ev, hr_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false, and_false,
      toSigned_w32_eq hnr_rng.1 (by omega), toSigned_w32_eq (by omega : (0 : ℤ) ≤ 128) (by omega),
      hmw, hr32, toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((tid : ℤ) - 128) / 16) (by omega),
      hr64, hmw64, hr_s64]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  unfold szAddrRowStep? at ht; split at ht
  · next nr r s =>
    split_ifs at ht with hcond
    injection ht with hs; subst s
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    have hb := eval_base nr r hcond.1.1 hcond.1.2
    have hs_rng : 0 ≤ step ∧ step ≤ 112 := by
      rcases hcond.2 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega
    have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le; have htid_lt := E.htid_lt
    have hb_s64 : toSigned .w64 (E.nRev * 128 + ((tid : ℤ) - 128) / 16) = E.nRev * 128 + ((tid : ℤ) - 128) / 16 := by
      unfold toSigned; split_ifs with h
      · simp [Width.bits] at h; omega
      · rfl
    have hs_s64 : toSigned .w64 step = step := by
      unfold toSigned; split_ifs with h
      · simp [Width.bits] at h; omega
      · rfl
    change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.mulWide { basic := .s, width := .w32 }) nr (.const 128))
        (.app1 (.cvt true .w32 true .w64 .w64) r)).eval env).bind (fun vb =>
      Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb step) = _
    rw [hb]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hb_s64, hs_s64]
    apply congrArg some
    exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · next nr r =>
    split_ifs at ht with hcond
    injection ht with hs; subst hs
    simp only [Bool.and_eq_true] at hcond
    simpa only [add_zero] using eval_base nr r hcond.1 hcond.2
  · cases ht

private theorem eval_isHbSumBH {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isHbSumBH t = true) :
    t.eval env = some ((E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64) % 2 ^ 64) := by
  unfold isHbSumBH at ht; split at ht
  · next bT hT =>
    simp only [Bool.and_eq_true] at ht
    have hb := eval_isBidbTerm E ht.1
    have hh := eval_isBidhTerm E ht.2
    have hb_lt31 : E.b < 2 ^ 31 := by have := E.hb_rng.2; have := F.hB_lt31; omega
    have hh_lt31 : E.h < 2 ^ 31 := by have := E.hh_rng.2; have := F.hH_lt31; omega
    simp only [SymTerm.eval, E.hp96, E.hp88, hb, hh, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt E.hb_rng.1 (by simp [Width.bits]; omega : E.b < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt E.hh_rng.1 (by simp [Width.bits]; omega : E.h < 2 ^ Width.w32.bits),
      toSigned_w32_eq E.hb_rng.1 hb_lt31, toSigned_w32_eq E.hh_rng.1 hh_lt31]
    apply congrArg some
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.emod_emod, Int.emod_emod]
    exact mul_add_mod64_signed (paramInt L 96 .w64) E.b (paramInt L 88 .w64) E.h
  · cases ht

private theorem eval_isHbSumHB {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isHbSumHB t = true) :
    t.eval env = some ((E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64) % 2 ^ 64) := by
  unfold isHbSumHB at ht; split at ht
  · next hT bT =>
    simp only [Bool.and_eq_true] at ht
    have hh := eval_isBidhTerm E ht.1
    have hb := eval_isBidbTerm E ht.2
    have hb_lt31 : E.b < 2 ^ 31 := by have := E.hb_rng.2; have := F.hB_lt31; omega
    have hh_lt31 : E.h < 2 ^ 31 := by have := E.hh_rng.2; have := F.hH_lt31; omega
    simp only [SymTerm.eval, E.hp88, E.hp96, hh, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt E.hb_rng.1 (by simp [Width.bits]; omega : E.b < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt E.hh_rng.1 (by simp [Width.bits]; omega : E.h < 2 ^ Width.w32.bits),
      toSigned_w32_eq E.hb_rng.1 hb_lt31, toSigned_w32_eq E.hh_rng.1 hh_lt31]
    apply congrArg some
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.emod_emod, Int.emod_emod, mul_add_mod64_signed (paramInt L 88 .w64) E.h (paramInt L 96 .w64) E.b, add_comm]
  · cases ht

private theorem eval_isSemHB {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isSemHB t = true) :
    t.eval env = some ((sz.Hk : ℤ) * (sz.B : ℤ)) := by
  unfold isSemHB at ht; split at ht
  · simp only [SymTerm.eval, E.hp8, E.hp992, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (Int.natCast_nonneg sz.Hk) F.hH_lt31,
      toSigned_w32_eq (Int.natCast_nonneg sz.B) F.hB_lt31]
    apply congrArg some
    exact Int.emod_eq_of_lt (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (by simp [Width.bits]; have := E.hHB_lt31; omega)
  · cases ht

private theorem eval_isSemBase {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz F env cx tid) {t : SymTerm} (ht : isSemBase t = true) :
    t.eval env = some ((E.h + (sz.Hk : ℤ) * E.b) % 2 ^ 64) := by
  unfold isSemBase at ht; split at ht
  · next hT bT =>
    simp only [Bool.and_eq_true] at ht
    have hh := eval_isBidhTerm E ht.1
    have hb := eval_isBidbTerm E ht.2
    have hb_lt31 : E.b < 2 ^ 31 := by have := E.hb_rng.2; have := F.hB_lt31; omega
    have hh_lt31 : E.h < 2 ^ 31 := by have := E.hh_rng.2; have := F.hH_lt31; omega
    have hmul_nn : 0 ≤ (sz.Hk : ℤ) * E.b := mul_nonneg (Int.natCast_nonneg _) E.hb_rng.1
    have hmul_lt31 : (sz.Hk : ℤ) * E.b < 2 ^ 31 := by
      have h1 : (sz.Hk : ℤ) * E.b ≤ (sz.Hk : ℤ) * (sz.B : ℤ) :=
        mul_le_mul_of_nonneg_left (le_of_lt E.hb_rng.2) (Int.natCast_nonneg _)
      have := E.hHB_lt31; omega
    have hmul_m : ((sz.Hk : ℤ) * E.b) % 2 ^ Width.w32.bits = (sz.Hk : ℤ) * E.b :=
      Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp8, hh, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt E.hh_rng.1 (by simp [Width.bits]; omega : E.h < 2 ^ Width.w32.bits),
      toSigned_w32_eq E.hh_rng.1 hh_lt31,
      toSigned_w32_eq (Int.natCast_nonneg sz.Hk) F.hH_lt31,
      toSigned_w32_eq E.hb_rng.1 hb_lt31,
      hmul_m, toSigned_w32_eq hmul_nn hmul_lt31]
    apply congrArg some
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod,
      Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · cases ht

/-! ## 5. Store & Loop Validity Helpers -/

private theorem dq_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {h b baseLin : ℤ}
    (hh : 0 ≤ h ∧ h < (sz₀.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192)
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L 64 .w64 + (b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j < 4096, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 4096 := by exact_mod_cast hj
  refine Or.inr (Or.inl ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩)
  have F' := extract_pre_facts hC hT hdescs hpre'
  have hobp' := (hpre_all sz' s' i' hpre').2
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by have h1 := F'.hp8_eq; have h2 := F₀.hp8_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hbc0 := outputBufferCell_dq_accum F'
    (lin := baseLin) (h := h) (b := b)
    ⟨hbase.1, by omega⟩ ⟨hh.1, by omega⟩ ⟨hb.1, by omega⟩
  have hmem0 := outputBufferCell_inMem hobp' hbc0
  have hw4 : Width.w32.bytes = 4 := rfl
  rw [hw4] at hmem0 ⊢
  set pBase : ℤ := paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
      b * signedBits .w64 (paramInt L 96 .w64) + baseLin) * 4
  have hpZ_eq : pZ = pBase := by
    rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) h b baseLin]
    exact Int.emod_eq_of_lt hmem0.1 (by omega)
  have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
      paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
        b * signedBits .w64 (paramInt L 96 .w64) + (baseLin + (j : ℤ))) * 4 := by
    rw [hpZ_eq]; push_cast
    rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
  rw [haddr_eq]
  exact outputBufferCell_dq_accum F'
    (lin := baseLin + (j : ℤ)) (h := h) (b := b)
    ⟨by omega, by omega⟩ ⟨hh.1, by omega⟩ ⟨hb.1, by omega⟩

private theorem dq_sem_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {idx : ℤ} (hidx : 0 ≤ idx ∧ idx < (sz₀.NM : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ))
    {pZ : ℤ} (hpZ : pZ = (paramInt L 1000 .w64 + idx * 4) % 2 ^ 64) :
    ∀ j < 1, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
  refine Or.inr (Or.inl ⟨rfl, fun sz' s' i' hpre' => Or.inl ?_⟩)
  have F' := extract_pre_facts hC hT hdescs hpre'
  have hvm' := (hpre_all sz' s' i' hpre').1
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by have h1 := F'.hp8_eq; have h2 := F₀.hp8_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hidx_nat : idx.toNat < sz'.NM * sz'.B * sz'.Hk := by
    rw [hNM_eq, hB_eq, hHk_eq]
    have h1 : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
    exact_mod_cast (h1.symm ▸ hidx.2)
  have hoc := outputCell_dq_sem (M₀ := M₀) F' hidx_nat
  have hmem := outputCell_inMem hvm' hoc
  have hw4 : Width.w32.bytes = 4 := rfl; rw [hw4] at hmem
  have hidx_eq : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
  rw [hidx_eq] at hoc hmem
  rw [hpZ, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
  exact hoc

private theorem sz_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (isV : Bool)
    {b h row col : ℤ}
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hh : 0 ≤ h ∧ h < (sz₀.Hk : ℤ))
    (hrow : 0 ≤ row ∧ row < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ))
    (hcol : 0 ≤ col ∧ col % 8 = 0 ∧ col < (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)))
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L (if isV then 1136 else 1088) .w64 +
      (paramInt L (if isV then 1168 else 1120) .w64 * h + col +
       paramInt L (if isV then 1176 else 1128) .w64 * b +
       row * paramInt L (if isV then 1160 else 1112) .w64) * 2) % 2 ^ 64) :
    ∀ j : Nat, j < 2 → AllowedWrite L M₀ (pZ.toNat + j * Width.w64.bytes) .w64 := by
  intro j hj
  refine Or.inr (Or.inr ⟨rfl, fun sz' s' i' hpre' k hk => ?_⟩)
  have F' := extract_pre_facts hC hT hdescs hpre'
  have hvm' := (hpre_all sz' s' i' hpre').1
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by have h1 := F'.hp8_eq; have h2 := F₀.hp8_eq; omega
  have hsk_eq : sz'.seqlen_k ⟨0, F'.hB_pos⟩ = sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ := by
    have h1 := F'.hp16_eq; have h2 := F₀.hp16_eq; omega
  have hb_nat : b.toNat < sz'.B := by omega
  have hh_nat : h.toNat < sz'.Hk := by omega
  have hrow_nat : row.toNat < sz'.seqlen_k ⟨b.toNat, hb_nat⟩ := by
    have := F'.hseqk_eq ⟨b.toNat, hb_nat⟩; omega
  cases isV with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcol hpZ
    have hD_eq : sz'.D = sz₀.D := by have h1 := F'.hp1100_eq; have h2 := F₀.hp1100_eq; omega
    have hD_mod8 := F'.hD_mod8
    have hcol_z : (col.toNat : ℤ) = col := Int.toNat_of_nonneg hcol.1
    have hcol0 : col.toNat < sz'.D := by omega
    have hcol_jk : col.toNat + 4 * j + k < sz'.D := by
      clear hpZ
      have hcm : col.toNat % 8 = 0 := by omega
      have h1 := Nat.div_add_mod col.toNat 8
      have h2 := Nat.div_add_mod sz'.D 8
      omega
    obtain ⟨m, s0, s1, s2, htf, _, hmbase, hs0, hs1, hs2⟩ := F'.htmdK
    have hoc0 := outputCell_dK (M₀ := M₀) F' htf hb_nat hrow_nat hh_nat hcol0
    have hmem0 := outputCell_inMem hvm' hoc0
    have hoc_jk := outputCell_dK (M₀ := M₀) F' htf hb_nat hrow_nat hh_nat hcol_jk
    have hb_z : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
    have hh_z : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.1
    have hrow_z : (row.toNat : ℤ) = row := Int.toNat_of_nonneg hrow.1
    rw [hb_z, hh_z, hrow_z, hcol_z, hmbase, hs0, hs1, hs2] at hoc0 hmem0
    have hw2 : Width.w16.bytes = 2 := rfl; rw [hw2] at hmem0
    have hpZ_eq : pZ = paramInt L 1088 .w64 +
        (b * signedBits .w64 (paramInt L 1128 .w64) + row * signedBits .w64 (paramInt L 1112 .w64) +
         h * signedBits .w64 (paramInt L 1120 .w64) + col) * 2 := by
      rw [hpZ, ← mod64_signed64_stride3_local (paramInt L 1088 .w64) (paramInt L 1112 .w64)
        (paramInt L 1120 .w64) (paramInt L 1128 .w64) row h b col]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have hw8 : Width.w64.bytes = 8 := rfl
    have haddr_eq : ((pZ.toNat + j * Width.w64.bytes + 2 * k : Nat) : ℤ) =
        (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
          (h.toNat : ℤ) * ((s1 : ℤ) / 2) + ((col.toNat + 4 * j + k : Nat) : ℤ)) * 2 := by
      rw [hw8, hpZ_eq, hmbase, hs0, hs1, hs2, hb_z, hh_z, hrow_z]
      push_cast; rw [Int.toNat_of_nonneg hmem0.1, hcol_z]; ring
    rw [haddr_eq]; exact hoc_jk
  | true =>
    simp only [↓reduceIte] at hcol hpZ
    have hDv_eq : sz'.Dv = sz₀.Dv := by have h1 := F'.hp1148_eq; have h2 := F₀.hp1148_eq; omega
    have hDv_mod8 := F'.hDv_mod8
    have hcol_z : (col.toNat : ℤ) = col := Int.toNat_of_nonneg hcol.1
    have hcol0 : col.toNat < sz'.Dv := by omega
    have hcol_jk : col.toNat + 4 * j + k < sz'.Dv := by
      clear hpZ
      have hcm : col.toNat % 8 = 0 := by omega
      have h1 := Nat.div_add_mod col.toNat 8
      have h2 := Nat.div_add_mod sz'.Dv 8
      omega
    obtain ⟨m, s0, s1, s2, htf, _, hmbase, hs0, hs1, hs2⟩ := F'.htmdV
    have hoc0 := outputCell_dV (M₀ := M₀) F' htf hb_nat hrow_nat hh_nat hcol0
    have hmem0 := outputCell_inMem hvm' hoc0
    have hoc_jk := outputCell_dV (M₀ := M₀) F' htf hb_nat hrow_nat hh_nat hcol_jk
    have hb_z : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
    have hh_z : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.1
    have hrow_z : (row.toNat : ℤ) = row := Int.toNat_of_nonneg hrow.1
    rw [hb_z, hh_z, hrow_z, hcol_z, hmbase, hs0, hs1, hs2] at hoc0 hmem0
    have hw2 : Width.w16.bytes = 2 := rfl; rw [hw2] at hmem0
    have hpZ_eq : pZ = paramInt L 1136 .w64 +
        (b * signedBits .w64 (paramInt L 1176 .w64) + row * signedBits .w64 (paramInt L 1160 .w64) +
         h * signedBits .w64 (paramInt L 1168 .w64) + col) * 2 := by
      rw [hpZ, ← mod64_signed64_stride3_local (paramInt L 1136 .w64) (paramInt L 1160 .w64)
        (paramInt L 1168 .w64) (paramInt L 1176 .w64) row h b col]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have hw8 : Width.w64.bytes = 8 := rfl
    have haddr_eq : ((pZ.toNat + j * Width.w64.bytes + 2 * k : Nat) : ℤ) =
        (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
          (h.toNat : ℤ) * ((s1 : ℤ) / 2) + ((col.toNat + 4 * j + k : Nat) : ℤ)) * 2 := by
      rw [hw8, hpZ_eq, hmbase, hs0, hs1, hs2, hb_z, hh_z, hrow_z]
      push_cast; rw [Int.toNat_of_nonneg hmem0.1, hcol_z]; ring
    rw [haddr_eq]; exact hoc_jk

private theorem eval_sz_addr_and_guard {L : Launch 𝕜} {sz₀ : Sizes} {F₀ : ConcretePreFacts L sz₀}
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz₀ F₀ env cx tid) (hge : 128 ≤ tid)
    (isV : Bool) {pc0 addr : SymTerm}
    (hchk : checkSzGuardAndAddr isV pc0 addr = true)
    (hpc0 : pc0.eval env ≠ some 0) :
    ∃ step : ℤ,
      0 ≤ step ∧ step ≤ 112 ∧
      (((tid : ℤ) - 128) % 16) * 8 < (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) ∧
      E.nRev * 128 + ((tid : ℤ) - 128) / 16 + step < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) ∧
      addr.eval env = some ((paramInt L (if isV then 1136 else 1088) .w64 +
        (paramInt L (if isV then 1168 else 1120) .w64 * E.h + (((tid : ℤ) - 128) % 16) * 8 +
         paramInt L (if isV then 1176 else 1128) .w64 * E.b +
         (E.nRev * 128 + ((tid : ℤ) - 128) / 16 + step) * paramInt L (if isV then 1160 else 1112) .w64) * 2) % 2 ^ 64) := by
  unfold checkSzGuardAndAddr at hchk
  split at hchk
  · next colG dOff rowG lim pOff shOff hT colA sbOff bT rowA srOff =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdOff, hpOff⟩, hsrOff⟩, hshOff⟩, hsbOff⟩, hcolG⟩, hcolA⟩, hlim⟩, hhT⟩, hbT⟩, hsteps⟩ := hchk
    cases hsg : szRowStep? rowG with
    | none => rw [hsg] at hsteps; cases hsteps
    | some sg =>
      cases hsa : szAddrRowStep? rowA with
      | none => rw [hsg, hsa] at hsteps; cases hsteps
      | some sa =>
        rw [hsg, hsa] at hsteps
        have hs_eq : sg = sa := by simpa using hsteps
        subst hs_eq
        obtain ⟨hsg0, hsg112, hrowG_ev⟩ := eval_szRowStep E hge hsg
        have hrowA_ev := eval_szAddrRowStep E hge hsa
        have hcolG_ev := eval_isSzColGuardTerm E hge hcolG
        have hcolA_ev := eval_isSzColRaw E hge hcolA
        have hlim_ev := eval_isSzRowLim E hlim
        have hh_ev := eval_isBidhTerm E hhT
        have hb_ev := eval_isBidbTerm E hbT
        have hdim_ev : env (.param dOff .w32) = some (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) := by
          subst hdOff; cases isV <;> simp [E.hp1100, E.hp1148]
        have hdim_lt31 : (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) < 2 ^ 31 := by
          cases isV <;> simp <;> have := F₀.hD_le <;> have := F₀.hDv_le <;> omega
        have hdim_nn : 0 ≤ (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) := by
          cases isV <;> simp
        set colV : ℤ := (((tid : ℤ) - 128) % 16) * 8
        set rowG_v : ℤ := ((tid : ℤ) - 128) / 16 + sg
        set lim_v : ℤ := (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - E.nRev * 128
        have htid_lt := E.htid_lt; have hnr_rng := E.hnRev_rng; have hNN_le := E.hNN_le
        have hsk_le := F₀.hseqk_le; have hNN_eq := F₀.hNN_eq
        have hlim_pos : 0 < lim_v := by omega
        have hpc0_ev : (SymTerm.app1 .pnot (.app2 (.pbin .or)
            (.app2 (.setp .ge { basic := .s, width := .w32 }) colG (.var (.param dOff .w32)))
            (.app2 (.setp .ge { basic := .s, width := .w32 }) rowG lim))).eval env =
            some (if (decide (colV ≥ (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ))) ||
                      decide (rowG_v ≥ lim_v)) then 0 else 1) := by
          simp only [SymTerm.eval, hcolG_ev, hdim_ev, hrowG_ev, hlim_ev,
            Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, ↓reduceIte,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ colV) (by omega),
            toSigned_w32_eq hdim_nn hdim_lt31,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ rowG_v) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ lim_v) (by omega)]
          by_cases hc : colV ≥ (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) <;>
          by_cases hr : rowG_v ≥ lim_v <;> simp [hc, hr]
        rw [hpc0_ev] at hpc0
        have hcol_lt : colV < (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) := by
          by_contra hge_c; have hc : colV ≥ (if isV then (sz₀.Dv : ℤ) else (sz₀.D : ℤ)) := by omega
          simp [hc] at hpc0
        have hrow_lt : rowG_v < lim_v := by
          by_contra hge_r; have hr : rowG_v ≥ lim_v := by omega
          simp [hr] at hpc0
        have hp_ev : env (.param pOff .w64) = some (paramInt L (if isV then 1136 else 1088) .w64) := by
          subst hpOff; cases isV <;> simp [E.hp1088, E.hp1136]
        have hsr_ev : env (.param srOff .w64) = some (paramInt L (if isV then 1160 else 1112) .w64) := by
          subst hsrOff; cases isV <;> simp [E.hp1112, E.hp1160]
        have hsh_ev : env (.param shOff .w64) = some (paramInt L (if isV then 1168 else 1120) .w64) := by
          subst hshOff; cases isV <;> simp [E.hp1120, E.hp1168]
        have hsb_ev : env (.param sbOff .w64) = some (paramInt L (if isV then 1176 else 1128) .w64) := by
          subst hsbOff; cases isV <;> simp [E.hp1128, E.hp1176]
        refine ⟨sg, hsg0, hsg112, hcol_lt, by omega, ?_⟩
        have hb_lt31 : E.b < 2 ^ 31 := by have := E.hb_rng.2; have := F₀.hB_lt31; omega
        have hh_lt31 : E.h < 2 ^ 31 := by have := E.hh_rng.2; have := F₀.hH_lt31; omega
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hsh1 : (2 : ℤ) ^ min (Int.toNat 1) Width.w64.bits = 2 := by decide
        simp only [SymTerm.eval, hp_ev, hsh_ev, hsb_ev, hsr_ev, hh_ev, hcolA_ev, hb_ev, hrowA_ev,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          Int.emod_eq_of_lt E.hh_rng.1 (by simp [Width.bits]; omega : E.h < 2 ^ Width.w32.bits),
          Int.emod_eq_of_lt E.hb_rng.1 (by simp [Width.bits]; omega : E.b < 2 ^ Width.w32.bits),
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ colV) (by simp [Width.bits]; omega : colV < 2 ^ Width.w32.bits),
          toSigned_w32_eq E.hh_rng.1 hh_lt31, toSigned_w32_eq E.hb_rng.1 hb_lt31,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ colV) (by omega), hw64, hsh1]
        apply congrArg some
        simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]
  · cases hchk

private theorem valid_top_op {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (hcta_tmaps : Lcta.tmaps = L.tmaps)
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz₀ F₀ env cx tid)
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  unfold checkTopOp at hchk_op
  split at hchk_op
  · -- Producer TMA loads
    intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · -- Epilogue 4D TMA store to `dK` (`1216`)
    next s pc cs g4 =>
    have hcs4 : cs.length = 4 := by simpa using hchk_op
    intro _
    refine ⟨1216, rfl, fun xs hxs _ mK hmK _ _ => ?_⟩
    rw [hcta_tmaps] at hmK; change L.tmaps 1216 = some mK at hmK
    obtain ⟨m0, s0, s1, s2, htf0, hbox0, _, _, _, _⟩ := F₀.htmdK
    have hmeq : mK = m0 := Option.some.inj (hmK.symm.trans htf0.htmap)
    subst mK
    refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
    have hxs4 : xs.length = 4 := by omega
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs4
    have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox0 hpl
    have hbase16 : m0.base % 16 = 0 := hBase16 1216 m0 htf0.htmap
    have ha_even : a % m0.elem.bytes = 0 := by
      rw [htf0.helem]; change a % 2 = 0
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      exact tma4_addr_even m0.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
    refine ⟨Or.inl ⟨htf0.helem, fun sz' s' i' hpre' => ?_⟩, ha_even⟩
    have F' := extract_pre_facts hC hT hdescs hpre'
    obtain ⟨m', s0', s1', s2', htf', _, _, _, _, _⟩ := F'.htmdK
    have hmeq' : m' = m0 := Option.some.inj (htf'.htmap.symm.trans htf0.htmap)
    subst m'
    have hdeq : [sz'.D, sz'.seqlen_k ⟨0, F'.hB_pos⟩, sz'.Hk, sz'.B] =
        [sz₀.D, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf'.hdims.symm.trans htf0.hdims
    have hseq : [s0', s1', s2'] = [s0, s1, s2] := htf'.hstr.symm.trans htf0.hstr
    simp only [List.cons.injEq, and_true] at hdeq hseq
    obtain ⟨hd_eq, hsk_eq, hhk_eq, hb_eq⟩ := hdeq
    obtain ⟨hs0e, hs1e, hs2e⟩ := hseq
    subst s0' s1' s2'
    set c0 := (x0 + ((idx % 64 : Nat) : ℤ)).toNat
    set c1 := (x1 + ((idx / 64 % 128 : Nat) : ℤ)).toNat
    set c2 := (x2 + ((idx / 64 / 128 % 1 : Nat) : ℤ)).toNat
    set c3 := (x3 + ((idx / 64 / 128 / 1 % 1 : Nat) : ℤ)).toNat
    have hc0 : c0 < sz'.D := by omega
    have hc3 : c3 < sz'.B := by omega
    have hc2 : c2 < sz'.Hk := by omega
    have hc1 : c1 < sz'.seqlen_k ⟨c3, hc3⟩ := by have := F'.hseqk_eq ⟨c3, hc3⟩; omega
    have hoc := outputCell_dK (M₀ := M₀) F' htf' hc3 hc1 hc2 hc0
    have ha_eq : (a : ℤ) = (m0.base : ℤ) + ((c3 : ℤ) * ((s2 : ℤ) / 2) +
        (c1 : ℤ) * ((s0 : ℤ) / 2) + (c2 : ℤ) * ((s1 : ℤ) / 2) + (c0 : ℤ)) * 2 := by
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      change ((m0.base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2) : Nat) : ℤ) = _
      push_cast
      have h0m : (s0 : ℤ) / 2 * 2 = (s0 : ℤ) := by have := htf0.hs0m; omega
      have h1m : (s1 : ℤ) / 2 * 2 = (s1 : ℤ) := by have := htf0.hs1m; omega
      have h2m : (s2 : ℤ) / 2 * 2 = (s2 : ℤ) := by have := htf0.hs2m; omega
      nlinarith only [h0m, h1m, h2m]
    rw [ha_eq]; exact hoc
  · -- Epilogue 4D TMA store to `dV` (`1408`)
    next s pc cs g4 =>
    have hcs4 : cs.length = 4 := by simpa using hchk_op
    intro _
    refine ⟨1408, rfl, fun xs hxs _ mV hmV _ _ => ?_⟩
    rw [hcta_tmaps] at hmV; change L.tmaps 1408 = some mV at hmV
    obtain ⟨m0, s0, s1, s2, htf0, hbox0, _, _, _, _⟩ := F₀.htmdV
    have hmeq : mV = m0 := Option.some.inj (hmV.symm.trans htf0.htmap)
    subst mV
    refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
    have hxs4 : xs.length = 4 := by omega
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs4
    have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox0 hpl
    have hbase16 : m0.base % 16 = 0 := hBase16 1408 m0 htf0.htmap
    have ha_even : a % m0.elem.bytes = 0 := by
      rw [htf0.helem]; change a % 2 = 0
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      exact tma4_addr_even m0.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
    refine ⟨Or.inl ⟨htf0.helem, fun sz' s' i' hpre' => ?_⟩, ha_even⟩
    have F' := extract_pre_facts hC hT hdescs hpre'
    obtain ⟨m', s0', s1', s2', htf', _, _, _, _, _⟩ := F'.htmdV
    have hmeq' : m' = m0 := Option.some.inj (htf'.htmap.symm.trans htf0.htmap)
    subst m'
    have hdeq : [sz'.Dv, sz'.seqlen_k ⟨0, F'.hB_pos⟩, sz'.Hk, sz'.B] =
        [sz₀.Dv, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf'.hdims.symm.trans htf0.hdims
    have hseq : [s0', s1', s2'] = [s0, s1, s2] := htf'.hstr.symm.trans htf0.hstr
    simp only [List.cons.injEq, and_true] at hdeq hseq
    obtain ⟨hdv_eq, hsk_eq, hhk_eq, hb_eq⟩ := hdeq
    obtain ⟨hs0e, hs1e, hs2e⟩ := hseq
    subst s0' s1' s2'
    set c0 := (x0 + ((idx % 64 : Nat) : ℤ)).toNat
    set c1 := (x1 + ((idx / 64 % 128 : Nat) : ℤ)).toNat
    set c2 := (x2 + ((idx / 64 / 128 % 1 : Nat) : ℤ)).toNat
    set c3 := (x3 + ((idx / 64 / 128 / 1 % 1 : Nat) : ℤ)).toNat
    have hc0 : c0 < sz'.Dv := by omega
    have hc3 : c3 < sz'.B := by omega
    have hc2 : c2 < sz'.Hk := by omega
    have hc1 : c1 < sz'.seqlen_k ⟨c3, hc3⟩ := by have := F'.hseqk_eq ⟨c3, hc3⟩; omega
    have hoc := outputCell_dV (M₀ := M₀) F' htf' hc3 hc1 hc2 hc0
    have ha_eq : (a : ℤ) = (m0.base : ℤ) + ((c3 : ℤ) * ((s2 : ℤ) / 2) +
        (c1 : ℤ) * ((s0 : ℤ) / 2) + (c2 : ℤ) * ((s1 : ℤ) / 2) + (c0 : ℤ)) * 2 := by
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      change ((m0.base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2) : Nat) : ℤ) = _
      push_cast
      have h0m : (s0 : ℤ) / 2 * 2 = (s0 : ℤ) := by have := htf0.hs0m; omega
      have h1m : (s1 : ℤ) / 2 * 2 = (s1 : ℤ) := by have := htf0.hs1m; omega
      have h2m : (s2 : ℤ) / 2 * 2 = (s2 : ℤ) := by have := htf0.hs2m; omega
      nlinarith only [h0m, h1m, h2m]
    rw [ha_eq]; exact hoc
  · -- Pre-loop odd-tile `bulkReduce` to `dQaccum` (`2211`, `2225`)
    next s pc0 pc1 pc2 pc3 pcTail addr =>
    simp only [Bool.and_eq_true] at hchk_op
    obtain ⟨hpc2_chk, haddr_chk⟩ := hchk_op
    intro hpc
    have hmMin_lt : E.mMin < (sz₀.NM : ℤ) :=
      eval_isNmLeMMinPc E hpc2_chk (hpc pc2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    unfold isPreDqAddr at haddr_chk; split at haddr_chk
    · next hb idxT =>
      simp only [Bool.and_eq_true] at haddr_chk
      have hhb_ev := eval_isHbSumBH E haddr_chk.1
      have hidx_cases : ∃ δ : ℤ, (δ = 0 ∨ δ = 4096) ∧ idxT.eval env = some (E.mMin * 8192 + δ) := by
        have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
        have hidx_chk := haddr_chk.2
        unfold isPreDqIdx at hidx_chk; split at hidx_chk
        · next mm =>
          have hmm := eval_isMMinTerm E hidx_chk
          refine ⟨0, Or.inl rfl, ?_⟩
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Fn2.eval, hsh13, add_zero]
          apply congrArg some
          exact Int.emod_eq_of_lt (by have := E.hmMin_rng.1; omega)
            (by simp [Width.bits]; have := E.hNM_le; omega)
        · next mm =>
          have hmm := eval_isMMinTerm E hidx_chk
          have hm8 : (E.mMin * 8192) % 2 ^ Width.w32.bits = E.mMin * 8192 :=
            Int.emod_eq_of_lt (by have := E.hmMin_rng.1; omega) (by simp [Width.bits]; have := E.hNM_le; omega)
          refine ⟨4096, Or.inr rfl, ?_⟩
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hsh13, hm8,
            toSigned_w32_eq (by have := E.hmMin_rng.1; omega : (0 : ℤ) ≤ E.mMin * 8192) (by have := E.hNM_le; omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4096) (by omega)]
          apply congrArg some
          exact Int.emod_eq_of_lt (by have := E.hmMin_rng.1; omega) (by simp [Width.bits]; have := E.hNM_le; omega)
        · cases hidx_chk
      obtain ⟨δ, hδ, hidx_ev⟩ := hidx_cases
      set baseLin : ℤ := E.mMin * 8192 + δ
      have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by
        have := E.hmMin_rng.1; rcases hδ with rfl | rfl <;> omega
      have hbase_lt31 : baseLin < 2 ^ 31 := by have := E.hNM_le; omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                hb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
        have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 64 .w64) (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64)
          baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
        simp only [SymTerm.eval, E.hp64, hhb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
        E.hh_rng E.hb_rng hbase_rng rfl⟩
    · cases haddr_chk
  · -- Pre-loop odd-tile `red.global.add.s32` to `dq_semaphore` (`2239`)
    next s pc0 pc1 pc2 pc3 pcTail addr =>
    simp only [Bool.and_eq_true] at hchk_op
    obtain ⟨hpc2_chk, haddr_chk⟩ := hchk_op
    intro hpc
    have hmMin_lt : E.mMin < (sz₀.NM : ℤ) :=
      eval_isNmLeMMinPc E hpc2_chk (hpc pc2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    unfold isPreSemAddr at haddr_chk; split at haddr_chk
    · next sb hbm mm =>
      simp only [Bool.and_eq_true] at haddr_chk
      have hsb_ev := eval_isSemBase E haddr_chk.1.1
      have hhbm_ev := eval_isSemHB E haddr_chk.1.2
      have hmm_ev := eval_isMMinTerm E haddr_chk.2
      have hsem_rng := sem_idx_lt E.hh_rng E.hb_rng ⟨E.hmMin_rng.1, hmMin_lt⟩
      set offM : ℤ := ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * E.mMin
      have hoffM_nn : 0 ≤ offM := mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) E.hmMin_rng.1
      have hoffM_lt31 : offM < 2 ^ 31 := by
        have := E.hNMBH_le; have hHB_pos : 0 < (sz₀.Hk : ℤ) * (sz₀.B : ℤ) :=
          mul_pos (by exact_mod_cast F₀.hHk_pos) (by exact_mod_cast F₀.hB_pos)
        nlinarith only [hmMin_lt, this, hHB_pos]
      have hmul_m : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp [Width.bits]; omega)
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 1000 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                sb
                (.app1 (.cvt true .w32 true .w64 .w64)
                  (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mm)))
              (.const 2))).eval env =
          some ((paramInt L 1000 .w64 + (E.h + (sz₀.Hk : ℤ) * E.b + offM) * 4) % 2 ^ 64) := by
        set offT := SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mm
        have hoffT_ev : offT.eval env = some offM := by
          simp only [offT, SymTerm.eval, hhbm_ev, hmm_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (mul_nonneg (Int.natCast_nonneg sz₀.Hk) (Int.natCast_nonneg sz₀.B)) E.hHB_lt31,
            toSigned_w32_eq E.hmMin_rng.1 (by have := E.hmMin_rng.2; omega)]
          exact congrArg some hmul_m
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (E.h + (sz₀.Hk : ℤ) * E.b) offM
          F₀.hp1000_rng ⟨hoffM_nn, hoffM_lt31⟩
        simp only [SymTerm.eval, E.hp1000, hsb_ev, hoffT_ev,
          Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hmul_m, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hT hdescs hpre_all hpre₀ F₀ hsem_rng rfl⟩
    · cases haddr_chk
  · -- Causal `store_zero` `stv.global.b64` writes to `dK` (`1390..1469`) and `dV` (`1480..1543`)
    next s pc0 pc1 pc2 pc3 addr =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk_op
    obtain ⟨hpc3_chk, hsz_or⟩ := hchk_op
    intro hpc
    have hge128 : 128 ≤ tid :=
      eval_isNotWg0Pc E hpc3_chk (hpc pc3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    have hpc0 : pc0.eval env ≠ some 0 := hpc pc0 (List.Mem.head _)
    rcases hsz_or with hszK | hszV
    · obtain ⟨step, hstep0, _, hcol_lt, hrow_lt, haddr_ev⟩ :=
        eval_sz_addr_and_guard E hge128 false hszK hpc0
      refine ⟨by decide, _, haddr_ev, sz_store_valid hC hT hdescs hpre_all hpre₀ F₀ false
        E.hb_rng E.hh_rng ⟨by have := E.hnRev_rng.1; omega, hrow_lt⟩ ⟨by omega, by omega, hcol_lt⟩ rfl⟩
    · obtain ⟨step, hstep0, _, hcol_lt, hrow_lt, haddr_ev⟩ :=
        eval_sz_addr_and_guard E hge128 true hszV hpc0
      refine ⟨by decide, _, haddr_ev, sz_store_valid hC hT hdescs hpre_all hpre₀ F₀ true
        E.hb_rng E.hh_rng ⟨by have := E.hnRev_rng.1; omega, hrow_lt⟩ ⟨by omega, by omega, hcol_lt⟩ rfl⟩
  · cases hchk_op

private theorem valid_l2250 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx tid : Nat}
    (E : LptEnvFacts L sz₀ F₀ env cx tid)
    {vc : SymLoopVCExt} (hvc : checkL2250 vc = true) :
    vc.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc0, epc1, epcTail, er, inv1, inv2, br, cond, bOps, rfl,
    hepc0_chk, hepc1_chk, hinv1, hinv2_chk, he6301, he6302_chk, hb6301, ⟨mbB, hb6302, hmbB_chk⟩,
    hcond_chk, hbOps_chk⟩ := checkL2250_elim hvc
  subst hinv1
  unfold SymLoopVCExt.Valid
  intro hepc
  have hne1 : (sz₀.NM : ℤ) ≠ E.mMin + 1 := eval_isNmEqMMin1Pc E hepc0_chk (hepc epc0 (List.Mem.head _))
  have hltM : E.mMin < (sz₀.NM : ℤ) := eval_isNmLeMMinPc E hepc1_chk (hepc epc1 (List.Mem.tail _ (List.Mem.head _)))
  have hge2 : E.mMin + 2 ≤ (sz₀.NM : ℤ) := by omega
  have hmStart_even : ((sz₀.NM : ℤ) - E.mStart) % 2 = 0 := by rw [E.hmStart_eq]; split_ifs <;> omega
  have hmStart_nn : 0 ≤ E.mStart := by rw [E.hmStart_eq]; have := E.hmMin_rng.1; split_ifs <;> omega
  have hInv0 : E.mStart + 2 * (0 : ℤ) + 1 < (sz₀.NM : ℤ) := by
    rw [E.hmStart_eq]; split_ifs <;> omega
  have lookup2 : ∀ τ i tInv,
      ([((3, 6301), dqOffInvTerm), ((3, 6302), inv2)] : List (RegKey × SymTerm)).lookup (tyCode τ, i) = some tInv →
      (τ = .bits .w32 ∧ i = 6301 ∧ tInv = dqOffInvTerm) ∨
      (τ = .bits .w32 ∧ i = 6302 ∧ tInv = inv2) := by
    intro τ i tInv hlu
    have hτ3 : ∀ hc : tyCode τ = 3, τ = .bits .w32 := fun hc => by
      cases τ with
      | pred => simp [tyCode] at hc
      | bits w => cases w <;> simp [tyCode] at hc ⊢
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6301)) = true
    · rw [h1] at hlu
      have h1' : tyCode τ = 3 ∧ i = 6301 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ3 h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · rw [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6302)) = true
      · rw [h2] at hlu
        have h2' : tyCode τ = 3 ∧ i = 6302 := by simpa [BEq.beq] using h2
        exact Or.inr ⟨hτ3 h2'.1, h2'.2, Option.some.inj hlu.symm⟩
      · rw [Bool.eq_false_iff.mpr h2] at hlu; cases hlu
  have eval_loopMBlk : ∀ (k : ℤ), 0 ≤ k → E.mStart + 2 * k < 2 ^ 31 → ∀ t, isLoopMBlk t = true →
      t.eval (updEnv env (.iter 1) (some k)) = some (E.mStart + 2 * k) := by
    intro k hk0 hklt t ht
    unfold isLoopMBlk at ht; split at ht
    · have h2k_m : (k * 2) % 2 ^ Width.w32.bits = k * 2 :=
        Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      simp only [SymTerm.eval, updEnv, ↓reduceIte, E.hit10_env, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read,
        toSigned_w32_eq hk0 (by omega), toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), h2k_m,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ k * 2) (by omega)]
      apply congrArg some
      rw [toSigned_w32_eq hmStart_nn (by omega), show E.mStart + k * 2 = E.mStart + 2 * k by ring]
      exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    · cases ht
  refine ⟨fun k => E.mStart + 2 * (k : ℤ) + 1 < (sz₀.NM : ℤ), hInv0, ?_, ?_⟩
  · -- Entry invariant at `k = 0`
    intro τ i tInv hlu z hz
    rcases lookup2 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [dqOffInvTerm, SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        Option.bind_eq_bind, Option.bind_some, Option.map_some,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega), zero_mul, Int.zero_emod,
        Option.some.injEq] at hz
      subst hz; rw [he6301]; rfl
    · have h0 := eval_loopMBlk 0 (le_refl 0) (by have := E.hNM_le; omega) tInv hinv2_chk
      rw [h0, mul_zero, add_zero, Option.some.injEq] at hz; subst hz
      exact eval_isMStartTerm E he6302_chk
  · -- Inductive step at iteration `k`
    intro k hk_inv
    set envK : Var → Option ℤ := updEnv env (.iter 1) (some (k : ℤ))
    let EK : LptEnvFacts L sz₀ F₀ envK cx tid := E.updIter1 (k : ℤ)
    have hK_it : envK (.iter 1) = some (k : ℤ) := by simp [envK, updEnv]
    have hmBlk_lt : E.mStart + 2 * (k : ℤ) + 1 < (sz₀.NM : ℤ) := hk_inv
    have hNM_le := E.hNM_le
    have hk_le : (k : ℤ) ≤ 8192 := by omega
    have hcond_ev : cond.eval envK = some (if E.mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) then 1 else 0) := by
      unfold checkL2250Cond at hcond_chk; split at hcond_chk
      · next mb nm =>
        simp only [Bool.and_eq_true] at hcond_chk
        have hmb : mb.eval envK = some (E.mStart + 2 * (k : ℤ)) :=
          eval_loopMBlk (k : ℤ) (Int.natCast_nonneg k) (by omega) mb hcond_chk.1
        have hnm := eval_isNmTerm EK hcond_chk.2
        have hadd_m : (E.mStart + 2 * (k : ℤ) + 2) % 2 ^ Width.w32.bits = E.mStart + 2 * (k : ℤ) + 2 :=
          Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        simp only [SymTerm.eval, hmb, hnm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart + 2 * (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), hadd_m,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart + 2 * (k : ℤ) + 2) (by omega),
          toSigned_w32_eq (Int.natCast_nonneg sz₀.NM) (by omega), decide_eq_true_eq]
      · cases hcond_chk
    refine ⟨envK,
      fun v hv => by simp [envK, updEnv, hv 1 List.mem_cons_self], hK_it,
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · -- Loop-body ops (`2283, 2295, 2309, 2338, 2348, 2362`)
      intro op hop
      have hop_chk := hbOps_chk op hop
      unfold checkL2250Op at hop_chk; split at hop_chk
      · -- Loop-body `bulkReduce` to `dQaccum` (`2283, 2295, 2338, 2348`)
        next s pc addr =>
        intro _
        have eval_dqBase : ∀ bT, isLoopDqBase bT = true →
            bT.eval envK = some ((paramInt L 64 .w64 +
              (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 +
                ((E.mStart + 2 * (k : ℤ)) * 8192 + 4096)) * 4) % 2 ^ 64) := by
          intro bT hbT
          unfold isLoopDqBase at hbT; split at hbT
          · next hb ms =>
            simp only [Bool.and_eq_true] at hbT
            have hhb_ev := eval_isHbSumHB EK hbT.1
            have hms_ev : ms.eval envK = some E.mStart := eval_isMStartTerm EK hbT.2
            have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
            have hdw : (2 : ℤ) ^ Width.w32.dbl.bits = 2 ^ 64 := rfl
            have hms8 : (E.mStart * 8192) % 2 ^ Width.w32.bits = E.mStart * 8192 :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            have hk16 : ((k : ℤ) * 16384) % 2 ^ Width.w32.bits = (k : ℤ) * 16384 :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            have hsum32 : (E.mStart * 8192 + (k : ℤ) * 16384) % 2 ^ Width.w32.bits = E.mStart * 8192 + (k : ℤ) * 16384 :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 })
                  (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13))
                  (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384)))
                (.const 4)).eval envK = some (((E.mStart * 8192 + (k : ℤ) * 16384) * 4) % 2 ^ 64) := by
              simp only [SymTerm.eval, hms_ev, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hsh13, hms8, hdw,
                toSigned_w32_eq (Int.natCast_nonneg k) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega), hk16,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart * 8192) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ) * 16384) (by omega), hsum32,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart * 8192 + (k : ℤ) * 16384) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4) (by omega)]
            have hstep := add_shl2_c_mw_mod64 (paramInt L 64 .w64)
              (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64) 16384 ((E.mStart * 8192 + (k : ℤ) * 16384) * 4)
            have hrew : (paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64) * 4 +
                16384 + (E.mStart * 8192 + (k : ℤ) * 16384) * 4) % 2 ^ 64 =
                (paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 +
                  ((E.mStart + 2 * (k : ℤ)) * 8192 + 4096)) * 4) % 2 ^ 64 := by
              congr 1; ring
            change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.var (.param 64 .w64))
                  (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                (.const 16384)).eval envK).bind (fun vb =>
              ((SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 })
                  (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13))
                  (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384)))
                (.const 4)).eval envK).bind fun vmw =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb vmw) = _
            rw [hmw]
            simp only [SymTerm.eval, EK.hp64, hhb_ev, Option.bind_eq_bind, Option.bind_some]
            rw [← hrew]; exact hstep
          · cases hbT
        unfold isLoopDqAddr at hop_chk; split at hop_chk
        · -- `2283`: `mBlk * 8192`
          next hb mb =>
          simp only [Bool.and_eq_true] at hop_chk
          have hhb_ev : hb.eval envK = some ((E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64) % 2 ^ 64) :=
            eval_isHbSumBH EK hop_chk.1
          have hmb_ev : mb.eval envK = some (E.mStart + 2 * (k : ℤ)) :=
            eval_loopMBlk (k : ℤ) (Int.natCast_nonneg k) (by omega) mb hop_chk.2
          set baseLin : ℤ := (E.mStart + 2 * (k : ℤ)) * 8192
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          have hbase_lt31 : baseLin < 2 ^ 31 := by omega
          have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
          have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
          have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
          have hstep := add_shl2_mod64 (paramInt L 64 .w64) (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64)
            baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 64 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    hb (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 13))))
                  (.const 2))).eval envK =
              some ((paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            set shT := SymTerm.app2 (.shl { basic := .b, width := .w32 }) mb (.const 13)
            have hshT_ev : shT.eval envK = some baseLin := by
              simp only [shT, SymTerm.eval, hmb_ev, Option.bind_eq_bind, Option.bind_some, Fn2.eval, hsh13]
              exact congrArg some hw32
            simp only [SymTerm.eval, EK.hp64, hhb_ev, hshT_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
              Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
            exact hstep
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            E.hh_rng E.hb_rng hbase_rng rfl⟩
        · -- `2338`: `base + 16384` (i.e. `mBlk * 8192 + 8192`)
          next base =>
          have hb_ev := eval_dqBase base hop_chk
          set baseLin : ℤ := (E.mStart + 2 * (k : ℤ)) * 8192 + 8192
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          have haddr_ev : (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) base (.const 16384)).eval envK =
              some ((paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            simp only [SymTerm.eval, hb_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw64]
            apply congrArg some
            rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
            congr 1; dsimp only [baseLin]; ring
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            E.hh_rng E.hb_rng hbase_rng rfl⟩
        · -- `2348`: `base + 32768` (i.e. `mBlk * 8192 + 12288`)
          next base =>
          have hb_ev := eval_dqBase base hop_chk
          set baseLin : ℤ := (E.mStart + 2 * (k : ℤ)) * 8192 + 12288
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          have haddr_ev : (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) base (.const 32768)).eval envK =
              some ((paramInt L 64 .w64 + (E.b * paramInt L 96 .w64 + E.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            simp only [SymTerm.eval, hb_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw64]
            apply congrArg some
            rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
            congr 1; dsimp only [baseLin]; ring
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            E.hh_rng E.hb_rng hbase_rng rfl⟩
        · -- `2295`: `base` (i.e. `mBlk * 8192 + 4096`)
          have hb_ev := eval_dqBase addr hop_chk
          set baseLin : ℤ := (E.mStart + 2 * (k : ℤ)) * 8192 + 4096
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          refine ⟨by decide, _, hb_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            E.hh_rng E.hb_rng hbase_rng rfl⟩
      · -- Loop-body `red.global.add.s32` to `dq_semaphore` (`2309`, `2362`)
        next s pc addr =>
        intro _
        unfold isLoopSemAddr at hop_chk; split at hop_chk
        · next sb offT =>
          simp only [Bool.and_eq_true] at hop_chk
          have hsb_ev := eval_isSemBase EK hop_chk.1
          have hHB_pos : 0 < (sz₀.Hk : ℤ) * (sz₀.B : ℤ) :=
            mul_pos (by exact_mod_cast F₀.hHk_pos) (by exact_mod_cast F₀.hB_pos)
          have hprod0_nn : 0 ≤ ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ)) :=
            mul_nonneg (le_of_lt hHB_pos) (by omega)
          have hprod1_lt31 : ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ) + 1) < 2 ^ 31 := by
            have := E.hNMBH_le; nlinarith only [hmBlk_lt, this, hHB_pos]
          have hprod0_lt31 : ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ)) < 2 ^ 31 := by
            nlinarith only [hprod1_lt31, hHB_pos]
          have hoff_cases : ∃ mB : ℤ, (mB = E.mStart + 2 * (k : ℤ) ∨ mB = E.mStart + 2 * (k : ℤ) + 1) ∧
              offT.eval envK = some (((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * mB) := by
            have hoff_chk := hop_chk.2
            unfold isLoopSemOff at hoff_chk; split at hoff_chk
            · next hbm mb =>
              simp only [Bool.and_eq_true] at hoff_chk
              have hhbm := eval_isSemHB EK hoff_chk.1
              have hmb : mb.eval envK = some (E.mStart + 2 * (k : ℤ)) :=
                eval_loopMBlk (k : ℤ) (Int.natCast_nonneg k) (by omega) mb hoff_chk.2
              refine ⟨E.mStart + 2 * (k : ℤ), Or.inl rfl, ?_⟩
              simp only [SymTerm.eval, hhbm, hmb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq (le_of_lt hHB_pos) E.hHB_lt31,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart + 2 * (k : ℤ)) (by omega)]
              apply congrArg some
              exact Int.emod_eq_of_lt hprod0_nn (by simp [Width.bits]; omega)
            · next hbm1 mb hbm2 =>
              simp only [Bool.and_eq_true] at hoff_chk
              have hhbm1 := eval_isSemHB EK hoff_chk.1.1
              have hmb : mb.eval envK = some (E.mStart + 2 * (k : ℤ)) :=
                eval_loopMBlk (k : ℤ) (Int.natCast_nonneg k) (by omega) mb hoff_chk.1.2
              have hhbm2 := eval_isSemHB EK hoff_chk.2
              have hm0 : (((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ))) % 2 ^ Width.w32.bits =
                  ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ)) :=
                Int.emod_eq_of_lt hprod0_nn (by simp [Width.bits]; omega)
              refine ⟨E.mStart + 2 * (k : ℤ) + 1, Or.inr rfl, ?_⟩
              simp only [SymTerm.eval, hhbm1, hmb, hhbm2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq (le_of_lt hHB_pos) E.hHB_lt31,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart + 2 * (k : ℤ)) (by omega),
                hm0, toSigned_w32_eq hprod0_nn hprod0_lt31]
              apply congrArg some
              rw [show ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ)) + (sz₀.Hk : ℤ) * (sz₀.B : ℤ) =
                  ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * (E.mStart + 2 * (k : ℤ) + 1) by ring]
              exact Int.emod_eq_of_lt (by nlinarith only [hprod0_nn, hHB_pos]) (by simp [Width.bits]; omega)
            · cases hoff_chk
          obtain ⟨mB, hmB_cases, hoff_ev⟩ := hoff_cases
          have hmB_rng : 0 ≤ mB ∧ mB < (sz₀.NM : ℤ) := by rcases hmB_cases with rfl | rfl <;> omega
          have hsem_rng := sem_idx_lt E.hh_rng E.hb_rng hmB_rng
          set offM : ℤ := ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * mB
          have hoffM_nn : 0 ≤ offM := mul_nonneg (le_of_lt hHB_pos) hmB_rng.1
          have hoffM_lt31 : offM < 2 ^ 31 := by rcases hmB_cases with rfl | rfl <;> omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 1000 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    sb (.app1 (.cvt true .w32 true .w64 .w64) offT))
                  (.const 2))).eval envK =
              some ((paramInt L 1000 .w64 + (E.h + (sz₀.Hk : ℤ) * E.b + offM) * 4) % 2 ^ 64) := by
            have hw32 : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (E.h + (sz₀.Hk : ℤ) * E.b) offM
              F₀.hp1000_rng ⟨hoffM_nn, hoffM_lt31⟩
            simp only [SymTerm.eval, EK.hp1000, hsb_ev, hoff_ev,
              Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
              Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
            exact hstep
          refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hT hdescs hpre_all hpre₀ F₀ hsem_rng rfl⟩
        · cases hop_chk
      · cases hop_chk
    · -- Back-edge (`cond ≠ 0`)
      intro _ hne0
      rw [hcond_ev] at hne0
      have hlt2 : E.mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) := by
        by_contra hge; simp [hge] at hne0
      have hk1_inv : E.mStart + 2 * ((k + 1 : Nat) : ℤ) + 1 < (sz₀.NM : ℤ) := by
        push_cast; omega
      refine ⟨hk1_inv, fun τ i tInv hlu z hz => ?_⟩
      rcases lookup2 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · -- Register `(3, 6301)`: `(k + 1) * 16384`
        simp only [dqOffInvTerm, SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          toSigned_w32_eq (Int.natCast_nonneg (k + 1)) (by push_cast; omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega), Option.some.injEq] at hz
        have hz_eq : z = (k : ℤ) * 16384 + 16384 := by
          rw [Int.emod_eq_of_lt (by push_cast; omega) (by simp [Width.bits]; omega)] at hz
          push_cast at hz; omega
        subst hz_eq
        rw [hb6301]
        have hk16_m : ((k : ℤ) * 16384) % 2 ^ Width.w32.bits = (k : ℤ) * 16384 :=
          Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        simp only [dqOffInvTerm, SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (Int.natCast_nonneg k) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega), hk16_m,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ) * 16384) (by omega)]
        apply congrArg some
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · -- Register `(3, 6302)`: `mStart + 2 * (k + 1)`
        have h1 := eval_loopMBlk ((k + 1 : Nat) : ℤ) (Int.natCast_nonneg (k + 1)) (by push_cast; omega) tInv hinv2_chk
        rw [h1, Option.some.injEq] at hz; subst hz
        rw [hb6302]
        have hmb : mbB.eval envK = some (E.mStart + 2 * (k : ℤ)) :=
          eval_loopMBlk (k : ℤ) (Int.natCast_nonneg k) (by omega) mbB hmbB_chk
        simp only [SymTerm.eval, hmb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ E.mStart + 2 * (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
        apply congrArg some
        push_cast
        rw [show E.mStart + 2 * (k : ℤ) + 2 = E.mStart + 2 * ((k : ℤ) + 1) by ring]
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)

/-! ## 6. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

private def shflPred {m : Nat} (_c : Fin m) (w : Nat) (φ : Nat) (v : Val 𝕜) : Prop :=
  if φ = 0 then v.bits? .w32 = some (w : ℤ) ∧ v.Fits .w32
  else v.bits? .w32 = some ((w / 4 : Nat) : ℤ) ∧ v.Fits .w32

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`e671f468a0`, Causal LPT=1, Deterministic=1):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, `TmaMapsFit L`,
`∀ a m, L.tmaps a = some m → m.base % 16 = 0`, `DescsLaid params binding tensorDescs L`,
`L.cluster = ⟨1, 1, 1⟩`, any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair` cell
strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g` from
`SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 384)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  have hchk := checkOut_eq
  unfold checkOut at hchk
  cases hfp : fpExecStmtExt adList loopHints [] [] shflSites FpTree.empty [] 0 body with
  | none => simp [hfp] at hchk
  | some out =>
    rw [hfp] at hchk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
    cases hl : out.loops with
    | nil => simp [hl] at hchk
    | cons vc0 rest =>
      cases rest with
      | nil => simp [hl] at hchk
      | cons vc1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hl] at hchk
        | nil =>
          simp only [hl, Bool.and_eq_true] at hchk
          obtain ⟨⟨⟨⟨hexOut, hroNil⟩, hsh_chk⟩, hops_chk⟩, hvc0_chk, hvc1_chk⟩ := hchk
          obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
          have F₀ := extract_pre_facts hC hT hdescs hpre₀
          have hntid_eq : L.ntid = some ⟨384, 1, 1⟩ := hC.1
          have hcta_bounds : ∀ c : Fin m, (L.cta c.val).ctaid.x < L.nctaid.x := by
            intro c
            have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
            have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
            have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
              unfold Launch.cta; simp [hcluster, Dim3.size]
            rw [hctaid]; exact Nat.mod_lt _ hxpos
          have hmain :=
            sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body)
              (regs := regs) (M₀ := M₀)
              (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
              (hints := loopHints) (assumes := []) (roHints := []) (shflSites := shflSites)
              (sp := shflPred (𝕜 := 𝕜))
              hfp
              (by rw [hexOut]; intro h; cases h)
              (fun c tid => by
                set cid := (L.cta c.val).ctaid
                have hcx_lt : cid.x < L.nctaid.x := hcta_bounds c
                have htid_lt : tid.val < 384 := by omega
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hC.2.1; omega
                have hNN_pos : 0 < (sz₀.NN : ℤ) := by have := F₀.hNN_eq; have := F₀.hseqk_pos; omega
                have hNM_pos : 1 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; have := F₀.hseqq_pos; omega
                have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
                have hNN_le : (sz₀.NN : ℤ) ≤ 8192 := by have := F₀.hNN_eq; have := F₀.hseqk_le; omega
                have hNNHB_lt31 : (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                  have := hC.2.1; rw [F₀.hgx] at this; exact_mod_cast this
                have hHB_lt31 : (sz₀.Hk : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                  have h1 : 1 * ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) ≤ (sz₀.NN : ℤ) * ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) :=
                    mul_le_mul_of_nonneg_right (by omega) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
                  linarith only [h1, hNNHB_lt31]
                have hNMBH_le : (sz₀.NM : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ) ≤ 2 ^ 31 := by
                  have h := F₀.hNM_B_H_le; rw [F₀.hG_eq1, Nat.mul_one] at h; exact_mod_cast h
                have hcx_ltZ : (cid.x : ℤ) < (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) := by
                  rw [F₀.hgx] at hcx_lt; exact_mod_cast hcx_lt
                have hlb := lpt_scheduler_bounds (B := (sz₀.B : ℤ)) (H := (sz₀.Hk : ℤ)) (NN := (sz₀.NN : ℤ))
                  (L2m := paramInt L 1732 .w32) (L2M := paramInt L 1744 .w32) (q := paramInt L 1768 .w32)
                  (L2r := paramInt L 1756 .w32) (x := (cid.x : ℤ))
                  (by exact_mod_cast F₀.hB_pos) (by exact_mod_cast F₀.hHk_pos) hNN_pos
                  F₀.hp1732_pos F₀.hp1744_eq F₀.hp1768_eq F₀.hp1756_eq
                  (Int.natCast_nonneg _) hcx_ltZ
                dsimp only at hlb
                rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnbRaw_nn, hnbRaw_lt,
                  hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt, _, _⟩
                set sec : ℤ := (cid.x : ℤ) / paramInt L 1744 .w32
                set rem : ℤ := (cid.x : ℤ) % paramInt L 1744 .w32
                set d : ℤ := if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
                set nbRaw : ℤ := rem / d
                set nRev : ℤ := (sz₀.NN : ℤ) - 1 - nbRaw
                set bh : ℤ := sec * paramInt L 1732 .w32 + rem % d
                set b : ℤ := bh / (sz₀.Hk : ℤ)
                set h : ℤ := bh % (sz₀.Hk : ℤ)
                set mMin : ℤ := max 0 ((paramInt L 0 .w32 + nRev * 128 - (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ)) / 64)
                set mStart : ℤ := if ((sz₀.NM : ℤ) - mMin) % 2 = 0 then mMin else mMin + 1
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .sreg .tidX => some (tid.val : ℤ)
                  | .iter 10 => some mStart
                  | .param off w =>
                    match MemRead.load L.param off w with
                    | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
                    | _ => none
                  | _ => none
                have hok : FpEnvOk (L.cta c.val) tid.val env := {
                  noInit := fun _ _ => rfl
                  sreg32 := fun sr _ v hv z hz => by
                    cases sr <;> simp [env] at hz
                    · subst hz
                      simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                      rw [Nat.mod_eq_of_lt htid_lt] at hv
                      subst hv; exact ⟨rfl, by omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; dsimp only [cid] at hcx_lt31; exact ⟨rfl, by omega⟩
                  sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env, SReg.width] at hw hz
                  param := fun off w v hv z hz => by
                    rw [hcta_param] at hv
                    have hv' : MemRead.load L.param off w = some v := hv
                    simp only [env] at hz; rw [hv'] at hz
                    cases v with
                    | int z' =>
                      simp only at hz; split_ifs at hz with hfit
                      injection hz with hz; subst hz
                      exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2], by simp [Val.Fits, hfit.1, hfit.2]⟩
                    | num _ _ | pair _ _ => cases hz
                }
                have hparam_env : ∀ {off w z}, MemRead.load L.param off w = some (.int z) →
                    0 ≤ z → z < 2 ^ w.bits → env (.param off w) = some z := by
                  intro off w z hl h0 hlt; dsimp only [env]; rw [hl]; simp [h0, hlt]
                have h1756_nn : 0 ≤ paramInt L 1756 .w32 := by
                  rw [F₀.hp1756_eq]; split_ifs
                  · omega
                  · exact Int.emod_nonneg _ (by have := F₀.hp1732_pos; omega)
                have h1756_lt32 : paramInt L 1756 .w32 < 2 ^ Width.w32.bits := by
                  rw [F₀.hp1756_eq]; split_ifs
                  · simp [Width.bits]
                  · have := Int.emod_lt_of_pos ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) (show 0 < paramInt L 1732 .w32 by have := F₀.hp1732_pos; omega)
                    have := F₀.hp1732_lt31; simp [Width.bits]; omega
                have h1768_nn : 0 ≤ paramInt L 1768 .w32 := by
                  rw [F₀.hp1768_eq]
                  exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by have := F₀.hp1732_pos; omega)
                have h1768_lt32 : paramInt L 1768 .w32 < 2 ^ Width.w32.bits := by
                  rw [F₀.hp1768_eq]
                  have := Int.ediv_le_self (paramInt L 1732 .w32) (mul_nonneg (Int.natCast_nonneg sz₀.Hk) (Int.natCast_nonneg sz₀.B))
                  simp [Width.bits]; omega
                let E : LptEnvFacts L sz₀ F₀ env cid.x tid.val := {
                  sec, rem, d, nbRaw, nRev, bh, b, h, mMin, mStart
                  hcx_lt31, htid_lt, hNN_pos, hNM_pos, hNM_le, hNN_le, hHB_lt31, hNMBH_le
                  hsec_eq := rfl, hrem_eq := rfl, hd_eq := rfl, hnbRaw_eq := rfl, hnRev_eq := rfl
                  hbh_eq := rfl, hb_eq := rfl, hh_eq := rfl, hmMin_eq := rfl, hmStart_eq := rfl
                  hsec_rng := ⟨hsec_nn, hsec_le⟩, hrem_rng := ⟨hrem_nn, hrem_lt⟩, hd_rng := ⟨hd_lo, hd_hi⟩
                  hnbRaw_rng := ⟨hnbRaw_nn, hnbRaw_lt⟩, hnRev_rng := ⟨by omega, by omega⟩
                  hbh_rng := ⟨hbh_nn, hbh_lt⟩, hb_rng := ⟨hb_nn, hb_lt⟩, hh_rng := ⟨hh_nn, hh_lt⟩
                  hmMin_rng := ⟨by omega, by have := F₀.hseqq_le; have := F₀.hseqk_pos; omega⟩
                  hcx_env := rfl, htid_env := rfl, hit10_env := rfl
                  hp0 := hparam_env F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp [Width.bits]; omega)
                  hp8 := by rw [← F₀.hp8_eq]; exact hparam_env F₀.hload_8 (by rw [F₀.hp8_eq]; omega) (by rw [F₀.hp8_eq]; have := F₀.hH_lt31; simp [Width.bits]; omega)
                  hp16 := by rw [← F₀.hp16_eq]; exact hparam_env F₀.hload_16 (by rw [F₀.hp16_eq]; omega) (by rw [F₀.hp16_eq]; have := F₀.hseqk_le; simp [Width.bits]; omega)
                  hp64 := hparam_env F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                  hp88 := hparam_env F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                  hp96 := hparam_env F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                  hp972 := by rw [← F₀.hp972_eq]; exact hparam_env F₀.hload_972 (by rw [F₀.hp972_eq]) (by rw [F₀.hp972_eq]; simp [Width.bits])
                  hp992 := by rw [← F₀.hp992_eq]; exact hparam_env F₀.hload_992 (by rw [F₀.hp992_eq]; omega) (by rw [F₀.hp992_eq]; have := F₀.hB_lt31; simp [Width.bits]; omega)
                  hp1000 := hparam_env F₀.hload_1000 F₀.hp1000_rng.1 F₀.hp1000_rng.2
                  hp1088 := hparam_env F₀.hload_1088 F₀.hp1088_rng.1 F₀.hp1088_rng.2
                  hp1096 := by rw [← F₀.hp1096_eq]; exact hparam_env F₀.hload_1096 (by rw [F₀.hp1096_eq]; omega) (by rw [F₀.hp1096_eq]; have := F₀.hseqk_le; simp [Width.bits]; omega)
                  hp1100 := by rw [← F₀.hp1100_eq]; exact hparam_env F₀.hload_1100 (by rw [F₀.hp1100_eq]; omega) (by rw [F₀.hp1100_eq]; have := F₀.hD_le; simp [Width.bits]; omega)
                  hp1112 := hparam_env F₀.hload_1112 F₀.hp1112_rng.1 F₀.hp1112_rng.2
                  hp1120 := hparam_env F₀.hload_1120 F₀.hp1120_rng.1 F₀.hp1120_rng.2
                  hp1128 := hparam_env F₀.hload_1128 F₀.hp1128_rng.1 F₀.hp1128_rng.2
                  hp1136 := hparam_env F₀.hload_1136 F₀.hp1136_rng.1 F₀.hp1136_rng.2
                  hp1148 := by rw [← F₀.hp1148_eq]; exact hparam_env F₀.hload_1148 (by rw [F₀.hp1148_eq]; omega) (by rw [F₀.hp1148_eq]; have := F₀.hDv_le; simp [Width.bits]; omega)
                  hp1160 := hparam_env F₀.hload_1160 F₀.hp1160_rng.1 F₀.hp1160_rng.2
                  hp1168 := hparam_env F₀.hload_1168 F₀.hp1168_rng.1 F₀.hp1168_rng.2
                  hp1176 := hparam_env F₀.hload_1176 F₀.hp1176_rng.1 F₀.hp1176_rng.2
                  hp1708 := by rw [← F₀.hp1708_eq]; exact hparam_env F₀.hload_1708 (by rw [F₀.hp1708_eq]; omega) (by rw [F₀.hp1708_eq]; simp [Width.bits]; omega)
                  hp1720 := by rw [← F₀.hp1720_eq]; exact hparam_env F₀.hload_1720 (by rw [F₀.hp1720_eq]; omega) (by rw [F₀.hp1720_eq]; have := F₀.hH_lt31; simp [Width.bits]; omega)
                  hp1724 := hparam_env F₀.hload_1724 F₀.hp1724_rng.1 F₀.hp1724_rng.2
                  hp1728 := hparam_env F₀.hload_1728 F₀.hp1728_rng.1 F₀.hp1728_rng.2
                  hp1732 := hparam_env F₀.hload_1732 (by have := F₀.hp1732_pos; omega) (by have := F₀.hp1732_lt31; simp [Width.bits]; omega)
                  hp1736 := hparam_env F₀.hload_1736 F₀.hp1736_rng.1 F₀.hp1736_rng.2
                  hp1740 := hparam_env F₀.hload_1740 F₀.hp1740_rng.1 F₀.hp1740_rng.2
                  hp1744 := hparam_env F₀.hload_1744 (by rw [F₀.hp1744_eq]; nlinarith only [F₀.hp1732_pos, hNN_pos]) (by have := F₀.hp1744_lt31; simp [Width.bits]; omega)
                  hp1748 := hparam_env F₀.hload_1748 F₀.hp1748_rng.1 F₀.hp1748_rng.2
                  hp1752 := hparam_env F₀.hload_1752 F₀.hp1752_rng.1 F₀.hp1752_rng.2
                  hp1756 := hparam_env F₀.hload_1756 h1756_nn h1756_lt32
                  hp1760 := hparam_env F₀.hload_1760 F₀.hp1760_rng.1 F₀.hp1760_rng.2
                  hp1764 := hparam_env F₀.hload_1764 F₀.hp1764_rng.1 F₀.hp1764_rng.2
                  hp1768 := hparam_env F₀.hload_1768 h1768_nn h1768_lt32
                }
                refine ⟨env, hok, (fun _ h => nomatch h), ?_,
                  (by rw [hroNil]; intro _ h; cases h), ?_, ?_⟩
                · exact fun op hop => valid_top_op hC hT hBase16 hdescs hpre_all hpre₀ F₀ hcta_tmaps E (hops_chk op hop)
                · intro sh hsh_mem
                  have hs := hsh_chk sh hsh_mem
                  unfold checkShfl at hs; split at hs
                  · -- `site=11, phase=0, src = tid >>> 5`
                    refine SymShflVC.valid_of_eval_eq (z := ((tid.val / 32 : Nat) : ℤ)) ?_ (fun v => by simp [shflPred])
                    intro _
                    have hsh5 : (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits = 32 := by decide
                    simp only [SymTerm.eval, E.htid_env, Option.bind_eq_bind, Option.bind_some,
                      Fn2.eval, ITy.read, ↓reduceIte, reduceCtorEq, hsh5]
                    apply congrArg some
                    rw [show ((tid.val : ℤ) / 32) = ((tid.val / 32 : Nat) : ℤ) by omega]
                    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
                  · -- `site=37, phase=1, src = tid >>> 7`
                    refine SymShflVC.valid_of_eval_eq (z := ((tid.val / 32 / 4 : Nat) : ℤ)) ?_ (fun v => by simp [shflPred])
                    intro _
                    have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
                    simp only [SymTerm.eval, E.htid_env, Option.bind_eq_bind, Option.bind_some,
                      Fn2.eval, ITy.read, ↓reduceIte, reduceCtorEq, hsh7]
                    apply congrArg some
                    rw [show ((tid.val : ℤ) / 128) = ((tid.val / 32 / 4 : Nat) : ℤ) by omega]
                    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
                  · cases hs
                · rw [hl]
                  intro vc' hvc_mem
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc_mem
                  rcases hvc_mem with rfl | rfl
                  · obtain ⟨epc, er, br, cnd, ops0, rfl, hops0⟩ := checkL1879_elim hvc0_chk
                    unfold SymLoopVCExt.Valid; intro _
                    refine ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 0) (some (k : ℤ)),
                      fun v hv => by simp [updEnv, hv 0 List.mem_cons_self], by simp [updEnv],
                      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                      fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                    intro op hop
                    have hld := hops0 op hop
                    unfold checkLoadOnly at hld; split at hld
                    · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
                      split_ifs <;> intro _ _ _ _ <;> trivial
                    · cases hld
                  · exact valid_l2250 hC hT hdescs hpre_all hpre₀ F₀ E hvc1_chk)
              hm8
              hsteps
          refine ⟨?_, hmain.2.2⟩
          intro a ha
          have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w haw
            rcases haw with ⟨rfl, h16⟩ | ⟨rfl, h32⟩ | ⟨rfl, h64⟩
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl (h16 sz₀ s₀ i₀ hpre₀))
              have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (h32 sz₀ s₀ i₀ hpre₀)
              have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
            · have hc0 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 0 : Nat) : ℤ) .w16 (Or.inl (h64 sz₀ s₀ i₀ hpre₀ 0 (by omega)))
              have hc1 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 1 : Nat) : ℤ) .w16 (Or.inl (h64 sz₀ s₀ i₀ hpre₀ 1 (by omega)))
              have hc2 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 2 : Nat) : ℤ) .w16 (Or.inl (h64 sz₀ s₀ i₀ hpre₀ 2 (by omega)))
              have hc3 := ha sz₀ s₀ i₀ hpre₀ ((b + 2 * 3 : Nat) : ℤ) .w16 (Or.inl (h64 sz₀ s₀ i₀ hpre₀ 3 (by omega)))
              have hw2 : Width.w16.bytes = 2 := rfl
              have hw8 : Width.w64.bytes = 8 := rfl
              rw [hw2] at hc0 hc1 hc2 hc3; rw [hw8]
              have h0123 : ∀ x y : Nat,
                  ((x : ℤ) + 8 ≤ ((y + 2 * 0 : Nat) : ℤ) ∨ ((y + 2 * 0 : Nat) : ℤ) + 2 ≤ (x : ℤ)) →
                  ((x : ℤ) + 8 ≤ ((y + 2 * 1 : Nat) : ℤ) ∨ ((y + 2 * 1 : Nat) : ℤ) + 2 ≤ (x : ℤ)) →
                  ((x : ℤ) + 8 ≤ ((y + 2 * 2 : Nat) : ℤ) ∨ ((y + 2 * 2 : Nat) : ℤ) + 2 ≤ (x : ℤ)) →
                  ((x : ℤ) + 8 ≤ ((y + 2 * 3 : Nat) : ℤ) ∨ ((y + 2 * 3 : Nat) : ℤ) + 2 ≤ (x : ℤ)) →
                  y + 8 ≤ x ∨ x + 8 ≤ y := by
                intro x y c0 c1 c2 c3
                by_cases hle : y + 8 ≤ x
                · exact Or.inl hle
                · right
                  rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1 <;>
                  rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;> omega
              exact h0123 a b hc0 hc1 hc2 hc3
          exact hmain.2.1 a hfar (hnp a)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdSm90.e671f468a0.Concrete
