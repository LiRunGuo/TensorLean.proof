import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdSm90` (`4a765dea3e`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnBwdSm90` (`hdim=128, bf16, GQA=1, Causal=1, LPT=1, Deterministic=1, TileShape_MNK=(64,128,128),
SingleTileBwdLPTScheduler`) directly via `sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering all 20 producer TMA loads (12 top-level + 8 inside loop `1768`), all 6 `bulkReduce`
writes to `dQaccum` (2 pre-loop odd-tile writes at `2100`/`2114` + 4 inside loop `2139`),
all 3 `red.global.add.s32` writes to `dq_semaphore` (1 pre-loop odd-tile write at `2128` +
2 inside loop `2139`), both epilogue `bulkReduce` writes to `dVaccum` (`1557`) and `dKaccum` (`1596`),
and both epilogue `red.global.add.s32` writes to `dv_semaphore` (`1564`) and `dk_semaphore` (`1603`).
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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«4a765dea3e».Concrete

/-! ## 1. Compiled PTX, Loop Hints, and Structural Certificate Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def step16kTerm : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384)

private def mCurTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.var (.iter 10))
    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2))

private def loopHints : List FpLoopHintExt :=
  [{ site := 1768, iterVar := 0, invModified := [] },
   { site := 2139, iterVar := 1,
      invModified := [((3, 6103), step16kTerm), ((3, 6104), mCurTerm)] }]

private def isFastDiv (pD pM pS : Nat) (isX : SymTerm → Bool) : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param pd .w32)) (.const 1))
      x1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) x2 (.var (.param pm .w32)))
        (.var (.param ps .w32))) =>
    pd == pD && pm == pM && ps == pS && isX x1 && isX x2
  | _ => false

private def isCtaidX : SymTerm → Bool
  | .var (.sreg .ctaidX) => true
  | _ => false

private def isSecTerm : SymTerm → Bool := isFastDiv 1304 1308 1312 isCtaidX

private def isRemTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1304 .w32)) sc) =>
    isSecTerm sc
  | _ => false

private def isNbRawTerm : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .lt { basic := .s, width := .w32 }) sc (.var (.param 1328 .w32)))
      q1 q2 =>
    isSecTerm sc && isFastDiv 1292 1296 1300 isRemTerm q1 && isFastDiv 1316 1320 1324 isRemTerm q2
  | _ => false

private def isNbTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.param 1268 .w32))
      (.app1 (.iun .not { basic := .b, width := .w32 }) nr) =>
    isNbRawTerm nr
  | _ => false

private def isBhTerm : SymTerm → Bool
  | .app3 (.madLo { basic := .s, width := .w32 })
      (.var (.param 1292 .w32)) sc1
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        rm
        (.app3 .selp
          (.app2 (.setp .lt { basic := .s, width := .w32 }) sc2 (.var (.param 1328 .w32)))
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1292 .w32)) q1)
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1316 .w32)) q2))) =>
    isSecTerm sc1 && isRemTerm rm && isSecTerm sc2 &&
    isFastDiv 1292 1296 1300 isRemTerm q1 && isFastDiv 1316 1320 1324 isRemTerm q2
  | _ => false

private def isBTerm : SymTerm → Bool := isFastDiv 1280 1284 1288 isBhTerm

private def isHTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      bh (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1280 .w32)) bt) =>
    isBhTerm bh && isBTerm bt
  | _ => false

private def isFastDivG : SymTerm → Bool := isFastDiv 1168 1172 1176 isHTerm

private def isSdiv64 (isX : SymTerm → Bool) : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        x1
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) x2 (.const 31))
          (.const 26)))
      (.const 6) => isX x1 && isX x2
  | _ => false

private def isSeqQPlus63 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 63) => true
  | _ => false

private def isNmTerm : SymTerm → Bool := isSdiv64 isSeqQPlus63

private def isMMinNum : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.var (.param 0 .w32))
          (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)))
        (.var (.param 16 .w32)))
      (.var (.param 972 .w32)) => isNbTerm nb
  | _ => false

private def isMMinTerm : SymTerm → Bool
  | .app2 (.ibin .max { basic := .s, width := .w32 }) q (.const 0) => isSdiv64 isMMinNum q
  | _ => false

private def isMStartTerm : SymTerm → Bool
  | .app3 .selp
      (.app1 .pnot
        (.app2 (.pbin .xor)
          (.app2 (.setp .eq { basic := .b, width := .w32 })
            (.app2 (.ibin .and { basic := .b, width := .w32 })
              (.app2 (.ibin .sub { basic := .s, width := .w32 }) nm mm1)
              (.const 1))
            (.const 1))
          (.const 0)))
      mm2
      (.app2 (.ibin .add { basic := .s, width := .w32 }) mm3 (.const 1)) =>
    isNmTerm nm && isMMinTerm mm1 && isMMinTerm mm2 && isMMinTerm mm3
  | _ => false

private def isStep16kTerm : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 16384) => true
  | _ => false

private def isMCurTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.iter 10))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2)) => true
  | _ => false

private def isMMinLtNmPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm) =>
    isNmTerm nm && isMMinTerm mm
  | _ => false

private def isNmNeMMinP1Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      nm (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1))) =>
    isNmTerm nm && isMMinTerm mm
  | _ => false

private def isHeadBatchSumZY : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bt))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) ht)) =>
    isBTerm bt && isHTerm ht
  | _ => false

private def isHeadBatchSumYZ : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) ht))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bt)) =>
    isHTerm ht && isBTerm bt
  | _ => false

private def isSemHB : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.var (.param 8 .w32)) (.var (.param 992 .w32)) => true
  | _ => false

private def isSemBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) ht)
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 8 .w32)) bt)) =>
    isHTerm ht && isBTerm bt
  | _ => false

private def isTopDqIdx : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 }) mm (.const 13) => isMMinTerm mm
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.shl { basic := .b, width := .w32 }) mm (.const 13))
      (.const 4096) => isMMinTerm mm
  | _ => false

private def isTopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isHeadBatchSumZY hb && isTopDqIdx idx
  | _ => false

private def isTopSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mm)))
        (.const 2)) => isSemBase sb && isSemHB hbm && isMMinTerm mm
  | _ => false

private def isLoopMwBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.var (.param 64 .w64))
          (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
        (.const 16384))
      (.app2 (.mulWide { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13))
          st)
        (.const 4)) =>
    isHeadBatchSumYZ hb && isMStartTerm ms && isStep16kTerm st
  | _ => false

private def isLoopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.shl { basic := .b, width := .w32 }) mc (.const 13))))
        (.const 2)) => isHeadBatchSumZY hb && isMCurTerm mc
  | .app2 (.ibin .add { basic := .s, width := .w64 }) base (.const c) =>
    (c == 16384 || c == 32768) && isLoopMwBase base
  | t => isLoopMwBase t

private def isLoopSemIdx : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mc =>
    isSemHB hbm && isMCurTerm mc
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm1 mc)
      hbm2 =>
    isSemHB hbm1 && isMCurTerm mc && isSemHB hbm2
  | _ => false

private def isLoopSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isSemBase sb && isLoopSemIdx idx
  | _ => false

private def isDkvAccumAddr (pBase pHead pBatch : Nat) : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param pb .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.var (.param ph .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) fdg))
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 14))))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.var (.param pbs .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) bt)))
        (.const 2)) =>
    pb == pBase && ph == pHead && pbs == pBatch && isFastDivG fdg && isNbTerm nb && isBTerm bt
  | _ => false

private def isDkvSemAddr (pSem : Nat) : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param ps .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1100 .w32)) bt))
            (.app1 (.cvt true .w32 true .w64 .w64) fdg))
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1200 .w32)) nb)
              (.var (.param 1100 .w32)))))
        (.const 2)) =>
    ps == pSem && isBTerm bt && isFastDivG fdg && isNbTerm nb
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .memStore _ _ addr .w32 16384 =>
    isDkvAccumAddr 1088 1112 1120 addr || isDkvAccumAddr 1128 1152 1160 addr
  | .memStore _ (_ :: _ :: pc2 :: _) addr .w32 4096 => isMMinLtNmPc pc2 && isTopDqAddr addr
  | .memStore _ (_ :: _ :: pc2 :: _) addr .w32 1 =>
    (isMMinLtNmPc pc2 && isTopSemAddr addr) || isDkvSemAddr 1184 addr || isDkvSemAddr 1192 addr
  | _ => false

private def checkL2139Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 4096 => isLoopDqAddr addr
  | .memStore _ _ addr .w32 1 => isLoopSemAddr addr
  | _ => false

private def checkL1768 : SymLoopVCExt → Bool
  | .mk 1768 0 [] _ _ [] _ _ false ops [] [] => ops.all checkLoadOnly
  | _ => false

private def checkL2139 : SymLoopVCExt → Bool
  | .mk 2139 1 [] (epc0 :: epc1 :: _) entryRegs
      [((3, 6103), tStep), ((3, 6104), tCur)]
      bodyRegs
      (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) mcCond (.const 2))
        nmCond)
      false ops [] [] =>
    isNmNeMMinP1Pc epc0 && isMMinLtNmPc epc1 &&
    isStep16kTerm tStep && isMCurTerm tCur && isMCurTerm mcCond && isNmTerm nmCond &&
    (match entryRegs.get (.bits .w32) 6103 with | .const 0 => true | _ => false) &&
    isMStartTerm (entryRegs.get (.bits .w32) 6104) &&
    (match bodyRegs.get (.bits .w32) 6103 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) st (.const 16384) => isStep16kTerm st
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6104 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) mc (.const 2) => isMCurTerm mc
     | _ => false) &&
    ops.all checkL2139Op
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] [] FpTree.empty [] 0 body with
  | some out =>
    out.exited && out.roLoads.isEmpty && out.shfls.isEmpty &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1768 vc0 && checkL2139 vc1
    | _ => false
  | none => false

set_option maxHeartbeats 1600000 in
private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1768_elim {vc : SymLoopVCExt} (h : checkL1768 vc = true) :
    ∃ epc er br c ops,
      vc = .mk 1768 0 [] epc er [] br c false ops [] [] ∧
      (∀ op ∈ ops, checkLoadOnly op = true) := by
  unfold checkL1768 at h; split at h
  · simp only [List.all_eq_true] at h
    exact ⟨_, _, _, _, _, rfl, h⟩
  · cases h

private theorem checkL2139_elim {vc : SymLoopVCExt} (h : checkL2139 vc = true) :
    ∃ epc0 epc1 epcTail entryRegs tStep tCur bodyRegs mcCond nmCond ops,
      vc = .mk 2139 1 [] (epc0 :: epc1 :: epcTail) entryRegs
             [((3, 6103), tStep), ((3, 6104), tCur)]
             bodyRegs
             (.app2 (.setp .lt { basic := .s, width := .w32 })
               (.app2 (.ibin .add { basic := .s, width := .w32 }) mcCond (.const 2))
               nmCond)
             false ops [] [] ∧
      isNmNeMMinP1Pc epc0 = true ∧ isMMinLtNmPc epc1 = true ∧
      isStep16kTerm tStep = true ∧ isMCurTerm tCur = true ∧
      isMCurTerm mcCond = true ∧ isNmTerm nmCond = true ∧
      (match entryRegs.get (.bits .w32) 6103 with | .const 0 => true | _ => false) = true ∧
      isMStartTerm (entryRegs.get (.bits .w32) 6104) = true ∧
      (match bodyRegs.get (.bits .w32) 6103 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) st (.const 16384) => isStep16kTerm st
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6104 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) mc (.const 2) => isMCurTerm mc
       | _ => false) = true ∧
      (∀ op ∈ ops, checkL2139Op op = true) := by
  unfold checkL2139 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl,
      h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
      h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-! ## 2. Arithmetic & 4D TMA Place Lemmas -/

private theorem magic_div80_exact {n : ℤ} (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    let hi : ℤ := (n * 1717986919) / 2 ^ 32
    hi / 32 + hi / 2 ^ 31 = n / 80 := by
  dsimp only
  set q := n / 80
  set r := n % 80
  have hqr : n = 80 * q + r := by omega
  have hq : 0 ≤ q ∧ q ≤ 26843545 := by omega
  have hr : 0 ≤ r ∧ r < 80 := by omega
  have hmul : n * 1717986919 = 32 * 2 ^ 32 * q + (48 * q + r * 1717986919) := by
    rw [hqr]; ring
  have hrem0 : 0 ≤ 48 * q + r * 1717986919 := by nlinarith
  have hrem1 : 48 * q + r * 1717986919 < 32 * 2 ^ 32 := by nlinarith
  have hhi0 : 32 * q ≤ (n * 1717986919) / 2 ^ 32 := by rw [hmul]; omega
  have hhi1 : (n * 1717986919) / 2 ^ 32 < 32 * (q + 1) := by rw [hmul]; omega
  have hd1 : ((n * 1717986919) / 2 ^ 32) / 32 = q := by omega
  have hd2 : ((n * 1717986919) / 2 ^ 32) / 2 ^ 31 = 0 := by omega
  rw [hd1, hd2]; omega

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

private theorem loweredHolds_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ} {rv : ExtReal 𝕜}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.int 1) ∨
      ∃ r : ExtReal 𝕜, eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.real r) ∧ r = rv) :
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
    dsimp only [Spec.Layout.Expr.fastDivmod] at h
    obtain ⟨hbounds, hmeq⟩ := loweredHolds_and_nz (loweredHolds_ite_zero hle0 h)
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
      have hpow_ge : (2 : ℤ) ^ 32 ≤ 2 ^ s.toNat :=
        pow_le_pow_right₀ (by norm_num) h32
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

private theorem toSigned_w32_eq {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  unfold toSigned
  split_ifs with h
  · simp [Width.bits] at h; omega
  · rfl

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

private theorem toSigned_w32_neg2 : toSigned .w32 4294967294 = -2 := by decide


private theorem sem_idx_lt {cy cz mBlock H B NM : ℤ}
    (hcy : 0 ≤ cy ∧ cy < H) (hcz : 0 ≤ cz ∧ cz < B) (hm : 0 ≤ mBlock ∧ mBlock < NM) :
    0 ≤ cy + H * cz + (H * B) * mBlock ∧
    cy + H * cz + (H * B) * mBlock < NM * B * H := by
  have h1 : cy + H * cz < H * B := by nlinarith
  have h2 : 0 ≤ H * B := by nlinarith
  have h3 : (H * B) * mBlock ≤ (H * B) * (NM - 1) := mul_le_mul_of_nonneg_left (by omega) h2
  refine ⟨by nlinarith, by nlinarith⟩

private theorem dkv_sem_idx_lt {hk cz cx Hk B NN : ℤ}
    (hhk : 0 ≤ hk ∧ hk < Hk) (hcz : 0 ≤ cz ∧ cz < B) (hcx : 0 ≤ cx ∧ cx < NN) :
    0 ≤ Hk * cz + hk + (B * cx) * Hk ∧
    Hk * cz + hk + (B * cx) * Hk < NN * B * Hk := by
  have h1 : Hk * cz + hk < B * Hk := by nlinarith
  have h2 : 0 ≤ B * Hk := by nlinarith
  have h3 : (B * cx) * Hk ≤ (B * (NN - 1)) * Hk := by nlinarith
  refine ⟨by nlinarith, by nlinarith⟩

private theorem loweredEvalNz_ite_nz {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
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

private theorem loweredEvalNz_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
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

private theorem lpt_scheduler_bounds_local {B H NN L2m L2M q L2r x : ℤ}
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
  have hL2M_pos : 0 < L2M := by rw [hL2M]; nlinarith
  have hsec_nn : 0 ≤ sec := Int.ediv_nonneg hx0 (by omega)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg x (by omega)
  have hrem_lt : rem < L2M := Int.emod_lt_of_pos x hL2M_pos
  have hx_eq : x = L2M * sec + rem := (Int.mul_ediv_add_emod x L2M).symm
  have hHB_eq : H * B = L2m * q + (H * B) % L2m := by rw [hq]; exact (Int.mul_ediv_add_emod (H * B) L2m).symm
  have hHB_mod_nn : 0 ≤ (H * B) % L2m := Int.emod_nonneg _ (by omega)
  have hHB_mod_lt : (H * B) % L2m < L2m := Int.emod_lt_of_pos _ (by omega)
  have hNNHB : NN * H * B = L2M * q + NN * ((H * B) % L2m) := by
    have h1 : NN * (H * B) = NN * (L2m * q + (H * B) % L2m) := congrArg (NN * ·) hHB_eq
    rw [hL2M]; linarith
  have hsec_le : sec ≤ q := by
    by_contra hgt
    have h1 : q + 1 ≤ sec := by omega
    have h2 : L2M * (q + 1) ≤ L2M * sec := mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : NN * ((H * B) % L2m) < L2M := by rw [hL2M]; nlinarith
    linarith
  have hcase_not : ¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d := by
    intro hnot
    have hsq : sec = q := by omega
    have hrem_lt_r : rem < NN * ((H * B) % L2m) := by rw [hsq] at hx_eq; linarith
    have hmod_pos : 0 < (H * B) % L2m := by
      by_contra h0
      have h0' : (H * B) % L2m = 0 := by omega
      rw [h0', mul_zero] at hrem_lt_r; omega
    have hd_eq : d = (H * B) % L2m := by
      simp only [d, hnot, ite_false, hL2r, show ¬ ((H * B) % L2m = 0) by omega, ite_false]
    exact ⟨hsq, hmod_pos, hd_eq, by rw [hd_eq]; exact hrem_lt_r⟩
  have hd_bounds : 1 ≤ d ∧ d ≤ L2m := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; omega
    · obtain ⟨_, hmp, hdeq, _⟩ := hcase_not hlt
      rw [hdeq]; omega
  have hrem_lt_NNd : rem < NN * d := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; rw [hL2M] at hrem_lt; linarith
    · exact (hcase_not hlt).2.2.2
  have hnb_nn : 0 ≤ nb := Int.ediv_nonneg hrem_nn (by omega)
  have hnb_lt : nb < NN := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < d)]; linarith
  have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
  have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
  have hbh_nn : 0 ≤ bh := by
    have : 0 ≤ sec * L2m := mul_nonneg hsec_nn (by omega)
    omega
  have hbh_lt : bh < H * B := by
    by_cases hlt : sec < q
    · have h1 : sec * L2m + L2m ≤ q * L2m := by nlinarith
      have h2 : d = L2m := by simp [d, hlt]
      have h3 : rem % d < L2m := by linarith
      linarith
    · obtain ⟨hsq, _, hdeq, _⟩ := hcase_not hlt
      have h1 : sec * L2m = L2m * q := by rw [hsq]; ring
      have h3 : rem % d < (H * B) % L2m := by linarith
      linarith
  have hb_nn : 0 ≤ bh / H := Int.ediv_nonneg hbh_nn (by omega)
  have hb_lt : bh / H < B := by rw [Int.ediv_lt_iff_lt_mul hH]; linarith
  have hh_nn : 0 ≤ bh % H := Int.emod_nonneg _ (by omega)
  have hh_lt : bh % H < H := Int.emod_lt_of_pos _ hH
  exact ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_bounds.1, hd_bounds.2, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt,
    fun _ => by rw [hL2M] at hrem_lt; linarith, hcase_not⟩

private theorem toSigned_w32_mod_eq {x : ℤ} (hlo : -(2 ^ 31) ≤ x) (hhi : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  unfold toSigned; simp only [Width.bits, Int.emod_emod]
  by_cases hx0 : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx0 (by omega)]; split_ifs <;> omega
  · have hm : x % 2 ^ 32 = x + 2 ^ 32 := by omega
    rw [hm]; split_ifs <;> omega

/-! ## 3. Concrete Precondition Extraction & Output Buffer Membership -/

section ConcreteProofs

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

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hB_pos      : 0 < sz.B
  hHk_pos     : 0 < sz.Hk
  hNM_B_H_le  : sz.NM * sz.B * (sz.Hk * sz.G) ≤ 2 ^ 31
  hNN_B_Hk_le : sz.NN * sz.B * sz.Hk ≤ 2 ^ 31
  hgx         : L.nctaid.x = sz.NN * (sz.Hk * sz.G) * sz.B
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
  hload_1100  : MemRead.load L.param 1100 .w32 = some (.int (paramInt L 1100 .w32))
  hload_1112  : MemRead.load L.param 1112 .w64 = some (.int (paramInt L 1112 .w64))
  hload_1120  : MemRead.load L.param 1120 .w64 = some (.int (paramInt L 1120 .w64))
  hload_1128  : MemRead.load L.param 1128 .w64 = some (.int (paramInt L 1128 .w64))
  hload_1152  : MemRead.load L.param 1152 .w64 = some (.int (paramInt L 1152 .w64))
  hload_1160  : MemRead.load L.param 1160 .w64 = some (.int (paramInt L 1160 .w64))
  hload_1168  : MemRead.load L.param 1168 .w32 = some (.int (paramInt L 1168 .w32))
  hload_1172  : MemRead.load L.param 1172 .w32 = some (.int (paramInt L 1172 .w32))
  hload_1176  : MemRead.load L.param 1176 .w32 = some (.int (paramInt L 1176 .w32))
  hload_1184  : MemRead.load L.param 1184 .w64 = some (.int (paramInt L 1184 .w64))
  hload_1192  : MemRead.load L.param 1192 .w64 = some (.int (paramInt L 1192 .w64))
  hload_1200  : MemRead.load L.param 1200 .w32 = some (.int (paramInt L 1200 .w32))
  hload_1268  : MemRead.load L.param 1268 .w32 = some (.int (paramInt L 1268 .w32))
  hload_1280  : MemRead.load L.param 1280 .w32 = some (.int (paramInt L 1280 .w32))
  hload_1284  : MemRead.load L.param 1284 .w32 = some (.int (paramInt L 1284 .w32))
  hload_1288  : MemRead.load L.param 1288 .w32 = some (.int (paramInt L 1288 .w32))
  hload_1292  : MemRead.load L.param 1292 .w32 = some (.int (paramInt L 1292 .w32))
  hload_1296  : MemRead.load L.param 1296 .w32 = some (.int (paramInt L 1296 .w32))
  hload_1300  : MemRead.load L.param 1300 .w32 = some (.int (paramInt L 1300 .w32))
  hload_1304  : MemRead.load L.param 1304 .w32 = some (.int (paramInt L 1304 .w32))
  hload_1308  : MemRead.load L.param 1308 .w32 = some (.int (paramInt L 1308 .w32))
  hload_1312  : MemRead.load L.param 1312 .w32 = some (.int (paramInt L 1312 .w32))
  hload_1316  : MemRead.load L.param 1316 .w32 = some (.int (paramInt L 1316 .w32))
  hload_1320  : MemRead.load L.param 1320 .w32 = some (.int (paramInt L 1320 .w32))
  hload_1324  : MemRead.load L.param 1324 .w32 = some (.int (paramInt L 1324 .w32))
  hload_1328  : MemRead.load L.param 1328 .w32 = some (.int (paramInt L 1328 .w32))
  hint_64     : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88     : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96     : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_1000   : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  hint_1088   : MemRead.intAt? L.param 1088 .w64 = some (paramInt L 1088 .w64)
  hint_1112   : MemRead.intAt? L.param 1112 .w64 = some (paramInt L 1112 .w64)
  hint_1120   : MemRead.intAt? L.param 1120 .w64 = some (paramInt L 1120 .w64)
  hint_1128   : MemRead.intAt? L.param 1128 .w64 = some (paramInt L 1128 .w64)
  hint_1152   : MemRead.intAt? L.param 1152 .w64 = some (paramInt L 1152 .w64)
  hint_1160   : MemRead.intAt? L.param 1160 .w64 = some (paramInt L 1160 .w64)
  hint_1184   : MemRead.intAt? L.param 1184 .w64 = some (paramInt L 1184 .w64)
  hint_1192   : MemRead.intAt? L.param 1192 .w64 = some (paramInt L 1192 .w64)
  hp8_eq      : paramInt L 8 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ)
  hp16_eq     : paramInt L 16 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp972_eq    : paramInt L 972 .w32 = 0
  hp992_eq    : paramInt L 992 .w32 = (sz.B : ℤ)
  hp1100_eq   : paramInt L 1100 .w32 = (sz.Hk : ℤ)
  hp1168_eq   : paramInt L 1168 .w32 = (sz.G : ℤ)
  hp1200_eq   : paramInt L 1200 .w32 = (sz.B : ℤ)
  hp1268_eq   : paramInt L 1268 .w32 = (sz.NN : ℤ)
  hp1280_eq   : paramInt L 1280 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ)
  hp1304_eq   : paramInt L 1304 .w32 = paramInt L 1292 .w32 * (sz.NN : ℤ)
  hp1316_eq   : paramInt L 1316 .w32 =
    if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
    else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32
  hp1328_eq   : paramInt L 1328 .w32 = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32
  hp64_rng    : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hp88_rng    : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hp96_rng    : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ Width.w64.bits
  hp1000_rng  : 0 ≤ paramInt L 1000 .w64 ∧ paramInt L 1000 .w64 < 2 ^ Width.w64.bits
  hp1088_rng  : 0 ≤ paramInt L 1088 .w64 ∧ paramInt L 1088 .w64 < 2 ^ Width.w64.bits
  hp1112_rng  : 0 ≤ paramInt L 1112 .w64 ∧ paramInt L 1112 .w64 < 2 ^ Width.w64.bits
  hp1120_rng  : 0 ≤ paramInt L 1120 .w64 ∧ paramInt L 1120 .w64 < 2 ^ Width.w64.bits
  hp1128_rng  : 0 ≤ paramInt L 1128 .w64 ∧ paramInt L 1128 .w64 < 2 ^ Width.w64.bits
  hp1152_rng  : 0 ≤ paramInt L 1152 .w64 ∧ paramInt L 1152 .w64 < 2 ^ Width.w64.bits
  hp1160_rng  : 0 ≤ paramInt L 1160 .w64 ∧ paramInt L 1160 .w64 < 2 ^ Width.w64.bits
  hp1172_rng  : 0 ≤ paramInt L 1172 .w32 ∧ paramInt L 1172 .w32 < 2 ^ Width.w32.bits
  hp1176_rng  : 0 ≤ paramInt L 1176 .w32 ∧ paramInt L 1176 .w32 < 2 ^ Width.w32.bits
  hp1184_rng  : 0 ≤ paramInt L 1184 .w64 ∧ paramInt L 1184 .w64 < 2 ^ Width.w64.bits
  hp1192_rng  : 0 ≤ paramInt L 1192 .w64 ∧ paramInt L 1192 .w64 < 2 ^ Width.w64.bits
  hp1284_rng  : 0 ≤ paramInt L 1284 .w32 ∧ paramInt L 1284 .w32 < 2 ^ Width.w32.bits
  hp1288_rng  : 0 ≤ paramInt L 1288 .w32 ∧ paramInt L 1288 .w32 < 2 ^ Width.w32.bits
  hp1296_rng  : 0 ≤ paramInt L 1296 .w32 ∧ paramInt L 1296 .w32 < 2 ^ Width.w32.bits
  hp1300_rng  : 0 ≤ paramInt L 1300 .w32 ∧ paramInt L 1300 .w32 < 2 ^ Width.w32.bits
  hp1308_rng  : 0 ≤ paramInt L 1308 .w32 ∧ paramInt L 1308 .w32 < 2 ^ Width.w32.bits
  hp1312_rng  : 0 ≤ paramInt L 1312 .w32 ∧ paramInt L 1312 .w32 < 2 ^ Width.w32.bits
  hp1320_rng  : 0 ≤ paramInt L 1320 .w32 ∧ paramInt L 1320 .w32 < 2 ^ Width.w32.bits
  hp1324_rng  : 0 ≤ paramInt L 1324 .w32 ∧ paramInt L 1324 .w32 < 2 ^ Width.w32.bits
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos   : 0 < paramInt L 0 .w32
  hseqq_le    : paramInt L 0 .w32 ≤ 1048576
  hseqk_pos   : 0 < sz.seqlen_k ⟨0, hB_pos⟩
  hseqk_le    : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq      : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64
  hNN_eq      : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hG_lt31     : (sz.G : ℤ) < 2 ^ 31
  hH_lt31     : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31
  hB_lt31     : (sz.B : ℤ) < 2 ^ 31
  hp1292_pos  : 1 ≤ paramInt L 1292 .w32
  hp1292_lt31 : paramInt L 1292 .w32 < 2 ^ 31
  hp1304_lt31 : paramInt L 1304 .w32 < 2 ^ 31
  hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31
  hfd_ep_s    : 1 < (sz.G : ℤ) → paramInt L 1176 .w32 ≤ 32
  hfd_ep      : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.G : ℤ) →
    (if (sz.G : ℤ) = 1 then n else (n * paramInt L 1172 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1176 .w32).toNat) = n / (sz.G : ℤ)
  hfd_head_s  : 1 < ((sz.Hk * sz.G : ℕ) : ℤ) → paramInt L 1288 .w32 ≤ 32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < ((sz.Hk * sz.G : ℕ) : ℤ) →
    (if ((sz.Hk * sz.G : ℕ) : ℤ) = 1 then n else (n * paramInt L 1284 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1288 .w32).toNat) = n / ((sz.Hk * sz.G : ℕ) : ℤ)
  hfd_l2m_s   : 1 < paramInt L 1292 .w32 → paramInt L 1300 .w32 ≤ 32
  hfd_l2m     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1292 .w32 →
    (if paramInt L 1292 .w32 = 1 then n else (n * paramInt L 1296 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1300 .w32).toNat) = n / paramInt L 1292 .w32
  hfd_l2M_s   : 1 < paramInt L 1304 .w32 → paramInt L 1312 .w32 ≤ 32
  hfd_l2M     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1304 .w32 →
    (if paramInt L 1304 .w32 = 1 then n else (n * paramInt L 1308 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1312 .w32).toNat) = n / paramInt L 1304 .w32
  hfd_l2r_s   : 1 < paramInt L 1316 .w32 → paramInt L 1324 .w32 ≤ 32
  hfd_l2r     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1316 .w32 →
    (if paramInt L 1316 .w32 = 1 then n else (n * paramInt L 1320 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1324 .w32).toNat) = n / paramInt L 1316 .w32
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) ∧
                (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ) ∧
                (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshKacc     : (MemRead.intAt? L.param 1096 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) ∧
                (MemRead.intAt? L.param 1100 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 1104 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshVacc     : (MemRead.intAt? L.param 1136 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) ∧
                (MemRead.intAt? L.param 1140 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 1144 .w32).map (signedBits .w32) = some (sz.B : ℤ)

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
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
  have p1088 := cuda_param_facts hC "epilogue.mdKaccum" 1088 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1100 := cuda_param_facts hC "epilogue.mdKaccum.shape[1]" 1100 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1112 := cuda_param_facts hC "epilogue.mdKaccum.stride[1]" 1112 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1120 := cuda_param_facts hC "epilogue.mdKaccum.stride[2]" 1120 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1128 := cuda_param_facts hC "epilogue.mdVaccum" 1128 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1152 := cuda_param_facts hC "epilogue.mdVaccum.stride[1]" 1152 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1160 := cuda_param_facts hC "epilogue.mdVaccum.stride[2]" 1160 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1168 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.divisor" 1168 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1172 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.multiplier" 1172 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1176 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.shift_right" 1176 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1184 := cuda_param_facts hC "epilogue.dk_semaphore" 1184 (.pointer (.int .w32 true)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1192 := cuda_param_facts hC "epilogue.dv_semaphore" 1192 (.pointer (.int .w32 true)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1200 := cuda_param_facts hC "epilogue.num_batch" 1200 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1268 := cuda_param_facts hC "scheduler.block_divmod.divisor" 1268 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1280 := cuda_param_facts hC "scheduler.head_divmod.divisor" 1280 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1284 := cuda_param_facts hC "scheduler.head_divmod.multiplier" 1284 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1288 := cuda_param_facts hC "scheduler.head_divmod.shift_right" 1288 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1292 := cuda_param_facts hC "scheduler.l2_minor_divmod.divisor" 1292 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1296 := cuda_param_facts hC "scheduler.l2_minor_divmod.multiplier" 1296 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1300 := cuda_param_facts hC "scheduler.l2_minor_divmod.shift_right" 1300 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1304 := cuda_param_facts hC "scheduler.l2_major_divmod.divisor" 1304 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1308 := cuda_param_facts hC "scheduler.l2_major_divmod.multiplier" 1308 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1312 := cuda_param_facts hC "scheduler.l2_major_divmod.shift_right" 1312 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1316 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.divisor" 1316 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1320 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.multiplier" 1320 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1324 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.shift_right" 1324 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1328 := cuda_param_facts hC "scheduler.num_hb_quotient" 1328 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  rcases hpre.1 with ⟨_, _, _, hNM_B_H_le, hNN_B_Hk_le, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, hv_causal,
    hv_B, hv_Hk, hv_G, _hv_D, _hv_Dv, hv_NM, hv_NN,
    hv_shapes, hv_dkvacc_sh, _hv_dkv_sh, hv_epout, _halign, _hv_tma_dkv, _hv_tma_in, _hv_dle,
    _hv_fdm1, _hfdm2, hv_fdm3, _hhw, hv_sched, hv_fdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hv_D _hv_Dv _hv_dkv_sh _halign
    _hv_tma_dkv _hv_tma_in _hv_dle _hv_fdm1 _hfdm2 _hhw _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_causal hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3 hv_sched hv_fdm4
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_causal hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3 hv_sched hv_fdm4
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
    p0.2.1, p104.2.1, p992.2.1]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_g
  have hB_s : signedBits .w32 (paramInt L 992 .w32) = (sz.B : ℤ) := hv_B
  obtain ⟨hB_lt31', hp992_eq⟩ := signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hB_s
  have hB_lt31 : (sz.B : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hB_lt31'; omega
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  obtain ⟨hG_lt31', hG_raw⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg _) hG_s
  have hG_lt31 : (sz.G : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hG_lt31'; omega
  simp only [ite_true] at hv_pos hv_shapes hv_causal hv_sched hv_fdm4
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_lit1 : eval binding params L M₀ (Layout.Expr.lit 1) = some (.int 1) := rfl
  have ev_Q0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 0 .w32))) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some]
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
    simp only [p16.2.1, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, hseqk_eq_raw] at hv_NN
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
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, _, _, _, _, _,
    _, _, _, _, hshLSE0, _, _, hshQacc0, hshQacc1, hshQacc2, _, _]
  obtain ⟨r8, hr8, hs8⟩ : ∃ r8, MemRead.intAt? L.param 8 .w32 = some r8 ∧ signedBits .w32 r8 = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hQ2_mul
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr24, p104.2.1, Option.map_some, hs24, hG_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb]; push_cast; rfl⟩
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int ((sz.Hk * sz.G : ℕ) : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr8, Option.map_some, hs8]
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  obtain ⟨_, hv_sched_c⟩ := loweredHolds_and_nz hv_sched
  have hv_sched_c' := loweredEvalNz_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_sched_c
  obtain ⟨hs_tot, hv_sched_c1⟩ := loweredEvalNz_and hv_sched_c'
  obtain ⟨hs_blk, hv_sched_c2⟩ := loweredEvalNz_and hv_sched_c1
  obtain ⟨hs_head, hv_sched_c3⟩ := loweredEvalNz_and hv_sched_c2
  obtain ⟨hs_l2m_pos, hv_sched_c4⟩ := loweredEvalNz_and hv_sched_c3
  obtain ⟨hs_l2M, hv_sched_c5⟩ := loweredEvalNz_and hv_sched_c4
  obtain ⟨hs_q, hs_l2r⟩ := loweredEvalNz_and hv_sched_c5
  obtain ⟨r1264, hr1264, hs1264⟩ : ∃ r1264, MemRead.intAt? L.param 1264 .w32 = some r1264 ∧
      signedBits .w32 r1264 = (sz.NN : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_tot
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p16.2.1, hr8, p992.2.1, Option.map_some, hseqk_eq_raw, hs8, hB_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb, htd]⟩
  have hgx : L.nctaid.x = sz.NN * (sz.Hk * sz.G) * sz.B := by
    have hgx' := hv_g.1
    simp only [not_false_eq_true, ite_true, hr1264, hs1264, Option.map_some, Option.bind_some, Option.some.injEq,
      SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq,
      not_true_eq_false, ite_false, Spec.Lowering.ite_one_zero_eq_one] at hgx'
    exact_mod_cast (show (L.nctaid.x : ℤ) = ((sz.NN * (sz.Hk * sz.G) * sz.B : ℕ) : ℤ) by push_cast at hgx' ⊢; exact hgx')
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
  have hp1268_s : signedBits .w32 (paramInt L 1268 .w32) = (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_blk
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p1268.2.1, p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp1268_eq : paramInt L 1268 .w32 = (sz.NN : ℤ) :=
    (signedBits_eq_of_nonneg p1268.2.2.1 p1268.2.2.2 (Nat.cast_nonneg _) hp1268_s).2
  have hp1280_s : signedBits .w32 (paramInt L 1280 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hs_head ev_Q2
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1280.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; exact hza
  obtain ⟨hH_lt31', hp1280_eq⟩ := signedBits_eq_of_nonneg p1280.2.2.1 p1280.2.2.2 (Nat.cast_nonneg _) hp1280_s
  have hH_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hH_lt31'; omega
  have ev_l2m_raw : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 1292 .w32))) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1292.2.1, Option.map_some]
  have hp1292_s_pos : 1 ≤ signedBits .w32 (paramInt L 1292 .w32) := loweredEvalNz_le_int hs_l2m_pos ev_lit1 ev_l2m_raw
  have hp1292_s_eq : signedBits .w32 (paramInt L 1292 .w32) = paramInt L 1292 .w32 := by
    unfold signedBits at hp1292_s_pos ⊢; split_ifs at hp1292_s_pos ⊢ <;> omega
  have hp1292_pos : 1 ≤ paramInt L 1292 .w32 := by omega
  have hp1292_lt31 : paramInt L 1292 .w32 < 2 ^ 31 := by
    have hlt32 := p1292.2.2.2
    unfold signedBits at hp1292_s_pos; simp only [Width.bits] at hp1292_s_pos hlt32
    split_ifs at hp1292_s_pos <;> omega
  have hp1304_s : signedBits .w32 (paramInt L 1304 .w32) = paramInt L 1292 .w32 * (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2M
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1304.2.1, p1292.2.1, p1268.2.1, Option.map_some,
      hp1292_s_eq, hp1268_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; rw [hza, ← hzb]
  obtain ⟨hp1304_lt31', hp1304_eq⟩ := signedBits_eq_of_nonneg p1304.2.2.1 p1304.2.2.2 (mul_nonneg p1292.2.2.1 (Nat.cast_nonneg _)) hp1304_s
  have hp1304_lt31 : paramInt L 1304 .w32 < 2 ^ 31 := by simp only [Width.bits] at hp1304_lt31'; omega
  have hp1328_eq : paramInt L 1328 .w32 = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_q
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1328.2.1, hr8, p992.2.1, p1292.2.1,
      Option.map_some, hs8, hB_s, hp1292_s_eq, show paramInt L 1292 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva; subst hvb
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)).tdiv (paramInt L 1292 .w32) =
        (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 :=
      Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hnn : 0 ≤ (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 :=
      Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by omega)
    exact (signedBits_eq_of_nonneg p1328.2.2.1 p1328.2.2.2 hnn (by rw [hza, ← hzb, htd])).2
  have hp1316_s : signedBits .w32 (paramInt L 1316 .w32) =
      if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2r
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.cmpOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1316.2.1, hr8, p992.2.1, p1292.2.1,
      Option.map_some, hs8, hB_s, hp1292_s_eq, show paramInt L 1292 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva
    simp only [SrcValue.toInt, Option.some.injEq] at hza
    have htm : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)).tmod (paramInt L 1292 .w32) =
        (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 :=
      Int.tmod_eq_emod_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [htm] at hvb
    by_cases hm0 : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0
    · simp only [hm0, ite_true] at hvb ⊢
      split_ifs at hvb
      · rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb; omega
      · omega
    · simp only [hm0, ite_false, ne_eq, not_true_eq_false, Option.some.injEq] at hvb ⊢
      subst hvb; simp only [SrcValue.toInt, Option.some.injEq] at hzb; rw [hza, ← hzb]
  have hp1316_nn : 0 ≤ (if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32) := by
    split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1316_eq : paramInt L 1316 .w32 =
      if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 :=
    (signedBits_eq_of_nonneg p1316.2.2.1 p1316.2.2.2 hp1316_nn hp1316_s).2
  have hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31 := by
    rw [hp1316_eq]; split_ifs
    · omega
    · have : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 < paramInt L 1292 .w32 :=
        Int.emod_lt_of_pos _ (by omega)
      omega
  have hv_fdm4' := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_fdm4
  structural_split_ands hv_fdm4' => [_hfd_blk, hfd_head_raw, hfd_l2m_raw, hfd_l2M_raw, hfd_l2r_raw]
  have ev_hd_d : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int ((sz.Hk * sz.G : ℕ) : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1280.2.1, Option.map_some, hp1280_s]
  have ev_hd_m : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") = some (.int (paramInt L 1284 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1284.2.1, Option.map_some]
  have ev_hd_s : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") = some (.int (paramInt L 1288 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1288.2.1, Option.map_some]
  have ev_l2m_d : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") = some (.int (paramInt L 1292 .w32)) := by
    rw [ev_l2m_raw, hp1292_s_eq]
  have ev_l2m_m : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.multiplier") = some (.int (paramInt L 1296 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1296.2.1, Option.map_some]
  have ev_l2m_s : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.shift_right") = some (.int (paramInt L 1300 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1300.2.1, Option.map_some]
  have ev_l2M_d : eval binding params L M₀ (.var "scheduler.l2_major_divmod.divisor") = some (.int (paramInt L 1304 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1304.2.1, Option.map_some, hp1304_s, ← hp1304_eq]
  have ev_l2M_m : eval binding params L M₀ (.var "scheduler.l2_major_divmod.multiplier") = some (.int (paramInt L 1308 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1308.2.1, Option.map_some]
  have ev_l2M_s : eval binding params L M₀ (.var "scheduler.l2_major_divmod.shift_right") = some (.int (paramInt L 1312 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1312.2.1, Option.map_some]
  have ev_l2r_d : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.divisor") = some (.int (paramInt L 1316 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1316.2.1, Option.map_some, hp1316_s, ← hp1316_eq]
  have ev_l2r_m : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.multiplier") = some (.int (paramInt L 1320 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1320.2.1, Option.map_some]
  have ev_l2r_s : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.shift_right") = some (.int (paramInt L 1324 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1324.2.1, Option.map_some]
  obtain ⟨hfd_head_s, hfd_head⟩ := loweredEvalNz_fastDivmod ev_hd_d ev_hd_m ev_hd_s p1288.2.2.1 (by omega) hfd_head_raw
  obtain ⟨hfd_l2m_s, hfd_l2m⟩ := loweredEvalNz_fastDivmod ev_l2m_d ev_l2m_m ev_l2m_s p1300.2.2.1 (by omega) hfd_l2m_raw
  obtain ⟨hfd_l2M_s, hfd_l2M⟩ := loweredEvalNz_fastDivmod ev_l2M_d ev_l2M_m ev_l2M_s p1312.2.2.1 (by omega) hfd_l2M_raw
  obtain ⟨hfd_l2r_s, hfd_l2r⟩ := loweredEvalNz_fastDivmod ev_l2r_d ev_l2r_m ev_l2r_s p1324.2.2.1 (by omega) hfd_l2r_raw
  simp only [ite_true] at hv_epout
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
  have hdkacc_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dKaccum") :=
    ⟨.pointer (paramInt L 1088 .w64) (.float .fp32), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, p1088.2.1, Option.map_some],
      paramInt L 1088 .w64, rfl, hp1088_nz⟩
  have hv_dkvacc_sh' := loweredHolds_ite_nz hdkacc_cond hv_dkvacc_sh
  have hv_fdm3' := loweredHolds_ite_nz hdkacc_cond hv_fdm3
  clear hv_dkvacc_sh hv_fdm3 hv_epout
  simp only [ite_true] at hv_dkvacc_sh' hv_fdm3'
  structural_split_ands hv_dkvacc_sh' => [hshKacc0, hshKacc1, hshKacc2, hshVacc0, hshVacc1, hshVacc2, hG_ep_eq, hB_ep_eq]
  have hp1168_eq : paramInt L 1168 .w32 = (sz.G : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hG_ep_eq
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p104.2.1, p1168.2.1, Option.map_some, hG_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have h1168_s : signedBits .w32 (paramInt L 1168 .w32) = (sz.G : ℤ) := by omega
    obtain ⟨_, hraw⟩ := signedBits_eq_of_nonneg p1168.2.2.1 p1168.2.2.2 (Nat.cast_nonneg _) h1168_s
    omega
  have ev_ep_d : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.divisor") = some (.int (sz.G : ℤ)) := by
    have h1168_s : signedBits .w32 (paramInt L 1168 .w32) = (sz.G : ℤ) := by
      unfold signedBits; split_ifs <;> omega
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1168.2.1, Option.map_some, h1168_s]
  have ev_ep_m : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.multiplier") = some (.int (paramInt L 1172 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1172.2.1, Option.map_some]
  have ev_ep_s : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.shift_right") = some (.int (paramInt L 1176 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1176.2.1, Option.map_some]
  obtain ⟨hfd_ep_s, hfd_ep⟩ := loweredHolds_fastDivmod ev_ep_d ev_ep_m ev_ep_s p1176.2.2.1 (by omega) hv_fdm3'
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
  have hNN_eq : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128 := by rw [hNN_eq_raw, ← hseqk0_eq]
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
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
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
  obtain ⟨r1096, hr1096, hs1096⟩ : ∃ r1096, MemRead.intAt? L.param 1096 .w32 = some r1096 ∧
      signedBits .w32 r1096 = (sz.NN : ℤ) * 128 * 128 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshKacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast,
      Int.toNat_natCast, Int.reduceSub, Int.reduceMul, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (paramInt L 16 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshKacc0_eq : (MemRead.intAt? L.param 1096 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) := by
    simp [hr1096, hs1096]
  have hshKacc1_eq : (MemRead.intAt? L.param 1100 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshKacc1 ev_K2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshKacc2_eq : (MemRead.intAt? L.param 1104 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshKacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshVacc0_eq : (MemRead.intAt? L.param 1136 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshVacc0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr1096, Option.map_some, hs1096] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshVacc1_eq : (MemRead.intAt? L.param 1140 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshVacc1 ev_K2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshVacc2_eq : (MemRead.intAt? L.param 1144 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshVacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hp8_eq : paramInt L 8 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    rw [p8.2.1, Option.some.injEq] at hr8; subst hr8
    exact (signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg _) hs8).2
  have hp1100_eq : paramInt L 1100 .w32 = (sz.Hk : ℤ) := by
    rw [p1100.2.1, Option.map_some, Option.some.injEq] at hshKacc1_eq
    exact (signedBits_eq_of_nonneg p1100.2.2.1 p1100.2.2.2 (Nat.cast_nonneg _) hshKacc1_eq).2
  have hp1200_eq : paramInt L 1200 .w32 = (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hB_ep_eq ev_B
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq,
      Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Nat.cast_zero, Nat.cast_ofNat, Int.natCast_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceAdd, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p1200.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1200.2.2.1 p1200.2.2.2 (Nat.cast_nonneg _) hza).2
  exact {
    hB_pos, hHk_pos, hNM_B_H_le, hNN_B_Hk_le, hgx, hgy, hgz
    hload_0 := p0.1, hload_8 := p8.1, hload_16 := p16.1
    hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_972 := p972.1, hload_992 := p992.1, hload_1000 := p1000.1
    hload_1088 := p1088.1, hload_1100 := p1100.1, hload_1112 := p1112.1, hload_1120 := p1120.1
    hload_1128 := p1128.1, hload_1152 := p1152.1, hload_1160 := p1160.1
    hload_1168 := p1168.1, hload_1172 := p1172.1, hload_1176 := p1176.1
    hload_1184 := p1184.1, hload_1192 := p1192.1, hload_1200 := p1200.1
    hload_1268 := p1268.1, hload_1280 := p1280.1, hload_1284 := p1284.1, hload_1288 := p1288.1
    hload_1292 := p1292.1, hload_1296 := p1296.1, hload_1300 := p1300.1
    hload_1304 := p1304.1, hload_1308 := p1308.1, hload_1312 := p1312.1
    hload_1316 := p1316.1, hload_1320 := p1320.1, hload_1324 := p1324.1, hload_1328 := p1328.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1, hint_1000 := p1000.2.1
    hint_1088 := p1088.2.1, hint_1112 := p1112.2.1, hint_1120 := p1120.2.1
    hint_1128 := p1128.2.1, hint_1152 := p1152.2.1, hint_1160 := p1160.2.1
    hint_1184 := p1184.2.1, hint_1192 := p1192.2.1
    hp8_eq, hp16_eq := hseqk0_eq.symm, hp972_eq, hp992_eq, hp1100_eq, hp1168_eq, hp1200_eq
    hp1268_eq, hp1280_eq, hp1304_eq, hp1316_eq, hp1328_eq
    hp64_rng := p64.2.2, hp88_rng := p88.2.2, hp96_rng := p96.2.2, hp1000_rng := p1000.2.2
    hp1088_rng := p1088.2.2, hp1112_rng := p1112.2.2, hp1120_rng := p1120.2.2
    hp1128_rng := p1128.2.2, hp1152_rng := p1152.2.2, hp1160_rng := p1160.2.2
    hp1172_rng := p1172.2.2, hp1176_rng := p1176.2.2
    hp1184_rng := p1184.2.2, hp1192_rng := p1192.2.2
    hp1284_rng := p1284.2.2, hp1288_rng := p1288.2.2
    hp1296_rng := p1296.2.2, hp1300_rng := p1300.2.2
    hp1308_rng := p1308.2.2, hp1312_rng := p1312.2.2
    hp1320_rng := p1320.2.2, hp1324_rng := p1324.2.2
    hseqq_eq, hseqq_pos, hseqq_le, hseqk_pos, hseqk_le, hNM_eq, hNN_eq
    hG_lt31, hH_lt31, hB_lt31
    hp1292_pos, hp1292_lt31, hp1304_lt31, hp1316_lt31
    hfd_ep_s, hfd_ep, hfd_head_s, hfd_head, hfd_l2m_s, hfd_l2m, hfd_l2M_s, hfd_l2M, hfd_l2r_s, hfd_l2r
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    hshKacc := ⟨hshKacc0_eq, hshKacc1_eq, hshKacc2_eq⟩
    hshVacc := ⟨hshVacc0_eq, hshVacc1_eq, hshVacc2_eq⟩
  }

private theorem dq_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 64 * 128, 1),
            (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L 88 .w64)),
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

private theorem dk_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "epilogue.mdKaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1112 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1120 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp F.hshKacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp F.hshKacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp F.hshKacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdKaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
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
    hr0, hr1, hr2, hs0, hs1, hs2, F.hint_1112, F.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dv_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "epilogue.mdVaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1152 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1160 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp F.hshVacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp F.hshVacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp F.hshVacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdVaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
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
    hr0, hr1, hr2, hs0, hs1, hs2, F.hint_1152, F.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dq_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dk_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "epilogue.mdKaccum" = some (.pointer (paramInt L 1088 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_1088, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dv_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "epilogue.mdVaccum" = some (.pointer (paramInt L 1128 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_1128, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem outputBufferCell_dq_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 8192)
    (hh : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ))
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

private theorem outputBufferCell_dk_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NN : ℤ) * 16384)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 1088 .w64 + (h * signedBits .w64 (paramInt L 1112 .w64) +
        b * signedBits .w64 (paramInt L 1120 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), Or.inl ?_⟩
  refine ⟨"epilogue.mdKaccum", rfl, paramInt L 1088 .w64, .float .fp32, dk_accum_srcVar F, rfl,
    _, dk_accum_buffer_dims F, [lin, h, b],
    List.Forall₂.cons ⟨hlin.1, by omega⟩
      (List.Forall₂.cons ⟨hh.1, hh.2⟩
      (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
  simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
  ring

private theorem outputBufferCell_dv_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NN : ℤ) * 16384)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 1128 .w64 + (h * signedBits .w64 (paramInt L 1152 .w64) +
        b * signedBits .w64 (paramInt L 1160 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), Or.inl ?_⟩
  refine ⟨"epilogue.mdVaccum", rfl, paramInt L 1128 .w64, .float .fp32, dv_accum_srcVar F, rfl,
    _, dv_accum_buffer_dims F, [lin, h, b],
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

private theorem outputCell_dq_sem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {k : Nat} (hk : k < sz.NM * sz.B * (sz.Hk * sz.G)) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 1000 .w64 + (k : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
    _, rfl, ⟨⟨k, hk⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
    Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, F.hint_1000,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_false]

private theorem outputCell_dk_sem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {k : Nat} (hk : k < sz.NN * sz.B * sz.Hk) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 1184 .w64 + (k : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
    _, rfl, ⟨⟨k, hk⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
    Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, F.hint_1184,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_false]

private theorem outputCell_dv_sem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {k : Nat} (hk : k < sz.NN * sz.B * sz.Hk) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 1192 .w64 + (k : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))),
    _, rfl, ⟨⟨k, hk⟩, ⟨⟩⟩, .int .w32 true, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
    Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, F.hint_1192,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_false]

/-- Global write predicate: every global store targets either a 32-bit semaphore output cell
(`dq_semaphore`, `dk_semaphore`, `dv_semaphore`) or a 32-bit accumulator output buffer cell
(`dQaccum`, `dKaccum`, `dVaccum`). -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  w = .w32 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w32 ∨
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (a : ℤ) .w32

/-! ## 4. LPT Scheduler Context & Symbolic Term Evaluation Lemmas -/

private structure LptCtx (L : Launch 𝕜) (sz : Sizes) (cx : ℤ) : Type where
  sec      : ℤ
  rem      : ℤ
  d        : ℤ
  nbRaw    : ℤ
  nb       : ℤ
  bh       : ℤ
  b        : ℤ
  h        : ℤ
  mMin     : ℤ
  mStart   : ℤ
  hcx_rng  : 0 ≤ cx ∧ cx < 2 ^ 31
  hG_pos   : 0 < sz.G
  hNN_pos  : 1 ≤ (sz.NN : ℤ)
  hNN_le   : (sz.NN : ℤ) ≤ 8192
  hNM_pos  : 1 ≤ (sz.NM : ℤ)
  hNM_le   : (sz.NM : ℤ) ≤ 16384
  hHB_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31
  hq_rng   : 0 ≤ paramInt L 1328 .w32 ∧ paramInt L 1328 .w32 < 2 ^ 31
  hsec_eq  : sec = cx / paramInt L 1304 .w32
  hsec_rng : 0 ≤ sec ∧ sec ≤ paramInt L 1328 .w32
  hrem_eq  : rem = cx % paramInt L 1304 .w32
  hrem_rng : 0 ≤ rem ∧ rem < paramInt L 1304 .w32
  hd_eq    : d = if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  hd_rng   : 1 ≤ d ∧ d ≤ paramInt L 1292 .w32
  hnbRaw_eq : nbRaw = rem / d
  hnbRaw_rng : 0 ≤ nbRaw ∧ nbRaw < (sz.NN : ℤ)
  hnb_eq   : nb = (sz.NN : ℤ) - 1 - nbRaw
  hnb_rng  : 0 ≤ nb ∧ nb < (sz.NN : ℤ)
  hbh_eq   : bh = sec * paramInt L 1292 .w32 + rem % d
  hbh_rng  : 0 ≤ bh ∧ bh < ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)
  hb_eq    : b = bh / ((sz.Hk * sz.G : ℕ) : ℤ)
  hb_rng   : 0 ≤ b ∧ b < (sz.B : ℤ)
  hh_eq    : h = bh % ((sz.Hk * sz.G : ℕ) : ℤ)
  hh_rng   : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ)
  hmMin_eq : mMin = max ((paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32) / 64) 0
  hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16
  hmStart_eq : mStart = mMin + ((sz.NM : ℤ) - mMin) % 2

private structure LptEnv (L : Launch 𝕜) (sz : Sizes) (env : Var → Option ℤ) (cx : ℤ) : Prop where
  hp0    : env (.param 0 .w32) = some (paramInt L 0 .w32)
  hp8    : env (.param 8 .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ)
  hp16   : env (.param 16 .w32) = some (paramInt L 16 .w32)
  hp64   : env (.param 64 .w64) = some (paramInt L 64 .w64)
  hp88   : env (.param 88 .w64) = some (paramInt L 88 .w64)
  hp96   : env (.param 96 .w64) = some (paramInt L 96 .w64)
  hp972  : env (.param 972 .w32) = some 0
  hp992  : env (.param 992 .w32) = some (sz.B : ℤ)
  hp1000 : env (.param 1000 .w64) = some (paramInt L 1000 .w64)
  hp1088 : env (.param 1088 .w64) = some (paramInt L 1088 .w64)
  hp1100 : env (.param 1100 .w32) = some (sz.Hk : ℤ)
  hp1112 : env (.param 1112 .w64) = some (paramInt L 1112 .w64)
  hp1120 : env (.param 1120 .w64) = some (paramInt L 1120 .w64)
  hp1128 : env (.param 1128 .w64) = some (paramInt L 1128 .w64)
  hp1152 : env (.param 1152 .w64) = some (paramInt L 1152 .w64)
  hp1160 : env (.param 1160 .w64) = some (paramInt L 1160 .w64)
  hp1168 : env (.param 1168 .w32) = some (sz.G : ℤ)
  hp1172 : env (.param 1172 .w32) = some (paramInt L 1172 .w32)
  hp1176 : env (.param 1176 .w32) = some (paramInt L 1176 .w32)
  hp1184 : env (.param 1184 .w64) = some (paramInt L 1184 .w64)
  hp1192 : env (.param 1192 .w64) = some (paramInt L 1192 .w64)
  hp1200 : env (.param 1200 .w32) = some (sz.B : ℤ)
  hp1268 : env (.param 1268 .w32) = some (sz.NN : ℤ)
  hp1280 : env (.param 1280 .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ)
  hp1284 : env (.param 1284 .w32) = some (paramInt L 1284 .w32)
  hp1288 : env (.param 1288 .w32) = some (paramInt L 1288 .w32)
  hp1292 : env (.param 1292 .w32) = some (paramInt L 1292 .w32)
  hp1296 : env (.param 1296 .w32) = some (paramInt L 1296 .w32)
  hp1300 : env (.param 1300 .w32) = some (paramInt L 1300 .w32)
  hp1304 : env (.param 1304 .w32) = some (paramInt L 1304 .w32)
  hp1308 : env (.param 1308 .w32) = some (paramInt L 1308 .w32)
  hp1312 : env (.param 1312 .w32) = some (paramInt L 1312 .w32)
  hp1316 : env (.param 1316 .w32) = some (paramInt L 1316 .w32)
  hp1320 : env (.param 1320 .w32) = some (paramInt L 1320 .w32)
  hp1324 : env (.param 1324 .w32) = some (paramInt L 1324 .w32)
  hp1328 : env (.param 1328 .w32) = some (paramInt L 1328 .w32)
  hcx    : env (.sreg .ctaidX) = some cx

private theorem lptEnv_updIter {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (E : LptEnv L sz env cx) (k : Nat) (v : Option ℤ) :
    LptEnv L sz (updEnv env (.iter k) v) cx := {
  hp0 := by simp [updEnv, E.hp0], hp8 := by simp [updEnv, E.hp8], hp16 := by simp [updEnv, E.hp16]
  hp64 := by simp [updEnv, E.hp64], hp88 := by simp [updEnv, E.hp88], hp96 := by simp [updEnv, E.hp96]
  hp972 := by simp [updEnv, E.hp972], hp992 := by simp [updEnv, E.hp992], hp1000 := by simp [updEnv, E.hp1000]
  hp1088 := by simp [updEnv, E.hp1088], hp1100 := by simp [updEnv, E.hp1100]
  hp1112 := by simp [updEnv, E.hp1112], hp1120 := by simp [updEnv, E.hp1120]
  hp1128 := by simp [updEnv, E.hp1128], hp1152 := by simp [updEnv, E.hp1152], hp1160 := by simp [updEnv, E.hp1160]
  hp1168 := by simp [updEnv, E.hp1168], hp1172 := by simp [updEnv, E.hp1172], hp1176 := by simp [updEnv, E.hp1176]
  hp1184 := by simp [updEnv, E.hp1184], hp1192 := by simp [updEnv, E.hp1192], hp1200 := by simp [updEnv, E.hp1200]
  hp1268 := by simp [updEnv, E.hp1268]
  hp1280 := by simp [updEnv, E.hp1280], hp1284 := by simp [updEnv, E.hp1284], hp1288 := by simp [updEnv, E.hp1288]
  hp1292 := by simp [updEnv, E.hp1292], hp1296 := by simp [updEnv, E.hp1296], hp1300 := by simp [updEnv, E.hp1300]
  hp1304 := by simp [updEnv, E.hp1304], hp1308 := by simp [updEnv, E.hp1308], hp1312 := by simp [updEnv, E.hp1312]
  hp1316 := by simp [updEnv, E.hp1316], hp1320 := by simp [updEnv, E.hp1320], hp1324 := by simp [updEnv, E.hp1324]
  hp1328 := by simp [updEnv, E.hp1328]
  hcx := by simp [updEnv, E.hcx]
}

private theorem eval_isFastDiv {env : Var → Option ℤ} {pD pM pS : Nat} {isX : SymTerm → Bool} {d m s x : ℤ}
    (hpD : env (.param pD .w32) = some d)
    (hpM : env (.param pM .w32) = some m)
    (hpS : env (.param pS .w32) = some s)
    (hd_pos : 0 < d) (hd_lt31 : d < 2 ^ 31)
    (hm_r : 0 ≤ m ∧ m < 2 ^ 32)
    (hs_nn : 0 ≤ s) (hs_le : 1 < d → s ≤ 32)
    (hx_r : 0 ≤ x ∧ x < 2 ^ 31)
    (hfd : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d)
    (hevalX : ∀ tx, isX tx = true → tx.eval env = some x)
    {t : SymTerm} (ht : isFastDiv pD pM pS isX t = true) :
    t.eval env = some (x / d) := by
  unfold isFastDiv at ht; split at ht
  · next pd x1 x2 pm ps =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx1⟩, hx2⟩ := ht
    have hx1_ev := hevalX x1 hx1
    have hx2_ev := hevalX x2 hx2
    have hq := hfd x hx_r.1 hx_r.2 hd_pos
    by_cases hd1 : d = 1
    · simp only [SymTerm.eval, hpD, hpM, hpS, hx1_ev, hx2_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hd1,
        toSigned_w32_eq (x := 1) (by omega) (by omega), decide_true]
      rw [Int.ediv_one]
    · simp only [hd1, ite_false] at hq
      have hs32 : s ≤ 32 := hs_le (by omega)
      have hmin : min s.toNat Width.w32.bits = s.toNat := by simp only [Width.bits]; omega
      have hmul_lo : 0 ≤ x * m / 2 ^ 32 := Int.ediv_nonneg (Int.mul_nonneg hx_r.1 hm_r.1) (by norm_num)
      have hmul_hi : x * m / 2 ^ 32 < 2 ^ 32 := by
        have hlt : x * m < 2 ^ 32 * 2 ^ 32 := by nlinarith
        exact Int.ediv_lt_of_lt_mul (by norm_num) hlt
      have hdiv_lo : 0 ≤ (x * m / 2 ^ 32) / 2 ^ s.toNat := Int.ediv_nonneg hmul_lo (by positivity)
      have hdiv_hi : (x * m / 2 ^ 32) / 2 ^ s.toNat < 2 ^ 32 := by
        have : (x * m / 2 ^ 32) / 2 ^ s.toNat ≤ x * m / 2 ^ 32 := Int.ediv_le_self _ (by positivity)
        omega
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
      simp only [SymTerm.eval, hpD, hpM, hpS, hx1_ev, hx2_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32,
        toSigned_w32_eq (x := d) (by omega) hd_lt31,
        toSigned_w32_eq (x := 1) (by omega) (by omega),
        hd1, decide_false, Int.emod_eq_of_lt hmul_lo hmul_hi, hmin,
        Int.emod_eq_of_lt hdiv_lo hdiv_hi, hq]
      simp only [show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.emod_eq_of_lt (hq ▸ hdiv_lo) (hq ▸ hdiv_hi)]
  · cases ht

private theorem eval_isSecTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isSecTerm t = true) :
    t.eval env = some S.sec := by
  have hL2M_pos : 0 < paramInt L 1304 .w32 := by
    rw [F.hp1304_eq]; exact Int.mul_pos (by have := F.hp1292_pos; omega) (by have := S.hNN_pos; omega)
  rw [S.hsec_eq]
  exact eval_isFastDiv E.hp1304 E.hp1308 E.hp1312 hL2M_pos F.hp1304_lt31 F.hp1308_rng
    F.hp1312_rng.1 F.hfd_l2M_s S.hcx_rng F.hfd_l2M
    (fun tx htx => by
      unfold isCtaidX at htx; split at htx
      · exact E.hcx
      · cases htx) ht

private theorem eval_isRemTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isRemTerm t = true) :
    t.eval env = some S.rem := by
  unfold isRemTerm at ht; split at ht
  · next sc =>
    have hsc := eval_isSecTerm F S E ht
    have hL2M_pos : 0 < paramInt L 1304 .w32 := by
      rw [F.hp1304_eq]; exact Int.mul_pos (by have := F.hp1292_pos; omega) (by have := S.hNN_pos; omega)
    have hprod_eq : paramInt L 1304 .w32 * S.sec = cx - S.rem := by
      rw [S.hsec_eq, S.hrem_eq]; linarith [Int.mul_ediv_add_emod cx (paramInt L 1304 .w32)]
    have hprod_nn : 0 ≤ paramInt L 1304 .w32 * S.sec := Int.mul_nonneg (by omega) S.hsec_rng.1
    have hprod_lt31 : paramInt L 1304 .w32 * S.sec < 2 ^ 31 := by
      have := S.hcx_rng.2; have := S.hrem_rng.1; omega
    have hsec_lt31 : S.sec < 2 ^ 31 := by have := S.hsec_rng; have := S.hq_rng; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, E.hcx, E.hp1304, hsc, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
      toSigned_w32_eq S.hcx_rng.1 S.hcx_rng.2,
      toSigned_w32_eq (by omega : 0 ≤ paramInt L 1304 .w32) F.hp1304_lt31,
      toSigned_w32_eq S.hsec_rng.1 hsec_lt31,
      Int.emod_eq_of_lt hprod_nn (by omega : paramInt L 1304 .w32 * S.sec < 2 ^ 32),
      toSigned_w32_eq hprod_nn hprod_lt31]
    congr 1; rw [hprod_eq, show cx - (cx - S.rem) = S.rem by ring]
    exact Int.emod_eq_of_lt S.hrem_rng.1 (by have := S.hrem_rng.2; have := F.hp1304_lt31; omega)
  · cases ht

private theorem eval_isNbRawTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isNbRawTerm t = true) :
    t.eval env = some S.nbRaw := by
  unfold isNbRawTerm at ht; split at ht
  · next sc q1 q2 =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨hsc_chk, hq1_chk⟩, hq2_chk⟩ := ht
    have hsc := eval_isSecTerm F S E hsc_chk
    have hrem_r : 0 ≤ S.rem ∧ S.rem < 2 ^ 31 := ⟨S.hrem_rng.1, by have := S.hrem_rng.2; have := F.hp1304_lt31; omega⟩
    have hq1 := eval_isFastDiv E.hp1292 E.hp1296 E.hp1300 (by have := F.hp1292_pos; omega) F.hp1292_lt31
      F.hp1296_rng F.hp1300_rng.1 F.hfd_l2m_s hrem_r F.hfd_l2m (fun _ h => eval_isRemTerm F S E h) hq1_chk
    have hp1316_pos : 0 < paramInt L 1316 .w32 := by
      rw [F.hp1316_eq]; split_ifs with h0
      · omega
      · have := Int.emod_nonneg (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by have := F.hp1292_pos; omega : paramInt L 1292 .w32 ≠ 0)
        omega
    have hq2 := eval_isFastDiv E.hp1316 E.hp1320 E.hp1324 hp1316_pos F.hp1316_lt31
      F.hp1320_rng F.hp1324_rng.1 F.hfd_l2r_s hrem_r F.hfd_l2r (fun _ h => eval_isRemTerm F S E h) hq2_chk
    have hsec_lt31 : S.sec < 2 ^ 31 := by have := S.hsec_rng; have := S.hq_rng; omega
    simp only [SymTerm.eval, hsc, E.hp1328, hq1, hq2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, Cmp.eval, Fn3.eval, ↓reduceIte,
      toSigned_w32_eq S.hsec_rng.1 hsec_lt31,
      toSigned_w32_eq S.hq_rng.1 S.hq_rng.2]
    rw [S.hnbRaw_eq, S.hd_eq]
    by_cases hlt : S.sec < paramInt L 1328 .w32 <;> simp [hlt]
  · cases ht

private theorem eval_isNbTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isNbTerm t = true) :
    t.eval env = some S.nb := by
  unfold isNbTerm at ht; split at ht
  · next nr =>
    have hnr := eval_isNbRawTerm F S E ht
    have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by have := S.hNN_le; omega
    have hnr_lo : -(2 ^ 31) ≤ -S.nbRaw - 1 := by have := S.hnbRaw_rng; have := S.hNN_le; omega
    have hnr_hi : -S.nbRaw - 1 < 2 ^ 31 := by have := S.hnbRaw_rng; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, E.hp1268, hnr, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
      toSigned_w32_eq (Int.natCast_nonneg _) hNN_lt31,
      toSigned_w32_mod_eq hnr_lo hnr_hi]
    congr 1
    rw [show (sz.NN : ℤ) + (-S.nbRaw - 1) = S.nb by rw [S.hnb_eq]; ring]
    exact Int.emod_eq_of_lt S.hnb_rng.1 (by have := S.hnb_rng.2; have := S.hNN_le; omega)
  · cases ht

private theorem eval_isBhTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isBhTerm t = true) :
    t.eval env = some S.bh := by
  unfold isBhTerm at ht; split at ht
  · next sc1 rm sc2 q1 q2 =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨hsc1_c, hrm_c⟩, hsc2_c⟩, hq1_c⟩, hq2_c⟩ := ht
    have hsc1 := eval_isSecTerm F S E hsc1_c
    have hsc2 := eval_isSecTerm F S E hsc2_c
    have hrm := eval_isRemTerm F S E hrm_c
    have hrem_r : 0 ≤ S.rem ∧ S.rem < 2 ^ 31 := ⟨S.hrem_rng.1, by have := S.hrem_rng.2; have := F.hp1304_lt31; omega⟩
    have hp1292_pos : 0 < paramInt L 1292 .w32 := by have := F.hp1292_pos; omega
    have hp1316_pos : 0 < paramInt L 1316 .w32 := by
      rw [F.hp1316_eq]; split_ifs with h0
      · omega
      · have := Int.emod_nonneg (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by omega : paramInt L 1292 .w32 ≠ 0)
        omega
    have hq1 := eval_isFastDiv E.hp1292 E.hp1296 E.hp1300 hp1292_pos F.hp1292_lt31
      F.hp1296_rng F.hp1300_rng.1 F.hfd_l2m_s hrem_r F.hfd_l2m (fun _ h => eval_isRemTerm F S E h) hq1_c
    have hq2 := eval_isFastDiv E.hp1316 E.hp1320 E.hp1324 hp1316_pos F.hp1316_lt31
      F.hp1320_rng F.hp1324_rng.1 F.hfd_l2r_s hrem_r F.hfd_l2r (fun _ h => eval_isRemTerm F S E h) hq2_c
    have hq1_nn : 0 ≤ S.rem / paramInt L 1292 .w32 := Int.ediv_nonneg S.hrem_rng.1 (by omega)
    have hq1_lt31 : S.rem / paramInt L 1292 .w32 < 2 ^ 31 := by
      have : S.rem / paramInt L 1292 .w32 ≤ S.rem := Int.ediv_le_self _ S.hrem_rng.1; omega
    have hq2_nn : 0 ≤ S.rem / paramInt L 1316 .w32 := Int.ediv_nonneg S.hrem_rng.1 (by omega)
    have hq2_lt31 : S.rem / paramInt L 1316 .w32 < 2 ^ 31 := by
      have : S.rem / paramInt L 1316 .w32 ≤ S.rem := Int.ediv_le_self _ S.hrem_rng.1; omega
    have hp1_nn : 0 ≤ paramInt L 1292 .w32 * (S.rem / paramInt L 1292 .w32) := Int.mul_nonneg (by omega) hq1_nn
    have hp1_le : paramInt L 1292 .w32 * (S.rem / paramInt L 1292 .w32) ≤ S.rem := by
      have := Int.mul_ediv_add_emod S.rem (paramInt L 1292 .w32)
      have := Int.emod_nonneg S.rem (by omega : paramInt L 1292 .w32 ≠ 0); omega
    have hp2_nn : 0 ≤ paramInt L 1316 .w32 * (S.rem / paramInt L 1316 .w32) := Int.mul_nonneg (by omega) hq2_nn
    have hp2_le : paramInt L 1316 .w32 * (S.rem / paramInt L 1316 .w32) ≤ S.rem := by
      have := Int.mul_ediv_add_emod S.rem (paramInt L 1316 .w32)
      have := Int.emod_nonneg S.rem (by omega : paramInt L 1316 .w32 ≠ 0); omega
    have hsec_lt31 : S.sec < 2 ^ 31 := by have := S.hsec_rng; have := S.hq_rng; omega
    have hmd_eq : S.rem - S.d * (S.rem / S.d) = S.rem % S.d := by
      linarith [Int.mul_ediv_add_emod S.rem S.d]
    have hmd_nn : 0 ≤ S.rem % S.d := Int.emod_nonneg _ (by have := S.hd_rng; omega)
    have hmd_lt31 : S.rem % S.d < 2 ^ 31 := by
      have := Int.emod_lt_of_pos S.rem (by have := S.hd_rng; omega : 0 < S.d)
      have := S.hd_rng.2; have := F.hp1292_lt31; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, E.hp1292, E.hp1316, E.hp1328, hsc1, hsc2, hrm, hq1, hq2,
      Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, hw32, decide_eq_true_eq,
      toSigned_w32_eq S.hsec_rng.1 hsec_lt31,
      toSigned_w32_eq S.hq_rng.1 S.hq_rng.2,
      toSigned_w32_eq (by omega : 0 ≤ paramInt L 1292 .w32) F.hp1292_lt31,
      toSigned_w32_eq (by omega : 0 ≤ paramInt L 1316 .w32) F.hp1316_lt31,
      toSigned_w32_eq hq1_nn hq1_lt31,
      toSigned_w32_eq hq2_nn hq2_lt31,
      toSigned_w32_eq hrem_r.1 hrem_r.2,
      Int.emod_eq_of_lt hp1_nn (by omega : paramInt L 1292 .w32 * (S.rem / paramInt L 1292 .w32) < 2 ^ 32),
      Int.emod_eq_of_lt hp2_nn (by omega : paramInt L 1316 .w32 * (S.rem / paramInt L 1316 .w32) < 2 ^ 32)]
    have hsel_opt : (if (if S.sec < paramInt L 1328 .w32 then (1 : ℤ) else 0) = 1
        then some (paramInt L 1292 .w32 * (S.rem / paramInt L 1292 .w32))
        else some (paramInt L 1316 .w32 * (S.rem / paramInt L 1316 .w32))) = some (S.d * (S.rem / S.d)) := by
      rw [S.hd_eq]; by_cases hlt : S.sec < paramInt L 1328 .w32 <;> simp [hlt]
    rw [hsel_opt]
    simp only [Option.bind_some]
    have hds_nn : 0 ≤ S.d * (S.rem / S.d) := by rw [S.hd_eq]; split_ifs <;> assumption
    have hds_lt31 : S.d * (S.rem / S.d) < 2 ^ 31 := by
      have : S.d * (S.rem / S.d) ≤ S.rem := by rw [S.hd_eq]; split_ifs <;> assumption
      omega
    rw [toSigned_w32_eq hds_nn hds_lt31, hmd_eq, Int.emod_eq_of_lt hmd_nn (by omega : S.rem % S.d < 2 ^ 32)]
    congr 1
    rw [show paramInt L 1292 .w32 * S.sec + S.rem % S.d = S.bh by rw [S.hbh_eq]; ring]
    exact Int.emod_eq_of_lt S.hbh_rng.1 (by have := S.hbh_rng.2; have := S.hHB_lt31; omega)
  · cases ht

private theorem eval_isBTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isBTerm t = true) :
    t.eval env = some S.b := by
  have hHq_pos : 0 < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos F.hHk_pos S.hG_pos
  have hbh_r : 0 ≤ S.bh ∧ S.bh < 2 ^ 31 := ⟨S.hbh_rng.1, by have := S.hbh_rng.2; have := S.hHB_lt31; omega⟩
  rw [S.hb_eq]
  exact eval_isFastDiv E.hp1280 E.hp1284 E.hp1288 hHq_pos F.hH_lt31 F.hp1284_rng
    F.hp1288_rng.1 F.hfd_head_s hbh_r F.hfd_head (fun _ h => eval_isBhTerm F S E h) ht

private theorem eval_isHTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isHTerm t = true) :
    t.eval env = some S.h := by
  unfold isHTerm at ht; split at ht
  · next bh bt =>
    simp only [Bool.and_eq_true] at ht
    have hbh := eval_isBhTerm F S E ht.1
    have hbt := eval_isBTerm F S E ht.2
    have hbh_lt31 : S.bh < 2 ^ 31 := by have := S.hbh_rng.2; have := S.hHB_lt31; omega
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hprod_eq : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b = S.bh - S.h := by
      rw [S.hb_eq, S.hh_eq]; linarith [Int.mul_ediv_add_emod S.bh ((sz.Hk * sz.G : ℕ) : ℤ)]
    have hprod_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * S.b := Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1
    have hprod_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < 2 ^ 31 := by have := S.hh_rng.1; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, E.hp1280, hbh, hbt, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
      toSigned_w32_eq S.hbh_rng.1 hbh_lt31,
      toSigned_w32_eq (Int.natCast_nonneg _) F.hH_lt31,
      toSigned_w32_eq S.hb_rng.1 hb_lt31,
      Int.emod_eq_of_lt hprod_nn (by omega : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < 2 ^ 32),
      toSigned_w32_eq hprod_nn hprod_lt31]
    congr 1; rw [hprod_eq, show S.bh - (S.bh - S.h) = S.h by ring]
    exact Int.emod_eq_of_lt S.hh_rng.1 (by have := S.hh_rng.2; have := F.hH_lt31; omega)
  · cases ht

private theorem eval_isFastDivG {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isFastDivG t = true) :
    t.eval env = some (S.h / (sz.G : ℤ)) := by
  have hG_pos : (0 : ℤ) < (sz.G : ℤ) := by exact_mod_cast S.hG_pos
  have hh_r : 0 ≤ S.h ∧ S.h < 2 ^ 31 := ⟨S.hh_rng.1, by have := S.hh_rng.2; have := F.hH_lt31; omega⟩
  exact eval_isFastDiv E.hp1168 E.hp1172 E.hp1176 hG_pos F.hG_lt31 F.hp1172_rng
    F.hp1176_rng.1 F.hfd_ep_s hh_r F.hfd_ep (fun _ h => eval_isHTerm F S E h) ht

private theorem eval_isSdiv64 {env : Var → Option ℤ} {isX : SymTerm → Bool} {x : ℤ}
    (hx_lo : -(2 ^ 30) ≤ x) (hx_hi : x < 2 ^ 30)
    (hevalX : ∀ tx, isX tx = true → tx.eval env = some (x % 2 ^ 32))
    {t : SymTerm} (ht : isSdiv64 isX t = true) :
    t.eval env = some ((if 0 ≤ x then x / 64 else (x + 63) / 64) % 2 ^ 32) := by
  unfold isSdiv64 at ht; split at ht
  · next x1 x2 =>
    simp only [Bool.and_eq_true] at ht
    have hx1 := hevalX x1 ht.1
    have hx2 := hevalX x2 ht.2
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
    have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
    have hsh6 : (2 : ℤ) ^ min (Int.toNat 6) Width.w32.bits = 64 := by decide
    simp only [SymTerm.eval, hx1, hx2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh26, hsh6,
      toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ x) (by omega : x < 2 ^ 31)]
    by_cases hx0 : 0 ≤ x
    · have hd31 : x / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt hx0 (by omega)
      simp only [hx0, ↓reduceIte, hd31, Int.zero_emod, Int.zero_ediv,
        toSigned_w32_eq (x := 0) (by omega) (by omega), add_zero,
        toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ x) (by omega : x < 2 ^ 31)]
    · have hd31 : x / 2 ^ 31 = -1 := by omega
      have hm1 : ((-1 : ℤ) % 2 ^ 32) / 2 ^ 26 % 2 ^ 32 = 63 := by decide
      simp only [hx0, ↓reduceIte, hd31, hm1,
        toSigned_w32_eq (x := 63) (by omega) (by omega),
        toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ x + 63) (by omega : x + 63 < 2 ^ 31)]
  · cases ht

private theorem eval_isNmTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isNmTerm t = true) :
    t.eval env = some (sz.NM : ℤ) := by
  have h0_pos := F.hseqq_pos; have h0_le := F.hseqq_le
  have hev := eval_isSdiv64 (env := env) (x := paramInt L 0 .w32 + 63) (by omega) (by omega) (fun tx htx => by
    unfold isSeqQPlus63 at htx; split at htx
    · have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
      simp only [SymTerm.eval, E.hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
        toSigned_w32_eq (by omega : 0 ≤ paramInt L 0 .w32) (by omega),
        toSigned_w32_eq (x := 63) (by omega) (by omega)]
    · cases htx) ht
  rw [hev]; simp only [show (0 : ℤ) ≤ paramInt L 0 .w32 + 63 by omega, ↓reduceIte, ← F.hNM_eq]
  congr 1; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := S.hNM_le; omega)

private theorem eval_isMMinTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isMMinTerm t = true) :
    t.eval env = some S.mMin := by
  unfold isMMinTerm at ht; split at ht
  · next q =>
    have h0_pos := F.hseqq_pos; have h0_le := F.hseqq_le
    have h16_pos : 0 < paramInt L 16 .w32 := by rw [F.hp16_eq]; exact_mod_cast F.hseqk_pos
    have h16_le : paramInt L 16 .w32 ≤ 1048576 := by rw [F.hp16_eq]; exact_mod_cast F.hseqk_le
    have hnb_lo := S.hnb_rng.1; have hnb_hi : S.nb < 8192 := by have := S.hnb_rng.2; have := S.hNN_le; omega
    set num : ℤ := paramInt L 0 .w32 + 128 * S.nb - paramInt L 16 .w32
    have hnum_lo : -(2 ^ 30) ≤ num := by omega
    have hnum_hi : num < 2 ^ 30 := by omega
    have hq_ev := eval_isSdiv64 (env := env) (x := num) hnum_lo hnum_hi (fun tx htx => by
      unfold isMMinNum at htx; split at htx
      · next nb =>
        have hnb := eval_isNbTerm F S E htx
        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
        have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
        have h128_eq : (S.nb * 128) % 2 ^ 32 = 128 * S.nb := by
          rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hadd_eq : (paramInt L 0 .w32 + 128 * S.nb) % 2 ^ 32 = paramInt L 0 .w32 + 128 * S.nb :=
          Int.emod_eq_of_lt (by omega) (by omega)
        simp only [SymTerm.eval, E.hp0, E.hp16, E.hp972, hnb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hsh7, h128_eq,
          toSigned_w32_eq (by omega : 0 ≤ paramInt L 0 .w32) (by omega),
          toSigned_w32_eq (by omega : 0 ≤ 128 * S.nb) (by omega),
          hadd_eq,
          toSigned_w32_eq (by omega : 0 ≤ paramInt L 0 .w32 + 128 * S.nb) (by omega),
          toSigned_w32_eq (by omega : 0 ≤ paramInt L 16 .w32) (by omega),
          toSigned_w32_eq (x := 0) (by omega) (by omega), sub_zero]
        congr 1
        change toSigned .w32 (num % 2 ^ 32) % 2 ^ 32 = num % 2 ^ 32
        rw [toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ num) (by omega : num < 2 ^ 31)]
      · cases htx) ht
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, hq_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
      toSigned_w32_eq (x := 0) (by omega) (by omega)]
    by_cases hnn : 0 ≤ num
    · simp only [hnn, ↓reduceIte,
        toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ num / 64) (by omega : num / 64 < 2 ^ 31)]
      congr 1; rw [S.hmMin_eq]
      have hmax : max (num / 64) 0 = num / 64 := by omega
      rw [hmax]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [hnn, ↓reduceIte,
        toSigned_w32_mod_eq (by omega : -(2 ^ 31) ≤ (num + 63) / 64) (by omega : (num + 63) / 64 < 2 ^ 31)]
      congr 1; rw [S.hmMin_eq]
      have hmax1 : max ((num + 63) / 64) 0 = 0 := by omega
      have hmax2 : max (num / 64) 0 = 0 := by omega
      rw [hmax1, hmax2]; norm_num
  · cases ht

private theorem eval_isMStartTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    (hmn : S.mMin < (sz.NM : ℤ))
    {t : SymTerm} (ht : isMStartTerm t = true) :
    t.eval env = some S.mStart := by
  unfold isMStartTerm at ht; split at ht
  · next nm mm1 mm2 mm3 =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hnm_c, hmm1_c⟩, hmm2_c⟩, hmm3_c⟩ := ht
    have hnm := eval_isNmTerm F S E hnm_c
    have hmm1 := eval_isMMinTerm F S E hmm1_c
    have hmm2 := eval_isMMinTerm F S E hmm2_c
    have hmm3 := eval_isMMinTerm F S E hmm3_c
    have hNM_lt31 : (sz.NM : ℤ) < 2 ^ 31 := by have := S.hNM_le; omega
    have hmm_lt31 : S.mMin < 2 ^ 31 := by have := S.hmMin_rng.2; omega
    have hdiff_nn : 0 ≤ (sz.NM : ℤ) - S.mMin := by omega
    have hdiff_lt32 : (sz.NM : ℤ) - S.mMin < 2 ^ 32 := by have := S.hNM_le; have := S.hmMin_rng.1; omega
    have hdiff_m : ((sz.NM : ℤ) - S.mMin) % 2 ^ 32 = (sz.NM : ℤ) - S.mMin := Int.emod_eq_of_lt hdiff_nn hdiff_lt32
    have hmod_m : (((sz.NM : ℤ) - S.mMin) % 2) % 2 ^ 32 = ((sz.NM : ℤ) - S.mMin) % 2 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hp1_m : (S.mMin + 1) % 2 ^ 32 = S.mMin + 1 := Int.emod_eq_of_lt (by have := S.hmMin_rng.1; omega) (by omega)
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    simp only [SymTerm.eval, hnm, hmm1, hmm2, hmm3, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32,
      toSigned_w32_eq (Int.natCast_nonneg _) hNM_lt31,
      toSigned_w32_eq S.hmMin_rng.1 hmm_lt31,
      toSigned_w32_eq (x := 1) (by omega) (by omega),
      hdiff_m, bitsOf_w32_and_one hdiff_nn hdiff_lt32, hmod_m, hp1_m]
    rw [S.hmStart_eq]
    by_cases hpar : ((sz.NM : ℤ) - S.mMin) % 2 = 1
    · simp [hpar]
    · have h0 : ((sz.NM : ℤ) - S.mMin) % 2 = 0 := by omega
      simp [h0]
  · cases ht

private theorem eval_isMMinLtNmPc {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {pc : SymTerm} (hpc_chk : isMMinLtNmPc pc = true) (hpc_nz : pc.eval env ≠ some 0) :
    S.mMin < (sz.NM : ℤ) := by
  unfold isMMinLtNmPc at hpc_chk; split at hpc_chk
  · next nm mm =>
    simp only [Bool.and_eq_true] at hpc_chk
    have hnm := eval_isNmTerm F S E hpc_chk.1
    have hmm := eval_isMMinTerm F S E hpc_chk.2
    have hNM_lt31 : (sz.NM : ℤ) < 2 ^ 31 := by have := S.hNM_le; omega
    have hmm_lt31 : S.mMin < 2 ^ 31 := by have := S.hmMin_rng.2; omega
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm)).eval env =
        some (if (sz.NM : ℤ) ≤ S.mMin then 0 else 1) := by
      simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, ↓reduceIte,
        toSigned_w32_eq (Int.natCast_nonneg _) hNM_lt31,
        toSigned_w32_eq S.hmMin_rng.1 hmm_lt31]
      by_cases hle : (sz.NM : ℤ) ≤ S.mMin <;> simp [hle]
    rw [hev] at hpc_nz; split_ifs at hpc_nz
    · exact absurd rfl hpc_nz
    · omega
  · cases hpc_chk

private theorem eval_isNmNeMMinP1Pc {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {pc : SymTerm} (hpc_chk : isNmNeMMinP1Pc pc = true) (hpc_nz : pc.eval env ≠ some 0) :
    (sz.NM : ℤ) ≠ S.mMin + 1 := by
  unfold isNmNeMMinP1Pc at hpc_chk; split at hpc_chk
  · next nm mm =>
    simp only [Bool.and_eq_true] at hpc_chk
    have hnm := eval_isNmTerm F S E hpc_chk.1
    have hmm := eval_isMMinTerm F S E hpc_chk.2
    have hNM_lt31 : (sz.NM : ℤ) < 2 ^ 31 := by have := S.hNM_le; omega
    have hmm_lt31 : S.mMin < 2 ^ 31 := by have := S.hmMin_rng.2; omega
    have hp1_m : (S.mMin + 1) % 2 ^ 32 = S.mMin + 1 := Int.emod_eq_of_lt (by have := S.hmMin_rng.1; omega) (by omega)
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
        nm (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1)))).eval env =
        some (if (sz.NM : ℤ) = S.mMin + 1 then 0 else 1) := by
      simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte, hw32,
        toSigned_w32_eq (Int.natCast_nonneg _) hNM_lt31,
        toSigned_w32_eq S.hmMin_rng.1 hmm_lt31,
        toSigned_w32_eq (x := 1) (by omega) (by omega),
        hp1_m, toSigned_w32_eq (x := S.mMin + 1) (by have := S.hmMin_rng.1; omega) (by have := S.hmMin_rng.2; omega)]
      by_cases heq : (sz.NM : ℤ) = S.mMin + 1 <;> simp [heq]
    rw [hev] at hpc_nz; split_ifs at hpc_nz
    · exact absurd rfl hpc_nz
    · assumption
  · cases hpc_chk

private theorem mul_toSigned_w64_emod (a b : ℤ) :
    (toSigned .w64 a * toSigned .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := by
  rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, ← Int.mul_emod]

private theorem add_toSigned_w64_emod (a b : ℤ) :
    (toSigned .w64 a + toSigned .w64 b) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, ← Int.add_emod]

private theorem mul_add_mod64_signed (a b c d : ℤ) :
    (toSigned .w64 (toSigned .w64 a * toSigned .w64 b % 2 ^ 64) +
     toSigned .w64 (toSigned .w64 c * toSigned .w64 d % 2 ^ 64)) % 2 ^ 64 =
    (b * a + d * c) % 2 ^ 64 := by
  rw [add_toSigned_w64_emod, mul_toSigned_w64_emod a b, mul_toSigned_w64_emod c d,
    Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

private theorem eval_isHeadBatchSumZY {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isHeadBatchSumZY t = true) :
    t.eval env = some ((S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) % 2 ^ 64) := by
  unfold isHeadBatchSumZY at ht; split at ht
  · next bt ht_ =>
    simp only [Bool.and_eq_true] at ht
    have hbt := eval_isBTerm F S E ht.1
    have hht := eval_isHTerm F S E ht.2
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hh_lt31 : S.h < 2 ^ 31 := by have := S.hh_rng.2; have := F.hH_lt31; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    simp only [SymTerm.eval, E.hp88, E.hp96, hbt, hht, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64,
      Int.emod_eq_of_lt S.hb_rng.1 (by omega : S.b < 2 ^ 32),
      Int.emod_eq_of_lt S.hh_rng.1 (by omega : S.h < 2 ^ 32),
      toSigned_w32_eq S.hb_rng.1 hb_lt31, toSigned_w32_eq S.hh_rng.1 hh_lt31,
      Int.emod_eq_of_lt S.hb_rng.1 (by omega : S.b < 2 ^ 64),
      Int.emod_eq_of_lt S.hh_rng.1 (by omega : S.h < 2 ^ 64)]
    congr 1; exact mul_add_mod64_signed (paramInt L 96 .w64) S.b (paramInt L 88 .w64) S.h
  · cases ht

private theorem eval_isHeadBatchSumYZ {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isHeadBatchSumYZ t = true) :
    t.eval env = some ((S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) % 2 ^ 64) := by
  unfold isHeadBatchSumYZ at ht; split at ht
  · next ht_ bt =>
    simp only [Bool.and_eq_true] at ht
    have hht := eval_isHTerm F S E ht.1
    have hbt := eval_isBTerm F S E ht.2
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hh_lt31 : S.h < 2 ^ 31 := by have := S.hh_rng.2; have := F.hH_lt31; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    simp only [SymTerm.eval, E.hp88, E.hp96, hbt, hht, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64,
      Int.emod_eq_of_lt S.hb_rng.1 (by omega : S.b < 2 ^ 32),
      Int.emod_eq_of_lt S.hh_rng.1 (by omega : S.h < 2 ^ 32),
      toSigned_w32_eq S.hb_rng.1 hb_lt31, toSigned_w32_eq S.hh_rng.1 hh_lt31,
      Int.emod_eq_of_lt S.hb_rng.1 (by omega : S.b < 2 ^ 64),
      Int.emod_eq_of_lt S.hh_rng.1 (by omega : S.h < 2 ^ 64)]
    congr 1; rw [mul_add_mod64_signed]; congr 1; ring
  · cases ht

private theorem add_shl2_mod64 (p64 hb lin : ℤ) :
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
          Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((mw * 4) % 2 ^ 64)) =
    some ((p64 + hb * 4 + c + mw * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

private theorem eval_isSemHB {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isSemHB t = true) :
    t.eval env = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
  unfold isSemHB at ht; split at ht
  · have hnn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    simp only [SymTerm.eval, E.hp8, E.hp992, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (Int.natCast_nonneg _) F.hH_lt31,
      toSigned_w32_eq (Int.natCast_nonneg _) F.hB_lt31]
    congr 1; exact Int.emod_eq_of_lt hnn (by have := S.hHB_lt31; simp only [Width.bits]; omega)
  · cases ht

private theorem eval_isSemBase {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {t : SymTerm} (ht : isSemBase t = true) :
    t.eval env = some ((S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b) % 2 ^ 64) := by
  unfold isSemBase at ht; split at ht
  · next ht_ bt =>
    simp only [Bool.and_eq_true] at ht
    have hht := eval_isHTerm F S E ht.1
    have hbt := eval_isBTerm F S E ht.2
    have hh_lt31 : S.h < 2 ^ 31 := by have := S.hh_rng.2; have := F.hH_lt31; omega
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hmul_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * S.b := Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1
    have hmul_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < 2 ^ 31 := by
      have h1 : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (by have := S.hb_rng.2; omega) (Int.natCast_nonneg _)
      have := S.hHB_lt31; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    simp only [SymTerm.eval, E.hp8, hht, hbt, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64,
      Int.emod_eq_of_lt S.hh_rng.1 (by omega : S.h < 2 ^ 32),
      toSigned_w32_eq S.hh_rng.1 hh_lt31,
      toSigned_w32_eq (Int.natCast_nonneg _) F.hH_lt31,
      toSigned_w32_eq S.hb_rng.1 hb_lt31,
      Int.emod_eq_of_lt hmul_nn (by omega : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < 2 ^ 32),
      toSigned_w32_eq hmul_nn hmul_lt31]
    congr 1
    rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod,
      Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · cases ht

private theorem eval_isDkvAccumAddr {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {pBase pHead pBatch : Nat} {bV hV btV : ℤ}
    (hpb : env (.param pBase .w64) = some bV)
    (hph : env (.param pHead .w64) = some hV)
    (hpbt : env (.param pBatch .w64) = some btV)
    {t : SymTerm} (ht : isDkvAccumAddr pBase pHead pBatch t = true) :
    t.eval env = some ((bV + (S.b * btV + (S.h / (sz.G : ℤ)) * hV + S.nb * 16384) * 4) % 2 ^ 64) := by
  unfold isDkvAccumAddr at ht; split at ht
  · next pb ph fdg nb pbs bt =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hfdg⟩, hnb_c⟩, hbt_c⟩ := ht
    have hq_ev := eval_isFastDivG F S E hfdg
    have hnb_ev := eval_isNbTerm F S E hnb_c
    have hbt_ev := eval_isBTerm F S E hbt_c
    have hG_pos : (0 : ℤ) < (sz.G : ℤ) := by exact_mod_cast S.hG_pos
    have hq_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg S.hh_rng.1 (by omega)
    have hq_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self _ S.hh_rng.1
      have := S.hh_rng.2; have := F.hH_lt31; omega
    have hnb_lt : S.nb < 8192 := by have := S.hnb_rng.2; have := S.hNN_le; omega
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hsh14 : (2 : ℤ) ^ min (Int.toNat 14) Width.w32.bits = 16384 := by decide
    have hsh2 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
    simp only [SymTerm.eval, hpb, hph, hpbt, hq_ev, hnb_ev, hbt_ev,
      Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64, hsh14, hsh2,
      Int.emod_eq_of_lt hq_nn (by omega : S.h / (sz.G : ℤ) < 2 ^ 32),
      Int.emod_eq_of_lt S.hnb_rng.1 (by omega : S.nb < 2 ^ 32),
      Int.emod_eq_of_lt (by have := S.hnb_rng.1; omega : 0 ≤ S.nb * 16384) (by omega : S.nb * 16384 < 2 ^ 32),
      Int.emod_eq_of_lt S.hb_rng.1 (by omega : S.b < 2 ^ 32),
      toSigned_w32_eq hq_nn hq_lt31,
      toSigned_w32_eq (by have := S.hnb_rng.1; omega : 0 ≤ S.nb * 16384) (by omega : S.nb * 16384 < 2 ^ 31),
      toSigned_w32_eq S.hb_rng.1 hb_lt31,
      Int.emod_emod]
    congr 1
    have hgoal : (bV + (hV * (S.h / (sz.G : ℤ)) + S.nb * 16384 + btV * S.b) * 4) % 2 ^ 64 =
        (bV + (S.b * btV + (S.h / (sz.G : ℤ)) * hV + S.nb * 16384) * 4) % 2 ^ 64 := by congr 1; ring
    rw [← hgoal]
    simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]
  · cases ht

private theorem eval_isDkvSemAddr {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (S : LptCtx L sz cx) (E : LptEnv L sz env cx)
    {pSem : Nat} {semV : ℤ}
    (hps : env (.param pSem .w64) = some semV)
    {t : SymTerm} (ht : isDkvSemAddr pSem t = true) :
    t.eval env = some ((semV + ((sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ) + ((sz.B : ℤ) * S.nb) * (sz.Hk : ℤ)) * 4) % 2 ^ 64) := by
  unfold isDkvSemAddr at ht; split at ht
  · next ps bt fdg nb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨rfl, hbt_c⟩, hfdg⟩, hnb_c⟩ := ht
    have hbt_ev := eval_isBTerm F S E hbt_c
    have hq_ev := eval_isFastDivG F S E hfdg
    have hnb_ev := eval_isNbTerm F S E hnb_c
    have hG_pos : (0 : ℤ) < (sz.G : ℤ) := by exact_mod_cast S.hG_pos
    have hHk_pos : (0 : ℤ) < (sz.Hk : ℤ) := by exact_mod_cast F.hHk_pos
    have hB_pos : (0 : ℤ) < (sz.B : ℤ) := by exact_mod_cast F.hB_pos
    have hNNBHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by exact_mod_cast F.hNN_B_Hk_le
    have hHk_lt31 : (sz.Hk : ℤ) < 2 ^ 31 := by
      have h1 : (sz.Hk : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_right sz.Hk S.hG_pos
      have := F.hH_lt31; omega
    have hb_lt31 : S.b < 2 ^ 31 := by have := S.hb_rng.2; have := F.hB_lt31; omega
    have hnb_lt31 : S.nb < 2 ^ 31 := by have := S.hnb_rng.2; have := S.hNN_le; omega
    have hq_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg S.hh_rng.1 (by omega)
    have hq_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self _ S.hh_rng.1
      have := S.hh_rng.2; have := F.hH_lt31; omega
    have hHkb_nn : 0 ≤ (sz.Hk : ℤ) * S.b := Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1
    have hHkb_lt31 : (sz.Hk : ℤ) * S.b < 2 ^ 31 := by
      have h1 : (sz.Hk : ℤ) * S.b < (sz.Hk : ℤ) * (sz.B : ℤ) := Int.mul_lt_mul_of_pos_left S.hb_rng.2 hHk_pos
      have h2 : (sz.Hk : ℤ) * (sz.B : ℤ) ≤ (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by
        have h1' : (1 : ℤ) * ((sz.B : ℤ) * (sz.Hk : ℤ)) ≤ (sz.NN : ℤ) * ((sz.B : ℤ) * (sz.Hk : ℤ)) :=
          Int.mul_le_mul_of_nonneg_right S.hNN_pos (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        linarith
      omega
    have hBnb_nn : 0 ≤ (sz.B : ℤ) * S.nb := Int.mul_nonneg (Int.natCast_nonneg _) S.hnb_rng.1
    have hBnb_lt31 : (sz.B : ℤ) * S.nb < 2 ^ 31 := by
      have h1 : (sz.B : ℤ) * S.nb < (sz.B : ℤ) * (sz.NN : ℤ) := Int.mul_lt_mul_of_pos_left S.hnb_rng.2 hB_pos
      have h2 : (sz.B : ℤ) * (sz.NN : ℤ) ≤ (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by
        have h1' : ((sz.NN : ℤ) * (sz.B : ℤ)) * 1 ≤ ((sz.NN : ℤ) * (sz.B : ℤ)) * (sz.Hk : ℤ) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        linarith
      omega
    have hBnbHk_nn : 0 ≤ ((sz.B : ℤ) * S.nb) * (sz.Hk : ℤ) := Int.mul_nonneg hBnb_nn (Int.natCast_nonneg _)
    have hBnbHk_lt31 : ((sz.B : ℤ) * S.nb) * (sz.Hk : ℤ) < 2 ^ 31 := by
      have hBHk_pos : 0 < (sz.B : ℤ) * (sz.Hk : ℤ) := Int.mul_pos hB_pos hHk_pos
      have h1 : S.nb * ((sz.B : ℤ) * (sz.Hk : ℤ)) < (sz.NN : ℤ) * ((sz.B : ℤ) * (sz.Hk : ℤ)) :=
        Int.mul_lt_mul_of_pos_right S.hnb_rng.2 hBHk_pos
      linarith
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hsh2 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
    simp only [SymTerm.eval, hps, E.hp1100, E.hp1200, hbt_ev, hq_ev, hnb_ev,
      Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64, hsh2,
      toSigned_w32_eq (Int.natCast_nonneg _) hHk_lt31,
      toSigned_w32_eq (Int.natCast_nonneg _) F.hB_lt31,
      toSigned_w32_eq S.hnb_rng.1 hnb_lt31,
      toSigned_w32_eq S.hb_rng.1 hb_lt31,
      Int.emod_eq_of_lt hHkb_nn (by omega : (sz.Hk : ℤ) * S.b < 2 ^ 32),
      Int.emod_eq_of_lt hq_nn (by omega : S.h / (sz.G : ℤ) < 2 ^ 32),
      Int.emod_eq_of_lt hBnb_nn (by omega : (sz.B : ℤ) * S.nb < 2 ^ 32),
      toSigned_w32_eq hBnb_nn hBnb_lt31,
      Int.emod_eq_of_lt hBnbHk_nn (by omega : ((sz.B : ℤ) * S.nb) * (sz.Hk : ℤ) < 2 ^ 32),
      toSigned_w32_eq hHkb_nn hHkb_lt31,
      toSigned_w32_eq hq_nn hq_lt31,
      toSigned_w32_eq hBnbHk_nn hBnbHk_lt31,
      Int.emod_emod]
    congr 1
    simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]
  · cases ht

private theorem dq_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {h b baseLin : ℤ}
    (hh : 0 ≤ h ∧ h < ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192)
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L 64 .w64 + (b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j < 4096, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 4096 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' := (hpre_all sz' s' i' hpre').2
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHq_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by have h1 := F'.hp8_eq; have h2 := F₀.hp8_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hbc0 := outputBufferCell_dq_accum F'
    (lin := baseLin) (h := h) (b := b)
    ⟨hbase.1, by omega⟩ ⟨hh.1, by rw [hHq_eq]; exact hh.2⟩ ⟨hb.1, by omega⟩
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
    ⟨by omega, by omega⟩ ⟨hh.1, by rw [hHq_eq]; exact hh.2⟩ ⟨hb.1, by omega⟩

private theorem dkv_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (isV : Bool)
    {nb hk b : ℤ}
    (hnb : 0 ≤ nb ∧ nb < (sz₀.NN : ℤ))
    (hhk : 0 ≤ hk ∧ hk < (sz₀.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L (if isV then 1128 else 1088) .w64 +
      (b * paramInt L (if isV then 1160 else 1120) .w64 +
       hk * paramInt L (if isV then 1152 else 1112) .w64 + nb * 16384) * 4) % 2 ^ 64) :
    ∀ j < 16384, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 16384 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' := (hpre_all sz' s' i' hpre').2
  have hNN_eq : sz'.NN = sz₀.NN := by have h1 := F'.hp1268_eq; have h2 := F₀.hp1268_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by have h1 := F'.hp1100_eq; have h2 := F₀.hp1100_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hw4 : Width.w32.bytes = 4 := rfl
  cases isV with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dk_accum F'
      (lin := nb * 16384) (h := hk) (b := b)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hb.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
        b * signedBits .w64 (paramInt L 1120 .w64) + nb * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1088 .w64) (paramInt L 1112 .w64) (paramInt L 1120 .w64) hk b (nb * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
          b * signedBits .w64 (paramInt L 1120 .w64) + (nb * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dk_accum F'
      (lin := nb * 16384 + (j : ℤ)) (h := hk) (b := b)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hb.1, by omega⟩
  | true =>
    simp only [↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dv_accum F'
      (lin := nb * 16384) (h := hk) (b := b)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hb.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
        b * signedBits .w64 (paramInt L 1160 .w64) + nb * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1128 .w64) (paramInt L 1152 .w64) (paramInt L 1160 .w64) hk b (nb * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
          b * signedBits .w64 (paramInt L 1160 .w64) + (nb * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dv_accum F'
      (lin := nb * 16384 + (j : ℤ)) (h := hk) (b := b)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hb.1, by omega⟩

private theorem dq_sem_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {idx : ℤ} (hidx : 0 ≤ idx ∧ idx < (sz₀.NM : ℤ) * (sz₀.B : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    {pZ : ℤ} (hpZ : pZ = (paramInt L 1000 .w64 + idx * 4) % 2 ^ 64) :
    ∀ j < 1, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inl ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hvm' := (hpre_all sz' s' i' hpre').1
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHq_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by have h1 := F'.hp8_eq; have h2 := F₀.hp8_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hidx_nat : idx.toNat < sz'.NM * sz'.B * (sz'.Hk * sz'.G) := by
    rw [hNM_eq, hB_eq, hHq_eq]
    have h1 : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
    exact_mod_cast (h1.symm ▸ hidx.2)
  have hoc := outputCell_dq_sem (M₀ := M₀) F' hidx_nat
  have hmem := outputCell_inMem hvm' hoc
  have hw4 : Width.w32.bytes = 4 := rfl; rw [hw4] at hmem
  have hidx_eq : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
  rw [hidx_eq] at hoc hmem
  rw [hpZ, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
  exact hoc

private theorem dkv_sem_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (isV : Bool)
    {idx : ℤ} (hidx : 0 ≤ idx ∧ idx < (sz₀.NN : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ))
    {pZ : ℤ} (hpZ : pZ = (paramInt L (if isV then 1192 else 1184) .w64 + idx * 4) % 2 ^ 64) :
    ∀ j < 1, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inl ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hvm' := (hpre_all sz' s' i' hpre').1
  have hNN_eq : sz'.NN = sz₀.NN := by have h1 := F'.hp1268_eq; have h2 := F₀.hp1268_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by have h1 := F'.hp1100_eq; have h2 := F₀.hp1100_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hidx_nat : idx.toNat < sz'.NN * sz'.B * sz'.Hk := by
    rw [hNN_eq, hB_eq, hHk_eq]
    have h1 : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
    exact_mod_cast (h1.symm ▸ hidx.2)
  have hw4 : Width.w32.bytes = 4 := rfl
  have hidx_eq : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hidx.1
  cases isV with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpZ
    have hoc := outputCell_dk_sem (M₀ := M₀) F' hidx_nat
    have hmem := outputCell_inMem hvm' hoc
    rw [hw4] at hmem; rw [hidx_eq] at hoc hmem
    rw [hpZ, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
    exact hoc
  | true =>
    simp only [↓reduceIte] at hpZ
    have hoc := outputCell_dv_sem (M₀ := M₀) F' hidx_nat
    have hmem := outputCell_inMem hvm' hoc
    rw [hw4] at hmem; rw [hidx_eq] at hoc hmem
    rw [hpZ, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
    exact hoc

private theorem valid_top_op {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx : ℤ}
    (S : LptCtx L sz₀ cx) (E : LptEnv L sz₀ env cx)
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  have hG_pos : (0 : ℤ) < (sz₀.G : ℤ) := by exact_mod_cast S.hG_pos
  have hdiv_nn : 0 ≤ S.h / (sz₀.G : ℤ) := Int.ediv_nonneg S.hh_rng.1 (by omega)
  have hdiv_lt : S.h / (sz₀.G : ℤ) < (sz₀.Hk : ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul hG_pos]; have := S.hh_rng.2; push_cast at this; linarith
  have hNMBH_le : (sz₀.NM : ℤ) * (sz₀.B : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNM_B_H_le
  have hNNBHk_le : (sz₀.NN : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNN_B_Hk_le
  have hHB_nn : 0 ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold checkTopOp at hchk_op
  split at hchk_op
  · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · -- Epilogue `bulkReduce` to `dKaccum` (`1596`) or `dVaccum` (`1557`), `cnt = 16384`
    next s pc addr =>
    intro _
    simp only [Bool.or_eq_true] at hchk_op
    rcases hchk_op with hdk | hdv
    · have haddr_ev := eval_isDkvAccumAddr F₀ S E E.hp1088 E.hp1112 E.hp1120 hdk
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ false S.hnb_rng ⟨hdiv_nn, hdiv_lt⟩ S.hb_rng rfl⟩
    · have haddr_ev := eval_isDkvAccumAddr F₀ S E E.hp1128 E.hp1152 E.hp1160 hdv
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ true S.hnb_rng ⟨hdiv_nn, hdiv_lt⟩ S.hb_rng rfl⟩
  · -- Pre-loop odd-tile `bulkReduce` to `dQaccum` (`2100`, `2114`), `cnt = 4096`
    next s pc0 pc1 pc2 pcs addr =>
    intro hpc
    simp only [Bool.and_eq_true] at hchk_op
    have hmn : S.mMin < (sz₀.NM : ℤ) := eval_isMMinLtNmPc F₀ S E hchk_op.1
      (hpc pc2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have haddr_chk := hchk_op.2
    unfold isTopDqAddr at haddr_chk; split at haddr_chk
    · next hb idx =>
      simp only [Bool.and_eq_true] at haddr_chk
      have hhb_ev := eval_isHeadBatchSumZY F₀ S E haddr_chk.1
      have hidx_chk := haddr_chk.2
      have hidx_cases : ∃ baseLin : ℤ, (baseLin = S.mMin * 8192 ∨ baseLin = S.mMin * 8192 + 4096) ∧
          idx.eval env = some baseLin := by
        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
        have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
        have hmMin_hi : S.mMin < 16384 := by have := S.hNM_le; omega
        unfold isTopDqIdx at hidx_chk; split at hidx_chk
        · next mm =>
          have hmm := eval_isMMinTerm F₀ S E hidx_chk
          refine ⟨S.mMin * 8192, Or.inl rfl, ?_⟩
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, hw32, hsh13]
          congr 1; exact Int.emod_eq_of_lt (by have := S.hmMin_rng.1; omega) (by omega)
        · next mm =>
          have hmm := eval_isMMinTerm F₀ S E hidx_chk
          refine ⟨S.mMin * 8192 + 4096, Or.inr rfl, ?_⟩
          have hmul_eq : (S.mMin * 8192) % 2 ^ 32 = S.mMin * 8192 :=
            Int.emod_eq_of_lt (by have := S.hmMin_rng.1; omega) (by omega)
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hsh13, hmul_eq,
            toSigned_w32_eq (by have := S.hmMin_rng.1; omega : 0 ≤ S.mMin * 8192) (by omega),
            toSigned_w32_eq (x := 4096) (by omega) (by omega)]
          congr 1; exact Int.emod_eq_of_lt (by have := S.hmMin_rng.1; omega) (by omega)
        · cases hidx_chk
      obtain ⟨baseLin, hbase_cases, hidx_ev⟩ := hidx_cases
      have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by
        have := S.hmMin_rng.1; rcases hbase_cases with rfl | rfl <;> omega
      have hbase_lt31 : baseLin < 2 ^ 31 := by have := S.hNM_le; omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                hb (.app1 (.cvt true .w32 true .w64 .w64) idx))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 +
            S.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
        have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp only [Width.bits]; omega)
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 64 .w64) (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) baseLin
        simp only [SymTerm.eval, E.hp64, hhb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ S.hh_rng S.hb_rng hbase_rng rfl⟩
    · cases haddr_chk
  · -- Top-level `red.global.add.s32` to `dq_semaphore` (`2128`), `dk_semaphore` (`1603`), `dv_semaphore` (`1564`)
    next s pc0 pc1 pc2 pcs addr =>
    intro hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk_op
    rcases hchk_op with (⟨hmn_chk, hdq_sem⟩ | hdk_sem) | hdv_sem
    · have hmn : S.mMin < (sz₀.NM : ℤ) := eval_isMMinLtNmPc F₀ S E hmn_chk
        (hpc pc2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      unfold isTopSemAddr at hdq_sem; split at hdq_sem
      · next sb hbm mm =>
        simp only [Bool.and_eq_true] at hdq_sem
        have hsb_ev := eval_isSemBase F₀ S E hdq_sem.1.1
        have hhbm_ev := eval_isSemHB F₀ S E hdq_sem.1.2
        have hmm_ev := eval_isMMinTerm F₀ S E hdq_sem.2
        have hsem_rng := sem_idx_lt S.hh_rng S.hb_rng (mBlock := S.mMin) (NM := (sz₀.NM : ℤ)) ⟨S.hmMin_rng.1, hmn⟩
        set offM : ℤ := (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * S.mMin
        have hoffM_nn : 0 ≤ offM := Int.mul_nonneg hHB_nn S.hmMin_rng.1
        have hoffM_lt31 : offM < 2 ^ 31 := by
          have h1 : S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b ≥ 0 :=
            add_nonneg S.hh_rng.1 (Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1)
          have h2 := hsem_rng.2; nlinarith
        have haddr_ev :
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
              (.var (.param 1000 .w64))
              (.app2 (.shl { basic := .b, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  sb (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mm)))
                (.const 2))).eval env =
            some ((paramInt L 1000 .w64 + (S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b + offM) * 4) % 2 ^ 64) := by
          have hmul_eq : ((((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * S.mMin) % 2 ^ Width.w32.bits = offM :=
            Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
          have hw32 : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
          have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
          have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b) offM
          simp only [SymTerm.eval, E.hp1000, hsb_ev, hhbm_ev, hmm_ev,
            Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.bind_assoc,
            Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            toSigned_w32_eq hHB_nn S.hHB_lt31,
            toSigned_w32_eq S.hmMin_rng.1 (by have := S.hmMin_rng.2; omega),
            hmul_eq, hw32, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
          simpa only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, hw64] using hstep
        refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hpre_all F₀ hsem_rng rfl⟩
      · cases hdq_sem
    · have haddr_ev := eval_isDkvSemAddr F₀ S E E.hp1184 hdk_sem
      have hsem_rng := sem_idx_lt ⟨hdiv_nn, hdiv_lt⟩ S.hb_rng S.hnb_rng
      have hidx_eq : (sz₀.Hk : ℤ) * S.b + S.h / (sz₀.G : ℤ) + ((sz₀.B : ℤ) * S.nb) * (sz₀.Hk : ℤ) =
          S.h / (sz₀.G : ℤ) + (sz₀.Hk : ℤ) * S.b + ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * S.nb := by ring
      rw [hidx_eq] at haddr_ev
      refine ⟨by decide, _, haddr_ev, dkv_sem_store_valid hC hpre_all F₀ false hsem_rng rfl⟩
    · have haddr_ev := eval_isDkvSemAddr F₀ S E E.hp1192 hdv_sem
      have hsem_rng := sem_idx_lt ⟨hdiv_nn, hdiv_lt⟩ S.hb_rng S.hnb_rng
      have hidx_eq : (sz₀.Hk : ℤ) * S.b + S.h / (sz₀.G : ℤ) + ((sz₀.B : ℤ) * S.nb) * (sz₀.Hk : ℤ) =
          S.h / (sz₀.G : ℤ) + (sz₀.Hk : ℤ) * S.b + ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) * S.nb := by ring
      rw [hidx_eq] at haddr_ev
      refine ⟨by decide, _, haddr_ev, dkv_sem_store_valid hC hpre_all F₀ true hsem_rng rfl⟩
  · cases hchk_op

private theorem valid_l2139 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx : ℤ}
    (S : LptCtx L sz₀ cx) (E : LptEnv L sz₀ env cx)
    (hit10 : env (.iter 10) = some S.mStart)
    {vc : SymLoopVCExt} (hvc_chk : checkL2139 vc = true) :
    vc.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc0, epc1, epcTail, entryRegs, tStep, tCur, bodyRegs, mcCond, nmCond, ops1, rfl,
    hne_chk, hlt_chk, htStep, htCur, hmcCond, hnmCond, he6103, he6104, hb6103, hb6104, hops1⟩ :=
    checkL2139_elim hvc_chk
  unfold SymLoopVCExt.Valid; intro hpc_entry
  have hne_p1 : (sz₀.NM : ℤ) ≠ S.mMin + 1 :=
    eval_isNmNeMMinP1Pc F₀ S E hne_chk (hpc_entry epc0 List.mem_cons_self)
  have hmn_lt : S.mMin < (sz₀.NM : ℤ) :=
    eval_isMMinLtNmPc F₀ S E hlt_chk (hpc_entry epc1 (List.mem_cons_of_mem _ List.mem_cons_self))
  have hms_nn : 0 ≤ S.mStart := by rw [S.hmStart_eq]; have := S.hmMin_rng.1; omega
  have hms_ge2 : S.mStart + 2 ≤ (sz₀.NM : ℤ) := by rw [S.hmStart_eq]; omega
  have hms_even : ((sz₀.NM : ℤ) - S.mStart) % 2 = 0 := by rw [S.hmStart_eq]; omega
  have hNM_le := S.hNM_le
  have hNMBH_le : (sz₀.NM : ℤ) * (sz₀.B : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNM_B_H_le
  have hHB_nn : 0 ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have lookup2 : ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
      ([((3, 6103), tStep), ((3, 6104), tCur)] : List (RegKey × SymTerm)).lookup (tyCode τ, i) = some tInv →
      (τ = .bits .w32 ∧ i = 6103 ∧ tInv = tStep) ∨
      (τ = .bits .w32 ∧ i = 6104 ∧ tInv = tCur) := by
    intro τ i tInv hlu
    have hτ3 : tyCode τ = 3 → τ = .bits .w32 := by
      cases τ with
      | pred => simp [tyCode]
      | bits w => cases w <;> simp [tyCode]
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6103)) = true
    · rw [h1] at hlu
      have h1' : tyCode τ = 3 ∧ i = 6103 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ3 h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · simp only [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6104)) = true
      · rw [h2] at hlu
        have h2' : tyCode τ = 3 ∧ i = 6104 := by simpa [BEq.beq] using h2
        exact Or.inr ⟨hτ3 h2'.1, h2'.2, Option.some.inj hlu.symm⟩
      · simp only [Bool.eq_false_iff.mpr h2] at hlu; cases hlu
  refine ⟨fun k => S.mStart + 2 * (k : ℤ) + 2 ≤ (sz₀.NM : ℤ), by omega, ?_, ?_⟩
  · -- Entry invariant at `k = 0`
    intro τ i tInv hlu z hz
    rcases lookup2 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · unfold isStep16kTerm at htStep; split at htStep
      · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          toSigned_w32_eq (x := 0) (by omega) (by omega),
          toSigned_w32_eq (x := 16384) (by omega) (by omega), Option.some.injEq] at hz
        have hz0 : z = 0 := by simp at hz; omega
        subst hz0
        split at he6103
        · next hget => rw [hget]; rfl
        · cases he6103
      · cases htStep
    · unfold isMCurTerm at htCur; split at htCur
      · simp only [SymTerm.eval, updEnv, show Var.iter 10 ≠ Var.iter 1 by decide, ↓reduceIte, hit10,
          Fn2.eval, IBin.eval, ITy.read,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          toSigned_w32_eq (x := 0) (by omega) (by omega),
          toSigned_w32_eq (x := 2) (by omega) (by omega),
          toSigned_w32_eq hms_nn (by omega : S.mStart < 2 ^ 31),
          zero_mul, Int.zero_emod, add_zero, Option.some.injEq] at hz
        have hz_eq : z = S.mStart := by
          rw [Int.emod_eq_of_lt hms_nn (by simp only [Width.bits]; omega)] at hz; exact hz.symm
        subst hz_eq
        exact eval_isMStartTerm F₀ S E hmn_lt he6104
      · cases htCur
  · -- Inductive step + 6 ops at iteration `k`
    intro k hk_inv
    let envK := updEnv env (.iter 1) (some (k : ℤ))
    have EK : LptEnv L sz₀ envK cx := lptEnv_updIter E 1 (some (k : ℤ))
    have hK_it1 : envK (.iter 1) = some (k : ℤ) := by simp [envK, updEnv]
    have hK_it10 : envK (.iter 10) = some S.mStart := by simp [envK, updEnv, hit10]
    have hk_le : (k : ℤ) ≤ 8192 := by omega
    have eval_step16k : ∀ t, isStep16kTerm t = true → t.eval envK = some ((k : ℤ) * 16384) := by
      intro t ht; unfold isStep16kTerm at ht; split at ht
      · simp only [SymTerm.eval, hK_it1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (Int.natCast_nonneg k) (by omega : (k : ℤ) < 2 ^ 31),
          toSigned_w32_eq (x := 16384) (by omega) (by omega)]
        congr 1; exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
      · cases ht
    have eval_mCur : ∀ t, isMCurTerm t = true → t.eval envK = some (S.mStart + 2 * (k : ℤ)) := by
      intro t ht; unfold isMCurTerm at ht; split at ht
      · have h2k_m : ((k : ℤ) * 2) % 2 ^ Width.w32.bits = 2 * (k : ℤ) := by
          rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
        simp only [SymTerm.eval, hK_it1, hK_it10, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (Int.natCast_nonneg k) (by omega : (k : ℤ) < 2 ^ 31),
          toSigned_w32_eq (x := 2) (by omega) (by omega),
          h2k_m, toSigned_w32_eq hms_nn (by omega : S.mStart < 2 ^ 31),
          toSigned_w32_eq (x := 2 * (k : ℤ)) (by omega) (by omega)]
        congr 1; exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
      · cases ht
    have eval_mwBase : ∀ t, isLoopMwBase t = true →
        t.eval envK = some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 +
          ((S.mStart + 2 * (k : ℤ)) * 8192 + 4096)) * 4) % 2 ^ 64) := by
      intro t ht; unfold isLoopMwBase at ht; split at ht
      · next hb ms st =>
        simp only [Bool.and_eq_true] at ht
        have hhb_ev := eval_isHeadBatchSumYZ F₀ S EK ht.1.1
        have hms_ev := eval_isMStartTerm F₀ S EK hmn_lt ht.1.2
        have hst_ev := eval_step16k st ht.2
        have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 })
              (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13)) st)
            (.const 4)).eval envK = some (((S.mStart + 2 * (k : ℤ)) * 8192 * 4) % 2 ^ 64) := by
          have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
          have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
          have hsh_m : (S.mStart * 8192) % 2 ^ 32 = S.mStart * 8192 := Int.emod_eq_of_lt (by omega) (by omega)
          have hsum_eq : S.mStart * 8192 + (k : ℤ) * 16384 = (S.mStart + 2 * (k : ℤ)) * 8192 := by ring
          have hsum_m : ((S.mStart + 2 * (k : ℤ)) * 8192) % 2 ^ 32 = (S.mStart + 2 * (k : ℤ)) * 8192 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          simp only [SymTerm.eval, hms_ev, hst_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hsh13, hsh_m,
            toSigned_w32_eq (by omega : 0 ≤ S.mStart * 8192) (by omega),
            toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
            hsum_eq, hsum_m,
            toSigned_w32_eq (by omega : 0 ≤ (S.mStart + 2 * (k : ℤ)) * 8192) (by omega),
            toSigned_w32_eq (x := 4) (by omega) (by omega)]
          rfl
        have hstep := add_shl2_c_mw_mod64 (paramInt L 64 .w64)
          (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) 16384 ((S.mStart + 2 * (k : ℤ)) * 8192)
        have hrew : (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) * 4 + 16384 +
            (S.mStart + 2 * (k : ℤ)) * 8192 * 4) =
            (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 +
              ((S.mStart + 2 * (k : ℤ)) * 8192 + 4096)) * 4) := by ring
        rw [hrew] at hstep
        change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.var (.param 64 .w64))
              (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
            (.const 16384)).eval envK).bind (fun vb =>
          ((SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 })
              (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13)) st)
            (.const 4)).eval envK).bind fun vmw =>
            Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb vmw) = _
        rw [hmw]
        simp only [SymTerm.eval, EK.hp64, hhb_ev, Option.bind_eq_bind, Option.bind_some]
        exact hstep
      · cases ht
    have hcond_ev : (SymTerm.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) mcCond (.const 2)) nmCond).eval envK =
        some (if S.mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) then 1 else 0) := by
      have hmc := eval_mCur mcCond hmcCond
      have hnm := eval_isNmTerm F₀ S EK hnmCond
      have hp2_m : (S.mStart + 2 * (k : ℤ) + 2) % 2 ^ Width.w32.bits = S.mStart + 2 * (k : ℤ) + 2 :=
        Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
      simp only [SymTerm.eval, hmc, hnm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : 0 ≤ S.mStart + 2 * (k : ℤ)) (by omega),
        toSigned_w32_eq (x := 2) (by omega) (by omega),
        hp2_m, toSigned_w32_eq (by omega : 0 ≤ S.mStart + 2 * (k : ℤ) + 2) (by omega),
        toSigned_w32_eq (Int.natCast_nonneg _) (by omega : (sz₀.NM : ℤ) < 2 ^ 31)]
      by_cases hlt : S.mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) <;> simp [hlt]
    refine ⟨envK, fun v hv => by simp [envK, updEnv, hv 1 List.mem_cons_self], hK_it1,
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · -- All 6 loop-body writes: 4 `dQaccum` bulkReduce + 2 `dq_semaphore` red.global
      intro op hop
      have hop_chk := hops1 op hop
      unfold checkL2139Op at hop_chk; split at hop_chk
      · next s pc addr =>
        intro _
        unfold isLoopDqAddr at hop_chk; split at hop_chk
        · next hb mc =>
          simp only [Bool.and_eq_true] at hop_chk
          have hhb_ev := eval_isHeadBatchSumZY F₀ S EK hop_chk.1
          have hmc_ev := eval_mCur mc hop_chk.2
          set baseLin : ℤ := (S.mStart + 2 * (k : ℤ)) * 8192
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          have hbase_lt31 : baseLin < 2 ^ 31 := by omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 64 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    hb (.app1 (.cvt true .w32 true .w64 .w64)
                      (.app2 (.shl { basic := .b, width := .w32 }) mc (.const 13))))
                  (.const 2))).eval envK =
              some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 +
                S.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
            have hm_eq : ((S.mStart + 2 * (k : ℤ)) * 8192) % 2 ^ 32 = baseLin := Int.emod_eq_of_lt (by omega) (by omega)
            have hstep := add_shl2_mod64 (paramInt L 64 .w64) (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64) baseLin
            simp only [SymTerm.eval, EK.hp64, hhb_ev, hmc_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.bind_assoc,
              Fn2.eval, Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, hsh13, hm_eq, Int.emod_eq_of_lt hbase_rng.1 (by omega : baseLin < 2 ^ 32),
              toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
            simpa only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, hw64] using hstep
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ S.hh_rng S.hb_rng hbase_rng rfl⟩
        · next base c =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hop_chk
          obtain ⟨hc_cases, hbase_chk⟩ := hop_chk
          have hbase_ev := eval_mwBase base hbase_chk
          have hc_div : (c = 16384 ∧ c / 4 = 4096) ∨ (c = 32768 ∧ c / 4 = 8192) := by
            rcases hc_cases with rfl | rfl <;> omega
          set baseLin : ℤ := (S.mStart + 2 * (k : ℤ)) * 8192 + 4096 + c / 4
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by
            rcases hc_div with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) base (.const c)).eval envK =
              some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            simp only [SymTerm.eval, hbase_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw64]
            congr 1
            rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
            congr 1
            have hc4 : c / 4 * 4 = c := by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
            dsimp only [baseLin]; linarith
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ S.hh_rng S.hb_rng hbase_rng rfl⟩
        · have hbase_ev := eval_mwBase addr hop_chk
          set baseLin : ℤ := (S.mStart + 2 * (k : ℤ)) * 8192 + 4096
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          refine ⟨by decide, _, hbase_ev, dq_bulk_store_valid hC hpre_all F₀ S.hh_rng S.hb_rng hbase_rng rfl⟩
      · -- Loop-body `red.global.add.s32` to `dq_semaphore` (`2198`, `2251`)
        next s pc addr =>
        intro _
        unfold isLoopSemAddr at hop_chk; split at hop_chk
        · next sb idxT =>
          simp only [Bool.and_eq_true] at hop_chk
          obtain ⟨hsb_chk, hidx_chk⟩ := hop_chk
          have hsb_ev := eval_isSemBase F₀ S EK hsb_chk
          have hidx_cases : ∃ mB : ℤ, (mB = S.mStart + 2 * (k : ℤ) ∨ mB = S.mStart + 2 * (k : ℤ) + 1) ∧
              idxT.eval envK = some ((((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * mB) := by
            unfold isLoopSemIdx at hidx_chk; split at hidx_chk
            · next hbm mc =>
              simp only [Bool.and_eq_true] at hidx_chk
              have hhbm := eval_isSemHB F₀ S EK hidx_chk.1
              have hmc := eval_mCur mc hidx_chk.2
              have hprod_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ)) < 2 ^ 31 := by
                have := sem_idx_lt S.hh_rng S.hb_rng (mBlock := S.mStart + 2 * (k : ℤ)) (NM := (sz₀.NM : ℤ)) ⟨by omega, by omega⟩
                have h1 : S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b ≥ 0 :=
                  add_nonneg S.hh_rng.1 (Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1)
                nlinarith
              refine ⟨S.mStart + 2 * (k : ℤ), Or.inl rfl, ?_⟩
              simp only [SymTerm.eval, hhbm, hmc, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq hHB_nn S.hHB_lt31,
                toSigned_w32_eq (x := S.mStart + 2 * (k : ℤ)) (by omega) (by omega)]
              congr 1; exact Int.emod_eq_of_lt (Int.mul_nonneg hHB_nn (by omega)) (by simp only [Width.bits]; omega)
            · next hbm1 mc hbm2 =>
              simp only [Bool.and_eq_true] at hidx_chk
              have hhbm1 := eval_isSemHB F₀ S EK hidx_chk.1.1
              have hmc := eval_mCur mc hidx_chk.1.2
              have hhbm2 := eval_isSemHB F₀ S EK hidx_chk.2
              have hprod1_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ) + 1) < 2 ^ 31 := by
                have := sem_idx_lt S.hh_rng S.hb_rng (mBlock := S.mStart + 2 * (k : ℤ) + 1) (NM := (sz₀.NM : ℤ)) ⟨by omega, by omega⟩
                have h1 : S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b ≥ 0 :=
                  add_nonneg S.hh_rng.1 (Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1)
                nlinarith
              have hprod0_nn : 0 ≤ (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ)) :=
                Int.mul_nonneg hHB_nn (by omega)
              have hprod0_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ)) < 2 ^ 31 := by nlinarith
              have hm0 : ((((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ))) % 2 ^ Width.w32.bits =
                  (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ)) :=
                Int.emod_eq_of_lt hprod0_nn (by simp only [Width.bits]; omega)
              refine ⟨S.mStart + 2 * (k : ℤ) + 1, Or.inr rfl, ?_⟩
              simp only [SymTerm.eval, hhbm1, hmc, hhbm2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq hHB_nn S.hHB_lt31,
                toSigned_w32_eq (x := S.mStart + 2 * (k : ℤ)) (by omega) (by omega),
                hm0, toSigned_w32_eq hprod0_nn hprod0_lt31]
              congr 1
              rw [show (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ)) + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) =
                  (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (S.mStart + 2 * (k : ℤ) + 1) by ring]
              exact Int.emod_eq_of_lt (Int.mul_nonneg hHB_nn (by omega)) (by simp only [Width.bits]; omega)
            · cases hidx_chk
          obtain ⟨mB, hmB_cases, hidx_ev⟩ := hidx_cases
          have hmB_rng : 0 ≤ mB ∧ mB < (sz₀.NM : ℤ) := by rcases hmB_cases with rfl | rfl <;> omega
          have hsem_rng := sem_idx_lt S.hh_rng S.hb_rng hmB_rng
          set offM : ℤ := (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * mB
          have hoffM_nn : 0 ≤ offM := Int.mul_nonneg hHB_nn hmB_rng.1
          have hoffM_lt31 : offM < 2 ^ 31 := by
            have h1 : S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b ≥ 0 :=
              add_nonneg S.hh_rng.1 (Int.mul_nonneg (Int.natCast_nonneg _) S.hb_rng.1)
            nlinarith
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 1000 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    sb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
                  (.const 2))).eval envK =
              some ((paramInt L 1000 .w64 + (S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b + offM) * 4) % 2 ^ 64) := by
            have hw32 : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (S.h + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * S.b) offM
            simp only [SymTerm.eval, EK.hp1000, hsb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
              Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
            exact hstep
          refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hpre_all F₀ hsem_rng rfl⟩
        · cases hop_chk
      · cases hop_chk
    · -- Back-edge
      intro _ hne0
      rw [hcond_ev] at hne0
      have hlt_nm : S.mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) := by
        by_contra hge; simp [hge] at hne0
      have hk1_inv : S.mStart + 2 * ((k + 1 : Nat) : ℤ) + 2 ≤ (sz₀.NM : ℤ) := by push_cast; omega
      refine ⟨hk1_inv, fun τ i tInv hlu z hz => ?_⟩
      rcases lookup2 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · unfold isStep16kTerm at htStep; split at htStep
        · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            toSigned_w32_eq (Int.natCast_nonneg (k + 1)) (by push_cast; omega : ((k + 1 : Nat) : ℤ) < 2 ^ 31),
            toSigned_w32_eq (x := 16384) (by omega) (by omega), Option.some.injEq] at hz
          have hz_eq : z = (k : ℤ) * 16384 + 16384 := by
            rw [Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; simp only [Width.bits]; omega)] at hz
            push_cast at hz; linarith
          subst hz_eq
          split at hb6103
          · next st hget =>
            rw [hget]
            have hst := eval_step16k st hb6103
            simp only [SymTerm.eval, hst, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
              toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
              toSigned_w32_eq (x := 16384) (by omega) (by omega)]
            congr 1; exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
          · cases hb6103
        · cases htStep
      · unfold isMCurTerm at htCur; split at htCur
        · have h2k1_m : (((k + 1 : Nat) : ℤ) * 2) % 2 ^ Width.w32.bits = 2 * (k : ℤ) + 2 := by
            push_cast; rw [show ((k : ℤ) + 1) * 2 = 2 * (k : ℤ) + 2 by ring]
            exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
          simp only [SymTerm.eval, updEnv, show Var.iter 10 ≠ Var.iter 1 by decide, ↓reduceIte, hit10,
            Fn2.eval, IBin.eval, ITy.read,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            toSigned_w32_eq (Int.natCast_nonneg (k + 1)) (by push_cast; omega : ((k + 1 : Nat) : ℤ) < 2 ^ 31),
            toSigned_w32_eq (x := 2) (by omega) (by omega), h2k1_m,
            toSigned_w32_eq hms_nn (by omega : S.mStart < 2 ^ 31),
            toSigned_w32_eq (x := 2 * (k : ℤ) + 2) (by omega) (by omega), Option.some.injEq] at hz
          have hz_eq : z = S.mStart + 2 * (k : ℤ) + 2 := by
            rw [Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)] at hz; linarith
          subst hz_eq
          split at hb6104
          · next mc hget =>
            rw [hget]
            have hmc := eval_mCur mc hb6104
            simp only [SymTerm.eval, hmc, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
              toSigned_w32_eq (by omega : 0 ≤ S.mStart + 2 * (k : ℤ)) (by omega),
              toSigned_w32_eq (x := 2) (by omega) (by omega)]
            congr 1; exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)
          · cases hb6104
        · cases htCur

/-! ## 5. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`4a765dea3e`, GQA=1, causal LPT=1, det=1):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, `L.cluster = ⟨1, 1, 1⟩`, any initial
global memory `M₀` with `M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address,
EVERY multi-CTA `SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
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
  cases hfp : fpExecStmtExt adList loopHints [] [] [] FpTree.empty [] 0 body with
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
          obtain ⟨⟨⟨⟨hexOut, hroNil⟩, hshNil⟩, hops_chk⟩, hvc0_chk, hvc1_chk⟩ := hchk
          obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
          have F₀ := extract_pre_facts hC hpre₀
          have hntid_eq : L.ntid = some ⟨384, 1, 1⟩ := hC.1
          have hcta_bounds : ∀ c : Fin m,
              (L.cta c.val).ctaid.x < L.nctaid.x ∧
              (L.cta c.val).ctaid.y < L.nctaid.y ∧
              (L.cta c.val).ctaid.z < L.nctaid.z := by
            intro c
            have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
            have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
            have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
            have hypos : 0 < L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
            have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
              unfold Launch.cta; simp [hcluster, Dim3.size]
            rw [hctaid]; dsimp only [Dim3.pos]
            refine ⟨Nat.mod_lt _ hxpos, Nat.mod_lt _ hypos, ?_⟩
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hxpos hypos)).mpr (by simpa [Nat.mul_comm] using hcm)
          have hmain :=
            sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body)
              (regs := regs) (M₀ := M₀)
              (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
              (hints := loopHints) (assumes := []) (roHints := []) (shflSites := [])
              (sp := fun _ _ _ _ => True)
              hfp
              (by rw [hexOut]; intro h; cases h)
              (fun c tid => by
                set cid := (L.cta c.val).ctaid
                obtain ⟨hcx_lt, _, _⟩ := hcta_bounds c
                change cid.x < L.nctaid.x at hcx_lt
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcx_lt31 : cid.x < 2 ^ 31 := by have := hC.2.1; omega
                have hcx_tot : (cid.x : ℤ) < (sz₀.NN : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) := by
                  rw [F₀.hgx] at hcx_lt
                  have h1 : (cid.x : ℤ) < ((sz₀.NN * (sz₀.Hk * sz₀.G) * sz₀.B : ℕ) : ℤ) := by exact_mod_cast hcx_lt
                  simpa only [Nat.cast_mul] using h1
                have hG_pos_nat : 0 < sz₀.G := by
                  by_contra h
                  have h0 : sz₀.G = 0 := by omega
                  rw [F₀.hgx, h0, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul] at hcx_lt; omega
                have hHq_pos : (0 : ℤ) < ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by
                  exact_mod_cast Nat.mul_pos F₀.hHk_pos hG_pos_nat
                have hB_pos : (0 : ℤ) < (sz₀.B : ℤ) := by exact_mod_cast F₀.hB_pos
                have hNN_pos : 1 ≤ (sz₀.NN : ℤ) := by have := F₀.hNN_eq; have := F₀.hseqk_pos; omega
                have hNN_le : (sz₀.NN : ℤ) ≤ 8192 := by have := F₀.hNN_eq; have := F₀.hseqk_le; omega
                have hNM_pos : 1 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; have := F₀.hseqq_pos; omega
                have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
                have hHB_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                  have hgx_lt : (L.nctaid.x : ℤ) < 2 ^ 31 := by exact_mod_cast hC.2.1
                  rw [F₀.hgx] at hgx_lt
                  have hgx_lt' : (sz₀.NN : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                    have : ((sz₀.NN * (sz₀.Hk * sz₀.G) * sz₀.B : ℕ) : ℤ) < 2 ^ 31 := hgx_lt
                    simpa only [Nat.cast_mul] using this
                  have h1 : (1 : ℤ) * (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) ≤
                      (sz₀.NN : ℤ) * (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) :=
                    Int.mul_le_mul_of_nonneg_right hNN_pos (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
                  linarith
                have hq_rng : 0 ≤ paramInt L 1328 .w32 ∧ paramInt L 1328 .w32 < 2 ^ 31 := by
                  rw [F₀.hp1328_eq]
                  have hHB_nn : 0 ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) :=
                    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
                  have h1 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) / paramInt L 1292 .w32 ≤
                      ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) :=
                    Int.ediv_le_self _ hHB_nn
                  exact ⟨Int.ediv_nonneg hHB_nn (by have := F₀.hp1292_pos; omega), by omega⟩
                have hlpt := lpt_scheduler_bounds_local hB_pos hHq_pos (by omega : (0 : ℤ) < (sz₀.NN : ℤ))
                  F₀.hp1292_pos F₀.hp1304_eq F₀.hp1328_eq F₀.hp1316_eq
                  (Int.natCast_nonneg cid.x) hcx_tot
                dsimp only at hlpt
                obtain ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_ge1, hd_le, hnbR_nn, hnbR_lt,
                  hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt, _, _⟩ := hlpt
                set sec : ℤ := (cid.x : ℤ) / paramInt L 1304 .w32
                set rem : ℤ := (cid.x : ℤ) % paramInt L 1304 .w32
                set d : ℤ := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
                set nbRaw : ℤ := rem / d
                set nb : ℤ := (sz₀.NN : ℤ) - 1 - nbRaw
                set bh : ℤ := sec * paramInt L 1292 .w32 + rem % d
                set b : ℤ := bh / ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
                set h : ℤ := bh % ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
                set mMin : ℤ := max ((paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32) / 64) 0
                set mStart : ℤ := mMin + ((sz₀.NM : ℤ) - mMin) % 2
                have hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16 := by
                  have h0_le := F₀.hseqq_le
                  have h16_pos : 0 < paramInt L 16 .w32 := by rw [F₀.hp16_eq]; exact_mod_cast F₀.hseqk_pos
                  dsimp only [mMin]; omega
                let S : LptCtx L sz₀ (cid.x : ℤ) := {
                  sec, rem, d, nbRaw, nb, bh, b, h, mMin, mStart
                  hcx_rng := ⟨Int.natCast_nonneg _, by exact_mod_cast hcx_lt31⟩
                  hG_pos := hG_pos_nat, hNN_pos, hNN_le, hNM_pos, hNM_le, hHB_lt31, hq_rng
                  hsec_eq := rfl, hsec_rng := ⟨hsec_nn, hsec_le⟩
                  hrem_eq := rfl, hrem_rng := ⟨hrem_nn, hrem_lt⟩
                  hd_eq := rfl, hd_rng := ⟨hd_ge1, hd_le⟩
                  hnbRaw_eq := rfl, hnbRaw_rng := ⟨hnbR_nn, hnbR_lt⟩
                  hnb_eq := rfl, hnb_rng := ⟨by omega, by omega⟩
                  hbh_eq := rfl, hbh_rng := ⟨hbh_nn, hbh_lt⟩
                  hb_eq := rfl, hb_rng := ⟨hb_nn, hb_lt⟩
                  hh_eq := rfl, hh_rng := ⟨hh_nn, hh_lt⟩
                  hmMin_eq := rfl, hmMin_rng, hmStart_eq := rfl
                }
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .iter 10 => some S.mStart
                  | .param off w =>
                    match MemRead.load L.param off w with
                    | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
                    | _ => none
                  | _ => none
                have hok : FpEnvOk (L.cta c.val) tid.val env := {
                  noInit := fun _ _ => rfl
                  sreg32 := fun sr _ v hv z hz => by
                    cases sr <;> simp [env] at hz
                    subst hz
                    simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                      show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                    subst hv; exact ⟨rfl, by dsimp only [cid] at hcx_lt31; omega⟩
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
                have hHk_lt31 : (sz₀.Hk : ℤ) < 2 ^ 31 := by
                  have h1 : (sz₀.Hk : ℤ) ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by
                    exact_mod_cast Nat.le_mul_of_pos_right sz₀.Hk hG_pos_nat
                  have := F₀.hH_lt31; omega
                have E : LptEnv L sz₀ env (cid.x : ℤ) := {
                  hp0 := hparam_env F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp only [Width.bits]; omega)
                  hp8 := by
                    have h := hparam_env F₀.hload_8 (by rw [F₀.hp8_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp8_eq]; have := F₀.hH_lt31; simp only [Width.bits]; omega)
                    rw [F₀.hp8_eq] at h; exact h
                  hp16 := hparam_env F₀.hload_16 (by rw [F₀.hp16_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp16_eq]; have := F₀.hseqk_le; simp only [Width.bits]; omega)
                  hp64 := hparam_env F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                  hp88 := hparam_env F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                  hp96 := hparam_env F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                  hp972 := by
                    have h := hparam_env F₀.hload_972 (by rw [F₀.hp972_eq])
                      (by rw [F₀.hp972_eq]; simp only [Width.bits]; omega)
                    rw [F₀.hp972_eq] at h; exact h
                  hp992 := by
                    have h := hparam_env F₀.hload_992 (by rw [F₀.hp992_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp992_eq]; have := F₀.hB_lt31; simp only [Width.bits]; omega)
                    rw [F₀.hp992_eq] at h; exact h
                  hp1000 := hparam_env F₀.hload_1000 F₀.hp1000_rng.1 F₀.hp1000_rng.2
                  hp1088 := hparam_env F₀.hload_1088 F₀.hp1088_rng.1 F₀.hp1088_rng.2
                  hp1100 := by
                    have h := hparam_env F₀.hload_1100 (by rw [F₀.hp1100_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp1100_eq]; simp only [Width.bits]; omega)
                    rw [F₀.hp1100_eq] at h; exact h
                  hp1112 := hparam_env F₀.hload_1112 F₀.hp1112_rng.1 F₀.hp1112_rng.2
                  hp1120 := hparam_env F₀.hload_1120 F₀.hp1120_rng.1 F₀.hp1120_rng.2
                  hp1128 := hparam_env F₀.hload_1128 F₀.hp1128_rng.1 F₀.hp1128_rng.2
                  hp1152 := hparam_env F₀.hload_1152 F₀.hp1152_rng.1 F₀.hp1152_rng.2
                  hp1160 := hparam_env F₀.hload_1160 F₀.hp1160_rng.1 F₀.hp1160_rng.2
                  hp1168 := by
                    have h := hparam_env F₀.hload_1168 (by rw [F₀.hp1168_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp1168_eq]; have := F₀.hG_lt31; simp only [Width.bits]; omega)
                    rw [F₀.hp1168_eq] at h; exact h
                  hp1172 := hparam_env F₀.hload_1172 F₀.hp1172_rng.1 F₀.hp1172_rng.2
                  hp1176 := hparam_env F₀.hload_1176 F₀.hp1176_rng.1 F₀.hp1176_rng.2
                  hp1184 := hparam_env F₀.hload_1184 F₀.hp1184_rng.1 F₀.hp1184_rng.2
                  hp1192 := hparam_env F₀.hload_1192 F₀.hp1192_rng.1 F₀.hp1192_rng.2
                  hp1200 := by
                    have h := hparam_env F₀.hload_1200 (by rw [F₀.hp1200_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp1200_eq]; have := F₀.hB_lt31; simp only [Width.bits]; omega)
                    rw [F₀.hp1200_eq] at h; exact h
                  hp1268 := by
                    have h := hparam_env F₀.hload_1268 (by rw [F₀.hp1268_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp1268_eq]; simp only [Width.bits]; omega)
                    rw [F₀.hp1268_eq] at h; exact h
                  hp1280 := by
                    have h := hparam_env F₀.hload_1280 (by rw [F₀.hp1280_eq]; exact Nat.cast_nonneg _)
                      (by rw [F₀.hp1280_eq]; have := F₀.hH_lt31; simp only [Width.bits]; omega)
                    rw [F₀.hp1280_eq] at h; exact h
                  hp1284 := hparam_env F₀.hload_1284 F₀.hp1284_rng.1 F₀.hp1284_rng.2
                  hp1288 := hparam_env F₀.hload_1288 F₀.hp1288_rng.1 F₀.hp1288_rng.2
                  hp1292 := hparam_env F₀.hload_1292 (by have := F₀.hp1292_pos; omega)
                    (by have := F₀.hp1292_lt31; simp only [Width.bits]; omega)
                  hp1296 := hparam_env F₀.hload_1296 F₀.hp1296_rng.1 F₀.hp1296_rng.2
                  hp1300 := hparam_env F₀.hload_1300 F₀.hp1300_rng.1 F₀.hp1300_rng.2
                  hp1304 := hparam_env F₀.hload_1304 (by rw [F₀.hp1304_eq]; exact Int.mul_nonneg (by have := F₀.hp1292_pos; omega) (Int.natCast_nonneg _))
                    (by have := F₀.hp1304_lt31; simp only [Width.bits]; omega)
                  hp1308 := hparam_env F₀.hload_1308 F₀.hp1308_rng.1 F₀.hp1308_rng.2
                  hp1312 := hparam_env F₀.hload_1312 F₀.hp1312_rng.1 F₀.hp1312_rng.2
                  hp1316 := hparam_env F₀.hload_1316 (by
                    rw [F₀.hp1316_eq]; split_ifs
                    · omega
                    · exact Int.emod_nonneg _ (by have := F₀.hp1292_pos; omega))
                    (by have := F₀.hp1316_lt31; simp only [Width.bits]; omega)
                  hp1320 := hparam_env F₀.hload_1320 F₀.hp1320_rng.1 F₀.hp1320_rng.2
                  hp1324 := hparam_env F₀.hload_1324 F₀.hp1324_rng.1 F₀.hp1324_rng.2
                  hp1328 := hparam_env F₀.hload_1328 hq_rng.1 (by have := hq_rng.2; simp only [Width.bits]; omega)
                  hcx := rfl
                }
                refine ⟨env, hok, (fun _ h => nomatch h), ?_,
                  (by rw [hroNil]; intro _ h; cases h),
                  (by rw [hshNil]; intro _ h; cases h), ?_⟩
                · intro op hop
                  exact valid_top_op hC hpre_all F₀ S E (hops_chk op hop)
                · rw [hl]; intro vc hvc
                  rcases List.mem_cons.mp hvc with rfl | hvc
                  · -- Loop `1768`: 8 producer TMA loads
                    obtain ⟨epc, er, br, condT, ops0, rfl, hops0⟩ := checkL1768_elim hvc0_chk
                    unfold SymLoopVCExt.Valid
                    refine fun _ => ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 0) (some (k : ℤ)),
                      fun v hv => by simp [updEnv, hv 0 List.mem_cons_self],
                      by simp [updEnv], ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                      fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                    intro op hop
                    have hld := hops0 op hop
                    unfold checkLoadOnly at hld; split at hld
                    · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
                      split_ifs <;> intro _ _ _ _ <;> trivial
                    · cases hld
                  · rcases List.mem_cons.mp hvc with rfl | hvc
                    · -- Loop `2139`: 4 `dQaccum` bulkReduce + 2 `dq_semaphore` red.global
                      exact valid_l2139 hC hpre_all F₀ S E rfl hvc1_chk
                    · cases hvc)
              hm8
              hsteps
          refine ⟨?_, hmain.2.2⟩
          intro a ha
          have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w haw
            rcases haw with ⟨rfl, h32⟩
            have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (h32 sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hdisj ⊢
            rcases hdisj with h1 | h2
            · right; exact_mod_cast h1
            · left; exact_mod_cast h2
          exact hmain.2.1 a hfar (hnp a)

end ConcreteProofs

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdSm90.«4a765dea3e».Concrete
