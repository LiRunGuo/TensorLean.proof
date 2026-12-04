import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-!
Standalone `ProofCore`-only **Concrete** operational-semantics global-memory frame and
footprint proof (`SGridStep*`) for FA-3 `FlashAttnBwdSm90` (`a432c8a67d`:
`kBlockM=64, kBlockN=128, kHeadDim=128, Is_causal=1, Deterministic=0, GQA=0, sm90`,
`SingleTileBwdLPTScheduler`).

Proves directly on the lowered PTX `Stmt` via `sgrid_footprint_of_fpExecExt_noPairStraddle`:
- All 22 top-level global writes (2 `dQaccum` `bulkReduce`, 16 `store_zero` `stv.global` for
  `dK`/`dV` on empty causal tiles, 4 `dK`/`dV` `tmaStore`),
- Both warp-uniform `shfl.sync.idx` broadcasts (site `11` `tidX >>> 5` and site `37` `tidX >>> 7`),
- Loop `1867` (producer `tmaLoad`-only loop),
- Loop `2197` (4 `dQaccum` `bulkReduce` per iteration, 2× unrolled),
stay strictly inside the spec's output cells / output buffer cells, preserving every non-output
byte of `M₀` across all multi-CTA `SGridStep*` schedules.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.a432c8a67d.Concrete

/-! ## 1. Lowered Kernel `Stmt` & Non-Recursive Footprint Checker -/

private def ptxSrc : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptxSrc "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE"

private def isCx : SymTerm → Bool
  | .var (.sreg .ctaidX) => true
  | _ => false

private def isFastDiv (isN : SymTerm → Bool) (oDiv oMul oShr : Nat) : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param od .w32)) (.const 1))
      n1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) n2 (.var (.param om .w32)))
        (.var (.param os .w32))) =>
    od == oDiv && om == oMul && os == oShr && isN n1 && isN n2
  | _ => false

private def isSecTerm (t : SymTerm) : Bool := isFastDiv isCx 1744 1748 1752 t

private def isRemTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1744 .w32)) s) =>
    isSecTerm s
  | _ => false

private def isQLtTerm (t : SymTerm) : Bool := isFastDiv isRemTerm 1732 1736 1740 t
private def isQGeTerm (t : SymTerm) : Bool := isFastDiv isRemTerm 1756 1760 1764 t

private def isCmpSec : SymTerm → Bool
  | .app2 (.setp .lt { basic := .s, width := .w32 }) s (.var (.param 1768 .w32)) => isSecTerm s
  | _ => false

private def isNbTerm : SymTerm → Bool
  | .app3 .selp c a b => isCmpSec c && isQLtTerm a && isQGeTerm b
  | _ => false

private def isBhTerm : SymTerm → Bool
  | .app3 (.madLo { basic := .s, width := .w32 }) (.var (.param 1732 .w32)) s
      (.app2 (.ibin .sub { basic := .s, width := .w32 }) r
        (.app3 .selp c
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1732 .w32)) a)
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1756 .w32)) b))) =>
    isSecTerm s && isRemTerm r && isCmpSec c && isQLtTerm a && isQGeTerm b
  | _ => false

private def isBTerm (t : SymTerm) : Bool := isFastDiv isBhTerm 1720 1724 1728 t

private def isHTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) bh
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 1720 .w32)) b) =>
    isBhTerm bh && isBTerm b
  | _ => false

private def isDiv64 (isX : SymTerm → Bool) : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) x1
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) x2 (.const 31))
          (.const 26)))
      (.const 6) => isX x1 && isX x2
  | _ => false

private def isP0Add63 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 63) => true
  | _ => false

private def isNmTerm (t : SymTerm) : Bool := isDiv64 isP0Add63 t

private def isMMinInner : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32))
          (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)))
        (.var (.param 16 .w32)))
      (.var (.param 972 .w32)) => isNbTerm nb
  | _ => false

private def isMMinTerm : SymTerm → Bool
  | .app2 (.ibin .max { basic := .s, width := .w32 }) x (.const 0) => isDiv64 isMMinInner x
  | _ => false

private def isDiffTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) nm mm => isNmTerm nm && isMMinTerm mm
  | _ => false

private def isMStartTerm : SymTerm → Bool
  | .app3 .selp
      (.app1 .pnot (.app2 (.pbin .xor)
        (.app2 (.setp .eq { basic := .b, width := .w32 })
          (.app2 (.ibin .and { basic := .b, width := .w32 }) d (.const 1)) (.const 1))
        (.const 0)))
      m1 (.app2 (.ibin .add { basic := .s, width := .w32 }) m2 (.const 1)) =>
    isDiffTerm d && isMMinTerm m1 && isMMinTerm m2
  | _ => false

private def isTxSub : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 4294967168) => true
  | _ => false

private def isTxAdj : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) a
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) b (.const 31)) (.const 28)) =>
    isTxSub a && isTxSub b
  | _ => false

private def isRow0Term : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 }) a (.const 4) => isTxAdj a
  | _ => false

private def isColTerm : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 }) a
        (.app2 (.ibin .and { basic := .b, width := .w32 }) b (.const 536870896)))
      (.const 3) => isTxSub a && isTxAdj b
  | _ => false

private def isWgNzPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0)) => true
  | _ => false

private def isMMinLtNmPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm) => isNmTerm nm && isMMinTerm mm
  | _ => false

private def isMMinNeNm1Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) nm
      (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1))) => isNmTerm nm && isMMinTerm mm
  | _ => false

private def isDqBaseBH : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h)) =>
    isBTerm b && isHTerm h
  | _ => false

private def isDqBaseHB : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b)) =>
    isHTerm h && isBTerm b
  | _ => false

private def isTopDqOff : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 }) mm (.const 13) => isMMinTerm mm
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.app2 (.shl { basic := .b, width := .w32 }) mm (.const 13)) (.const 4096) =>
    isMMinTerm mm
  | _ => false

private def isTopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 }) bh (.app1 (.cvt true .w32 true .w64 .w64) off))
        (.const 2)) => isDqBaseBH bh && isTopDqOff off
  | _ => false

private def parseSzRow32 : SymTerm → Option ℤ
  | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const off) =>
    if isRow0Term r && (0 ≤ off && off ≤ 112) then some off else none
  | r => if isRow0Term r then some 0 else none

private def isSzRow64Base : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.mulWide { basic := .s, width := .w32 }) nb (.const 128))
      (.app1 (.cvt true .w32 true .w64 .w64) r) => isNbTerm nb && isRow0Term r
  | _ => false

private def parseSzRow64 : SymTerm → Option ℤ
  | .app2 (.ibin .add { basic := .s, width := .w64 }) b (.const off) =>
    if isSzRow64Base b && (0 ≤ off && off ≤ 112) then some off else none
  | b => if isSzRow64Base b then some 0 else none

private def isSzColPc : SymTerm → Bool
  | .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) c) => isColTerm c
  | c => isColTerm c

private def checkSzOp (oBase oRowS oHeadS oBatchS oColLim : Nat) (pc : List SymTerm) (addr : SymTerm) : Bool :=
  pc.any isWgNzPc &&
  match pc.head?, addr with
  | some (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ge { basic := .s, width := .w32 }) c (.var (.param oc .w32)))
      (.app2 (.setp .ge { basic := .s, width := .w32 }) r
        (.app2 (.ibin .sub { basic := .s, width := .w32 }) (.var (.param 1096 .w32))
          (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)))))),
    .app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param ob .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param oh .w64)) (.app1 (.cvt true .w32 true .w64 .w64) h))
              (.app1 (.cvt true .w32 true .w64 .w64) col))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param obatch .w64)) (.app1 (.cvt true .w32 true .w64 .w64) b)))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) r64 (.var (.param ors .w64))))
        (.const 1)) =>
    oc == oColLim && ob == oBase && oh == oHeadS && obatch == oBatchS && ors == oRowS &&
    isSzColPc c && isColTerm col && isNbTerm nb && isHTerm h && isBTerm b &&
    match parseSzRow32 r, parseSzRow64 r64 with
    | some o1, some o2 => o1 == o2
    | _, _ => false
  | _, _ => false

private def isK16384 : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 9)) (.const 16384) => true
  | _ => false

private def isMCur : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 10))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 9)) (.const 2)) => true
  | _ => false

private def isMCurOff : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 }) m (.const 13) => isMCur m
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .store _ _ (.const tm) [c0, c1, c2, c3] _ =>
    (tm == 1216 || tm == 1408) &&
    (match c0 with | .const 0 | .const 64 => true | _ => false) &&
    (match c1 with | .app2 (.shl { basic := .b, width := .w32 }) nb (.const 7) => isNbTerm nb | _ => false) &&
    isHTerm c2 && isBTerm c3
  | .memStore _ pc addr .w32 4096 =>
    pc.any isMMinLtNmPc && isTopDqAddr addr
  | .memStore _ pc addr .w64 2 =>
    checkSzOp 1088 1112 1120 1128 1100 pc addr ||
    checkSzOp 1136 1160 1168 1176 1148 pc addr
  | _ => false

private def checkLoopOp : SymTmaOp → Bool
  | .memStore _ _ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 }) bh (.app1 (.cvt true .w32 true .w64 .w64) moff))
        (.const 2))) .w32 4096 =>
    isDqBaseBH bh && isMCurOff moff
  | .memStore _ _ (.app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
          (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
        (.const boff))
      (.app2 (.mulWide { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13)) k16)
        (.const 4))) .w32 4096 =>
    (boff == 16384 || boff == 32768 || boff == 49152) &&
    isDqBaseHB hb && isMStartTerm ms && isK16384 k16
  | _ => false

private def checkShfl (sh : SymShflVC) : Bool :=
  match sh.phase, sh.src with
  | 0, .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5) => true
  | 1, .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7) => true
  | _, _ => false

private def s32T : ITy := { basic := .s, width := .w32 }
private def b32T : ITy := { basic := .b, width := .w32 }
private def k16384T : SymTerm := .app2 (.ibin .mulLo s32T) (.var (.iter 9)) (.const 16384)
private def mCurT : SymTerm := .app2 (.ibin .add s32T) (.var (.iter 10)) (.app2 (.ibin .mulLo s32T) (.var (.iter 9)) (.const 2))
private def mCurOffT : SymTerm := .app2 (.shl b32T) mCurT (.const 13)

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def loopHints : List FpLoopHintExt :=
  [{ site := 1811, iterVar := 0, invModified := [] },
   { site := 1867, iterVar := 1, invModified := [] },
   { site := 1869, iterVar := 2, invModified := [] },
   { site := 1893, iterVar := 3, invModified := [] },
   { site := 1914, iterVar := 4, invModified := [] },
   { site := 1937, iterVar := 5, invModified := [] },
   { site := 1960, iterVar := 6, invModified := [] },
   { site := 1984, iterVar := 7, invModified := [] },
   { site := 2009, iterVar := 8, invModified := [] },
   { site := 2197, iterVar := 9,
     invModified := [((3, 6239), k16384T), ((3, 6241), mCurT), ((3, 6240), mCurOffT)] }]

private def checkL1867 : SymLoopVCExt → Bool
  | .mk 1867 1 [] _ _ [] _ _ false ops0 [] [] => ops0.all checkLoadOnly
  | _ => false

private def checkL2197 : SymLoopVCExt → Bool
  | .mk 2197 9 [] epc er [((3, 6239), tK), ((3, 6241), tM), ((3, 6240), tO)] br cond false ops1 [] [] =>
    epc.any isMMinLtNmPc && epc.any isMMinNeNm1Pc &&
    isK16384 tK && isMCur tM && isMCurOff tO &&
    (match er.get (.bits .w32) 6239 with | .const 0 => true | _ => false) &&
    isMStartTerm (er.get (.bits .w32) 6241) &&
    (match er.get (.bits .w32) 6240 with
     | .app2 (.shl { basic := .b, width := .w32 }) ms (.const 13) => isMStartTerm ms
     | _ => false) &&
    (match br.get (.bits .w32) 6239 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) k16 (.const 16384) => isK16384 k16
     | _ => false) &&
    (match br.get (.bits .w32) 6241 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) m (.const 2) => isMCur m
     | _ => false) &&
    (match br.get (.bits .w32) 6240 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) mo (.const 16384) => isMCurOff mo
     | _ => false) &&
    (match cond with
     | .app2 (.setp .lt { basic := .s, width := .w32 })
         (.app2 (.ibin .add { basic := .s, width := .w32 }) m (.const 2)) nm => isMCur m && isNmTerm nm
     | _ => false) &&
    ops1.all checkLoopOp
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] [11, 37] FpTree.empty [] 0 body with
  | none => false
  | some out =>
    out.exited && out.roLoads.isEmpty &&
    out.shfls.all checkShfl &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1867 vc0 && checkL2197 vc1
    | _ => false

private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1867_elim {vc : SymLoopVCExt} (h : checkL1867 vc = true) :
    ∃ epc er br cnd ops0,
      vc = .mk 1867 1 [] epc er [] br cnd false ops0 [] [] ∧
      ∀ op ∈ ops0, checkLoadOnly op = true := by
  unfold checkL1867 at h; split at h
  · exact ⟨_, _, _, _, _, rfl, List.all_eq_true.mp h⟩
  · cases h

private theorem checkL2197_elim {vc : SymLoopVCExt} (h : checkL2197 vc = true) :
    ∃ epc er tK tM tO br cond ops1,
      vc = .mk 2197 9 [] epc er [((3, 6239), tK), ((3, 6241), tM), ((3, 6240), tO)] br cond false ops1 [] [] ∧
      (∃ p ∈ epc, isMMinLtNmPc p = true) ∧
      (∃ p ∈ epc, isMMinNeNm1Pc p = true) ∧
      isK16384 tK = true ∧ isMCur tM = true ∧ isMCurOff tO = true ∧
      er.get (.bits .w32) 6239 = .const 0 ∧
      isMStartTerm (er.get (.bits .w32) 6241) = true ∧
      (match er.get (.bits .w32) 6240 with
       | .app2 (.shl { basic := .b, width := .w32 }) ms (.const 13) => isMStartTerm ms
       | _ => false) = true ∧
      (match br.get (.bits .w32) 6239 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) k16 (.const 16384) => isK16384 k16
       | _ => false) = true ∧
      (match br.get (.bits .w32) 6241 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) m (.const 2) => isMCur m
       | _ => false) = true ∧
      (match br.get (.bits .w32) 6240 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) mo (.const 16384) => isMCurOff mo
       | _ => false) = true ∧
      (match cond with
       | .app2 (.setp .lt { basic := .s, width := .w32 })
           (.app2 (.ibin .add { basic := .s, width := .w32 }) m (.const 2)) nm => isMCur m && isNmTerm nm
       | _ => false) = true ∧
      ∀ op ∈ ops1, checkLoopOp op = true := by
  unfold checkL2197 at h; split at h
  · next epc er tK tM tO br cond ops1 =>
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    have he6239 : er.get (.bits .w32) 6239 = .const 0 := by
      split at h6
      · next heq => exact heq
      · cases h6
    exact ⟨epc, er, tK, tM, tO, br, cond, ops1, rfl, h1, h2, h3, h4, h5, he6239, h7, h8, h9, h10, h11, h12, h13⟩
  · cases h

/-! ## 2. Pure Integer, Modular & LPT Scheduler Arithmetic Helpers -/

private theorem signedBits_eq_mod64 (x : ℤ) : signedBits .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

private theorem mod64_signed64_stride_local (elemBytes base s1 s2 i1 i2 off : ℤ) :
    (base + (i1 * signedBits .w64 s1 + i2 * signedBits .w64 s2 + off) * elemBytes) % 2 ^ 64 =
      (base + (i1 * s1 + i2 * s2 + off) * elemBytes) % 2 ^ 64 := by
  have h1 : (i1 * signedBits .w64 s1) % 2 ^ 64 = (i1 * s1) % 2 ^ 64 := by
    rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
  have h2 : (i2 * signedBits .w64 s2) % 2 ^ 64 = (i2 * s2) % 2 ^ 64 := by
    rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
  have h12 : (i1 * signedBits .w64 s1 + i2 * signedBits .w64 s2 + off) % 2 ^ 64 =
      (i1 * s1 + i2 * s2 + off) % 2 ^ 64 := by
    rw [Int.add_emod (i1 * signedBits .w64 s1 + i2 * signedBits .w64 s2),
      Int.add_emod (i1 * signedBits .w64 s1), h1, h2,
      ← Int.add_emod (i1 * s1), ← Int.add_emod (i1 * s1 + i2 * s2)]
  rw [Int.add_emod, Int.mul_emod, h12, ← Int.mul_emod, ← Int.add_emod]

private theorem toSigned_w32_eq {x : ℤ} (h0 : 0 ≤ x) (h31 : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  unfold toSigned
  have hb : (2 : ℤ) ^ (Width.w32.bits - 1) = 2 ^ 31 := by decide
  rw [hb]; simp only [show ¬ ((2 : ℤ) ^ 31 ≤ x) by omega, ite_false]

private theorem toSigned_w32_neg {x : ℤ} (hlo : -(2 ^ 31 : ℤ) ≤ x) (hhi : x < 0) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  unfold toSigned
  have h1 : (2 : ℤ) ^ (Width.w32.bits - 1) = 2 ^ 31 := by decide
  have h2 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
  rw [h1, h2]
  have hm : x % 2 ^ 32 = x + 2 ^ 32 := by omega
  rw [hm]; simp only [show (2 : ℤ) ^ 31 ≤ x + 2 ^ 32 by omega, ite_true]; omega

private theorem toSigned_w64_emod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold toSigned
  have h1 : (2 : ℤ) ^ (Width.w64.bits - 1) = 2 ^ 63 := by decide
  have h2 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := by decide
  rw [h1, h2]; split_ifs
  · exact Int.sub_emod_right x (2 ^ 64)
  · rfl

private theorem bitsOf_w32_and_one {x : ℤ} (h0 : 0 ≤ x) (h32 : x < 2 ^ 32) :
    ((bitsOf .w32 x &&& bitsOf .w32 1 : Nat) : ℤ) = x % 2 := by
  have hx : bitsOf .w32 x = x.toNat := by
    unfold bitsOf; rw [show (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 by decide, Int.emod_eq_of_lt h0 h32]
  have h1 : bitsOf .w32 1 = 1 := by decide
  rw [hx, h1, Nat.and_one_is_mod]
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  omega

private theorem and_536870896_fin256 :
    ∀ u : Fin 256, (u.val &&& 536870896) = (u.val / 16) * 16 := by decide

private theorem bitsOf_w32_and_536870896 {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 256) :
    ((bitsOf .w32 x &&& bitsOf .w32 536870896 : Nat) : ℤ) = (x / 16) * 16 := by
  have hx : bitsOf .w32 x = x.toNat := by
    unfold bitsOf; rw [show (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 by decide, Int.emod_eq_of_lt h0 (by omega)]
  have hm : bitsOf .w32 536870896 = 536870896 := by decide
  rw [hx, hm]
  have hltN : x.toNat < 256 := by omega
  have hfin := and_536870896_fin256 ⟨x.toNat, hltN⟩
  dsimp only at hfin
  rw [hfin]; omega

private theorem mul_add_mod64_signed (a b c d : ℤ) :
    (toSigned .w64 (toSigned .w64 a * toSigned .w64 (b % 2 ^ 64) % 2 ^ 64) +
     toSigned .w64 (toSigned .w64 c * toSigned .w64 (d % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 =
    (b * a + d * c) % 2 ^ 64 := by
  have hm : ∀ x y : ℤ, (toSigned .w64 x * toSigned .w64 (y % 2 ^ 64)) % 2 ^ 64 = (y * x) % 2 ^ 64 := fun x y => by
    rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm, hm, ← Int.add_emod]

private theorem add_shl2_mod64 (base hb off : ℤ) :
    (toSigned .w64 base +
      toSigned .w64 ((toSigned .w64 (hb % 2 ^ 64) + toSigned .w64 (off % 2 ^ 64)) % 2 ^ 64 *
        2 ^ min (Int.toNat 2) Width.w64.bits % 2 ^ 64)) % 2 ^ 64 =
    (base + (hb + off) * 4) % 2 ^ 64 := by
  have hsh : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hsh]
  have h1 : ((toSigned .w64 (hb % 2 ^ 64) + toSigned .w64 (off % 2 ^ 64)) % 2 ^ 64 * 4) % 2 ^ 64 =
      ((hb + off) * 4) % 2 ^ 64 := by
    rw [Int.mul_emod, Int.emod_emod, Int.add_emod, toSigned_w64_emod, toSigned_w64_emod,
      Int.emod_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, h1, Int.emod_emod, ← Int.add_emod]

private theorem fastDivmod_quotient_pure {d s m n : ℤ}
    (hd1 : 1 < d) (hs0 : 0 ≤ s) (hd_le : d ≤ 2 ^ (s.toNat + 1))
    (hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d)
    (hn0 : 0 ≤ n) (hn_lt31 : n < 2 ^ 31) :
    (n * m / 2 ^ 32) / 2 ^ s.toNat = n / d := by
  set sn := s.toNat
  have hp32s : (2 : ℤ) ^ 32 * 2 ^ sn = 2 ^ (32 + sn) := by rw [← pow_add]
  have hdiv_nest : (n * m / 2 ^ 32) / 2 ^ sn = n * m / 2 ^ (32 + sn) := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), hp32s]
  rw [hdiv_nest]
  have hrem_m := Int.emod_add_mul_ediv (2 ^ (32 + sn) + d - 1) d
  have hrm0 := Int.emod_nonneg (2 ^ (32 + sn) + d - 1) (by omega : d ≠ 0)
  have hrm1 := Int.emod_lt_of_pos (2 ^ (32 + sn) + d - 1) (by omega : 0 < d)
  have hdm_lo : (2 : ℤ) ^ (32 + sn) ≤ d * m := by rw [hm_eq]; linarith
  have hdm_hi : d * m ≤ 2 ^ (32 + sn) + (d - 1) := by rw [hm_eq]; linarith
  have hpow0 : (0 : ℤ) < 2 ^ (32 + sn) := by positivity
  have hm0 : 0 ≤ m := by nlinarith
  have hrem_n := Int.emod_add_mul_ediv n d
  have hrn0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrn1 := Int.emod_lt_of_pos n (by omega : 0 < d)
  have hq0 : 0 ≤ n / d := Int.ediv_nonneg hn0 (by omega)
  have hlo : (n / d) * 2 ^ (32 + sn) ≤ n * m := by
    have h1 : (n / d) * 2 ^ (32 + sn) ≤ (n / d) * (d * m) := mul_le_mul_of_nonneg_left hdm_lo hq0
    have h2 : (n / d) * (d * m) ≤ (d * (n / d) + n % d) * m := by nlinarith
    rw [show d * (n / d) + n % d = n by linarith] at h2
    linarith
  have hhi : n * m < (n / d + 1) * 2 ^ (32 + sn) := by
    have hp_split : (2 : ℤ) ^ 31 * 2 ^ (sn + 1) = 2 ^ (32 + sn) := by rw [← pow_add]; congr 1; omega
    have hnd : n * (d - 1) < 2 ^ (32 + sn) := by
      have h1 : n * (d - 1) ≤ n * (2 ^ (sn + 1) - 1) := mul_le_mul_of_nonneg_left (by omega) hn0
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hmul : d * (n * m) < d * ((n / d + 1) * 2 ^ (32 + sn)) := by
      have h1 : d * (n * m) = n * (d * m) := by ring
      have h2 : n * (d * m) ≤ n * (2 ^ (32 + sn) + (d - 1)) := mul_le_mul_of_nonneg_left hdm_hi hn0
      have h3 : n * 2 ^ (32 + sn) = (n / d) * d * 2 ^ (32 + sn) + (n % d) * 2 ^ (32 + sn) := by
        have : n = (n / d) * d + n % d := by linarith
        conv_lhs => rw [this]; rw [add_mul]
      have h4 : (n % d) * 2 ^ (32 + sn) ≤ (d - 1) * 2 ^ (32 + sn) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (by omega : (0 : ℤ) ≤ d)
  have hrem_res := Int.emod_add_mul_ediv (n * m) (2 ^ (32 + sn))
  have hrr0 := Int.emod_nonneg (n * m) (by positivity : (2 : ℤ) ^ (32 + sn) ≠ 0)
  have hrr1 := Int.emod_lt_of_pos (n * m) (by positivity : (0 : ℤ) < 2 ^ (32 + sn))
  nlinarith

private theorem lpt_scheduler_bounds {B H NN L2m L2M q L2r x : ℤ}
    (hB : 0 < B) (hH : 0 < H) (hNN : 0 < NN)
    (hL2m : 1 ≤ L2m) (hL2M : L2M = L2m * NN)
    (hq : q = (H * B) / L2m)
    (hL2r : L2r = if (H * B) % L2m = 0 then 1 else (H * B) % L2m)
    (hx0 : 0 ≤ x) (hxlt : x < NN * H * B) :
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
    0 ≤ bh % H ∧ bh % H < H := by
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
      by_contra h0; have h0' : (H * B) % L2m = 0 := by omega
      rw [h0', mul_zero] at hrem_lt_r; omega
    have hd_eq : d = (H * B) % L2m := by
      simp only [d, hnot, ite_false, hL2r, show ¬ ((H * B) % L2m = 0) by omega, ite_false]
    exact ⟨hsq, hmod_pos, hd_eq, by rw [hd_eq]; exact hrem_lt_r⟩
  have hd_bounds : 1 ≤ d ∧ d ≤ L2m := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; omega
    · obtain ⟨_, hmp, hdeq, _⟩ := hcase_not hlt; rw [hdeq]; omega
  have hrem_lt_NNd : rem < NN * d := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; rw [hL2M] at hrem_lt; linarith
    · exact (hcase_not hlt).2.2.2
  have hnb_nn : 0 ≤ nb := Int.ediv_nonneg hrem_nn (by omega)
  have hnb_lt : nb < NN := by rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < d)]; linarith
  have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
  have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
  have hbh_nn : 0 ≤ bh := by have : 0 ≤ sec * L2m := mul_nonneg hsec_nn (by omega); omega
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
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt⟩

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
  hG_eq1      : sz.G = 1
  hD_le       : sz.D ≤ 128
  hDv_le      : sz.Dv ≤ 128
  hD_mod8     : sz.D % 8 = 0
  hDv_mod8    : sz.Dv % 8 = 0
  hgx         : L.nctaid.x = sz.NN * sz.Hk * sz.B
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hload_0     : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_16    : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_64    : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88    : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96    : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_972   : MemRead.load L.param 972 .w32 = some (.int (paramInt L 972 .w32))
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
  hp64_rng    : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ 64
  hp88_rng    : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ 64
  hp96_rng    : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ 64
  hp1088_rng  : 0 ≤ paramInt L 1088 .w64 ∧ paramInt L 1088 .w64 < 2 ^ 64
  hp1112_rng  : 0 ≤ paramInt L 1112 .w64 ∧ paramInt L 1112 .w64 < 2 ^ 64
  hp1120_rng  : 0 ≤ paramInt L 1120 .w64 ∧ paramInt L 1120 .w64 < 2 ^ 64
  hp1128_rng  : 0 ≤ paramInt L 1128 .w64 ∧ paramInt L 1128 .w64 < 2 ^ 64
  hp1136_rng  : 0 ≤ paramInt L 1136 .w64 ∧ paramInt L 1136 .w64 < 2 ^ 64
  hp1160_rng  : 0 ≤ paramInt L 1160 .w64 ∧ paramInt L 1160 .w64 < 2 ^ 64
  hp1168_rng  : 0 ≤ paramInt L 1168 .w64 ∧ paramInt L 1168 .w64 < 2 ^ 64
  hp1176_rng  : 0 ≤ paramInt L 1176 .w64 ∧ paramInt L 1176 .w64 < 2 ^ 64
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
  hp1724_rng  : 0 ≤ paramInt L 1724 .w32 ∧ paramInt L 1724 .w32 < 2 ^ 32
  hp1728_rng  : 0 ≤ paramInt L 1728 .w32 ∧ paramInt L 1728 .w32 < 2 ^ 32
  hfd_head_s  : 1 < (sz.Hk : ℤ) → paramInt L 1728 .w32 ≤ 32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.Hk : ℤ) →
    (if (sz.Hk : ℤ) = 1 then n else (n * paramInt L 1724 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1728 .w32).toNat) = n / (sz.Hk : ℤ)
  hp1736_rng  : 0 ≤ paramInt L 1736 .w32 ∧ paramInt L 1736 .w32 < 2 ^ 32
  hp1740_rng  : 0 ≤ paramInt L 1740 .w32 ∧ paramInt L 1740 .w32 < 2 ^ 32
  hfd_l2m_s   : 1 < paramInt L 1732 .w32 → paramInt L 1740 .w32 ≤ 32
  hfd_l2m     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1732 .w32 →
    (if paramInt L 1732 .w32 = 1 then n else (n * paramInt L 1736 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1740 .w32).toNat) = n / paramInt L 1732 .w32
  hp1748_rng  : 0 ≤ paramInt L 1748 .w32 ∧ paramInt L 1748 .w32 < 2 ^ 32
  hp1752_rng  : 0 ≤ paramInt L 1752 .w32 ∧ paramInt L 1752 .w32 < 2 ^ 32
  hfd_l2M_s   : 1 < paramInt L 1744 .w32 → paramInt L 1752 .w32 ≤ 32
  hfd_l2M     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1744 .w32 →
    (if paramInt L 1744 .w32 = 1 then n else (n * paramInt L 1748 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1752 .w32).toNat) = n / paramInt L 1744 .w32
  hp1760_rng  : 0 ≤ paramInt L 1760 .w32 ∧ paramInt L 1760 .w32 < 2 ^ 32
  hp1764_rng  : 0 ≤ paramInt L 1764 .w32 ∧ paramInt L 1764 .w32 < 2 ^ 32
  hfd_l2r_s   : 1 < paramInt L 1756 .w32 → paramInt L 1764 .w32 ≤ 32
  hfd_l2r     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1756 .w32 →
    (if paramInt L 1756 .w32 = 1 then n else (n * paramInt L 1760 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1764 .w32).toNat) = n / paramInt L 1756 .w32
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) ∧
                (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  htmdK       : ∃ m s0 s1 s2, TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                (m.base : ℤ) = paramInt L 1088 .w64 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64)
  htmdV       : ∃ m s0 s1 s2, TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                (m.base : ℤ) = paramInt L 1136 .w64 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64)

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    ConcretePreFacts L sz := by
  have p0    := cuda_param_facts hC "mainloop.shape_Q[0]" 0 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p16   := cuda_param_facts hC "mainloop.shape_K[0]" 16 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p64   := cuda_param_facts hC "mainloop.mdQaccum" 64 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p88   := cuda_param_facts hC "mainloop.mdQaccum.stride[1]" 88 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p96   := cuda_param_facts hC "mainloop.mdQaccum.stride[2]" 96 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p104  := cuda_param_facts hC "mainloop.qhead_per_khead_divmod.divisor" 104 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p972  := cuda_param_facts hC "mainloop.window_size_right" 972 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p992  := cuda_param_facts hC "mainloop.num_batch" 992 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1088 := cuda_param_facts hC "epilogue.mdK" 1088 (.pointer (.float .bf16)) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1096 := cuda_param_facts hC "epilogue.mdK.shape[0]" 1096 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1100 := cuda_param_facts hC "epilogue.mdK.shape[1]" 1100 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1112 := cuda_param_facts hC "epilogue.mdK.stride[0]" 1112 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1120 := cuda_param_facts hC "epilogue.mdK.stride[2]" 1120 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1128 := cuda_param_facts hC "epilogue.mdK.stride[3]" 1128 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1136 := cuda_param_facts hC "epilogue.mdV" 1136 (.pointer (.float .bf16)) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1148 := cuda_param_facts hC "epilogue.mdV.shape[1]" 1148 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1160 := cuda_param_facts hC "epilogue.mdV.stride[0]" 1160 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1168 := cuda_param_facts hC "epilogue.mdV.stride[2]" 1168 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1176 := cuda_param_facts hC "epilogue.mdV.stride[3]" 1176 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1708 := cuda_param_facts hC "scheduler.block_divmod.divisor" 1708 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1720 := cuda_param_facts hC "scheduler.head_divmod.divisor" 1720 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1724 := cuda_param_facts hC "scheduler.head_divmod.multiplier" 1724 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1728 := cuda_param_facts hC "scheduler.head_divmod.shift_right" 1728 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1732 := cuda_param_facts hC "scheduler.l2_minor_divmod.divisor" 1732 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1736 := cuda_param_facts hC "scheduler.l2_minor_divmod.multiplier" 1736 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1740 := cuda_param_facts hC "scheduler.l2_minor_divmod.shift_right" 1740 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1744 := cuda_param_facts hC "scheduler.l2_major_divmod.divisor" 1744 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1748 := cuda_param_facts hC "scheduler.l2_major_divmod.multiplier" 1748 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1752 := cuda_param_facts hC "scheduler.l2_major_divmod.shift_right" 1752 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1756 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.divisor" 1756 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1760 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.multiplier" 1760 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1764 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.shift_right" 1764 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  have p1768 := cuda_param_facts hC "scheduler.num_hb_quotient" 1768 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => nomatch h)
  rcases hpre.1 with ⟨_, hD_mod8, hDv_mod8, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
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
    p0.2.1, p104.2.1, p992.2.1]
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
      simp only [h12, Option.map_some, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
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
    simp only [p16.2.1, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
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
  obtain ⟨r8, hr8, hs8⟩ : ∃ r8, MemRead.intAt? L.param 8 .w32 = some r8 ∧ signedBits .w32 r8 = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ2_eq_K2 ev_K2
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    exact intAt_signed_of_eq hva hza
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr8, Option.map_some, hs8]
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
  -- Extract LPT scheduler equations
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
      ite_true, ite_false, p16.2.1, hr8, p992.2.1, Option.map_some, hseqk_eq_raw, hs8, hB_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb, htd]⟩
  obtain ⟨r1704, hr1704, hs1704⟩ := htot_eq
  have hgx : L.nctaid.x = sz.NN * sz.Hk * sz.B := by
    have hgx' := hv_g.1
    simp only [not_false_eq_true, ite_true, hr1704, hs1704, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq, SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq,
      not_true_eq_false, ite_false, Spec.Lowering.ite_one_zero_eq_one] at hgx'
    exact_mod_cast (show (L.nctaid.x : ℤ) = ((sz.NN * sz.Hk * sz.B : ℕ) : ℤ) by push_cast at hgx' ⊢; exact hgx')
  have hgy : L.nctaid.y = 1 := by
    have hgy' := hv_g.2.1
    simp only [not_false_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hgy'
    omega
  have hgz : L.nctaid.z = 1 := by
    have hgz' := hv_g.2.2
    simp only [not_false_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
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
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1768.2.1, hr8, p992.2.1, p1732.2.1,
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
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1756.2.1, hr8, p992.2.1, p1732.2.1,
      Option.map_some, hs8, hB_s, hp1732_s_eq, show paramInt L 1732 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva
    simp only [SrcValue.toInt, Option.some.injEq] at hza
    have htm : ((sz.Hk : ℤ) * (sz.B : ℤ)).tmod (paramInt L 1732 .w32) =
        ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 :=
      Int.tmod_eq_emod_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [htm] at hvb
    by_cases hm0 : ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0
    · simp only [hm0, ite_true, show (1 : ℤ) ≠ 0 by decide] at hvb ⊢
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
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr904, Option.map_some, hs904] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc2_eq : (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  -- TMA descriptors for dK (1216) and dV (1408)
  structural_split_ands hv_tma_dkv' => [tdKb, tdKs1, tdKs2, tdKs3, tdVb, tdVs1, tdVs2, tdVs3,
    tdK0, tdK1, tdK2, tdK3, tdV0, tdV1, tdV2, tdV3]
  have desc_of : ∀ (name : String) (off : Nat) (box : List Nat),
      (∃ td, (name, td) ∈ tensorDescs ∧ td.box = box) →
      ∀ ptxName, ptxName = ptxParam0.name → binding name = some (.tensorMap ptxName off .base (.pointer (.float .bf16))) →
      ∃ m, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.box = box := by
    intro name off box ⟨td, hmem, htd⟩ ptxName hpn hbind
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs (name, td) hmem ptxName off (.float .bf16) hbind ptxParam0 hp0_mem hpn.symm
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd⟩
  have htmdK : ∃ m s0 s1 s2, TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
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
    exact ⟨m, s0, s1, s2, htf, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩
  have htmdV : ∃ m s0 s1 s2, TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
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
    exact ⟨m, s0, s1, s2, htf, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩
  exact {
    hB_pos, hHk_pos, hG_eq1, hD_le, hDv_le, hD_mod8, hDv_mod8, hgx, hgy, hgz
    hload_0 := p0.1, hload_16 := p16.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_972 := p972.1
    hload_1088 := p1088.1, hload_1096 := p1096.1, hload_1100 := p1100.1
    hload_1112 := p1112.1, hload_1120 := p1120.1, hload_1128 := p1128.1
    hload_1136 := p1136.1, hload_1148 := p1148.1
    hload_1160 := p1160.1, hload_1168 := p1168.1, hload_1176 := p1176.1
    hload_1720 := p1720.1, hload_1724 := p1724.1, hload_1728 := p1728.1
    hload_1732 := p1732.1, hload_1736 := p1736.1, hload_1740 := p1740.1
    hload_1744 := p1744.1, hload_1748 := p1748.1, hload_1752 := p1752.1
    hload_1756 := p1756.1, hload_1760 := p1760.1, hload_1764 := p1764.1, hload_1768 := p1768.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1
    hp64_rng := ⟨p64.2.2.1, p64.2.2.2⟩, hp88_rng := ⟨p88.2.2.1, p88.2.2.2⟩, hp96_rng := ⟨p96.2.2.1, p96.2.2.2⟩
    hp1088_rng := ⟨p1088.2.2.1, p1088.2.2.2⟩, hp1112_rng := ⟨p1112.2.2.1, p1112.2.2.2⟩
    hp1120_rng := ⟨p1120.2.2.1, p1120.2.2.2⟩, hp1128_rng := ⟨p1128.2.2.1, p1128.2.2.2⟩
    hp1136_rng := ⟨p1136.2.2.1, p1136.2.2.2⟩, hp1160_rng := ⟨p1160.2.2.1, p1160.2.2.2⟩
    hp1168_rng := ⟨p1168.2.2.1, p1168.2.2.2⟩, hp1176_rng := ⟨p1176.2.2.1, p1176.2.2.2⟩
    hp16_eq := hseqk0_eq.symm
    hp972_eq, hp992_eq, hp1096_eq, hp1100_eq, hp1148_eq
    hseqq_eq, hseqq_pos, hseqq_le
    hseqk_eq := fun b => by rw [hseqk_r16 b, ← hseqk0_eq]
    hseqk_pos, hseqk_le
    hNM_eq
    hNN_eq := by rw [hNN_eq_raw, ← hseqk0_eq]
    hp1720_eq, hH_lt31, hB_lt31
    hp1732_pos, hp1732_lt31, hp1744_eq, hp1744_lt31, hp1768_eq, hp1756_eq
    hp1724_rng := ⟨p1724.2.2.1, p1724.2.2.2⟩, hp1728_rng := ⟨p1728.2.2.1, p1728.2.2.2⟩
    hfd_head_s, hfd_head
    hp1736_rng := ⟨p1736.2.2.1, p1736.2.2.2⟩, hp1740_rng := ⟨p1740.2.2.1, p1740.2.2.2⟩
    hfd_l2m_s, hfd_l2m
    hp1748_rng := ⟨p1748.2.2.1, p1748.2.2.2⟩, hp1752_rng := ⟨p1752.2.2.1, p1752.2.2.2⟩
    hfd_l2M_s, hfd_l2M
    hp1760_rng := ⟨p1760.2.2.1, p1760.2.2.2⟩, hp1764_rng := ⟨p1764.2.2.1, p1764.2.2.2⟩
    hfd_l2r_s, hfd_l2r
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

private theorem outputBufferCell_dQaccum {L : Launch 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {b h lin : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hh : 0 ≤ h ∧ h < sz.Hk)
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 8192) :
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

/-- Global write predicate: every global store targets either
1. a 16-bit `dK`/`dV` TMA output cell,
2. a 32-bit `dQaccum` output buffer cell, or
3. a 64-bit `store_zero` word consisting of 4 consecutive 16-bit `dK`/`dV` output cells. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  (w = .w16 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w16) ∨
  (w = .w32 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (a : ℤ) .w32) ∨
  (w = .w64 ∧ ∀ k : Nat, k < 4 → ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((a : ℤ) + 2 * (k : ℤ)) .w16)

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
    {b h baseLin : ℤ}
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hh : 0 ≤ h ∧ h < (sz₀.Hk : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192)
    {a : ℤ}
    (ha : a = (paramInt L 64 .w64 + (b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j : Nat, j < 4096 → AllowedWrite L M₀ (a.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 4096 := by omega
  right; left; refine ⟨rfl, ?_⟩
  intro sz s i hpre
  have F := extract_pre_facts hC hT hdescs hpre
  have hB_eq : (sz.B : ℤ) = (sz₀.B : ℤ) := by rw [← F.hp992_eq, F₀.hp992_eq]
  have hH_eq : (sz.Hk : ℤ) = (sz₀.Hk : ℤ) := by rw [← F.hp1720_eq, F₀.hp1720_eq]
  have hNM_eq : (sz.NM : ℤ) = (sz₀.NM : ℤ) := by rw [F.hNM_eq, ← F₀.hNM_eq]
  have hbc0 := outputBufferCell_dQaccum F (b := b) (h := h) (lin := baseLin)
    ⟨hb.1, by omega⟩ ⟨hh.1, by omega⟩ ⟨hbase.1, by omega⟩
  have hbcJ := outputBufferCell_dQaccum F (b := b) (h := h) (lin := baseLin + (j : ℤ))
    ⟨hb.1, by omega⟩ ⟨hh.1, by omega⟩ ⟨by omega, by omega⟩
  have hin0 := outputBufferCell_inMem (hpre_all sz s i hpre).2 hbc0
  have hmod0 : a = paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
      b * signedBits .w64 (paramInt L 96 .w64) + baseLin) * 4 := by
    rw [ha, show b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + baseLin =
        h * paramInt L 88 .w64 + b * paramInt L 96 .w64 + baseLin by ring,
      ← mod64_signed64_stride_local 4]
    exact Int.emod_eq_of_lt hin0.1 (by simp [Width.bytes] at hin0; omega)
  have ha_nn : 0 ≤ a := by rw [hmod0]; exact hin0.1
  have haddr_eq : ((a.toNat + j * Width.w32.bytes : Nat) : ℤ) =
      paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
        b * signedBits .w64 (paramInt L 96 .w64) + (baseLin + (j : ℤ))) * 4 := by
    push_cast; rw [Int.toNat_of_nonneg ha_nn, hmod0, show (Width.w32.bytes : ℤ) = 4 from rfl]; ring
  rw [haddr_eq]; exact hbcJ

private theorem sz_dK_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {b h row col : ℤ}
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hh : 0 ≤ h ∧ h < (sz₀.Hk : ℤ))
    (hrow : 0 ≤ row ∧ row < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ))
    (hcol : 0 ≤ col ∧ col + 8 ≤ (sz₀.D : ℤ))
    {a : ℤ}
    (ha : a = (paramInt L 1088 .w64 +
      (b * paramInt L 1128 .w64 + row * paramInt L 1112 .w64 +
        h * paramInt L 1120 .w64 + col) * 2) % 2 ^ 64) :
    ∀ j : Nat, j < 2 → AllowedWrite L M₀ (a.toNat + j * Width.w64.bytes) .w64 := by
  intro j hj
  right; right; refine ⟨rfl, fun k hk sz s i hpre => ?_⟩
  have F := extract_pre_facts hC hT hdescs hpre
  have hB_eq : (sz.B : ℤ) = (sz₀.B : ℤ) := by rw [← F.hp992_eq, F₀.hp992_eq]
  have hH_eq : (sz.Hk : ℤ) = (sz₀.Hk : ℤ) := by rw [← F.hp1720_eq, F₀.hp1720_eq]
  have hD_eq : (sz.D : ℤ) = (sz₀.D : ℤ) := by rw [← F.hp1100_eq, F₀.hp1100_eq]
  have hsk_eq : (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) = (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) := by
    rw [← F.hp16_eq, F₀.hp16_eq]
  obtain ⟨m, s0, s1, s2, htf, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩ := F.htmdK
  have hbN : b.toNat < sz.B := by omega
  have hhN : h.toNat < sz.Hk := by omega
  have hrowN : row.toNat < sz.seqlen_k ⟨b.toNat, hbN⟩ := by
    have := F.hseqk_eq ⟨b.toNat, hbN⟩; omega
  have hcol0N : col.toNat < sz.D := by omega
  have hcolKN : col.toNat + 4 * j + k < sz.D := by omega
  have hcell0 := outputCell_dK (M₀ := M₀) F htf hbN hrowN hhN hcol0N
  have hcellK := outputCell_dK (M₀ := M₀) F htf hbN hrowN hhN hcolKN
  have hin0 := outputCell_inMem (hpre_all sz s i hpre).1 hcell0
  have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
  have hh_cast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.1
  have hrow_cast : (row.toNat : ℤ) = row := Int.toNat_of_nonneg hrow.1
  have hcol_cast : (col.toNat : ℤ) = col := Int.toNat_of_nonneg hcol.1
  have hmod0 : a = (m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2 := by
    have h0' : (m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2 =
        (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
          (h.toNat : ℤ) * ((s1 : ℤ) / 2) + (col.toNat : ℤ)) * 2 := by
      rw [hb_cast, hh_cast, hrow_cast, hcol_cast]
    have hmod_step : (paramInt L 1088 .w64 + (b * paramInt L 1128 .w64 + row * paramInt L 1112 .w64 +
        h * paramInt L 1120 .w64 + col) * 2) % 2 ^ 64 =
        ((m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2) % 2 ^ 64 := by
      rw [hbase_eq, hs0_eq, hs1_eq, hs2_eq]
      have hs_b : (b * signedBits .w64 (paramInt L 1128 .w64)) % 2 ^ 64 = (b * paramInt L 1128 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have hs_r : (row * signedBits .w64 (paramInt L 1112 .w64)) % 2 ^ 64 = (row * paramInt L 1112 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have hs_h : (h * signedBits .w64 (paramInt L 1120 .w64)) % 2 ^ 64 = (h * paramInt L 1120 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have h1 : (b * signedBits .w64 (paramInt L 1128 .w64) + row * signedBits .w64 (paramInt L 1112 .w64)) % 2 ^ 64 =
          (b * paramInt L 1128 .w64 + row * paramInt L 1112 .w64) % 2 ^ 64 := by
        rw [Int.add_emod, hs_b, hs_r, ← Int.add_emod]
      have h2 : (b * signedBits .w64 (paramInt L 1128 .w64) + row * signedBits .w64 (paramInt L 1112 .w64) +
          h * signedBits .w64 (paramInt L 1120 .w64)) % 2 ^ 64 =
          (b * paramInt L 1128 .w64 + row * paramInt L 1112 .w64 + h * paramInt L 1120 .w64) % 2 ^ 64 := by
        rw [Int.add_emod, h1, hs_h, ← Int.add_emod]
      have hsum : (b * signedBits .w64 (paramInt L 1128 .w64) + row * signedBits .w64 (paramInt L 1112 .w64) +
          h * signedBits .w64 (paramInt L 1120 .w64) + col) % 2 ^ 64 =
          (b * paramInt L 1128 .w64 + row * paramInt L 1112 .w64 + h * paramInt L 1120 .w64 + col) % 2 ^ 64 := by
        rw [Int.add_emod, h2, ← Int.add_emod]
      rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]
    rw [ha, hmod_step, h0']
    have hlt64 : (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
        (h.toNat : ℤ) * ((s1 : ℤ) / 2) + (col.toNat : ℤ)) * 2 < 2 ^ 64 := by
      have h2 := hin0.2; simp only [Width.bytes] at h2; omega
    exact Int.emod_eq_of_lt hin0.1 hlt64
  have ha_nn : 0 ≤ a := by rw [hmod0, ← hb_cast, ← hh_cast, ← hrow_cast, ← hcol_cast]; exact hin0.1
  have haddr_eq : ((a.toNat + j * Width.w64.bytes : Nat) : ℤ) + 2 * (k : ℤ) =
      (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
        (h.toNat : ℤ) * ((s1 : ℤ) / 2) + ((col.toNat + 4 * j + k : Nat) : ℤ)) * 2 := by
    push_cast; rw [Int.toNat_of_nonneg ha_nn, hmod0, hb_cast, hh_cast, hrow_cast, hcol_cast,
      show (Width.w64.bytes : ℤ) = 8 from rfl]; ring
  rw [haddr_eq]; exact hcellK

private theorem sz_dV_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {b h row col : ℤ}
    (hb : 0 ≤ b ∧ b < (sz₀.B : ℤ))
    (hh : 0 ≤ h ∧ h < (sz₀.Hk : ℤ))
    (hrow : 0 ≤ row ∧ row < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ))
    (hcol : 0 ≤ col ∧ col + 8 ≤ (sz₀.Dv : ℤ))
    {a : ℤ}
    (ha : a = (paramInt L 1136 .w64 +
      (b * paramInt L 1176 .w64 + row * paramInt L 1160 .w64 +
        h * paramInt L 1168 .w64 + col) * 2) % 2 ^ 64) :
    ∀ j : Nat, j < 2 → AllowedWrite L M₀ (a.toNat + j * Width.w64.bytes) .w64 := by
  intro j hj
  right; right; refine ⟨rfl, fun k hk sz s i hpre => ?_⟩
  have F := extract_pre_facts hC hT hdescs hpre
  have hB_eq : (sz.B : ℤ) = (sz₀.B : ℤ) := by rw [← F.hp992_eq, F₀.hp992_eq]
  have hH_eq : (sz.Hk : ℤ) = (sz₀.Hk : ℤ) := by rw [← F.hp1720_eq, F₀.hp1720_eq]
  have hDv_eq : (sz.Dv : ℤ) = (sz₀.Dv : ℤ) := by rw [← F.hp1148_eq, F₀.hp1148_eq]
  have hsk_eq : (sz.seqlen_k ⟨0, F.hB_pos⟩ : ℤ) = (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) := by
    rw [← F.hp16_eq, F₀.hp16_eq]
  obtain ⟨m, s0, s1, s2, htf, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩ := F.htmdV
  have hbN : b.toNat < sz.B := by omega
  have hhN : h.toNat < sz.Hk := by omega
  have hrowN : row.toNat < sz.seqlen_k ⟨b.toNat, hbN⟩ := by
    have := F.hseqk_eq ⟨b.toNat, hbN⟩; omega
  have hcol0N : col.toNat < sz.Dv := by omega
  have hcolKN : col.toNat + 4 * j + k < sz.Dv := by omega
  have hcell0 := outputCell_dV (M₀ := M₀) F htf hbN hrowN hhN hcol0N
  have hcellK := outputCell_dV (M₀ := M₀) F htf hbN hrowN hhN hcolKN
  have hin0 := outputCell_inMem (hpre_all sz s i hpre).1 hcell0
  have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
  have hh_cast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.1
  have hrow_cast : (row.toNat : ℤ) = row := Int.toNat_of_nonneg hrow.1
  have hcol_cast : (col.toNat : ℤ) = col := Int.toNat_of_nonneg hcol.1
  have hmod0 : a = (m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2 := by
    have h0' : (m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2 =
        (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
          (h.toNat : ℤ) * ((s1 : ℤ) / 2) + (col.toNat : ℤ)) * 2 := by
      rw [hb_cast, hh_cast, hrow_cast, hcol_cast]
    have hmod_step : (paramInt L 1136 .w64 + (b * paramInt L 1176 .w64 + row * paramInt L 1160 .w64 +
        h * paramInt L 1168 .w64 + col) * 2) % 2 ^ 64 =
        ((m.base : ℤ) + (b * ((s2 : ℤ) / 2) + row * ((s0 : ℤ) / 2) + h * ((s1 : ℤ) / 2) + col) * 2) % 2 ^ 64 := by
      rw [hbase_eq, hs0_eq, hs1_eq, hs2_eq]
      have hs_b : (b * signedBits .w64 (paramInt L 1176 .w64)) % 2 ^ 64 = (b * paramInt L 1176 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have hs_r : (row * signedBits .w64 (paramInt L 1160 .w64)) % 2 ^ 64 = (row * paramInt L 1160 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have hs_h : (h * signedBits .w64 (paramInt L 1168 .w64)) % 2 ^ 64 = (h * paramInt L 1168 .w64) % 2 ^ 64 := by
        rw [Int.mul_emod, signedBits_eq_mod64, ← Int.mul_emod]
      have h1 : (b * signedBits .w64 (paramInt L 1176 .w64) + row * signedBits .w64 (paramInt L 1160 .w64)) % 2 ^ 64 =
          (b * paramInt L 1176 .w64 + row * paramInt L 1160 .w64) % 2 ^ 64 := by
        rw [Int.add_emod, hs_b, hs_r, ← Int.add_emod]
      have h2 : (b * signedBits .w64 (paramInt L 1176 .w64) + row * signedBits .w64 (paramInt L 1160 .w64) +
          h * signedBits .w64 (paramInt L 1168 .w64)) % 2 ^ 64 =
          (b * paramInt L 1176 .w64 + row * paramInt L 1160 .w64 + h * paramInt L 1168 .w64) % 2 ^ 64 := by
        rw [Int.add_emod, h1, hs_h, ← Int.add_emod]
      have hsum : (b * signedBits .w64 (paramInt L 1176 .w64) + row * signedBits .w64 (paramInt L 1160 .w64) +
          h * signedBits .w64 (paramInt L 1168 .w64) + col) % 2 ^ 64 =
          (b * paramInt L 1176 .w64 + row * paramInt L 1160 .w64 + h * paramInt L 1168 .w64 + col) % 2 ^ 64 := by
        rw [Int.add_emod, h2, ← Int.add_emod]
      rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]
    rw [ha, hmod_step, h0']
    have hlt64 : (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
        (h.toNat : ℤ) * ((s1 : ℤ) / 2) + (col.toNat : ℤ)) * 2 < 2 ^ 64 := by
      have h2 := hin0.2; simp only [Width.bytes] at h2; omega
    exact Int.emod_eq_of_lt hin0.1 hlt64
  have ha_nn : 0 ≤ a := by rw [hmod0, ← hb_cast, ← hh_cast, ← hrow_cast, ← hcol_cast]; exact hin0.1
  have haddr_eq : ((a.toNat + j * Width.w64.bytes : Nat) : ℤ) + 2 * (k : ℤ) =
      (m.base : ℤ) + ((b.toNat : ℤ) * ((s2 : ℤ) / 2) + (row.toNat : ℤ) * ((s0 : ℤ) / 2) +
        (h.toNat : ℤ) * ((s1 : ℤ) / 2) + ((col.toNat + 4 * j + k : Nat) : ℤ)) * 2 := by
    push_cast; rw [Int.toNat_of_nonneg ha_nn, hmod0, hb_cast, hh_cast, hrow_cast, hcol_cast,
      show (Width.w64.bytes : ℤ) = 8 from rfl]; ring
  rw [haddr_eq]; exact hcellK

/-! ## 4. Symbolic Term Evaluators & Loop / Op Validity -/

private theorem eval_isFastDiv {env : Var → Option ℤ} {isN : SymTerm → Bool}
    {oDiv oMul oShr : Nat} {d m s nv : ℤ}
    (hpD : env (.param oDiv .w32) = some d)
    (hpM : env (.param oMul .w32) = some m)
    (hpS : env (.param oShr .w32) = some s)
    (hN : ∀ t, isN t = true → t.eval env = some nv)
    (hd_pos : 0 < d) (hd_lt31 : d < 2 ^ 31)
    (hm_rng : 0 ≤ m ∧ m < 2 ^ 32)
    (hs_nn : 0 ≤ s) (hs_lt32 : s < 2 ^ 32) (hs_le : 1 < d → s ≤ 32)
    (hn_nn : 0 ≤ nv) (hn_lt31 : nv < 2 ^ 31)
    (hfd : ∀ x : ℤ, 0 ≤ x → x < 2 ^ 31 → 0 < d →
      (if d = 1 then x else (x * m / 2 ^ 32) / 2 ^ s.toNat) = x / d)
    {t : SymTerm} (ht : isFastDiv isN oDiv oMul oShr t = true) :
    t.eval env = some (nv / d) := by
  unfold isFastDiv at ht; split at ht
  · next od n1 n2 om os =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hn1⟩, hn2⟩ := ht
    have he1 := hN n1 hn1
    have he2 := hN n2 hn2
    have hfd' := hfd nv hn_nn hn_lt31 hd_pos
    by_cases hd1 : d = 1
    · simp only [SymTerm.eval, hpD, hpM, hpS, he1, he2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.eval,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ d) hd_lt31,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega),
        hd1, decide_true, ↓reduceIte, one_ne_zero, not_false_eq_true, Int.ediv_one]
    · have hs32 : s ≤ 32 := hs_le (by omega)
      have hmin : min s.toNat Width.w32.bits = s.toNat := by simp [Width.bits]; omega
      have hq_nn : 0 ≤ nv * m / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hn_nn hm_rng.1) (by norm_num)
      have hq_lt : nv * m / 2 ^ 32 < 2 ^ 32 :=
        Int.ediv_lt_of_lt_mul (by norm_num) (by nlinarith)
      have hq_mod : (nv * m / 2 ^ 32) % 2 ^ Width.w32.bits = nv * m / 2 ^ 32 :=
        Int.emod_eq_of_lt hq_nn (by simp [Width.bits]; omega)
      have hres_nn : 0 ≤ (nv * m / 2 ^ 32) / 2 ^ s.toNat :=
        Int.ediv_nonneg hq_nn (by positivity)
      have hres_lt : (nv * m / 2 ^ 32) / 2 ^ s.toNat < 2 ^ 32 := by
        have h1 : (nv * m / 2 ^ 32) / 2 ^ s.toNat ≤ nv * m / 2 ^ 32 :=
          Int.ediv_le_self _ hq_nn
        omega
      simp only [hd1, ite_false] at hfd'
      simp only [SymTerm.eval, hpD, hpM, hpS, he1, he2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.eval,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ d) hd_lt31,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega),
        hd1, decide_false, ↓reduceIte, not_true_eq_false, reduceCtorEq, zero_ne_one,
        show (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 by decide,
        Int.emod_eq_of_lt hn_nn (by omega : nv < 2 ^ 32),
        Int.emod_eq_of_lt hm_rng.1 hm_rng.2,
        Int.emod_eq_of_lt hs_nn hs_lt32,
        Int.emod_eq_of_lt hq_nn hq_lt,
        hmin, hfd', Int.emod_eq_of_lt (Int.ediv_nonneg hn_nn (by omega))
          (lt_of_le_of_lt (Int.ediv_le_self d hn_nn) (by omega : nv < 2 ^ 32))]
  · cases ht

private structure LptEnvFacts (L : Launch 𝕜) (sz : Sizes) (env : Var → Option ℤ) (cx : ℤ) : Prop where
  hcx_env   : env (.sreg .ctaidX) = some cx
  hp0       : env (.param 0 .w32) = some (paramInt L 0 .w32)
  hp16      : env (.param 16 .w32) = some (paramInt L 16 .w32)
  hp64      : env (.param 64 .w64) = some (paramInt L 64 .w64)
  hp88      : env (.param 88 .w64) = some (paramInt L 88 .w64)
  hp96      : env (.param 96 .w64) = some (paramInt L 96 .w64)
  hp972     : env (.param 972 .w32) = some 0
  hp1088    : env (.param 1088 .w64) = some (paramInt L 1088 .w64)
  hp1096    : env (.param 1096 .w32) = some (paramInt L 1096 .w32)
  hp1100    : env (.param 1100 .w32) = some (paramInt L 1100 .w32)
  hp1112    : env (.param 1112 .w64) = some (paramInt L 1112 .w64)
  hp1120    : env (.param 1120 .w64) = some (paramInt L 1120 .w64)
  hp1128    : env (.param 1128 .w64) = some (paramInt L 1128 .w64)
  hp1136    : env (.param 1136 .w64) = some (paramInt L 1136 .w64)
  hp1148    : env (.param 1148 .w32) = some (paramInt L 1148 .w32)
  hp1160    : env (.param 1160 .w64) = some (paramInt L 1160 .w64)
  hp1168    : env (.param 1168 .w64) = some (paramInt L 1168 .w64)
  hp1176    : env (.param 1176 .w64) = some (paramInt L 1176 .w64)
  hp1720    : env (.param 1720 .w32) = some (sz.Hk : ℤ)
  hp1724    : env (.param 1724 .w32) = some (paramInt L 1724 .w32)
  hp1728    : env (.param 1728 .w32) = some (paramInt L 1728 .w32)
  hp1732    : env (.param 1732 .w32) = some (paramInt L 1732 .w32)
  hp1736    : env (.param 1736 .w32) = some (paramInt L 1736 .w32)
  hp1740    : env (.param 1740 .w32) = some (paramInt L 1740 .w32)
  hp1744    : env (.param 1744 .w32) = some (paramInt L 1744 .w32)
  hp1748    : env (.param 1748 .w32) = some (paramInt L 1748 .w32)
  hp1752    : env (.param 1752 .w32) = some (paramInt L 1752 .w32)
  hp1756    : env (.param 1756 .w32) = some (paramInt L 1756 .w32)
  hp1760    : env (.param 1760 .w32) = some (paramInt L 1760 .w32)
  hp1764    : env (.param 1764 .w32) = some (paramInt L 1764 .w32)
  hp1768    : env (.param 1768 .w32) = some (paramInt L 1768 .w32)

private structure LptEvalResult (L : Launch 𝕜) (sz : Sizes) (env : Var → Option ℤ) (cx : ℤ) where
  sec : ℤ
  rem : ℤ
  d   : ℤ
  nb  : ℤ
  bh  : ℤ
  b   : ℤ
  h   : ℤ
  mMin : ℤ
  hsec_eq : sec = cx / paramInt L 1744 .w32
  hrem_eq : rem = cx % paramInt L 1744 .w32
  hd_eq   : d = if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
  hnb_eq  : nb = rem / d
  hbh_eq  : bh = sec * paramInt L 1732 .w32 + rem % d
  hb_eq   : b = bh / (sz.Hk : ℤ)
  hh_eq   : h = bh % (sz.Hk : ℤ)
  hmMin_eq : mMin = max 0 ((paramInt L 0 .w32 + nb * 128 - paramInt L 16 .w32) / 64)
  hnb_rng : 0 ≤ nb ∧ nb < (sz.NN : ℤ)
  hb_rng  : 0 ≤ b ∧ b < (sz.B : ℤ)
  hh_rng  : 0 ≤ h ∧ h < (sz.Hk : ℤ)
  hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16
  eval_nb : ∀ t, isNbTerm t = true → t.eval env = some nb
  eval_b  : ∀ t, isBTerm t = true → t.eval env = some b
  eval_h  : ∀ t, isHTerm t = true → t.eval env = some h
  eval_nm : ∀ t, isNmTerm t = true → t.eval env = some (sz.NM : ℤ)
  eval_mMin : ∀ t, isMMinTerm t = true → t.eval env = some mMin

private def build_lpt_eval {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (E : LptEnvFacts L sz env cx)
    (hcx_nn : 0 ≤ cx) (hcx_lt : cx < (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ))
    (hNNHB_lt31 : (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31) :
    LptEvalResult L sz env cx := by
  have hNN_pos : 0 < (sz.NN : ℤ) := by
    by_contra h0; have : (sz.NN : ℤ) = 0 := by omega
    rw [this, zero_mul, zero_mul] at hcx_lt; omega
  have hB_pos : 0 < (sz.B : ℤ) := by exact_mod_cast F.hB_pos
  have hH_pos : 0 < (sz.Hk : ℤ) := by exact_mod_cast F.hHk_pos
  have hcx_lt31 : cx < 2 ^ 31 := by omega
  have hHB_lt31 : (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
    have h1 : 1 * ((sz.Hk : ℤ) * (sz.B : ℤ)) ≤ (sz.NN : ℤ) * ((sz.Hk : ℤ) * (sz.B : ℤ)) :=
      mul_le_mul_of_nonneg_right (by omega) (mul_nonneg (le_of_lt hH_pos) (le_of_lt hB_pos))
    linarith
  have hlb := lpt_scheduler_bounds hB_pos hH_pos hNN_pos F.hp1732_pos F.hp1744_eq F.hp1768_eq F.hp1756_eq hcx_nn hcx_lt
  dsimp only at hlb
  rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt⟩
  set sec : ℤ := cx / paramInt L 1744 .w32
  set rem : ℤ := cx % paramInt L 1744 .w32
  set d   : ℤ := if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
  set nb  : ℤ := rem / d
  set bh  : ℤ := sec * paramInt L 1732 .w32 + rem % d
  set b   : ℤ := bh / (sz.Hk : ℤ)
  set h   : ℤ := bh % (sz.Hk : ℤ)
  have hL2M_pos : 0 < paramInt L 1744 .w32 := by rw [F.hp1744_eq]; nlinarith
  have hq_nn : 0 ≤ paramInt L 1768 .w32 := by rw [F.hp1768_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1768 .w32 < 2 ^ 31 := by
    rw [F.hp1768_eq]
    have : ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 ≤ (sz.Hk : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self _ (by nlinarith)
    omega
  have hp1756_pos : 0 < paramInt L 1756 .w32 := by
    rw [F.hp1756_eq]; split_ifs
    · omega
    · have := Int.emod_nonneg ((sz.Hk : ℤ) * (sz.B : ℤ)) (by omega : paramInt L 1732 .w32 ≠ 0); omega
  have hp1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
    rw [F.hp1756_eq]; split_ifs
    · omega
    · have := Int.emod_lt_of_pos ((sz.Hk : ℤ) * (sz.B : ℤ)) (by omega : 0 < paramInt L 1732 .w32)
      have := F.hp1732_lt31; omega
  have eval_cx : ∀ t, isCx t = true → t.eval env = some cx := fun t ht => by
    unfold isCx at ht; split at ht
    · exact E.hcx_env
    · cases ht
  have eval_sec : ∀ t, isSecTerm t = true → t.eval env = some sec := fun t ht =>
    eval_isFastDiv E.hp1744 E.hp1748 E.hp1752 eval_cx hL2M_pos F.hp1744_lt31
      F.hp1748_rng F.hp1752_rng.1 F.hp1752_rng.2 F.hfd_l2M_s hcx_nn hcx_lt31 F.hfd_l2M ht
  have eval_rem : ∀ t, isRemTerm t = true → t.eval env = some rem := fun t ht => by
    unfold isRemTerm at ht; split at ht
    · next s =>
      have hs := eval_sec s ht
      have hmul_nn : 0 ≤ paramInt L 1744 .w32 * sec := mul_nonneg (by omega) hsec_nn
      have hmul_le : paramInt L 1744 .w32 * sec ≤ cx := by
        have hdm := Int.mul_ediv_add_emod cx (paramInt L 1744 .w32)
        have hrm := Int.emod_nonneg cx (by omega : paramInt L 1744 .w32 ≠ 0)
        change paramInt L 1744 .w32 * sec + rem = cx at hdm; omega
      have hmul_mod : (paramInt L 1744 .w32 * sec) % 2 ^ Width.w32.bits = paramInt L 1744 .w32 * sec :=
        Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
      have hsub_eq : cx - paramInt L 1744 .w32 * sec = rem := by
        have hdm := Int.mul_ediv_add_emod cx (paramInt L 1744 .w32)
        change paramInt L 1744 .w32 * sec + rem = cx at hdm; omega
      simp only [SymTerm.eval, E.hcx_env, E.hp1744, hs, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1744 .w32) F.hp1744_lt31,
        toSigned_w32_eq hsec_nn (by omega : sec < 2 ^ 31),
        hmul_mod, toSigned_w32_eq hcx_nn hcx_lt31, toSigned_w32_eq hmul_nn (by omega : paramInt L 1744 .w32 * sec < 2 ^ 31),
        hsub_eq]
      congr 1; exact Int.emod_eq_of_lt hrem_nn (by simp [Width.bits]; have := F.hp1744_lt31; omega)
    · cases ht
  have hrem_lt31 : rem < 2 ^ 31 := by have := F.hp1744_lt31; omega
  have eval_qLt : ∀ t, isQLtTerm t = true → t.eval env = some (rem / paramInt L 1732 .w32) := fun t ht =>
    eval_isFastDiv E.hp1732 E.hp1736 E.hp1740 eval_rem (by omega) F.hp1732_lt31
      F.hp1736_rng F.hp1740_rng.1 F.hp1740_rng.2 F.hfd_l2m_s hrem_nn hrem_lt31 F.hfd_l2m ht
  have eval_qGe : ∀ t, isQGeTerm t = true → t.eval env = some (rem / paramInt L 1756 .w32) := fun t ht =>
    eval_isFastDiv E.hp1756 E.hp1760 E.hp1764 eval_rem hp1756_pos hp1756_lt31
      F.hp1760_rng F.hp1764_rng.1 F.hp1764_rng.2 F.hfd_l2r_s hrem_nn hrem_lt31 F.hfd_l2r ht
  have eval_cmpSec : ∀ t, isCmpSec t = true → t.eval env = some (if sec < paramInt L 1768 .w32 then 1 else 0) := fun t ht => by
    unfold isCmpSec at ht; split at ht
    · next s =>
      have hs := eval_sec s ht
      simp only [SymTerm.eval, hs, E.hp1768, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hsec_nn (by omega : sec < 2 ^ 31),
        toSigned_w32_eq hq_nn hq_lt31, decide_eq_true_eq]
    · cases ht
  have eval_nb : ∀ t, isNbTerm t = true → t.eval env = some nb := fun t ht => by
    unfold isNbTerm at ht; split at ht
    · next c a b' =>
      simp only [Bool.and_eq_true] at ht
      have hc := eval_cmpSec c ht.1.1
      have ha := eval_qLt a ht.1.2
      have hb' := eval_qGe b' ht.2
      simp only [SymTerm.eval, hc, ha, hb', Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn3.eval]
      by_cases hlt : sec < paramInt L 1768 .w32
      · simp only [hlt, ite_true, one_ne_zero, not_false_eq_true, nb, d]
      · simp only [hlt, ite_false, not_true_eq_false, zero_ne_one, nb, d]
    · cases ht
  have eval_bh : ∀ t, isBhTerm t = true → t.eval env = some bh := fun t ht => by
    unfold isBhTerm at ht; split at ht
    · next s r c a b' =>
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨hs_c, hr_c⟩, hc_c⟩, ha_c⟩, hb_c⟩ := ht
      have hs := eval_sec s hs_c
      have hr := eval_rem r hr_c
      have hc := eval_cmpSec c hc_c
      have ha := eval_qLt a ha_c
      have hb' := eval_qGe b' hb_c
      have hqLt_nn : 0 ≤ rem / paramInt L 1732 .w32 := Int.ediv_nonneg hrem_nn (by omega)
      have hqLt_lt31 : rem / paramInt L 1732 .w32 < 2 ^ 31 :=
        lt_of_le_of_lt (Int.ediv_le_self _ hrem_nn) hrem_lt31
      have hqGe_nn : 0 ≤ rem / paramInt L 1756 .w32 := Int.ediv_nonneg hrem_nn (by omega)
      have hqGe_lt31 : rem / paramInt L 1756 .w32 < 2 ^ 31 :=
        lt_of_le_of_lt (Int.ediv_le_self _ hrem_nn) hrem_lt31
      have hm1_nn : 0 ≤ paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32) := mul_nonneg (by omega) hqLt_nn
      have hm1_le : paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32) ≤ rem := by
        have := Int.mul_ediv_add_emod rem (paramInt L 1732 .w32)
        have := Int.emod_nonneg rem (by omega : paramInt L 1732 .w32 ≠ 0); omega
      have hm2_nn : 0 ≤ paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32) := mul_nonneg (by omega) hqGe_nn
      have hm2_le : paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32) ≤ rem := by
        have := Int.mul_ediv_add_emod rem (paramInt L 1756 .w32)
        have := Int.emod_nonneg rem (by omega : paramInt L 1756 .w32 ≠ 0); omega
      have hm1_mod : (paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32)) % 2 ^ Width.w32.bits =
          paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32) :=
        Int.emod_eq_of_lt hm1_nn (by simp [Width.bits]; omega)
      have hm2_mod : (paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32)) % 2 ^ Width.w32.bits =
          paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32) :=
        Int.emod_eq_of_lt hm2_nn (by simp [Width.bits]; omega)
      have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg rem (by omega)
      have hrm_lt31 : rem % d < 2 ^ 31 := by have := Int.emod_lt_of_pos rem (by omega : 0 < d); have := F.hp1732_lt31; omega
      have hsub_eq : rem - (if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32)
          else paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32)) = rem % d := by
        by_cases hlt : sec < paramInt L 1768 .w32
        · simp only [hlt, ite_true, d]
          have := Int.mul_ediv_add_emod rem (paramInt L 1732 .w32); omega
        · simp only [hlt, ite_false, d]
          have := Int.mul_ediv_add_emod rem (paramInt L 1756 .w32); omega
      have hrm_mod : (rem % d) % 2 ^ Width.w32.bits = rem % d :=
        Int.emod_eq_of_lt hrm_nn (by simp [Width.bits]; omega)
      simp only [SymTerm.eval, E.hp1732, E.hp1756, hs, hr, hc, ha, hb',
        Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, Fn3.eval, ↓reduceIte,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1732 .w32) F.hp1732_lt31,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1756 .w32) hp1756_lt31,
        toSigned_w32_eq hsec_nn (by omega : sec < 2 ^ 31),
        toSigned_w32_eq hrem_nn hrem_lt31,
        toSigned_w32_eq hqLt_nn hqLt_lt31,
        toSigned_w32_eq hqGe_nn hqGe_lt31,
        hm1_mod, hm2_mod]
      by_cases hlt : sec < paramInt L 1768 .w32
      · simp only [hlt, ite_true, Option.bind_some,
          toSigned_w32_eq hm1_nn (by omega : paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32) < 2 ^ 31)]
        have hsub1 : rem - paramInt L 1732 .w32 * (rem / paramInt L 1732 .w32) = rem % d := by
          simpa [hlt] using hsub_eq
        rw [hsub1, hrm_mod]
        congr 1; rw [show paramInt L 1732 .w32 * sec + rem % d = bh by dsimp only [bh]; ring]
        exact Int.emod_eq_of_lt hbh_nn (by simp [Width.bits]; omega)
      · simp only [hlt, ite_false, zero_ne_one, Option.bind_some,
          toSigned_w32_eq hm2_nn (by omega : paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32) < 2 ^ 31)]
        have hsub2 : rem - paramInt L 1756 .w32 * (rem / paramInt L 1756 .w32) = rem % d := by
          simpa [hlt] using hsub_eq
        rw [hsub2, hrm_mod]
        congr 1; rw [show paramInt L 1732 .w32 * sec + rem % d = bh by dsimp only [bh]; ring]
        exact Int.emod_eq_of_lt hbh_nn (by simp [Width.bits]; omega)
    · cases ht
  have hbh_lt31 : bh < 2 ^ 31 := by omega
  have eval_b : ∀ t, isBTerm t = true → t.eval env = some b := fun t ht =>
    eval_isFastDiv E.hp1720 E.hp1724 E.hp1728 eval_bh hH_pos F.hH_lt31
      F.hp1724_rng F.hp1728_rng.1 F.hp1728_rng.2 F.hfd_head_s hbh_nn hbh_lt31 F.hfd_head ht
  have eval_h : ∀ t, isHTerm t = true → t.eval env = some h := fun t ht => by
    unfold isHTerm at ht; split at ht
    · next bhT bT =>
      simp only [Bool.and_eq_true] at ht
      have hbhE := eval_bh bhT ht.1
      have hbE := eval_b bT ht.2
      have hmul_nn : 0 ≤ (sz.Hk : ℤ) * b := mul_nonneg (by omega) hb_nn
      have hmul_le : (sz.Hk : ℤ) * b ≤ bh := by
        have hdm := Int.mul_ediv_add_emod bh (sz.Hk : ℤ)
        have hrm := Int.emod_nonneg bh (by omega : (sz.Hk : ℤ) ≠ 0)
        change (sz.Hk : ℤ) * b + h = bh at hdm; omega
      have hmul_mod : ((sz.Hk : ℤ) * b) % 2 ^ Width.w32.bits = (sz.Hk : ℤ) * b :=
        Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
      have hsub_eq : bh - (sz.Hk : ℤ) * b = h := by
        have hdm := Int.mul_ediv_add_emod bh (sz.Hk : ℤ)
        change (sz.Hk : ℤ) * b + h = bh at hdm; omega
      have hb_lt31 : b < 2 ^ 31 := by have := F.hB_lt31; omega
      simp only [SymTerm.eval, E.hp1720, hbhE, hbE, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ (sz.Hk : ℤ)) F.hH_lt31,
        toSigned_w32_eq hb_nn hb_lt31,
        hmul_mod, toSigned_w32_eq hbh_nn hbh_lt31, toSigned_w32_eq hmul_nn (by omega : (sz.Hk : ℤ) * b < 2 ^ 31),
        hsub_eq]
      congr 1; exact Int.emod_eq_of_lt hh_nn (by simp [Width.bits]; have := F.hH_lt31; omega)
    · cases ht
  have eval_div64 : ∀ {isX : SymTerm → Bool} {v : ℤ},
      (∀ t, isX t = true → t.eval env = some (v % 2 ^ 32)) →
      -(2 ^ 25 : ℤ) ≤ v → v < 2 ^ 25 →
      ∀ t, isDiv64 isX t = true → t.eval env = some ((if 0 ≤ v then v / 64 else (v + 63) / 64) % 2 ^ 32) := by
    intro isX v hX hv_lo hv_hi t ht
    unfold isDiv64 at ht; split at ht
    · next x1 x2 =>
      simp only [Bool.and_eq_true] at ht
      have h1 := hX x1 ht.1
      have h2 := hX x2 ht.2
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
      have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
      have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
      have hsh6 : (2 : ℤ) ^ min (Int.toNat 6) Width.w32.bits = 64 := by decide
      by_cases hv0 : 0 ≤ v
      · have hvm : v % 2 ^ 32 = v := Int.emod_eq_of_lt hv0 (by omega)
        have hd31 : v / 2 ^ 31 = 0 := by omega
        simp only [SymTerm.eval, h1, h2, hvm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh26, hsh6,
          toSigned_w32_eq hv0 (by omega : v < 2 ^ 31), hd31, Int.zero_emod, Int.zero_ediv,
          toSigned_w32_eq (le_refl 0) (by omega : (0 : ℤ) < 2 ^ 31), add_zero, hv0, ite_true]
      · have hv_neg : v < 0 := by omega
        have hd31 : v / 2 ^ 31 = -1 := by omega
        have hm1 : (-1 : ℤ) % 2 ^ 32 = 4294967295 := by norm_num
        have h63 : (4294967295 : ℤ) / 2 ^ 26 % 2 ^ 32 = 63 := by norm_num
        have hts63 : toSigned .w32 ((v + 63) % 2 ^ 32) = v + 63 := by
          by_cases h63p : 0 ≤ v + 63
          · rw [Int.emod_eq_of_lt h63p (by omega)]; exact toSigned_w32_eq h63p (by omega)
          · exact toSigned_w32_neg (by omega) (by omega)
        have hts_v : toSigned .w32 (v % 2 ^ 32) = v := toSigned_w32_neg (by omega) hv_neg
        simp only [SymTerm.eval, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh26, hsh6,
          hts_v, hd31, hm1, h63,
          toSigned_w32_eq (x := 63) (by omega) (by omega),
          hts63, hv0, ite_false]
    · cases ht
  have eval_nm : ∀ t, isNmTerm t = true → t.eval env = some (sz.NM : ℤ) := fun t ht => by
    have hP0 : ∀ u, isP0Add63 u = true → u.eval env = some ((paramInt L 0 .w32 + 63) % 2 ^ 32) := fun u hu => by
      unfold isP0Add63 at hu; split at hu
      · simp only [SymTerm.eval, E.hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (x := paramInt L 0 .w32) (by have := F.hseqq_pos; omega) (by have := F.hseqq_le; omega),
          toSigned_w32_eq (x := 63) (by omega) (by omega),
          show (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 by decide]
      · cases hu
    have hres := eval_div64 hP0 (by have := F.hseqq_pos; omega) (by have := F.hseqq_le; omega) t ht
    simp only [show 0 ≤ paramInt L 0 .w32 + 63 by have := F.hseqq_pos; omega, ite_true, ← F.hNM_eq] at hres
    rw [hres]
    congr 1; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := F.hNM_eq; have := F.hseqq_le; omega)
  set vM : ℤ := paramInt L 0 .w32 + nb * 128 - paramInt L 16 .w32
  have hvM_lo : -(2 ^ 25 : ℤ) ≤ vM := by
    have := F.hseqq_pos; have := F.hseqk_le; have := F.hp16_eq; omega
  have hvM_hi : vM < 2 ^ 25 := by
    have := F.hseqq_le; have := F.hNN_eq; have := F.hseqk_le; have := F.hp16_eq; omega
  set mMin : ℤ := max 0 (vM / 64)
  have hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16 := by
    have := F.hseqq_le; have := F.hNN_eq; have := F.hseqk_le; have := F.hp16_eq; omega
  have eval_mMin : ∀ t, isMMinTerm t = true → t.eval env = some mMin := fun t ht => by
    unfold isMMinTerm at ht; split at ht
    · next x =>
      have hInner : ∀ u, isMMinInner u = true → u.eval env = some (vM % 2 ^ 32) := fun u hu => by
        unfold isMMinInner at hu; split at hu
        · next nbT =>
          have hnbE := eval_nb nbT hu
          have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
          have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
          have hnb128_nn : 0 ≤ nb * 128 := by omega
          have hnb128_lt : nb * 128 < 2 ^ 24 := by have := F.hNN_eq; have := F.hseqk_le; omega
          have hadd_nn : 0 ≤ paramInt L 0 .w32 + nb * 128 := by have := F.hseqq_pos; omega
          have hadd_lt : paramInt L 0 .w32 + nb * 128 < 2 ^ 25 := by have := F.hseqq_le; omega
          have hp16_nn : 0 ≤ paramInt L 16 .w32 := by rw [F.hp16_eq]; exact Nat.cast_nonneg _
          have hp16_lt : paramInt L 16 .w32 < 2 ^ 21 := by rw [F.hp16_eq]; have := F.hseqk_le; omega
          have hts_vM : toSigned .w32 (vM % 2 ^ 32) = vM := by
            by_cases h0 : 0 ≤ vM
            · rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_eq h0 (by omega)
            · exact toSigned_w32_neg (by omega) (by omega)
          simp only [SymTerm.eval, E.hp0, E.hp16, E.hp972, hnbE, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh7,
            Int.emod_eq_of_lt hnb_nn (by omega : nb < 2 ^ 32),
            Int.emod_eq_of_lt hnb128_nn (by omega : nb * 128 < 2 ^ 32),
            toSigned_w32_eq (x := paramInt L 0 .w32) (by have := F.hseqq_pos; omega) (by have := F.hseqq_le; omega),
            toSigned_w32_eq hnb128_nn (by omega : nb * 128 < 2 ^ 31),
            Int.emod_eq_of_lt hadd_nn (by omega : paramInt L 0 .w32 + nb * 128 < 2 ^ 32),
            toSigned_w32_eq hadd_nn (by omega : paramInt L 0 .w32 + nb * 128 < 2 ^ 31),
            toSigned_w32_eq hp16_nn (by omega : paramInt L 16 .w32 < 2 ^ 31),
            show paramInt L 0 .w32 + nb * 128 - paramInt L 16 .w32 = vM from rfl,
            hts_vM, toSigned_w32_eq (x := 0) (le_refl 0) (by omega : (0 : ℤ) < 2 ^ 31), sub_zero]
        · cases hu
      have hx := eval_div64 hInner hvM_lo hvM_hi x ht
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
      simp only [SymTerm.eval, hx, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
        toSigned_w32_eq (le_refl 0) (by omega : (0 : ℤ) < 2 ^ 31)]
      by_cases h0 : 0 ≤ vM
      · have hq0 : 0 ≤ vM / 64 := by omega
        have hqlt : vM / 64 < 2 ^ 16 := by omega
        simp only [h0, ite_true, Int.emod_eq_of_lt hq0 (by omega : vM / 64 < 2 ^ 32),
          toSigned_w32_eq hq0 (by omega : vM / 64 < 2 ^ 31)]
        congr 1; dsimp only [mMin]; rw [show max (vM / 64) 0 = max 0 (vM / 64) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hqle0 : (vM + 63) / 64 ≤ 0 := by omega
        have hts : toSigned .w32 ((vM + 63) / 64 % 2 ^ 32) = (vM + 63) / 64 := by
          by_cases hq0 : (vM + 63) / 64 = 0
          · rw [hq0]; decide
          · exact toSigned_w32_neg (by omega) (by omega)
        simp only [h0, ite_false, hts, show max ((vM + 63) / 64) 0 = 0 by omega, Int.zero_emod]
        congr 1; dsimp only [mMin]; omega
    · cases ht
  exact {
    sec, rem, d, nb, bh, b, h, mMin
    hsec_eq := rfl, hrem_eq := rfl, hd_eq := rfl, hnb_eq := rfl, hbh_eq := rfl, hb_eq := rfl, hh_eq := rfl
    hmMin_eq := rfl, hnb_rng := ⟨hnb_nn, hnb_lt⟩, hb_rng := ⟨hb_nn, hb_lt⟩, hh_rng := ⟨hh_nn, hh_lt⟩
    hmMin_rng, eval_nb, eval_b, eval_h, eval_nm, eval_mMin
  }

attribute [irreducible] build_lpt_eval

private theorem eval_isMStartTerm {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (R : LptEvalResult L sz env cx)
    (hm_le : R.mMin ≤ (sz.NM : ℤ))
    {t : SymTerm} (ht : isMStartTerm t = true) :
    t.eval env = some (R.mMin + ((sz.NM : ℤ) - R.mMin) % 2) := by
  unfold isMStartTerm at ht; split at ht
  · next d m1 m2 =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨hd_c, hm1_c⟩, hm2_c⟩ := ht
    have hm1 := R.eval_mMin m1 hm1_c
    have hm2 := R.eval_mMin m2 hm2_c
    have hNM_le : (sz.NM : ℤ) ≤ 16384 := by have := F.hNM_eq; have := F.hseqq_le; omega
    have hdiff : d.eval env = some ((sz.NM : ℤ) - R.mMin) := by
      unfold isDiffTerm at hd_c; split at hd_c
      · next nm mm =>
        simp only [Bool.and_eq_true] at hd_c
        have hnm := R.eval_nm nm hd_c.1
        have hmm := R.eval_mMin mm hd_c.2
        simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (Nat.cast_nonneg _) (by omega : (sz.NM : ℤ) < 2 ^ 31),
          toSigned_w32_eq R.hmMin_rng.1 (by have := R.hmMin_rng.2; omega)]
        congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; have := R.hmMin_rng.1; omega)
      · cases hd_c
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    have hm1_add : (R.mMin + 1) % 2 ^ 32 = R.mMin + 1 := Int.emod_eq_of_lt (by have := R.hmMin_rng.1; omega) (by have := R.hmMin_rng.2; omega)
    have hmod_m : (((sz.NM : ℤ) - R.mMin) % 2) % 2 ^ 32 = ((sz.NM : ℤ) - R.mMin) % 2 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hdiff_lt32 : (sz.NM : ℤ) - R.mMin < 2 ^ 32 := by have := R.hmMin_rng.1; omega
    simp only [SymTerm.eval, hdiff, hm1, hm2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.eval,
      ↓reduceIte, reduceCtorEq, hw32,
      bitsOf_w32_and_one (by omega : (0 : ℤ) ≤ (sz.NM : ℤ) - R.mMin) hdiff_lt32,
      hmod_m, toSigned_w32_eq R.hmMin_rng.1 (by have := R.hmMin_rng.2; omega),
      toSigned_w32_eq (x := 1) (by omega) (by omega), hm1_add]
    by_cases hodd : ((sz.NM : ℤ) - R.mMin) % 2 = 1
    · simp [hodd]
    · have hev : ((sz.NM : ℤ) - R.mMin) % 2 = 0 := by omega
      simp [hev]
  · cases ht

private theorem eval_isDqBaseBH {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (E : LptEnvFacts L sz env cx) (R : LptEvalResult L sz env cx)
    {t : SymTerm} (ht : isDqBaseBH t = true) :
    t.eval env = some ((R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) % 2 ^ 64) := by
  unfold isDqBaseBH at ht; split at ht
  · next bT hT =>
    simp only [Bool.and_eq_true] at ht
    have hbE := R.eval_b bT ht.1
    have hhE := R.eval_h hT ht.2
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hb_lt31 : R.b < 2 ^ 31 := by have := F.hB_lt31; have := R.hb_rng.2; omega
    have hh_lt31 : R.h < 2 ^ 31 := by have := F.hH_lt31; have := R.hh_rng.2; omega
    have hbm : R.b % 2 ^ Width.w32.bits = R.b := Int.emod_eq_of_lt R.hb_rng.1 (by simp [Width.bits]; omega)
    have hhm : R.h % 2 ^ Width.w32.bits = R.h := Int.emod_eq_of_lt R.hh_rng.1 (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp96, E.hp88, hbE, hhE, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hbm, hhm, toSigned_w32_eq R.hb_rng.1 hb_lt31, toSigned_w32_eq R.hh_rng.1 hh_lt31, hw64]
    congr 1; rw [Int.emod_emod, Int.emod_emod]
    exact mul_add_mod64_signed (paramInt L 96 .w64) R.b (paramInt L 88 .w64) R.h
  · cases ht

private theorem eval_isDqBaseHB {L : Launch 𝕜} {sz : Sizes} {env : Var → Option ℤ} {cx : ℤ}
    (F : ConcretePreFacts L sz) (E : LptEnvFacts L sz env cx) (R : LptEvalResult L sz env cx)
    {t : SymTerm} (ht : isDqBaseHB t = true) :
    t.eval env = some ((R.h * paramInt L 88 .w64 + R.b * paramInt L 96 .w64) % 2 ^ 64) := by
  unfold isDqBaseHB at ht; split at ht
  · next hT bT =>
    simp only [Bool.and_eq_true] at ht
    have hhE := R.eval_h hT ht.1
    have hbE := R.eval_b bT ht.2
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hb_lt31 : R.b < 2 ^ 31 := by have := F.hB_lt31; have := R.hb_rng.2; omega
    have hh_lt31 : R.h < 2 ^ 31 := by have := F.hH_lt31; have := R.hh_rng.2; omega
    have hbm : R.b % 2 ^ Width.w32.bits = R.b := Int.emod_eq_of_lt R.hb_rng.1 (by simp [Width.bits]; omega)
    have hhm : R.h % 2 ^ Width.w32.bits = R.h := Int.emod_eq_of_lt R.hh_rng.1 (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, E.hp88, E.hp96, hhE, hbE, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hbm, hhm, toSigned_w32_eq R.hh_rng.1 hh_lt31, toSigned_w32_eq R.hb_rng.1 hb_lt31, hw64]
    congr 1; rw [Int.emod_emod, Int.emod_emod]
    exact mul_add_mod64_signed (paramInt L 88 .w64) R.h (paramInt L 96 .w64) R.b
  · cases ht

private theorem eval_isTxSub {env : Var → Option ℤ} {tx : ℤ}
    (htx : env (.sreg .tidX) = some tx) (hlo : 128 ≤ tx) (hhi : tx < 384)
    {t : SymTerm} (ht : isTxSub t = true) :
    t.eval env = some (tx - 128) := by
  unfold isTxSub at ht; split at ht
  · have hneg : toSigned .w32 4294967168 = -128 := by decide
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    simp only [SymTerm.eval, htx, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hneg,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ tx) (by omega : tx < 2 ^ 31)]
    congr 1; rw [show tx + -128 = tx - 128 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · cases ht

private theorem eval_isTxAdj {env : Var → Option ℤ} {tx : ℤ}
    (htx : env (.sreg .tidX) = some tx) (hlo : 128 ≤ tx) (hhi : tx < 384)
    {t : SymTerm} (ht : isTxAdj t = true) :
    t.eval env = some (tx - 128) := by
  unfold isTxAdj at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isTxSub htx hlo hhi ht.1
    have hb := eval_isTxSub htx hlo hhi ht.2
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
    have hsh28 : (2 : ℤ) ^ min (Int.toNat 28) Width.w32.bits = 2 ^ 28 := by decide
    have hd31 : (tx - 128) / 2 ^ 31 = 0 := by omega
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh28,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ tx - 128) (by omega : tx - 128 < 2 ^ 31),
      hd31, Int.zero_emod, Int.zero_ediv, toSigned_w32_eq (le_refl 0) (by omega : (0 : ℤ) < 2 ^ 31), add_zero]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  · cases ht

private theorem eval_isRow0Term {env : Var → Option ℤ} {tx : ℤ}
    (htx : env (.sreg .tidX) = some tx) (hlo : 128 ≤ tx) (hhi : tx < 384)
    {t : SymTerm} (ht : isRow0Term t = true) :
    t.eval env = some ((tx - 128) / 16) := by
  unfold isRow0Term at ht; split at ht
  · next a =>
    have ha := eval_isTxAdj htx hlo hhi ht
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    have hsh4 : (2 : ℤ) ^ min (Int.toNat 4) Width.w32.bits = 16 := by decide
    simp only [SymTerm.eval, ha, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, ITy.read, ↓reduceIte, hw32, hsh4,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ tx - 128) (by omega : tx - 128 < 2 ^ 31)]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  · cases ht

private theorem eval_isColTerm {env : Var → Option ℤ} {tx : ℤ}
    (htx : env (.sreg .tidX) = some tx) (hlo : 128 ≤ tx) (hhi : tx < 384)
    {t : SymTerm} (ht : isColTerm t = true) :
    t.eval env = some (8 * ((tx - 128) % 16)) := by
  unfold isColTerm at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isTxSub htx hlo hhi ht.1
    have hb := eval_isTxAdj htx hlo hhi ht.2
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    have hsh3 : (2 : ℤ) ^ min (Int.toNat 3) Width.w32.bits = 8 := by decide
    have hand := bitsOf_w32_and_536870896 (x := tx - 128) (by omega) (by omega)
    have hm1 : ((tx - 128) / 16 * 16) % 2 ^ 32 = (tx - 128) / 16 * 16 := Int.emod_eq_of_lt (by omega) (by omega)
    have hsub_eq : tx - 128 - (tx - 128) / 16 * 16 = (tx - 128) % 16 := by omega
    have hm2 : ((tx - 128) % 16) % 2 ^ 32 = (tx - 128) % 16 := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh3, hand, hm1,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ tx - 128) (by omega : tx - 128 < 2 ^ 31),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ (tx - 128) / 16 * 16) (by omega),
      hsub_eq, hm2]
    congr 1; rw [show (tx - 128) % 16 * 8 = 8 * ((tx - 128) % 16) by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · cases ht

private theorem eval_isSzColPc {env : Var → Option ℤ} {tx : ℤ}
    (htx : env (.sreg .tidX) = some tx) (hlo : 128 ≤ tx) (hhi : tx < 384)
    {t : SymTerm} (ht : isSzColPc t = true) :
    t.eval env = some (8 * ((tx - 128) % 16)) := by
  unfold isSzColPc at ht; split at ht
  · next c =>
    have hc := eval_isColTerm htx hlo hhi ht
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hcm : (8 * ((tx - 128) % 16)) % 2 ^ 32 = 8 * ((tx - 128) % 16) := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [SymTerm.eval, hc, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false, hw32, hw64,
      hcm, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 8 * ((tx - 128) % 16)) (by omega)]
    congr 1
    simp only [Int.emod_eq_of_lt (by omega : 0 ≤ 8 * ((tx - 128) % 16)) (by omega : 8 * ((tx - 128) % 16) < 2 ^ 64),
      Int.emod_eq_of_lt (by omega : 0 ≤ 8 * ((tx - 128) % 16)) (by omega : 8 * ((tx - 128) % 16) < 2 ^ 32)]
  · exact eval_isColTerm htx hlo hhi ht

private theorem sz_addr_eval_mod64 (base sHead sBatch sRow h col b row : ℤ) :
    (toSigned .w64 base +
      toSigned .w64 ((toSigned .w64
        ((toSigned .w64
          ((toSigned .w64 (toSigned .w64 sHead * toSigned .w64 (h % 2 ^ 64) % 2 ^ 64) +
            toSigned .w64 (col % 2 ^ 64)) % 2 ^ 64) +
          toSigned .w64 (toSigned .w64 sBatch * toSigned .w64 (b % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64) +
        toSigned .w64 (toSigned .w64 (row % 2 ^ 64) * toSigned .w64 sRow % 2 ^ 64)) % 2 ^ 64 *
        2 ^ min (Int.toNat 1) Width.w64.bits % 2 ^ 64)) % 2 ^ 64 =
    (base + (b * sBatch + row * sRow + h * sHead + col) * 2) % 2 ^ 64 := by
  have hsh : (2 : ℤ) ^ min (Int.toNat 1) Width.w64.bits = 2 := by decide
  rw [hsh]
  have hm : ∀ x y : ℤ, (toSigned .w64 x * toSigned .w64 (y % 2 ^ 64)) % 2 ^ 64 = (y * x) % 2 ^ 64 := fun x y => by
    rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
  have hm' : ∀ x y : ℤ, (toSigned .w64 (x % 2 ^ 64) * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64 := fun x y => by
    rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.mul_emod]
  have h1 : (toSigned .w64 (toSigned .w64 sHead * toSigned .w64 (h % 2 ^ 64) % 2 ^ 64) +
      toSigned .w64 (col % 2 ^ 64)) % 2 ^ 64 = (h * sHead + col) % 2 ^ 64 := by
    rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm, ← Int.add_emod]
  have h2 : (toSigned .w64 ((h * sHead + col) % 2 ^ 64) +
      toSigned .w64 (toSigned .w64 sBatch * toSigned .w64 (b % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 =
      (h * sHead + col + b * sBatch) % 2 ^ 64 := by
    rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm, ← Int.add_emod]
  have h3 : (toSigned .w64 ((h * sHead + col + b * sBatch) % 2 ^ 64) +
      toSigned .w64 (toSigned .w64 (row % 2 ^ 64) * toSigned .w64 sRow % 2 ^ 64)) % 2 ^ 64 =
      (h * sHead + col + b * sBatch + row * sRow) % 2 ^ 64 := by
    rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm', ← Int.add_emod]
  rw [h1, h2, h3]
  have h4 : ((h * sHead + col + b * sBatch + row * sRow) % 2 ^ 64 * 2) % 2 ^ 64 =
      ((b * sBatch + row * sRow + h * sHead + col) * 2) % 2 ^ 64 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    congr 1; ring
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, h4, Int.emod_emod, ← Int.add_emod]

private theorem valid_sz_op {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx tx : ℤ}
    (E : LptEnvFacts L sz₀ env cx) (R : LptEvalResult L sz₀ env cx)
    (htx_env : env (.sreg .tidX) = some tx) (htx_rng : 0 ≤ tx ∧ tx < 384)
    {s : Nat} {pc : List SymTerm} {addr : SymTerm}
    (hsz_chk : checkSzOp 1088 1112 1120 1128 1100 pc addr = true ∨
               checkSzOp 1136 1160 1168 1176 1148 pc addr = true) :
    (SymTmaOp.memStore s pc addr .w64 2).Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  intro hpc
  have extract_sz : ∀ {oBase oRowS oHeadS oBatchS oColLim : Nat} {colLim : ℤ},
      checkSzOp oBase oRowS oHeadS oBatchS oColLim pc addr = true →
      env (.param oBase .w64) = some (paramInt L oBase .w64) →
      env (.param oRowS .w64) = some (paramInt L oRowS .w64) →
      env (.param oHeadS .w64) = some (paramInt L oHeadS .w64) →
      env (.param oBatchS .w64) = some (paramInt L oBatchS .w64) →
      env (.param oColLim .w32) = some colLim →
      0 ≤ colLim → colLim ≤ 128 → colLim % 8 = 0 →
      ∃ row col : ℤ,
        0 ≤ row ∧ row < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) ∧
        0 ≤ col ∧ col + 8 ≤ colLim ∧
        addr.eval env = some ((paramInt L oBase .w64 +
          (R.b * paramInt L oBatchS .w64 + row * paramInt L oRowS .w64 +
            R.h * paramInt L oHeadS .w64 + col) * 2) % 2 ^ 64) := by
    intro oBase oRowS oHeadS oBatchS oColLim colLim hchk hpB hpRS hpHS hpBS hpCL hcl0 hcl128 hcl8
    unfold checkSzOp at hchk
    simp only [Bool.and_eq_true, List.any_eq_true] at hchk
    obtain ⟨⟨pWg, hpWg_mem, hpWg_chk⟩, hmatch⟩ := hchk
    have htx_ge128 : 128 ≤ tx := by
      have hpWg_nz := hpc pWg hpWg_mem
      unfold isWgNzPc at hpWg_chk; split at hpWg_chk
      · have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
        have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
        have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
            (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0))).eval env =
            some (if tx / 128 = 0 then 0 else 1) := by
          simp only [SymTerm.eval, htx_env, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn1.evalIn, Fn1.eval, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte, reduceCtorEq, hw32, hsh7,
            Int.emod_eq_of_lt htx_rng.1 (by omega : tx < 2 ^ 32),
            Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ tx / 128) (by omega : tx / 128 < 2 ^ 32),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ tx / 128) (by omega : tx / 128 < 2 ^ 31),
            toSigned_w32_eq (x := 0) (le_refl 0) (by omega : (0 : ℤ) < 2 ^ 31), decide_eq_true_eq]
          by_cases h0 : tx / 128 = 0 <;> simp [h0]
        rw [hev] at hpWg_nz
        by_contra hlt; have : tx / 128 = 0 := by omega
        simp [this] at hpWg_nz
      · cases hpWg_chk
    cases hpc_hd : pc.head? with
    | none => simp [hpc_hd] at hmatch
    | some p0 =>
      rw [hpc_hd] at hmatch
      have hp0_mem : p0 ∈ pc := List.mem_of_head? hpc_hd
      have hp0_nz := hpc p0 hp0_mem
      split at hmatch
      · next _ _ c oc r nb ob oh h col obatch b r64 ors h_eq1 =>
        rcases Option.some.inj h_eq1 with rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hc_chk⟩, hcol_chk⟩, hnb_chk⟩, hh_chk⟩, hb_chk⟩, hoff_chk⟩ := hmatch
        cases hr32 : parseSzRow32 r with
        | none => simp [hr32] at hoff_chk
        | some off1 =>
          cases hr64 : parseSzRow64 r64 with
          | none => simp [hr32, hr64] at hoff_chk
          | some off2 =>
            simp only [hr32, hr64, beq_iff_eq] at hoff_chk
            subst hoff_chk
            set row0 : ℤ := (tx - 128) / 16
            set colV : ℤ := 8 * ((tx - 128) % 16)
            have hrow0_rng : 0 ≤ row0 ∧ row0 < 16 := ⟨by omega, by omega⟩
            have hcolV_rng : 0 ≤ colV ∧ colV < 128 ∧ colV % 8 = 0 := ⟨by omega, by omega, by omega⟩
            have hr32_ev : (0 ≤ off1 ∧ off1 ≤ 112) ∧ r.eval env = some (row0 + off1) := by
              unfold parseSzRow32 at hr32; split at hr32
              · next r0 off' =>
                split_ifs at hr32 with hcond
                · rcases Option.some.inj hr32 with rfl
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hr0 : r0.eval env = some row0 := eval_isRow0Term htx_env htx_ge128 htx_rng.2 hcond.1
                  refine ⟨hcond.2, ?_⟩
                  simp only [SymTerm.eval, hr0, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                    Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                    toSigned_w32_eq hrow0_rng.1 (by omega : row0 < 2 ^ 31),
                    toSigned_w32_eq hcond.2.1 (by omega : off' < 2 ^ 31)]
                  congr 1; have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                  rw [hw32]; exact Int.emod_eq_of_lt (by omega) (by omega)
              · next r0 =>
                split_ifs at hr32 with hcond
                · rcases Option.some.inj hr32 with rfl
                  refine ⟨⟨by omega, by omega⟩, ?_⟩
                  rw [add_zero]; exact eval_isRow0Term htx_env htx_ge128 htx_rng.2 hcond
            have hr64_ev : r64.eval env = some ((R.nb * 128 + row0 + off1) % 2 ^ 64) := by
              have hbase_ev : ∀ u, isSzRow64Base u = true → u.eval env = some ((R.nb * 128 + row0) % 2 ^ 64) := fun u hu => by
                unfold isSzRow64Base at hu; split at hu
                · next nbU rU =>
                  simp only [Bool.and_eq_true] at hu
                  have hnbU := R.eval_nb nbU hu.1
                  have hrU : rU.eval env = some row0 := eval_isRow0Term htx_env htx_ge128 htx_rng.2 hu.2
                  have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
                  have hnb_lt31 : R.nb < 2 ^ 31 := by have := F₀.hNN_eq; have := F₀.hseqk_le; have := R.hnb_rng.2; omega
                  have hnb128_nn : 0 ≤ R.nb * 128 := by have := R.hnb_rng.1; omega
                  have hnb128_lt : R.nb * 128 < 2 ^ 24 := by have := F₀.hNN_eq; have := F₀.hseqk_le; have := R.hnb_rng.2; omega
                  simp only [SymTerm.eval, hnbU, hrU, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                    Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq,
                    ne_eq, not_true_eq_false, and_false,
                    hw32, hw64, toSigned_w32_eq R.hnb_rng.1 hnb_lt31,
                    toSigned_w32_eq (by omega : (0 : ℤ) ≤ 128) (by omega : (128 : ℤ) < 2 ^ 31),
                    Int.emod_eq_of_lt hrow0_rng.1 (by omega : row0 < 2 ^ 32),
                    toSigned_w32_eq hrow0_rng.1 (by omega : row0 < 2 ^ 31),
                    Int.emod_eq_of_lt hnb128_nn (by omega : R.nb * 128 < 2 ^ 64),
                    Int.emod_eq_of_lt hrow0_rng.1 (by omega : row0 < 2 ^ 64)]
                  congr 1
                  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, ← Int.add_emod]
                · cases hu
              unfold parseSzRow64 at hr64; split at hr64
              · next b64 off' =>
                split_ifs at hr64 with hcond
                · rcases Option.some.inj hr64 with rfl
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hb64 := hbase_ev b64 hcond.1
                  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
                  simp only [SymTerm.eval, hb64, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                    Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw64]
                  congr 1
                  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
              · split_ifs at hr64 with hcond
                · rcases Option.some.inj hr64 with rfl
                  rw [add_zero]; exact hbase_ev r64 hcond
            -- Decode pc[0] -> colV < colLim ∧ row0 + off1 < seqlen_k - R.nb * 128
            have hcE : c.eval env = some colV := eval_isSzColPc htx_env htx_ge128 htx_rng.2 hc_chk
            have hnbE := R.eval_nb nb hnb_chk
            have hsk_nn : 0 ≤ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) := Nat.cast_nonneg _
            have hsk_le : (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) ≤ 1048576 := by exact_mod_cast F₀.hseqk_le
            have hp1096' : env (.param 1096 .w32) = some (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) := by
              rw [E.hp1096, F₀.hp1096_eq]
            have hnb128_nn : 0 ≤ R.nb * 128 := by have := R.hnb_rng.1; omega
            have hnb128_lt : R.nb * 128 < 2 ^ 24 := by have := F₀.hNN_eq; have := R.hnb_rng.2; omega
            have hremK_pos : 0 < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 := by
              have := F₀.hNN_eq; have := R.hnb_rng.2; omega
            have hp0_ev : (SymTerm.app1 .pnot (.app2 (.pbin .or)
                (.app2 (.setp .ge { basic := .s, width := .w32 }) c (.var (.param oc .w32)))
                (.app2 (.setp .ge { basic := .s, width := .w32 }) r
                  (.app2 (.ibin .sub { basic := .s, width := .w32 }) (.var (.param 1096 .w32))
                    (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)))))).eval env =
                some (if colV ≥ colLim ∨ row0 + off1 ≥ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 then 0 else 1) := by
              have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
              have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
              simp only [SymTerm.eval, hcE, hpCL, hr32_ev.2, hp1096', hnbE,
                Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Cmp.eval,
                ↓reduceIte, reduceCtorEq, hw32, hsh7,
                Int.emod_eq_of_lt R.hnb_rng.1 (by omega : R.nb < 2 ^ 32),
                Int.emod_eq_of_lt hnb128_nn (by omega : R.nb * 128 < 2 ^ 32),
                toSigned_w32_eq hcolV_rng.1 (by omega : colV < 2 ^ 31),
                toSigned_w32_eq hcl0 (by omega : colLim < 2 ^ 31),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ row0 + off1) (by omega : row0 + off1 < 2 ^ 31),
                toSigned_w32_eq hsk_nn (by omega : (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) < 2 ^ 31),
                toSigned_w32_eq hnb128_nn (by omega : R.nb * 128 < 2 ^ 31),
                Int.emod_eq_of_lt (by omega : 0 ≤ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128)
                  (by omega : (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 < 2 ^ 32),
                toSigned_w32_eq (by omega : 0 ≤ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128)
                  (by omega : (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 < 2 ^ 31)]
              by_cases h1 : colV ≥ colLim <;> by_cases h2 : row0 + off1 ≥ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 <;>
                simp [h1, h2]
            rw [hp0_ev] at hp0_nz
            have hlt_both : colV < colLim ∧ row0 + off1 < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 := by
              by_contra hbad
              have hor : colV ≥ colLim ∨ row0 + off1 ≥ (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) - R.nb * 128 := by omega
              simp [hor] at hp0_nz; omega
            have hcol_le : colV + 8 ≤ colLim := by omega
            have hrow_rng : 0 ≤ R.nb * 128 + row0 + off1 ∧ R.nb * 128 + row0 + off1 < (sz₀.seqlen_k ⟨0, F₀.hB_pos⟩ : ℤ) := by
              omega
            -- Evaluate addr
            have hhE := R.eval_h h hh_chk
            have hbE := R.eval_b b hb_chk
            have hcolE : col.eval env = some colV := eval_isColTerm htx_env htx_ge128 htx_rng.2 hcol_chk
            have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hh_lt31 : R.h < 2 ^ 31 := by have := F₀.hH_lt31; have := R.hh_rng.2; omega
            have hb_lt31 : R.b < 2 ^ 31 := by have := F₀.hB_lt31; have := R.hb_rng.2; omega
            refine ⟨R.nb * 128 + row0 + off1, colV, hrow_rng.1, hrow_rng.2, hcolV_rng.1, hcol_le, ?_⟩
            simp only [SymTerm.eval, hpB, hpHS, hpBS, hpRS, hhE, hbE, hcolE, hr64_ev,
              Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64,
              Int.emod_eq_of_lt R.hh_rng.1 (by omega : R.h < 2 ^ 32),
              Int.emod_eq_of_lt R.hb_rng.1 (by omega : R.b < 2 ^ 32),
              Int.emod_eq_of_lt hcolV_rng.1 (by omega : colV < 2 ^ 32),
              toSigned_w32_eq R.hh_rng.1 hh_lt31, toSigned_w32_eq R.hb_rng.1 hb_lt31,
              toSigned_w32_eq hcolV_rng.1 (by omega : colV < 2 ^ 31)]
            congr 1
            rw [Int.emod_emod, Int.emod_emod, Int.emod_emod]
            exact sz_addr_eval_mod64 (paramInt L ob .w64) (paramInt L oh .w64)
              (paramInt L obatch .w64) (paramInt L ors .w64) R.h colV R.b (R.nb * 128 + row0 + off1)
      · cases hmatch
  rcases hsz_chk with hK | hV
  · have hp1100' : env (.param 1100 .w32) = some (sz₀.D : ℤ) := by rw [E.hp1100, F₀.hp1100_eq]
    obtain ⟨row, col, hrow0, hrow1, hcol0, hcol1, haddr⟩ :=
      extract_sz hK E.hp1088 E.hp1112 E.hp1120 E.hp1128 hp1100' (Nat.cast_nonneg _)
        (by exact_mod_cast F₀.hD_le) (by exact_mod_cast F₀.hD_mod8)
    exact ⟨by decide, _, haddr, sz_dK_store_valid hC hT hdescs hpre_all F₀ R.hb_rng R.hh_rng ⟨hrow0, hrow1⟩ ⟨hcol0, hcol1⟩ rfl⟩
  · have hp1148' : env (.param 1148 .w32) = some (sz₀.Dv : ℤ) := by rw [E.hp1148, F₀.hp1148_eq]
    obtain ⟨row, col, hrow0, hrow1, hcol0, hcol1, haddr⟩ :=
      extract_sz hV E.hp1136 E.hp1160 E.hp1168 E.hp1176 hp1148' (Nat.cast_nonneg _)
        (by exact_mod_cast F₀.hDv_le) (by exact_mod_cast F₀.hDv_mod8)
    exact ⟨by decide, _, haddr, sz_dV_store_valid hC hT hdescs hpre_all F₀ R.hb_rng R.hh_rng ⟨hrow0, hrow1⟩ ⟨hcol0, hcol1⟩ rfl⟩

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
  have h0 : s0 % 2 = 0 := by omega
  have h1 : s1 % 2 = 0 := by omega
  have h2 : s2 % 2 = 0 := by omega
  have hbase : base % 2 = 0 := by omega
  have hm0 : (c1 * s0) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
  have hm1 : (c2 * s1) % 2 = 0 := by rw [Nat.mul_mod, h1]; simp
  have hm2 : (c3 * s2) % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
  omega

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
    {env : Var → Option ℤ} {cx tx : ℤ}
    (E : LptEnvFacts L sz₀ env cx) (R : LptEvalResult L sz₀ env cx)
    (htx_env : env (.sreg .tidX) = some tx) (htx_rng : 0 ≤ tx ∧ tx < 384)
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  unfold checkTopOp at hchk_op
  split at hchk_op
  · -- TMA load
    next _ _ tm _ _ =>
    intro _; refine ⟨tm, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · -- TMA store (dK: 1216, dV: 1408)
    next s pc tm c0 c1 c2 c3 add =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk_op
    obtain ⟨⟨⟨⟨htm_or, _⟩, _⟩, _⟩, _⟩ := hchk_op
    intro _
    refine ⟨tm, rfl, fun xs hxs _ m hm hwf _ => ?_⟩
    rw [hcta_tmaps] at hm
    have hxs4 : xs.length = 4 := by simpa using hxs
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs4
    have hbox_len : m.box.length = m.dims.length := by
      simp only [TensorMap.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
      exact hwf.1.1.1.1.1.1.2
    rcases htm_or with rfl | rfl
    · change L.tmaps 1216 = some m at hm
      obtain ⟨m0, s0, s1, s2, htf0, _, _, _, _⟩ := F₀.htmdK
      have hm_eq : m = m0 := Option.some.inj (hm.symm.trans htf0.htmap)
      subst hm_eq
      rw [htf0.hdims] at hbox_len
      rcases hbox : m.box with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp [hbox] at hbox_len
      refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
      have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox hpl
      have hbase16 : m.base % 16 = 0 := hBase16 1216 m htf0.htmap
      have ha_even : a % m.elem.bytes = 0 := by
        rw [htf0.helem]; change a % 2 = 0
        rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
        exact tma4_addr_even m.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
      refine ⟨Or.inl ⟨htf0.helem, fun sz s' i' hpre => ?_⟩, ha_even⟩
      have F := extract_pre_facts hC hT hdescs hpre
      obtain ⟨m1, s0', s1', s2', htf1, _, _, _, _⟩ := F.htmdK
      have hm1 : m1 = m := Option.some.inj (htf1.htmap.symm.trans htf0.htmap)
      subst m1
      have hdims_eq : [sz.D, sz.seqlen_k ⟨0, F.hB_pos⟩, sz.Hk, sz.B] =
          [sz₀.D, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf1.hdims.symm.trans htf0.hdims
      have hstr_eq : [s0', s1', s2'] = [s0, s1, s2] := htf1.hstr.symm.trans htf0.hstr
      simp only [List.cons.injEq, and_true] at hdims_eq hstr_eq
      obtain ⟨hs0e, hs1e, hs2e⟩ := hstr_eq
      subst s0' s1' s2'
      set k0 := (x0 + ((idx % b0 : Nat) : ℤ)).toNat
      set k1 := (x1 + ((idx / b0 % b1 : Nat) : ℤ)).toNat
      set k2 := (x2 + ((idx / b0 / b1 % b2 : Nat) : ℤ)).toNat
      set k3 := (x3 + ((idx / b0 / b1 / b2 % b3 : Nat) : ℤ)).toNat
      have hk0 : k0 < sz.D := by omega
      have hk3 : k3 < sz.B := by omega
      have hk2 : k2 < sz.Hk := by omega
      have hk1 : k1 < sz.seqlen_k ⟨k3, hk3⟩ := by have := F.hseqk_eq ⟨k3, hk3⟩; omega
      have hcell := outputCell_dK (M₀ := M₀) F htf1 hk3 hk1 hk2 hk0
      have ha_eq : (a : ℤ) = (m.base : ℤ) + ((k3 : ℤ) * ((s2 : ℤ) / 2) +
          (k1 : ℤ) * ((s0 : ℤ) / 2) + (k2 : ℤ) * ((s1 : ℤ) / 2) + (k0 : ℤ)) * 2 := by
        rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
        change ((m.base + k0 * 2 + (k1 * s0 + k2 * s1 + k3 * s2) : Nat) : ℤ) = _
        push_cast
        have h0m : (s0 : ℤ) = ((s0 : ℤ) / 2) * 2 := by have := htf0.hs0m; omega
        have h1m : (s1 : ℤ) = ((s1 : ℤ) / 2) * 2 := by have := htf0.hs1m; omega
        have h2m : (s2 : ℤ) = ((s2 : ℤ) / 2) * 2 := by have := htf0.hs2m; omega
        conv_lhs => rw [h0m, h1m, h2m]
        ring
      rw [ha_eq]; exact hcell
    · change L.tmaps 1408 = some m at hm
      obtain ⟨m0, s0, s1, s2, htf0, _, _, _, _⟩ := F₀.htmdV
      have hm_eq : m = m0 := Option.some.inj (hm.symm.trans htf0.htmap)
      subst hm_eq
      rw [htf0.hdims] at hbox_len
      rcases hbox : m.box with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp [hbox] at hbox_len
      refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
      have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox hpl
      have hbase16 : m.base % 16 = 0 := hBase16 1408 m htf0.htmap
      have ha_even : a % m.elem.bytes = 0 := by
        rw [htf0.helem]; change a % 2 = 0
        rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
        exact tma4_addr_even m.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
      refine ⟨Or.inl ⟨htf0.helem, fun sz s' i' hpre => ?_⟩, ha_even⟩
      have F := extract_pre_facts hC hT hdescs hpre
      obtain ⟨m1, s0', s1', s2', htf1, _, _, _, _⟩ := F.htmdV
      have hm1 : m1 = m := Option.some.inj (htf1.htmap.symm.trans htf0.htmap)
      subst m1
      have hdims_eq : [sz.Dv, sz.seqlen_k ⟨0, F.hB_pos⟩, sz.Hk, sz.B] =
          [sz₀.Dv, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf1.hdims.symm.trans htf0.hdims
      have hstr_eq : [s0', s1', s2'] = [s0, s1, s2] := htf1.hstr.symm.trans htf0.hstr
      simp only [List.cons.injEq, and_true] at hdims_eq hstr_eq
      obtain ⟨hs0e, hs1e, hs2e⟩ := hstr_eq
      subst s0' s1' s2'
      set k0 := (x0 + ((idx % b0 : Nat) : ℤ)).toNat
      set k1 := (x1 + ((idx / b0 % b1 : Nat) : ℤ)).toNat
      set k2 := (x2 + ((idx / b0 / b1 % b2 : Nat) : ℤ)).toNat
      set k3 := (x3 + ((idx / b0 / b1 / b2 % b3 : Nat) : ℤ)).toNat
      have hk0 : k0 < sz.Dv := by omega
      have hk3 : k3 < sz.B := by omega
      have hk2 : k2 < sz.Hk := by omega
      have hk1 : k1 < sz.seqlen_k ⟨k3, hk3⟩ := by have := F.hseqk_eq ⟨k3, hk3⟩; omega
      have hcell := outputCell_dV (M₀ := M₀) F htf1 hk3 hk1 hk2 hk0
      have ha_eq : (a : ℤ) = (m.base : ℤ) + ((k3 : ℤ) * ((s2 : ℤ) / 2) +
          (k1 : ℤ) * ((s0 : ℤ) / 2) + (k2 : ℤ) * ((s1 : ℤ) / 2) + (k0 : ℤ)) * 2 := by
        rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
        change ((m.base + k0 * 2 + (k1 * s0 + k2 * s1 + k3 * s2) : Nat) : ℤ) = _
        push_cast
        have h0m : (s0 : ℤ) = ((s0 : ℤ) / 2) * 2 := by have := htf0.hs0m; omega
        have h1m : (s1 : ℤ) = ((s1 : ℤ) / 2) * 2 := by have := htf0.hs1m; omega
        have h2m : (s2 : ℤ) = ((s2 : ℤ) / 2) * 2 := by have := htf0.hs2m; omega
        conv_lhs => rw [h0m, h1m, h2m]
        ring
      rw [ha_eq]; exact hcell
  · -- Top-level dQaccum bulkReduce (2160, 2174)
    next s pc addr =>
    simp only [Bool.and_eq_true, List.any_eq_true] at hchk_op
    obtain ⟨⟨pLt, hpLt_mem, hpLt_chk⟩, haddr_chk⟩ := hchk_op
    intro hpc
    have hm_lt : R.mMin < (sz₀.NM : ℤ) := by
      have hp_nz := hpc pLt hpLt_mem
      unfold isMMinLtNmPc at hpLt_chk; split at hpLt_chk
      · next nm mm =>
        simp only [Bool.and_eq_true] at hpLt_chk
        have hnm := R.eval_nm nm hpLt_chk.1
        have hmm := R.eval_mMin mm hpLt_chk.2
        have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
        have hev : (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm)).eval env =
            some (if (sz₀.NM : ℤ) ≤ R.mMin then 0 else 1) := by
          simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn1.evalIn, Fn1.eval, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte,
            toSigned_w32_eq (Nat.cast_nonneg _) (by omega : (sz₀.NM : ℤ) < 2 ^ 31),
            toSigned_w32_eq R.hmMin_rng.1 (by have := R.hmMin_rng.2; omega), decide_eq_true_eq]
          by_cases hle : (sz₀.NM : ℤ) ≤ R.mMin <;> simp [hle]
        rw [hev] at hp_nz
        by_contra hge; have hle : (sz₀.NM : ℤ) ≤ R.mMin := by omega
        simp [hle] at hp_nz
      · cases hpLt_chk
    unfold isTopDqAddr at haddr_chk; split at haddr_chk
    · next bh off =>
      simp only [Bool.and_eq_true] at haddr_chk
      have hbhE := eval_isDqBaseBH F₀ E R haddr_chk.1
      have hoff_val : ∃ o : ℤ, (o = 0 ∨ o = 4096) ∧ off.eval env = some (R.mMin * 8192 + o) := by
        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
        have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
        have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
        unfold isTopDqOff at haddr_chk; split at haddr_chk
        · next mm =>
          have hmm := R.eval_mMin mm haddr_chk.2
          refine ⟨0, Or.inl rfl, ?_⟩
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, ITy.read, ↓reduceIte, hw32, hsh13, add_zero,
            Int.emod_eq_of_lt R.hmMin_rng.1 (by omega : R.mMin < 2 ^ 32),
            Int.emod_eq_of_lt (by have := R.hmMin_rng.1; omega : 0 ≤ R.mMin * 8192) (by omega : R.mMin * 8192 < 2 ^ 32)]
        · next mm =>
          have hmm := R.eval_mMin mm haddr_chk.2
          refine ⟨4096, Or.inr rfl, ?_⟩
          simp only [SymTerm.eval, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hsh13,
            Int.emod_eq_of_lt R.hmMin_rng.1 (by omega : R.mMin < 2 ^ 32),
            Int.emod_eq_of_lt (by have := R.hmMin_rng.1; omega : 0 ≤ R.mMin * 8192) (by omega : R.mMin * 8192 < 2 ^ 32),
            toSigned_w32_eq (by have := R.hmMin_rng.1; omega : 0 ≤ R.mMin * 8192) (by omega : R.mMin * 8192 < 2 ^ 31),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4096) (by omega : (4096 : ℤ) < 2 ^ 31)]
          congr 1; exact Int.emod_eq_of_lt (by have := R.hmMin_rng.1; omega : 0 ≤ R.mMin * 8192 + 4096) (by omega : R.mMin * 8192 + 4096 < 2 ^ 32)
        · cases haddr_chk.2
      obtain ⟨o, ho_cases, hoff_ev⟩ := hoff_val
      have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
      have hlin_nn : 0 ≤ R.mMin * 8192 + o := by rcases ho_cases with rfl | rfl <;> have := R.hmMin_rng.1 <;> omega
      have hlin_lt31 : R.mMin * 8192 + o < 2 ^ 31 := by rcases ho_cases with rfl | rfl <;> omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 }) bh (.app1 (.cvt true .w32 true .w64 .w64) off))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64 + (R.mMin * 8192 + o)) * 4) % 2 ^ 64) := by
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hlm : (R.mMin * 8192 + o) % 2 ^ Width.w32.bits = R.mMin * 8192 + o :=
          Int.emod_eq_of_lt hlin_nn (by simp [Width.bits]; omega)
        simp only [SymTerm.eval, E.hp64, hbhE, hoff_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hlm, toSigned_w32_eq hlin_nn hlin_lt31, hw64]
        congr 1; rw [Int.emod_emod]
        exact add_shl2_mod64 (paramInt L 64 .w64) (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) (R.mMin * 8192 + o)
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀ R.hb_rng R.hh_rng
        ⟨hlin_nn, by rcases ho_cases with rfl | rfl <;> omega⟩ rfl⟩
    · cases haddr_chk
  · -- Top-level store_zero stv.global (1384..1537)
    next s pc addr =>
    simp only [Bool.or_eq_true] at hchk_op
    exact valid_sz_op hC hT hdescs hpre_all F₀ E R htx_env htx_rng hchk_op
  · cases hchk_op

private theorem valid_l2197 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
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
    {env : Var → Option ℤ} {cx : ℤ}
    (E : LptEnvFacts L sz₀ env cx) (R : LptEvalResult L sz₀ env cx)
    (hcx_nn : 0 ≤ cx) (hcx_lt : cx < (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ))
    (hNNHB_lt31 : (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) < 2 ^ 31)
    (hit10 : env (.iter 10) = some (R.mMin + ((sz₀.NM : ℤ) - R.mMin) % 2))
    {vc1 : SymLoopVCExt} (hvc1_chk : checkL2197 vc1 = true) :
    vc1.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc, er, tK, tM, tO, br, cond, ops1, rfl,
    ⟨pLt, hpLt_mem, hpLt_chk⟩, ⟨pNe, hpNe_mem, hpNe_chk⟩,
    htK, htM, htO, he6239, he6241, he6240, hb6239, hb6241, hb6240, hcond_chk, hops1⟩ :=
    checkL2197_elim hvc1_chk
  unfold SymLoopVCExt.Valid
  intro hpc_entry
  have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
  have hm_lt : R.mMin < (sz₀.NM : ℤ) := by
    have hp_nz := hpc_entry pLt hpLt_mem
    unfold isMMinLtNmPc at hpLt_chk; split at hpLt_chk
    · next nm mm =>
      simp only [Bool.and_eq_true] at hpLt_chk
      have hnm := R.eval_nm nm hpLt_chk.1
      have hmm := R.eval_mMin mm hpLt_chk.2
      have hev : (SymTerm.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) nm mm)).eval env =
          some (if (sz₀.NM : ℤ) ≤ R.mMin then 0 else 1) := by
        simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn1.evalIn, Fn1.eval, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte,
          toSigned_w32_eq (Nat.cast_nonneg _) (by omega : (sz₀.NM : ℤ) < 2 ^ 31),
          toSigned_w32_eq R.hmMin_rng.1 (by have := R.hmMin_rng.2; omega), decide_eq_true_eq]
        by_cases hle : (sz₀.NM : ℤ) ≤ R.mMin <;> simp [hle]
      rw [hev] at hp_nz; by_contra hge; simp [show (sz₀.NM : ℤ) ≤ R.mMin by omega] at hp_nz
    · cases hpLt_chk
  have hm_ne1 : (sz₀.NM : ℤ) ≠ R.mMin + 1 := by
    have hp_nz := hpc_entry pNe hpNe_mem
    unfold isMMinNeNm1Pc at hpNe_chk; split at hpNe_chk
    · next nm mm =>
      simp only [Bool.and_eq_true] at hpNe_chk
      have hnm := R.eval_nm nm hpNe_chk.1
      have hmm := R.eval_mMin mm hpNe_chk.2
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
      have hm1_mod : (R.mMin + 1) % 2 ^ 32 = R.mMin + 1 := Int.emod_eq_of_lt (by have := R.hmMin_rng.1; omega) (by omega)
      have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) nm
          (.app2 (.ibin .add { basic := .s, width := .w32 }) mm (.const 1)))).eval env =
          some (if (sz₀.NM : ℤ) = R.mMin + 1 then 0 else 1) := by
        simp only [SymTerm.eval, hnm, hmm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, ↓reduceIte, hw32,
          toSigned_w32_eq (Nat.cast_nonneg _) (by omega : (sz₀.NM : ℤ) < 2 ^ 31),
          toSigned_w32_eq R.hmMin_rng.1 (by have := R.hmMin_rng.2; omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega),
          hm1_mod, toSigned_w32_eq (by have := R.hmMin_rng.1; omega : 0 ≤ R.mMin + 1) (by omega), decide_eq_true_eq]
        by_cases heq : (sz₀.NM : ℤ) = R.mMin + 1 <;> simp [heq]
      rw [hev] at hp_nz; intro heq; simp [heq] at hp_nz
    · cases hpNe_chk
  set mStart : ℤ := R.mMin + ((sz₀.NM : ℤ) - R.mMin) % 2
  have hmStart_nn : 0 ≤ mStart := by have := R.hmMin_rng.1; omega
  have hmStart_ge2 : mStart + 2 ≤ (sz₀.NM : ℤ) := by omega
  have hmStart_ev : ((sz₀.NM : ℤ) - mStart) % 2 = 0 := by omega
  have eval_tK_env : ∀ {e : Var → Option ℤ} {kv : ℤ}, e (.iter 9) = some kv →
      0 ≤ kv → kv ≤ 16384 → ∀ t, isK16384 t = true → t.eval e = some (kv * 16384) := by
    intro e kv hk9 hk0 hkhi t ht
    unfold isK16384 at ht; split at ht
    · simp only [SymTerm.eval, hk9, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hk0 (by omega : kv < 2 ^ 31),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    · cases ht
  have eval_tM_env : ∀ {e : Var → Option ℤ} {kv : ℤ}, e (.iter 9) = some kv → e (.iter 10) = some mStart →
      0 ≤ kv → mStart + 2 * kv ≤ (sz₀.NM : ℤ) → ∀ t, isMCur t = true → t.eval e = some (mStart + 2 * kv) := by
    intro e kv hk9 hk10 hk0 hle t ht
    unfold isMCur at ht; split at ht
    · have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
      have hm2 : (kv * 2) % 2 ^ 32 = 2 * kv := by rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by omega)
      simp only [SymTerm.eval, hk9, hk10, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32,
        toSigned_w32_eq hmStart_nn (by omega : mStart < 2 ^ 31),
        toSigned_w32_eq hk0 (by omega : kv < 2 ^ 31),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega),
        hm2, toSigned_w32_eq (by omega : 0 ≤ 2 * kv) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
    · cases ht
  have eval_tO_env : ∀ {e : Var → Option ℤ} {kv : ℤ}, e (.iter 9) = some kv → e (.iter 10) = some mStart →
      0 ≤ kv → mStart + 2 * kv ≤ (sz₀.NM : ℤ) → ∀ t, isMCurOff t = true → t.eval e = some ((mStart + 2 * kv) * 8192) := by
    intro e kv hk9 hk10 hk0 hle t ht
    unfold isMCurOff at ht; split at ht
    · next m =>
      have hm := eval_tM_env hk9 hk10 hk0 hle m ht
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
      have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
      simp only [SymTerm.eval, hm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, ITy.read, ↓reduceIte, hw32, hsh13,
        Int.emod_eq_of_lt (by omega : 0 ≤ mStart + 2 * kv) (by omega : mStart + 2 * kv < 2 ^ 32),
        Int.emod_eq_of_lt (by omega : 0 ≤ (mStart + 2 * kv) * 8192) (by omega : (mStart + 2 * kv) * 8192 < 2 ^ 32)]
    · cases ht
  have lookup3 : ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
      List.lookup (tyCode τ, i) [((3, 6239), tK), ((3, 6241), tM), ((3, 6240), tO)] = some tInv →
      (τ = .bits .w32 ∧ i = 6239 ∧ tInv = tK) ∨
      (τ = .bits .w32 ∧ i = 6241 ∧ tInv = tM) ∨
      (τ = .bits .w32 ∧ i = 6240 ∧ tInv = tO) := by
    intro τ i tInv hlu
    have hτ_of_code : tyCode τ = 3 → τ = .bits .w32 := fun hc => by
      cases τ with | pred => simp [tyCode] at hc | bits w => cases w <;> simp [tyCode] at hc ⊢
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6239)) = true
    · rw [h1] at hlu
      have h1' : tyCode τ = 3 ∧ i = 6239 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ_of_code h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · simp only [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6241)) = true
      · rw [h2] at hlu
        have h2' : tyCode τ = 3 ∧ i = 6241 := by simpa [BEq.beq] using h2
        exact Or.inr (Or.inl ⟨hτ_of_code h2'.1, h2'.2, Option.some.inj hlu.symm⟩)
      · simp only [Bool.eq_false_iff.mpr h2] at hlu
        by_cases h3 : ((tyCode τ, i) == (3, 6240)) = true
        · rw [h3] at hlu
          have h3' : tyCode τ = 3 ∧ i = 6240 := by simpa [BEq.beq] using h3
          exact Or.inr (Or.inr ⟨hτ_of_code h3'.1, h3'.2, Option.some.inj hlu.symm⟩)
        · simp only [Bool.eq_false_iff.mpr h3] at hlu; cases hlu
  refine ⟨fun k : Nat => mStart + 2 * (k : ℤ) + 2 ≤ (sz₀.NM : ℤ), by omega, ?_, ?_⟩
  · -- Base case (k = 0)
    intro τ i tInv hlu z hz
    have h0_9 : updEnv env (.iter 9) (some 0) (.iter 9) = some 0 := by simp [updEnv]
    have h0_10 : updEnv env (.iter 9) (some 0) (.iter 10) = some mStart := by simp [updEnv, hit10, mStart]
    rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [eval_tK_env h0_9 (le_refl 0) (by omega) tInv htK, Option.some.injEq] at hz
      rw [he6239]; simp [SymTerm.eval, ← hz]
    · rw [eval_tM_env h0_9 h0_10 (le_refl 0) (by omega) tInv htM, Option.some.injEq] at hz
      have hms := eval_isMStartTerm F₀ R (by omega) he6241
      rw [hms]; congr 1; omega
    · rw [eval_tO_env h0_9 h0_10 (le_refl 0) (by omega) tInv htO, Option.some.injEq] at hz
      split at he6240
      · next ms hget =>
        rw [hget]
        have hms := eval_isMStartTerm F₀ R (by omega) he6240
        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
        have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
        simp only [SymTerm.eval, hms, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, ITy.read, ↓reduceIte, hw32, hsh13]
        rw [Int.emod_eq_of_lt (by omega : 0 ≤ mStart * 8192) (by omega : mStart * 8192 < 2 ^ 32)]
        congr 1; omega
      · cases he6240
  · -- Inductive step (iteration k)
    intro k hk_inv
    let envK := updEnv env (.iter 9) (some (k : ℤ))
    have hK_agree : ∀ v, v ≠ .iter 9 → envK v = env v := fun v hv => by simp [envK, updEnv, hv]
    have hK_9 : envK (.iter 9) = some (k : ℤ) := by simp [envK, updEnv]
    have hK_10 : envK (.iter 10) = some mStart := by rw [hK_agree _ (by decide), hit10]
    have EK : LptEnvFacts L sz₀ envK cx := {
      hcx_env := by rw [hK_agree _ (by decide), E.hcx_env]
      hp0 := by rw [hK_agree _ (by decide), E.hp0]
      hp16 := by rw [hK_agree _ (by decide), E.hp16]
      hp64 := by rw [hK_agree _ (by decide), E.hp64]
      hp88 := by rw [hK_agree _ (by decide), E.hp88]
      hp96 := by rw [hK_agree _ (by decide), E.hp96]
      hp972 := by rw [hK_agree _ (by decide), E.hp972]
      hp1088 := by rw [hK_agree _ (by decide), E.hp1088]
      hp1096 := by rw [hK_agree _ (by decide), E.hp1096]
      hp1100 := by rw [hK_agree _ (by decide), E.hp1100]
      hp1112 := by rw [hK_agree _ (by decide), E.hp1112]
      hp1120 := by rw [hK_agree _ (by decide), E.hp1120]
      hp1128 := by rw [hK_agree _ (by decide), E.hp1128]
      hp1136 := by rw [hK_agree _ (by decide), E.hp1136]
      hp1148 := by rw [hK_agree _ (by decide), E.hp1148]
      hp1160 := by rw [hK_agree _ (by decide), E.hp1160]
      hp1168 := by rw [hK_agree _ (by decide), E.hp1168]
      hp1176 := by rw [hK_agree _ (by decide), E.hp1176]
      hp1720 := by rw [hK_agree _ (by decide), E.hp1720]
      hp1724 := by rw [hK_agree _ (by decide), E.hp1724]
      hp1728 := by rw [hK_agree _ (by decide), E.hp1728]
      hp1732 := by rw [hK_agree _ (by decide), E.hp1732]
      hp1736 := by rw [hK_agree _ (by decide), E.hp1736]
      hp1740 := by rw [hK_agree _ (by decide), E.hp1740]
      hp1744 := by rw [hK_agree _ (by decide), E.hp1744]
      hp1748 := by rw [hK_agree _ (by decide), E.hp1748]
      hp1752 := by rw [hK_agree _ (by decide), E.hp1752]
      hp1756 := by rw [hK_agree _ (by decide), E.hp1756]
      hp1760 := by rw [hK_agree _ (by decide), E.hp1760]
      hp1764 := by rw [hK_agree _ (by decide), E.hp1764]
      hp1768 := by rw [hK_agree _ (by decide), E.hp1768]
    }
    have RK := build_lpt_eval F₀ EK hcx_nn hcx_lt hNNHB_lt31
    have hRK_sec : RK.sec = R.sec := by rw [RK.hsec_eq, R.hsec_eq]
    have hRK_rem : RK.rem = R.rem := by rw [RK.hrem_eq, R.hrem_eq]
    have hRK_d : RK.d = R.d := by rw [RK.hd_eq, R.hd_eq, hRK_sec]
    have hRK_nb : RK.nb = R.nb := by rw [RK.hnb_eq, R.hnb_eq, hRK_rem, hRK_d]
    have hRK_bh : RK.bh = R.bh := by rw [RK.hbh_eq, R.hbh_eq, hRK_sec, hRK_rem, hRK_d]
    have hRK_b : RK.b = R.b := by rw [RK.hb_eq, R.hb_eq, hRK_bh]
    have hRK_h : RK.h = R.h := by rw [RK.hh_eq, R.hh_eq, hRK_bh]
    have hRK_mMin : RK.mMin = R.mMin := by rw [RK.hmMin_eq, R.hmMin_eq, hRK_nb]
    refine ⟨envK,
      (fun v hv => hK_agree v (hv 9 List.mem_cons_self)),
      hK_9, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · -- All 4 loop ops (dQaccum bulkReduce)
      intro op hop
      have hchk_op := hops1 op hop
      unfold checkLoopOp at hchk_op
      split at hchk_op
      · -- Op 0: (mStart + 2*k) * 8192
        next s pc bh moff =>
        simp only [Bool.and_eq_true] at hchk_op
        have hbhE := eval_isDqBaseBH F₀ EK RK hchk_op.1
        rw [hRK_b, hRK_h] at hbhE
        have hmoE := eval_tO_env hK_9 hK_10 (Nat.cast_nonneg _) (by omega) moff hchk_op.2
        have hlin_nn : 0 ≤ (mStart + 2 * (k : ℤ)) * 8192 := by omega
        have hlin_lt31 : (mStart + 2 * (k : ℤ)) * 8192 < 2 ^ 31 := by omega
        have haddr_ev :
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
              (.app2 (.shl { basic := .b, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 }) bh (.app1 (.cvt true .w32 true .w64 .w64) moff))
                (.const 2))).eval envK =
            some ((paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64 +
              (mStart + 2 * (k : ℤ)) * 8192) * 4) % 2 ^ 64) := by
          have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
          have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
          simp only [SymTerm.eval, EK.hp64, hbhE, hmoE, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            hw32, hw64, Int.emod_eq_of_lt hlin_nn (by omega : (mStart + 2 * (k : ℤ)) * 8192 < 2 ^ 32),
            toSigned_w32_eq hlin_nn hlin_lt31]
          congr 1; rw [Int.emod_emod]
          exact add_shl2_mod64 (paramInt L 64 .w64) (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64)
            ((mStart + 2 * (k : ℤ)) * 8192)
        intro _
        exact ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀ R.hb_rng R.hh_rng
          ⟨hlin_nn, by omega⟩ rfl⟩
      · -- Ops 1, 2, 3: base64 + boff + mulWide (mStart*8192 + k*16384) 4
        next s pc hb boff ms k16 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk_op
        obtain ⟨⟨⟨hboff_or, hhb_chk⟩, hms_chk⟩, hk16_chk⟩ := hchk_op
        have hhbE := eval_isDqBaseHB F₀ EK RK hhb_chk
        rw [hRK_b, hRK_h] at hhbE
        have hmsE := eval_isMStartTerm F₀ RK (by omega) hms_chk
        rw [hRK_mMin] at hmsE
        have hk16E := eval_tK_env hK_9 (Nat.cast_nonneg _) (by omega) k16 hk16_chk
        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
        have hsh2 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
        have hmStart_lt : mStart * 8192 < 2 ^ 31 := by omega
        have hlin0_eq : mStart * 8192 + (k : ℤ) * 16384 = (mStart + 2 * (k : ℤ)) * 8192 := by ring
        have hlin0_nn : 0 ≤ (mStart + 2 * (k : ℤ)) * 8192 := by omega
        have hlin0_lt31 : (mStart + 2 * (k : ℤ)) * 8192 < 2 ^ 31 := by omega
        have hboff_div : ∃ eoff : ℤ, (eoff = 4096 ∨ eoff = 8192 ∨ eoff = 12288) ∧ boff = eoff * 4 := by
          rcases hboff_or with (rfl | rfl) | rfl
          · exact ⟨4096, Or.inl rfl, rfl⟩
          · exact ⟨8192, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨12288, Or.inr (Or.inr rfl), rfl⟩
        obtain ⟨eoff, heoff_cases, hboff_eq⟩ := hboff_div
        have haddr_ev :
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 }) (.var (.param 64 .w64))
                  (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                (.const boff))
              (.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 })
                  (.app2 (.shl { basic := .b, width := .w32 }) ms (.const 13)) k16)
                (.const 4))).eval envK =
            some ((paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64 +
              ((mStart + 2 * (k : ℤ)) * 8192 + eoff)) * 4) % 2 ^ 64) := by
          simp only [SymTerm.eval, EK.hp64, hhbE, hmsE, hk16E,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hw64, hsh13, hsh2,
            show R.mMin + ((sz₀.NM : ℤ) - R.mMin) % 2 = mStart from rfl,
            Int.emod_eq_of_lt hmStart_nn (by omega : mStart < 2 ^ 32),
            Int.emod_eq_of_lt (by omega : 0 ≤ mStart * 8192) (by omega : mStart * 8192 < 2 ^ 32),
            toSigned_w32_eq (by omega : 0 ≤ mStart * 8192) hmStart_lt,
            toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
            hlin0_eq, Int.emod_eq_of_lt hlin0_nn (by omega : (mStart + 2 * (k : ℤ)) * 8192 < 2 ^ 32),
            toSigned_w32_eq hlin0_nn hlin0_lt31,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4) (by omega)]
          congr 1
          have hb_step : ((R.h * paramInt L 88 .w64 + R.b * paramInt L 96 .w64) % 2 ^ 64 * 4) % 2 ^ 64 =
              ((R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) * 4) % 2 ^ 64 := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
          have h1 : (toSigned .w64 (paramInt L 64 .w64) +
              toSigned .w64 (((R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) * 4) % 2 ^ 64)) % 2 ^ 64 =
              (paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) * 4) % 2 ^ 64 := by
            rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
          have h2 : (toSigned .w64 ((paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) * 4) % 2 ^ 64) +
              toSigned .w64 boff) % 2 ^ 64 =
              (paramInt L 64 .w64 + (R.b * paramInt L 96 .w64 + R.h * paramInt L 88 .w64) * 4 + boff) % 2 ^ 64 := by
            rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.add_emod]
          rw [hb_step, h1, h2, Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod,
            ← Int.add_emod, hboff_eq]
          congr 1; ring
        intro _
        exact ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀ R.hb_rng R.hh_rng
          ⟨by rcases heoff_cases with rfl | rfl | rfl <;> omega,
           by rcases heoff_cases with rfl | rfl | rfl <;> omega⟩ rfl⟩
      · cases hchk_op
    · -- Loop back-edge: cond ≠ 0 ⇒ Inv (k + 1) and bodyRegs agree with invModified at k + 1
      intro _ hcond_nz
      have hcond_ev : cond.eval envK = some (if mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) then 1 else 0) := by
        split at hcond_chk
        · next m nm =>
          simp only [Bool.and_eq_true] at hcond_chk
          have hm := eval_tM_env hK_9 hK_10 (Nat.cast_nonneg _) (by omega) m hcond_chk.1
          have hnm := RK.eval_nm nm hcond_chk.2
          have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
          have hadd_m : (mStart + 2 * (k : ℤ) + 2) % 2 ^ 32 = mStart + 2 * (k : ℤ) + 2 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          simp only [SymTerm.eval, hm, hnm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, Cmp.eval, ↓reduceIte, hw32,
            toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega),
            hadd_m, toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ) + 2) (by omega),
            toSigned_w32_eq (Nat.cast_nonneg _) (by omega : (sz₀.NM : ℤ) < 2 ^ 31),
            decide_eq_true_eq]
        · cases hcond_chk
      rw [hcond_ev] at hcond_nz
      have hlt_next : mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) := by
        by_contra hge; simp [hge] at hcond_nz
      have hk1_inv : mStart + 2 * ((k + 1 : Nat) : ℤ) + 2 ≤ (sz₀.NM : ℤ) := by push_cast; omega
      refine ⟨hk1_inv, ?_⟩
      intro τ i tInv hlu z hz
      have h1_9 : updEnv env (.iter 9) (some ((k + 1 : Nat) : ℤ)) (.iter 9) = some ((k + 1 : Nat) : ℤ) := by simp [updEnv]
      have h1_10 : updEnv env (.iter 9) (some ((k + 1 : Nat) : ℤ)) (.iter 10) = some mStart := by simp [updEnv, hit10, mStart]
      rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [eval_tK_env h1_9 (Nat.cast_nonneg _) (by push_cast; omega) tInv htK, Option.some.injEq] at hz
        split at hb6239
        · next k16 hget =>
          rw [hget]
          have hk16 := eval_tK_env hK_9 (Nat.cast_nonneg _) (by omega) k16 hb6239
          simp only [SymTerm.eval, hk16, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
          congr 1; rw [Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)]; push_cast at hz; omega
        · cases hb6239
      · rw [eval_tM_env h1_9 h1_10 (Nat.cast_nonneg _) (by push_cast; omega) tInv htM, Option.some.injEq] at hz
        split at hb6241
        · next m hget =>
          rw [hget]
          have hm := eval_tM_env hK_9 hK_10 (Nat.cast_nonneg _) (by omega) m hb6241
          simp only [SymTerm.eval, hm, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
          congr 1; rw [Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)]; push_cast at hz; omega
        · cases hb6241
      · rw [eval_tO_env h1_9 h1_10 (Nat.cast_nonneg _) (by push_cast; omega) tInv htO, Option.some.injEq] at hz
        split at hb6240
        · next mo hget =>
          rw [hget]
          have hmo := eval_tO_env hK_9 hK_10 (Nat.cast_nonneg _) (by omega) mo hb6240
          simp only [SymTerm.eval, hmo, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (by omega : 0 ≤ (mStart + 2 * (k : ℤ)) * 8192) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
          congr 1; rw [Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)]; push_cast at hz; omega
        · cases hb6240

/-! ## 5. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`a432c8a67d`):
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
  cases hfp : fpExecStmtExt adList loopHints [] [] [11, 37] FpTree.empty [] 0 body with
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
          have hNNHB_lt31 : (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
            have := hC.2.1; rw [F₀.hgx] at this; exact_mod_cast this
          let sp : Fin m → Nat → Nat → Val 𝕜 → Prop := fun _ w φ v =>
            (φ = 0 ∧ v.bits? .w32 = some (w : ℤ) ∧ v.Fits .w32) ∨
            (φ = 1 ∧ v.bits? .w32 = some ((w / 4 : Nat) : ℤ) ∧ v.Fits .w32)
          have hmain :=
            sgrid_footprint_of_fpExecExt_noPairStraddle (L := L) (body := body) (regs := regs) (M₀ := M₀)
              (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
              (hints := loopHints) (assumes := []) (roHints := []) (shflSites := [11, 37])
              (sp := sp) (out := out)
              hfp
              (fun h => absurd hexOut (by simp [h]))
              (fun c tid => by
                have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
                have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
                have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
                have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
                  unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcx_lt : (L.cta c.val).ctaid.x < L.nctaid.x := by
                  rw [hctaid]; exact Nat.mod_lt _ hxpos
                have htid_lt : tid.val < 384 := by omega
                have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by
                  unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                set cid := (L.cta c.val).ctaid
                have hcx_ltZ : (cid.x : ℤ) < (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) := by
                  rw [F₀.hgx] at hcx_lt; exact_mod_cast hcx_lt
                have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by omega
                let env0 : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .sreg .tidX => some (tid.val : ℤ)
                  | .param off w =>
                    match MemRead.load L.param off w with
                    | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
                    | _ => none
                  | _ => none
                have hparam_env0 : ∀ {off w z}, MemRead.load L.param off w = some (.int z) →
                    0 ≤ z → z < 2 ^ w.bits → env0 (.param off w) = some z := by
                  intro off w z hl h0 hlt; dsimp only [env0]; rw [hl]; simp [h0, hlt]
                have hE0 : LptEnvFacts L sz₀ env0 (cid.x : ℤ) := {
                  hcx_env := rfl
                  hp0 := hparam_env0 F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp [Width.bits]; omega)
                  hp16 := hparam_env0 F₀.hload_16 (by rw [F₀.hp16_eq]; exact Nat.cast_nonneg _) (by rw [F₀.hp16_eq]; have := F₀.hseqk_le; simp [Width.bits]; omega)
                  hp64 := hparam_env0 F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                  hp88 := hparam_env0 F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                  hp96 := hparam_env0 F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                  hp972 := by rw [← F₀.hp972_eq]; exact hparam_env0 F₀.hload_972 (by rw [F₀.hp972_eq]) (by rw [F₀.hp972_eq]; decide)
                  hp1088 := hparam_env0 F₀.hload_1088 F₀.hp1088_rng.1 F₀.hp1088_rng.2
                  hp1096 := hparam_env0 F₀.hload_1096 (by rw [F₀.hp1096_eq]; exact Nat.cast_nonneg _) (by rw [F₀.hp1096_eq]; have := F₀.hseqk_le; simp [Width.bits]; omega)
                  hp1100 := hparam_env0 F₀.hload_1100 (by rw [F₀.hp1100_eq]; exact Nat.cast_nonneg _) (by rw [F₀.hp1100_eq]; have := F₀.hD_le; simp [Width.bits]; omega)
                  hp1112 := hparam_env0 F₀.hload_1112 F₀.hp1112_rng.1 F₀.hp1112_rng.2
                  hp1120 := hparam_env0 F₀.hload_1120 F₀.hp1120_rng.1 F₀.hp1120_rng.2
                  hp1128 := hparam_env0 F₀.hload_1128 F₀.hp1128_rng.1 F₀.hp1128_rng.2
                  hp1136 := hparam_env0 F₀.hload_1136 F₀.hp1136_rng.1 F₀.hp1136_rng.2
                  hp1148 := hparam_env0 F₀.hload_1148 (by rw [F₀.hp1148_eq]; exact Nat.cast_nonneg _) (by rw [F₀.hp1148_eq]; have := F₀.hDv_le; simp [Width.bits]; omega)
                  hp1160 := hparam_env0 F₀.hload_1160 F₀.hp1160_rng.1 F₀.hp1160_rng.2
                  hp1168 := hparam_env0 F₀.hload_1168 F₀.hp1168_rng.1 F₀.hp1168_rng.2
                  hp1176 := hparam_env0 F₀.hload_1176 F₀.hp1176_rng.1 F₀.hp1176_rng.2
                  hp1720 := by rw [← F₀.hp1720_eq]; exact hparam_env0 F₀.hload_1720 (by rw [F₀.hp1720_eq]; exact Nat.cast_nonneg _) (by rw [F₀.hp1720_eq]; have := F₀.hH_lt31; simp [Width.bits]; omega)
                  hp1724 := hparam_env0 F₀.hload_1724 F₀.hp1724_rng.1 F₀.hp1724_rng.2
                  hp1728 := hparam_env0 F₀.hload_1728 F₀.hp1728_rng.1 F₀.hp1728_rng.2
                  hp1732 := hparam_env0 F₀.hload_1732 (by have := F₀.hp1732_pos; omega) (by have := F₀.hp1732_lt31; simp [Width.bits]; omega)
                  hp1736 := hparam_env0 F₀.hload_1736 F₀.hp1736_rng.1 F₀.hp1736_rng.2
                  hp1740 := hparam_env0 F₀.hload_1740 F₀.hp1740_rng.1 F₀.hp1740_rng.2
                  hp1744 := hparam_env0 F₀.hload_1744 (by rw [F₀.hp1744_eq]; exact mul_nonneg (by have := F₀.hp1732_pos; omega) (Nat.cast_nonneg _)) (by have := F₀.hp1744_lt31; simp [Width.bits]; omega)
                  hp1748 := hparam_env0 F₀.hload_1748 F₀.hp1748_rng.1 F₀.hp1748_rng.2
                  hp1752 := hparam_env0 F₀.hload_1752 F₀.hp1752_rng.1 F₀.hp1752_rng.2
                  hp1756 := hparam_env0 F₀.hload_1756
                    (by rw [F₀.hp1756_eq]; split_ifs
                        · omega
                        · exact Int.emod_nonneg _ (b := paramInt L 1732 .w32) (by have := F₀.hp1732_pos; omega))
                    (by rw [F₀.hp1756_eq]; split_ifs
                        · decide
                        · have hlt := Int.emod_lt_of_pos ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) F₀.hp1732_pos
                          have h31 := F₀.hp1732_lt31
                          have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                          omega)
                  hp1760 := hparam_env0 F₀.hload_1760 F₀.hp1760_rng.1 F₀.hp1760_rng.2
                  hp1764 := hparam_env0 F₀.hload_1764 F₀.hp1764_rng.1 F₀.hp1764_rng.2
                  hp1768 := hparam_env0 F₀.hload_1768
                    (by rw [F₀.hp1768_eq]; exact Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by have := F₀.hp1732_pos; omega))
                    (by rw [F₀.hp1768_eq]
                        have hdiv : ((sz₀.Hk : ℤ) * (sz₀.B : ℤ)) / paramInt L 1732 .w32 ≤ (sz₀.Hk : ℤ) * (sz₀.B : ℤ) :=
                          Int.ediv_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                        have hcid0 : (0 : ℤ) ≤ (cid.x : ℤ) := Nat.cast_nonneg _
                        have hNN_ge1 : (sz₀.NN : ℤ) ≥ 1 := by
                          by_contra h0
                          have hNN0 : (sz₀.NN : ℤ) = 0 := by omega
                          rw [hNN0, zero_mul, zero_mul] at hcx_ltZ; omega
                        have hHB_nn : (0 : ℤ) ≤ (sz₀.Hk : ℤ) * (sz₀.B : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                        have hHB_le : (sz₀.Hk : ℤ) * (sz₀.B : ℤ) ≤ (sz₀.NN : ℤ) * (sz₀.Hk : ℤ) * (sz₀.B : ℤ) := by
                          have h1 := mul_le_mul_of_nonneg_right hNN_ge1 hHB_nn
                          simpa [one_mul, mul_assoc] using h1
                        have hHB_lt : (sz₀.Hk : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := lt_of_le_of_lt hHB_le hNNHB_lt31
                        have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                        omega)
                }
                have R0 := build_lpt_eval F₀ hE0 (Nat.cast_nonneg _) hcx_ltZ hNNHB_lt31
                let mStart0 : ℤ := R0.mMin + ((sz₀.NM : ℤ) - R0.mMin) % 2
                let env : Var → Option ℤ := updEnv env0 (.iter 10) (some mStart0)
                have hagree0 : ∀ v, v ≠ .iter 10 → env v = env0 v := fun v hv => by simp [env, updEnv, hv]
                have hok : FpEnvOk (L.cta c.val) tid.val env := {
                  noInit := fun τ i => by rw [hagree0 _ (by intro h; cases h)]
                  sreg32 := fun sr _ v hv z hz => by
                    rw [hagree0 _ (by intro h; cases h)] at hz
                    cases sr <;> simp [env0] at hz
                    · subst hz
                      have hlocal : (L.cta c.val).localTid tid.val = tid.val := by
                        unfold Launch.cta Launch.localTid Launch.clustered; simp [hcluster, Dim3.size]
                      have htx_pos : ({ x := 384, y := 1, z := 1 } : Dim3).pos tid.val = ⟨tid.val, 0, 0⟩ := by
                        simp [Dim3.pos, Nat.mod_eq_of_lt htid_lt, Nat.div_eq_of_lt htid_lt]
                      simp [Launch.sreg, hcta_ntid, hlocal, htx_pos] at hv
                      subst hv; exact ⟨by simp [Nat.mod_eq_of_lt htid_lt], by omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcx_lt31; omega⟩
                  sreg64 := fun sr hw _ _ _ hz => by
                    rw [hagree0 _ (by intro h; cases h)] at hz
                    cases sr <;> simp [env0, SReg.width] at hw hz
                  param := fun off w v hv z hz => by
                    rw [hagree0 _ (by intro h; cases h)] at hz
                    rw [hcta_param] at hv
                    have hv' : MemRead.load L.param off w = some v := hv
                    simp only [env0] at hz; rw [hv'] at hz
                    cases v with
                    | int z' =>
                      simp only at hz; split_ifs at hz with hfit
                      injection hz with hz; subst hz
                      exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2], by simp [Val.Fits, hfit.1, hfit.2]⟩
                    | num _ _ | pair _ _ => cases hz
                }
                have hE : LptEnvFacts L sz₀ env (cid.x : ℤ) := {
                  hcx_env := by rw [hagree0 _ (by decide), hE0.hcx_env]
                  hp0 := by rw [hagree0 _ (by decide), hE0.hp0]
                  hp16 := by rw [hagree0 _ (by decide), hE0.hp16]
                  hp64 := by rw [hagree0 _ (by decide), hE0.hp64]
                  hp88 := by rw [hagree0 _ (by decide), hE0.hp88]
                  hp96 := by rw [hagree0 _ (by decide), hE0.hp96]
                  hp972 := by rw [hagree0 _ (by decide), hE0.hp972]
                  hp1088 := by rw [hagree0 _ (by decide), hE0.hp1088]
                  hp1096 := by rw [hagree0 _ (by decide), hE0.hp1096]
                  hp1100 := by rw [hagree0 _ (by decide), hE0.hp1100]
                  hp1112 := by rw [hagree0 _ (by decide), hE0.hp1112]
                  hp1120 := by rw [hagree0 _ (by decide), hE0.hp1120]
                  hp1128 := by rw [hagree0 _ (by decide), hE0.hp1128]
                  hp1136 := by rw [hagree0 _ (by decide), hE0.hp1136]
                  hp1148 := by rw [hagree0 _ (by decide), hE0.hp1148]
                  hp1160 := by rw [hagree0 _ (by decide), hE0.hp1160]
                  hp1168 := by rw [hagree0 _ (by decide), hE0.hp1168]
                  hp1176 := by rw [hagree0 _ (by decide), hE0.hp1176]
                  hp1720 := by rw [hagree0 _ (by decide), hE0.hp1720]
                  hp1724 := by rw [hagree0 _ (by decide), hE0.hp1724]
                  hp1728 := by rw [hagree0 _ (by decide), hE0.hp1728]
                  hp1732 := by rw [hagree0 _ (by decide), hE0.hp1732]
                  hp1736 := by rw [hagree0 _ (by decide), hE0.hp1736]
                  hp1740 := by rw [hagree0 _ (by decide), hE0.hp1740]
                  hp1744 := by rw [hagree0 _ (by decide), hE0.hp1744]
                  hp1748 := by rw [hagree0 _ (by decide), hE0.hp1748]
                  hp1752 := by rw [hagree0 _ (by decide), hE0.hp1752]
                  hp1756 := by rw [hagree0 _ (by decide), hE0.hp1756]
                  hp1760 := by rw [hagree0 _ (by decide), hE0.hp1760]
                  hp1764 := by rw [hagree0 _ (by decide), hE0.hp1764]
                  hp1768 := by rw [hagree0 _ (by decide), hE0.hp1768]
                }
                have R := build_lpt_eval F₀ hE (Nat.cast_nonneg _) hcx_ltZ hNNHB_lt31
                have hR_mMin : R.mMin = R0.mMin := by
                  have h1 : R.sec = R0.sec := by rw [R.hsec_eq, R0.hsec_eq]
                  have h2 : R.rem = R0.rem := by rw [R.hrem_eq, R0.hrem_eq]
                  have h3 : R.d = R0.d := by rw [R.hd_eq, R0.hd_eq, h1]
                  have h4 : R.nb = R0.nb := by rw [R.hnb_eq, R0.hnb_eq, h2, h3]
                  rw [R.hmMin_eq, R0.hmMin_eq, h4]
                have hit10 : env (.iter 10) = some (R.mMin + ((sz₀.NM : ℤ) - R.mMin) % 2) := by
                  simp [env, updEnv, mStart0, hR_mMin]
                have htx_env : env (.sreg .tidX) = some (tid.val : ℤ) := by
                  rw [hagree0 _ (by decide)]
                refine ⟨env, hok, (fun _ h => nomatch h), ?_,
                  (by rw [hroNil]; intro _ h; cases h), ?_, ?_⟩
                · exact fun op hop => valid_top_op hC hT hBase16 hdescs hpre_all hpre₀ F₀ hcta_tmaps
                    hE R htx_env ⟨Int.natCast_nonneg _, by exact_mod_cast htid_lt⟩ (hops_chk op hop)
                · -- Both warp-uniform shfl.sync.idx VCs (phase 0: tidX >>> 5, phase 1: tidX >>> 7)
                  intro sh hsh_mem
                  have hsh := hsh_chk sh hsh_mem
                  unfold checkShfl at hsh
                  split at hsh
                  · next hph hsrc =>
                    refine SymShflVC.valid_of_eval_eq (z := ((tid.val / 32 : Nat) : ℤ)) (fun _ => ?_) (fun v => ?_)
                    · rw [hsrc]
                      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                      have hsh5 : (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits = 32 := by decide
                      simp only [SymTerm.eval, htx_env, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                        Fn2.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh5,
                        Int.emod_eq_of_lt (Int.natCast_nonneg tid.val) (by omega : (tid.val : ℤ) < 2 ^ 32)]
                      congr 1
                      have hd : (tid.val : ℤ) / 32 = ((tid.val / 32 : Nat) : ℤ) := by omega
                      rw [hd]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
                    · simp [sp, hph]
                  · next hph hsrc =>
                    refine SymShflVC.valid_of_eval_eq (z := (((tid.val / 32) / 4 : Nat) : ℤ)) (fun _ => ?_) (fun v => ?_)
                    · rw [hsrc]
                      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := by decide
                      have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
                      simp only [SymTerm.eval, htx_env, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                        Fn2.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh7,
                        Int.emod_eq_of_lt (Int.natCast_nonneg tid.val) (by omega : (tid.val : ℤ) < 2 ^ 32)]
                      congr 1
                      have hd : (tid.val : ℤ) / 128 = (((tid.val / 32) / 4 : Nat) : ℤ) := by omega
                      rw [hd]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
                    · simp [sp, hph]
                  · cases hsh
                · -- Both loops (1867: TMA load only; 2197: dQaccum bulkReduce)
                  rw [hl]
                  intro vc' hvc_mem
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc_mem
                  rcases hvc_mem with rfl | rfl
                  · obtain ⟨epc, er, br, cnd, ops0, rfl, hops0⟩ := checkL1867_elim hvc0_chk
                    unfold SymLoopVCExt.Valid; intro _
                    refine ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 1) (some (k : ℤ)),
                      fun v hv => by simp [updEnv, hv 1 List.mem_cons_self], by simp [updEnv],
                      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                      fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                    intro op hop
                    have hld := hops0 op hop
                    unfold checkLoadOnly at hld; split at hld
                    · next _ _ tm _ _ =>
                      intro _; refine ⟨tm, rfl, fun _ _ _ _ _ _ => ?_⟩
                      split_ifs <;> intro _ _ _ _ <;> trivial
                    · cases hld
                  · exact valid_l2197 hC hT hdescs hpre_all hpre₀ F₀ hE R (Nat.cast_nonneg _)
                      hcx_ltZ hNNHB_lt31 hit10 hvc1_chk)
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
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (h32 sz₀ s₀ i₀ hpre₀))
              have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
            · have h0 := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2 * (0 : Nat)) .w16 (Or.inl (h64 0 (by decide) sz₀ s₀ i₀ hpre₀))
              have h1 := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2 * (1 : Nat)) .w16 (Or.inl (h64 1 (by decide) sz₀ s₀ i₀ hpre₀))
              have h2 := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2 * (2 : Nat)) .w16 (Or.inl (h64 2 (by decide) sz₀ s₀ i₀ hpre₀))
              have h3 := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2 * (3 : Nat)) .w16 (Or.inl (h64 3 (by decide) sz₀ s₀ i₀ hpre₀))
              have hw16 : (Width.w16.bytes : ℤ) = 2 := rfl
              have hw64 : Width.w64.bytes = 8 := rfl
              rw [hw16] at h0 h1 h2 h3; rw [hw64]
              simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
              rcases h0 with h0a | h0b
              · right; exact_mod_cast (by omega : (a : ℤ) + 8 ≤ (b : ℤ))
              · rcases h1 with h1a | h1b
                · omega
                · rcases h2 with h2a | h2b
                  · omega
                  · rcases h3 with h3a | h3b
                    · omega
                    · left; exact_mod_cast (by omega : (b : ℤ) + 8 ≤ (a : ℤ))
          exact hmain.2.1 a hfar (hnp a)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdSm90.a432c8a67d.Concrete



