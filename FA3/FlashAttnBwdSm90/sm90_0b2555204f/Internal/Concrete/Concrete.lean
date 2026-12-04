import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdSm90` (`0b2555204f`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnBwdSm90` (`hdim=128, bf16, GQA=1, LPT=0, Deterministic=1, TileShape_MNK=(80,128,128),
SingleTileScheduler`) directly via `sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering all 20 producer TMA loads (12 top-level + 8 inside loop `1878`), all 6 `bulkReduce`
writes to `dQaccum` (4 inside loop `1619` + 2 post-loop odd-tile writes at `1747`/`1761`),
all 3 `red.global.add.s32` writes to `dq_semaphore` (2 inside loop `1619` + 1 post-loop odd-tile
write at `1775`), both epilogue `bulkReduce` writes to `dVaccum` (`1448`) and `dKaccum` (`1551`),
and both epilogue `red.global.add.s32` writes to `dv_semaphore` (`1455`) and `dk_semaphore` (`1558`).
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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0b2555204f».Concrete

/-! ## 1. Compiled PTX, Loop Hints, and Structural Certificate Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def nmMulHiTerm : SymTerm :=
  .app2 (.ibin .mulHi { basic := .s, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
    (.const 1717986919)

private def nmTerm : SymTerm :=
  .app2 (.ibin .max { basic := .s, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 }) nmMulHiTerm (.const 5))
      (.app2 (.shr { basic := .u, width := .w32 }) nmMulHiTerm (.const 31)))
    (.const 1)

private def nmEvenTerm : SymTerm :=
  .app2 (.ibin .sub { basic := .s, width := .w32 })
    nmTerm
    (.app2 (.ibin .and { basic := .b, width := .w32 }) nmTerm (.const 1))

private def twoKTerm : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2)

private def remKTerm : SymTerm :=
  .app2 (.ibin .sub { basic := .s, width := .w32 }) nmEvenTerm twoKTerm

private def loopHints : List FpLoopHintExt :=
  [{ site := 1878, iterVar := 0, invModified := [] },
   { site := 1619, iterVar := 1,
      invModified := [((3, 6751), .var (.iter 1)), ((3, 6754), twoKTerm), ((3, 6753), remKTerm)],
      postModified := [((3, 6754), nmEvenTerm)] }]

private def isNmMulHi : SymTerm → Bool
  | .app2 (.ibin .mulHi { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
      (.const 1717986919) => true
  | _ => false

private def isNmTerm : SymTerm → Bool
  | .app2 (.ibin .max { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) a (.const 5))
        (.app2 (.shr { basic := .u, width := .w32 }) b (.const 31)))
      (.const 1) => isNmMulHi a && isNmMulHi b
  | _ => false

private def isNmEvenTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) a
      (.app2 (.ibin .and { basic := .b, width := .w32 }) b (.const 1)) =>
    isNmTerm a && isNmTerm b
  | _ => false

private def isTwoKTerm : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2) => true
  | _ => false

private def isRemKTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) a b => isNmEvenTerm a && isTwoKTerm b
  | _ => false

private def isGe81Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.var (.param 0 .w32)) (.const 81)) => true
  | _ => false

private def isNmOddPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.ibin .and { basic := .b, width := .w32 }) nm (.const 1)) (.const 0)) =>
    isNmTerm nm
  | _ => false

private def isPostMBlock : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 81))
      (.const 0)
      ev => isNmEvenTerm ev
  | _ => false

private def isPostDqIdx : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) mb (.const 10240) => isPostMBlock mb
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) mb (.const 10240))
      (.const 5120) => isPostMBlock mb
  | _ => false

private def isHeadBatchSumZY : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ))))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))) => true
  | _ => false

private def isHeadBatchSumYZ : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))) => true
  | _ => false

private def isSemHB : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.var (.param 8 .w32)) (.var (.param 992 .w32)) => true
  | _ => false

private def isSemBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
          (.var (.param 8 .w32)) (.var (.sreg .ctaidZ)))) => true
  | _ => false

private def isPostDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isHeadBatchSumZY hb && isPostDqIdx idx
  | _ => false

private def isPostSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mb)))
        (.const 2)) => isSemBase sb && isSemHB hbm && isPostMBlock mb
  | _ => false

private def isLoopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) tk (.const 10240))))
        (.const 2)) => isHeadBatchSumZY hb && isTwoKTerm tk
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.var (.param 64 .w64))
          (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
        (.const c))
      (.app2 (.mulWide { basic := .s, width := .w32 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
        (.const 4)) =>
    isHeadBatchSumYZ hb && (c == 20480 || c == 40960 || c == 61440)
  | _ => false

private def isLoopSemIdx : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm tk =>
    isSemHB hbm && isTwoKTerm tk
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm1 tk)
      hbm2 =>
    isSemHB hbm1 && isTwoKTerm tk && isSemHB hbm2
  | _ => false

private def isLoopSemAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1000 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          sb
          (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isSemBase sb && isLoopSemIdx idx
  | _ => false

private def isFastDivG : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 })
        (.var (.param 1168 .w32)) (.const 1))
      (.var (.sreg .ctaidY))
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 })
          (.var (.sreg .ctaidY)) (.var (.param 1172 .w32)))
        (.var (.param 1176 .w32))) => true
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
              (.app2 (.shl { basic := .b, width := .w32 })
                (.var (.sreg .ctaidX)) (.const 14))))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.var (.param pbs .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
        (.const 2)) => pb == pBase && ph == pHead && pbs == pBatch && isFastDivG fdg
  | _ => false

private def isDkvSemAddr (pSem : Nat) : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param ps .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
                (.var (.param 1100 .w32)) (.var (.sreg .ctaidZ))))
            (.app1 (.cvt true .w32 true .w64 .w64) fdg))
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
                (.var (.param 1200 .w32)) (.var (.sreg .ctaidX)))
              (.var (.param 1100 .w32)))))
        (.const 2)) => ps == pSem && isFastDivG fdg
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .memStore _ _ addr .w32 16384 =>
    isDkvAccumAddr 1088 1112 1120 addr || isDkvAccumAddr 1128 1152 1160 addr
  | .memStore _ (_ :: pc1 :: _) addr .w32 5120 => isNmOddPc pc1 && isPostDqAddr addr
  | .memStore _ (_ :: pc1 :: _) addr .w32 1 =>
    (isNmOddPc pc1 && isPostSemAddr addr) || isDkvSemAddr 1184 addr || isDkvSemAddr 1192 addr
  | _ => false

private def checkL1619Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 5120 => isLoopDqAddr addr
  | .memStore _ _ addr .w32 1 => isLoopSemAddr addr
  | _ => false

private def checkL1878 : SymLoopVCExt → Bool
  | .mk 1878 0 [] _ _ [] _ _ false ops [] [] => ops.all checkLoadOnly
  | _ => false

private def checkL1619 : SymLoopVCExt → Bool
  | .mkPost 1619 1 [] (epc0 :: _) entryRegs
      [((3, 6751), .var (.iter 1)), ((3, 6754), tTwo), ((3, 6753), tRem)]
      bodyRegs
      (.app2 (.setp .ne { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
        (.const 0))
      false ops [] [] [((3, 6754), tPost)] =>
    isGe81Pc epc0 && isTwoKTerm tTwo && isRemKTerm tRem && isRemKTerm rCond && isNmEvenTerm tPost &&
    (match entryRegs.get (.bits .w32) 6751 with | .const 0 => true | _ => false) &&
    (match entryRegs.get (.bits .w32) 6754 with | .const 0 => true | _ => false) &&
    isNmEvenTerm (entryRegs.get (.bits .w32) 6753) &&
    (match bodyRegs.get (.bits .w32) 6751 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 1) => true
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6754 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.const 2) => isTwoKTerm t
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6753 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const 4294967294) => isRemKTerm r
     | _ => false) &&
    ops.all checkL1619Op
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] [] FpTree.empty [] 0 body with
  | some out =>
    out.exited && out.roLoads.isEmpty && out.shfls.isEmpty &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1878 vc0 && checkL1619 vc1
    | _ => false
  | none => false

set_option maxHeartbeats 1600000 in
private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1878_elim {vc : SymLoopVCExt} (h : checkL1878 vc = true) :
    ∃ epc er br c ops,
      vc = .mk 1878 0 [] epc er [] br c false ops [] [] ∧
      (∀ op ∈ ops, checkLoadOnly op = true) := by
  unfold checkL1878 at h; split at h
  · simp only [List.all_eq_true] at h
    exact ⟨_, _, _, _, _, rfl, h⟩
  · cases h

private theorem checkL1619_elim {vc : SymLoopVCExt} (h : checkL1619 vc = true) :
    ∃ epc0 epcTail entryRegs tTwo tRem bodyRegs rCond ops tPost,
      vc = .mkPost 1619 1 [] (epc0 :: epcTail) entryRegs
             [((3, 6751), .var (.iter 1)), ((3, 6754), tTwo), ((3, 6753), tRem)]
             bodyRegs
             (.app2 (.setp .ne { basic := .s, width := .w32 })
               (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
               (.const 0))
             false ops [] [] [((3, 6754), tPost)] ∧
      isGe81Pc epc0 = true ∧ isTwoKTerm tTwo = true ∧ isRemKTerm tRem = true ∧
      isRemKTerm rCond = true ∧ isNmEvenTerm tPost = true ∧
      (match entryRegs.get (.bits .w32) 6751 with | .const 0 => true | _ => false) = true ∧
      (match entryRegs.get (.bits .w32) 6754 with | .const 0 => true | _ => false) = true ∧
      isNmEvenTerm (entryRegs.get (.bits .w32) 6753) = true ∧
      (match bodyRegs.get (.bits .w32) 6751 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 1) => true
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6754 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.const 2) => isTwoKTerm t
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6753 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const 4294967294) => isRemKTerm r
       | _ => false) = true ∧
      (∀ op ∈ ops, checkL1619Op op = true) := by
  unfold checkL1619 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,
      h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
      h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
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

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hB_pos      : 0 < sz.B
  hHk_pos     : 0 < sz.Hk
  hNM_B_H_le  : sz.NM * sz.B * (sz.Hk * sz.G) ≤ 2 ^ 31
  hNN_B_Hk_le : sz.NN * sz.B * sz.Hk ≤ 2 ^ 31
  hgx         : L.nctaid.x = sz.NN
  hgy         : L.nctaid.y = sz.Hk * sz.G
  hgz         : L.nctaid.z = sz.B
  hload_0     : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8     : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_64    : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88    : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96    : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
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
  hp992_eq    : paramInt L 992 .w32 = (sz.B : ℤ)
  hp1100_eq   : paramInt L 1100 .w32 = (sz.Hk : ℤ)
  hp1200_eq   : paramInt L 1200 .w32 = (sz.B : ℤ)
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
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos   : 0 < paramInt L 0 .w32
  hseqq_le    : paramInt L 0 .w32 ≤ 1048576
  hseqk_le    : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq      : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80
  hNN_eq      : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hp1168_eq   : paramInt L 1168 .w32 = (sz.G : ℤ)
  hG_lt31     : (sz.G : ℤ) < 2 ^ 31
  hfd_ep_s    : 1 < (sz.G : ℤ) → paramInt L 1176 .w32 ≤ 32
  hfd_ep      : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.G : ℤ) →
    (if (sz.G : ℤ) = 1 then n else (n * paramInt L 1172 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1176 .w32).toNat) = n / (sz.G : ℤ)
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) ∧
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
  have p64   := cuda_param_facts hC "mainloop.mdQaccum" 64 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p88   := cuda_param_facts hC "mainloop.stride_dQaccum[1]" 88 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p96   := cuda_param_facts hC "mainloop.stride_dQaccum[2]" 96 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p104  := cuda_param_facts hC "mainloop.qhead_per_khead_divmod.divisor" 104 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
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
  rcases hpre.1 with ⟨_, _, _, hNM_B_H_le, hNN_B_Hk_le, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, _hcausal,
    hv_B, hv_Hk, hv_G, _hv_D, _hv_Dv, hv_NM, hv_NN,
    hv_shapes, hv_dkvacc_sh, _hv_dkv_sh, hv_epout, _halign, _hv_tma_dkv, _hv_tma_in, _hv_dle,
    _hv_fdm1, _hfdm2, hv_fdm3, _hhw, _hsched, _hfdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hcausal _hv_D _hv_Dv _hv_dkv_sh _halign
    _hv_tma_dkv _hv_tma_in _hv_dle _hv_fdm1 _hfdm2 _hhw _hsched _hfdm4 _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3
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
    p0.2.1, p104.2.1]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_g
  obtain ⟨r992, hr992, hs992⟩ := opt_map_signed_eq_int hv_B
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  obtain ⟨hG_lt31', hG_raw⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg _) hG_s
  have hG_lt31 : (sz.G : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hG_lt31'; omega
  simp only [hr992, hr24, hs992, hs24, Option.map_some, Option.bind_some,
    Option.some.injEq, SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false,
    or_false, ne_eq, not_true_eq_false, ite_true, ite_false] at hv_g hv_NN hv_NM
  simp only [ite_true] at hv_pos hv_shapes
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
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
      hr992, Option.map_some, hs992]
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
  have ⟨r16, hr16, hr16_pos⟩ : ∃ r16, MemRead.intAt? L.param 16 .w32 = some r16 ∧ 0 < signedBits .w32 r16 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos2
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h16 : MemRead.intAt? L.param 16 .w32 with
    | none => simp [h16] at hv
    | some r16 =>
      simp only [h16, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r16, rfl, hlt⟩
      · omega
  have hNM_eq : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80 := by
    rw [hseqq_eq_raw] at hv_NM
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hNN_eq_r16 : (sz.NN : ℤ) = (signedBits .w32 r16 + 127) / 128 := by
    simp only [hr16, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hv_NN
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hgx : L.nctaid.x = sz.NN := by
    have hgx' := hv_g.1
    simp only [hr16, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false] at hgx'
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    split_ifs at hgx' with heq
    · omega
    · simp at hgx'
  have hgz : L.nctaid.z = sz.B := by
    have hgz' := hv_g.2.2
    split_ifs at hgz' with heq
    · omega
    · simp at hgz'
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
  have hgy : L.nctaid.y = sz.Hk * sz.G := by
    have hgy' := hv_g.2.1
    simp only [hr8, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false, hs8] at hgy'
    split_ifs at hgy' with heq
    · omega
    · simp at hgy'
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
      some (.int (signedBits .w32 r16)) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr16, Option.map_some]
  have hseqk_r16 : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = signedBits .w32 r16 := by
    intro b; have hb := hv_seqk ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_K0_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have hseqk0_eq : (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) = signedBits .w32 r16 := hseqk_r16 ⟨0, hB_pos⟩
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have hseqk_le : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576 := (hsk_bound ⟨0, hB_pos⟩).2
  have hNN_eq : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128 := by omega
  obtain ⟨r904, hr904, hs904⟩ : ∃ r904, MemRead.intAt? L.param 904 .w32 = some r904 ∧
      signedBits .w32 r904 = (sz.NM : ℤ) * 80 := by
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
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) := by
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
      hr16, Option.map_some] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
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
  have hp992_eq : paramInt L 992 .w32 = (sz.B : ℤ) := by
    rw [p992.2.1, Option.some.injEq] at hr992; subst hr992
    exact (signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hs992).2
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
    hload_0 := p0.1, hload_8 := p8.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_992 := p992.1, hload_1000 := p1000.1
    hload_1088 := p1088.1, hload_1100 := p1100.1, hload_1112 := p1112.1, hload_1120 := p1120.1
    hload_1128 := p1128.1, hload_1152 := p1152.1, hload_1160 := p1160.1
    hload_1168 := p1168.1, hload_1172 := p1172.1, hload_1176 := p1176.1
    hload_1184 := p1184.1, hload_1192 := p1192.1, hload_1200 := p1200.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1, hint_1000 := p1000.2.1
    hint_1088 := p1088.2.1, hint_1112 := p1112.2.1, hint_1120 := p1120.2.1
    hint_1128 := p1128.2.1, hint_1152 := p1152.2.1, hint_1160 := p1160.2.1
    hint_1184 := p1184.2.1, hint_1192 := p1192.2.1
    hp8_eq, hp992_eq, hp1100_eq, hp1200_eq
    hp64_rng := p64.2.2, hp88_rng := p88.2.2, hp96_rng := p96.2.2, hp1000_rng := p1000.2.2
    hp1088_rng := p1088.2.2, hp1112_rng := p1112.2.2, hp1120_rng := p1120.2.2
    hp1128_rng := p1128.2.2, hp1152_rng := p1152.2.2, hp1160_rng := p1160.2.2
    hp1172_rng := p1172.2.2, hp1176_rng := p1176.2.2
    hp1184_rng := p1184.2.2, hp1192_rng := p1192.2.2
    hseqq_eq, hseqq_pos, hseqq_le, hseqk_le, hNM_eq, hNN_eq
    hp1168_eq, hG_lt31, hfd_ep_s, hfd_ep
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    hshKacc := ⟨hshKacc0_eq, hshKacc1_eq, hshKacc2_eq⟩
    hshVacc := ⟨hshVacc0_eq, hshVacc1_eq, hshVacc2_eq⟩
  }

private theorem dq_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 80 * 128, 1),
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
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 10240)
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

/-! ## 4. Symbolic Term Evaluation Lemmas -/

private theorem eval_isNmMulHi {env : Var → Option ℤ} {p0 : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    {t : SymTerm} (ht : isNmMulHi t = true) :
    t.eval env = some ((p0 + 79) * 1717986919 / 2 ^ 32) := by
  unfold isNmMulHi at ht; split at ht
  · simp only [SymTerm.eval, hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ p0) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 79) (by omega)]
    have h79 : (p0 + 79) % 2 ^ Width.w32.bits = p0 + 79 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [h79, toSigned_w32_eq (by omega : (0 : ℤ) ≤ p0 + 79) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1717986919) (by omega)]
    have hprod : 0 ≤ (p0 + 79) * 1717986919 ∧ (p0 + 79) * 1717986919 < 2 ^ 31 * 2 ^ 32 :=
      ⟨by nlinarith, by nlinarith⟩
    have hq_lo : 0 ≤ (p0 + 79) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg hprod.1 (by norm_num)
    have hq_hi : (p0 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := Int.ediv_lt_of_lt_mul (by norm_num) hprod.2
    simp only [Width.bits, Option.some.injEq]
    exact Int.emod_eq_of_lt hq_lo (by omega)
  · cases ht

private theorem eval_isNmTerm {env : Var → Option ℤ} {p0 nm : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    (hnm : nm = (p0 + 79) / 80)
    {t : SymTerm} (ht : isNmTerm t = true) :
    t.eval env = some nm := by
  unfold isNmTerm at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isNmMulHi hp0 h0 hle ht.1
    have hb := eval_isNmMulHi hp0 h0 hle ht.2
    have hmd := magic_div80_exact (n := p0 + 79) (by omega) (by omega)
    dsimp only at hmd
    have hprod : 0 ≤ (p0 + 79) * 1717986919 ∧ (p0 + 79) * 1717986919 < 2 ^ 31 * 2 ^ 32 :=
      ⟨by nlinarith, by nlinarith⟩
    have hhi_lo : 0 ≤ (p0 + 79) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg hprod.1 (by norm_num)
    have hhi_hi : (p0 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := Int.ediv_lt_of_lt_mul (by norm_num) hprod.2
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, reduceCtorEq, toSigned_w32_eq hhi_lo hhi_hi]
    have hsh1_eq : ((p0 + 79) * 1717986919 / 2 ^ 32 / (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits) % 2 ^ Width.w32.bits =
        (p0 + 79) * 1717986919 / 2 ^ 32 / 32 := by
      have h5 : (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits = 32 := by decide
      rw [h5]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hsh2_eq : ((p0 + 79) * 1717986919 / 2 ^ 32 / (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits) % 2 ^ Width.w32.bits =
        (p0 + 79) * 1717986919 / 2 ^ 32 / 2 ^ 31 := by
      have h31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
      rw [h31]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hsh1_eq, hsh2_eq,
      toSigned_w32_eq (x := (p0 + 79) * 1717986919 / 2 ^ 32 / 32) (by omega) (by omega),
      toSigned_w32_eq (x := (p0 + 79) * 1717986919 / 2 ^ 32 / 2 ^ 31) (by omega) (by omega),
      hmd, ← hnm]
    have hnm_lo : 0 ≤ nm := by omega
    have hnm_hi : nm < 2 ^ 31 := by omega
    have hnm_m : nm % 2 ^ Width.w32.bits = nm := Int.emod_eq_of_lt hnm_lo (by simp [Width.bits]; omega)
    rw [hnm_m, toSigned_w32_eq hnm_lo hnm_hi, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega)]
    rw [show max nm 1 = nm by omega, hnm_m]
  · cases ht

private theorem eval_isNmEvenTerm {env : Var → Option ℤ} {p0 nm : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    (hnm : nm = (p0 + 79) / 80)
    {t : SymTerm} (ht : isNmEvenTerm t = true) :
    t.eval env = some (nm - nm % 2) := by
  unfold isNmEvenTerm at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isNmTerm hp0 h0 hle hnm ht.1
    have hb := eval_isNmTerm hp0 h0 hle hnm ht.2
    have hnm_lo : 0 ≤ nm := by omega
    have hnm_lt31 : nm < 2 ^ 31 := by omega
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, reduceCtorEq, bitsOf_w32_and_one hnm_lo (by omega)]
    have hmod_m : (nm % 2) % 2 ^ Width.w32.bits = nm % 2 := Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hmod_m, toSigned_w32_eq hnm_lo hnm_lt31, toSigned_w32_eq (by omega) (by omega)]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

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

private theorem eval_isHeadBatchSumZY {env : Var → Option ℤ} {p88 p96 cy cz : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hcy : env (.sreg .ctaidY) = some cy) (hcz : env (.sreg .ctaidZ) = some cz)
    (hp88_r : 0 ≤ p88 ∧ p88 < 2 ^ 64) (hp96_r : 0 ≤ p96 ∧ p96 < 2 ^ 64)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    {t : SymTerm} (ht : isHeadBatchSumZY t = true) :
    t.eval env = some ((cz * p96 + cy * p88) % 2 ^ 64) := by
  unfold isHeadBatchSumZY at ht; split at ht
  · simp only [SymTerm.eval, hp88, hp96, hcy, hcz, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hcz_r.1 (by simp [Width.bits]; omega : cz < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hcy_r.1 (by simp [Width.bits]; omega : cy < 2 ^ Width.w32.bits),
      toSigned_w32_eq hcz_r.1 (by omega), toSigned_w32_eq hcy_r.1 (by omega)]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hcz64 : cz % 2 ^ 64 = cz := Int.emod_eq_of_lt hcz_r.1 (by omega)
    have hcy64 : cy % 2 ^ 64 = cy := Int.emod_eq_of_lt hcy_r.1 (by omega)
    simp only [hw64, hcz64, hcy64]
    exact mul_add_mod64_signed p96 cz p88 cy
  · cases ht

private theorem eval_isHeadBatchSumYZ {env : Var → Option ℤ} {p88 p96 cy cz : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hcy : env (.sreg .ctaidY) = some cy) (hcz : env (.sreg .ctaidZ) = some cz)
    (hp88_r : 0 ≤ p88 ∧ p88 < 2 ^ 64) (hp96_r : 0 ≤ p96 ∧ p96 < 2 ^ 64)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    {t : SymTerm} (ht : isHeadBatchSumYZ t = true) :
    t.eval env = some ((cz * p96 + cy * p88) % 2 ^ 64) := by
  unfold isHeadBatchSumYZ at ht; split at ht
  · simp only [SymTerm.eval, hp88, hp96, hcy, hcz, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hcz_r.1 (by simp [Width.bits]; omega : cz < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hcy_r.1 (by simp [Width.bits]; omega : cy < 2 ^ Width.w32.bits),
      toSigned_w32_eq hcz_r.1 (by omega), toSigned_w32_eq hcy_r.1 (by omega)]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hcz64 : cz % 2 ^ 64 = cz := Int.emod_eq_of_lt hcz_r.1 (by omega)
    have hcy64 : cy % 2 ^ 64 = cy := Int.emod_eq_of_lt hcy_r.1 (by omega)
    simp only [hw64, hcz64, hcy64]
    rw [mul_add_mod64_signed]; congr 1; ring
  · cases ht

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

private theorem add_shl2_c_mw_mod64 (p64 hb c k : ℤ)
    (hp64 : 0 ≤ p64 ∧ p64 < 2 ^ 64) (hc : 0 ≤ c ∧ c < 2 ^ 31) (hk : 0 ≤ k ∧ k * 20480 < 2 ^ 31) :
    ((Fn2.eval (.shl { basic := .b, width := .w64 }) (hb % 2 ^ 64) 2).bind fun vs =>
      (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs).bind fun va =>
        (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
          Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((k * 20480 * 4) % 2 ^ 64)) =
    some ((p64 + hb * 4 + c + k * 20480 * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

private theorem eval_isFastDivG {env : Var → Option ℤ} {g m s cy : ℤ}
    (hp1168 : env (.param 1168 .w32) = some g)
    (hp1172 : env (.param 1172 .w32) = some m)
    (hp1176 : env (.param 1176 .w32) = some s)
    (hcy : env (.sreg .ctaidY) = some cy)
    (hg_pos : 0 < g) (hg_lt31 : g < 2 ^ 31)
    (hm_r : 0 ≤ m ∧ m < 2 ^ 32)
    (hs_nn : 0 ≤ s) (hs_le : 1 < g → s ≤ 32)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16)
    (hfd : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < g →
      (if g = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / g)
    {t : SymTerm} (ht : isFastDivG t = true) :
    t.eval env = some (cy / g) := by
  unfold isFastDivG at ht; split at ht
  · have hq := hfd cy hcy_r.1 (by omega) hg_pos
    by_cases hg1 : g = 1
    · simp only [SymTerm.eval, hp1168, hp1172, hp1176, hcy, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hg1,
        toSigned_w32_eq (x := 1) (by omega) (by omega), decide_true]
      rw [Int.ediv_one]
    · simp only [hg1, ite_false] at hq
      have hs32 : s ≤ 32 := hs_le (by omega)
      have hmin : min s.toNat Width.w32.bits = s.toNat := by simp [Width.bits]; omega
      have hmul_lo : 0 ≤ cy * m / 2 ^ 32 := Int.ediv_nonneg (Int.mul_nonneg hcy_r.1 hm_r.1) (by norm_num)
      have hmul_hi : cy * m / 2 ^ 32 < 2 ^ 32 := by
        have hlt : cy * m < 2 ^ 32 * 2 ^ 32 := by nlinarith
        exact Int.ediv_lt_of_lt_mul (by norm_num) hlt
      have hdiv_lo : 0 ≤ (cy * m / 2 ^ 32) / 2 ^ s.toNat := Int.ediv_nonneg hmul_lo (by positivity)
      have hdiv_hi : (cy * m / 2 ^ 32) / 2 ^ s.toNat < 2 ^ 32 := by
        have : (cy * m / 2 ^ 32) / 2 ^ s.toNat ≤ cy * m / 2 ^ 32 := Int.ediv_le_self _ (by positivity)
        omega
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
      simp only [SymTerm.eval, hp1168, hp1172, hp1176, hcy, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32,
        toSigned_w32_eq (x := g) (by omega) hg_lt31,
        toSigned_w32_eq (x := 1) (by omega) (by omega),
        hg1, decide_false,
        Int.emod_eq_of_lt hmul_lo hmul_hi,
        hmin,
        Int.emod_eq_of_lt hdiv_lo hdiv_hi,
        hq]
      simp only [show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.emod_eq_of_lt (hq ▸ hdiv_lo) (hq ▸ hdiv_hi)]
  · cases ht

private theorem eval_isDkvAccumAddr {env : Var → Option ℤ}
    {pBase pHead pBatch : Nat} {bV hV btV g m s cx cy cz : ℤ}
    (hpb : env (.param pBase .w64) = some bV)
    (hph : env (.param pHead .w64) = some hV)
    (hpbt : env (.param pBatch .w64) = some btV)
    (hp1168 : env (.param 1168 .w32) = some g)
    (hp1172 : env (.param 1172 .w32) = some m)
    (hp1176 : env (.param 1176 .w32) = some s)
    (hcx : env (.sreg .ctaidX) = some cx)
    (hcy : env (.sreg .ctaidY) = some cy)
    (hcz : env (.sreg .ctaidZ) = some cz)
    (hb_r : 0 ≤ bV ∧ bV < 2 ^ 64)
    (hh_r : 0 ≤ hV ∧ hV < 2 ^ 64)
    (hbt_r : 0 ≤ btV ∧ btV < 2 ^ 64)
    (hg_pos : 0 < g) (hg_lt31 : g < 2 ^ 31)
    (hm_r : 0 ≤ m ∧ m < 2 ^ 32) (hs_nn : 0 ≤ s) (hs_le : 1 < g → s ≤ 32)
    (hcx_r : 0 ≤ cx ∧ cx < 8192) (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hfd : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < g →
      (if g = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / g)
    {t : SymTerm} (ht : isDkvAccumAddr pBase pHead pBatch t = true) :
    t.eval env = some ((bV + (cz * btV + (cy / g) * hV + cx * 16384) * 4) % 2 ^ 64) := by
  unfold isDkvAccumAddr at ht; split at ht
  · next pb ph fdg pbs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hfdg⟩ := ht
    have hq_ev := eval_isFastDivG hp1168 hp1172 hp1176 hcy hg_pos hg_lt31 hm_r hs_nn hs_le hcy_r hfd hfdg
    have hq_nn : 0 ≤ cy / g := Int.ediv_nonneg hcy_r.1 (by omega)
    have hq_lt : cy / g < 2 ^ 16 := by
      have : cy / g ≤ cy := Int.ediv_le_self _ hcy_r.1
      omega
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hsh14 : (2 : ℤ) ^ min (Int.toNat 14) Width.w32.bits = 16384 := by decide
    have hsh2 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
    simp only [SymTerm.eval, hpb, hph, hpbt, hcx, hcz, hq_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64, hsh14, hsh2,
      Int.emod_eq_of_lt hq_nn (by omega : cy / g < 2 ^ 32),
      Int.emod_eq_of_lt hcx_r.1 (by omega : cx < 2 ^ 32),
      Int.emod_eq_of_lt (by omega : 0 ≤ cx * 16384) (by omega : cx * 16384 < 2 ^ 32),
      Int.emod_eq_of_lt hcz_r.1 (by omega : cz < 2 ^ 32),
      toSigned_w32_eq hq_nn (by omega),
      toSigned_w32_eq (by omega : 0 ≤ cx * 16384) (by omega),
      toSigned_w32_eq hcz_r.1 (by omega),
      Int.emod_emod]
    congr 1
    have hgoal : (bV + (hV * (cy / g) + cx * 16384 + btV * cz) * 4) % 2 ^ 64 =
        (bV + (cz * btV + (cy / g) * hV + cx * 16384) * 4) % 2 ^ 64 := by congr 1; ring
    rw [← hgoal]
    simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]
  · cases ht

private theorem eval_isSemHB {env : Var → Option ℤ} {Hq B : ℤ}
    (hp8 : env (.param 8 .w32) = some Hq) (hp992 : env (.param 992 .w32) = some B)
    (hHq : 0 < Hq) (hB : 0 < B) (hHq_lt : Hq < 2 ^ 31) (hB_lt : B < 2 ^ 31)
    (hprod_lt : Hq * B < 2 ^ 31)
    {t : SymTerm} (ht : isSemHB t = true) :
    t.eval env = some (Hq * B) := by
  unfold isSemHB at ht; split at ht
  · simp only [SymTerm.eval, hp8, hp992, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ Hq) hHq_lt,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ B) hB_lt]
    congr 1; exact Int.emod_eq_of_lt (by nlinarith) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_isSemBase {env : Var → Option ℤ} {Hq cy cz : ℤ}
    (hp8 : env (.param 8 .w32) = some Hq)
    (hcy : env (.sreg .ctaidY) = some cy) (hcz : env (.sreg .ctaidZ) = some cz)
    (hHq : 0 < Hq) (hHq_lt : Hq < 2 ^ 31)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hprod_lt : Hq * cz < 2 ^ 31)
    {t : SymTerm} (ht : isSemBase t = true) :
    t.eval env = some ((cy + Hq * cz) % 2 ^ 64) := by
  unfold isSemBase at ht; split at ht
  · have hmul_nn : 0 ≤ Hq * cz := by nlinarith
    have hmul_m : (Hq * cz) % 2 ^ Width.w32.bits = Hq * cz :=
      Int.emod_eq_of_lt hmul_nn (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, hp8, hcy, hcz, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hcy_r.1 (by simp [Width.bits]; omega : cy < 2 ^ Width.w32.bits),
      toSigned_w32_eq hcy_r.1 (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ Hq) hHq_lt,
      toSigned_w32_eq hcz_r.1 (by omega),
      hmul_m, toSigned_w32_eq hmul_nn hprod_lt]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod,
      Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · cases ht

private theorem eval_isDkvSemAddr {env : Var → Option ℤ}
    {pSem : Nat} {semV Hk B g m s cx cy cz NN : ℤ}
    (hps : env (.param pSem .w64) = some semV)
    (hp1100 : env (.param 1100 .w32) = some Hk)
    (hp1200 : env (.param 1200 .w32) = some B)
    (hp1168 : env (.param 1168 .w32) = some g)
    (hp1172 : env (.param 1172 .w32) = some m)
    (hp1176 : env (.param 1176 .w32) = some s)
    (hcx : env (.sreg .ctaidX) = some cx)
    (hcy : env (.sreg .ctaidY) = some cy)
    (hcz : env (.sreg .ctaidZ) = some cz)
    (hsem_r : 0 ≤ semV ∧ semV < 2 ^ 64)
    (hHk_pos : 0 < Hk) (hB_pos : 0 < B) (hg_pos : 0 < g) (hg_lt31 : g < 2 ^ 31)
    (hm_r : 0 ≤ m ∧ m < 2 ^ 32) (hs_nn : 0 ≤ s) (hs_le : 1 < g → s ≤ 32)
    (hcx_NN : 0 ≤ cx ∧ cx < NN) (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_B : 0 ≤ cz ∧ cz < B)
    (hNN_BHk : NN * B * Hk ≤ 2 ^ 31)
    (hHk_lt31 : Hk < 2 ^ 31) (hB_lt31 : B < 2 ^ 31)
    (hcx_lt31 : cx < 2 ^ 31) (hcz_lt31 : cz < 2 ^ 31)
    (hfd : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < g →
      (if g = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / g)
    {t : SymTerm} (ht : isDkvSemAddr pSem t = true) :
    t.eval env = some ((semV + (Hk * cz + cy / g + (B * cx) * Hk) * 4) % 2 ^ 64) := by
  unfold isDkvSemAddr at ht; split at ht
  · next ps fdg =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨rfl, hfdg⟩ := ht
    have hq_ev := eval_isFastDivG hp1168 hp1172 hp1176 hcy hg_pos hg_lt31 hm_r hs_nn hs_le hcy_r hfd hfdg
    have hq_nn : 0 ≤ cy / g := Int.ediv_nonneg hcy_r.1 (by omega)
    have hq_lt : cy / g < 2 ^ 16 := by
      have : cy / g ≤ cy := Int.ediv_le_self _ hcy_r.1; omega
    have hNN_pos : 1 ≤ NN := by omega
    have hHkcz_nn : 0 ≤ Hk * cz := by nlinarith
    have hHkcz_lt31 : Hk * cz < 2 ^ 31 := by
      have h1 : Hk * cz < Hk * B := by nlinarith
      have h2 : Hk * B ≤ NN * B * Hk := by nlinarith
      omega
    have hBcx_nn : 0 ≤ B * cx := by nlinarith
    have hBcx_lt31 : B * cx < 2 ^ 31 := by
      have h1 : B * cx < B * NN := by nlinarith
      have h2 : B * NN ≤ NN * B * Hk := by nlinarith
      omega
    have hBcxHk_nn : 0 ≤ (B * cx) * Hk := by nlinarith
    have hBcxHk_lt31 : (B * cx) * Hk < 2 ^ 31 := by
      have h1 : B * Hk ≥ 1 := by nlinarith
      have h2 : (B * cx) * Hk ≤ (NN - 1) * B * Hk := by nlinarith
      nlinarith
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hsh2 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
    simp only [SymTerm.eval, hps, hp1100, hp1200, hcx, hcz, hq_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64, hsh2,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ Hk) hHk_lt31,
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ B) hB_lt31,
      toSigned_w32_eq hcx_NN.1 hcx_lt31,
      toSigned_w32_eq hcz_B.1 hcz_lt31,
      Int.emod_eq_of_lt hHkcz_nn (by omega : Hk * cz < 2 ^ 32),
      Int.emod_eq_of_lt hq_nn (by omega : cy / g < 2 ^ 32),
      Int.emod_eq_of_lt hBcx_nn (by omega : B * cx < 2 ^ 32),
      toSigned_w32_eq hBcx_nn hBcx_lt31,
      Int.emod_eq_of_lt hBcxHk_nn (by omega : (B * cx) * Hk < 2 ^ 32),
      toSigned_w32_eq hHkcz_nn hHkcz_lt31,
      toSigned_w32_eq hq_nn (by omega : cy / g < 2 ^ 31),
      toSigned_w32_eq hBcxHk_nn hBcxHk_lt31,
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
    {cy cz baseLin : ℤ}
    (hcy : 0 ≤ cy ∧ cy < ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hcz : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240)
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j < 5120, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 5120 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' := (hpre_all sz' s' i' hpre').2
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHq_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by have h1 := F'.hgy; have h2 := F₀.hgy; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hgz; have h2 := F₀.hgz; omega
  have hbc0 := outputBufferCell_dq_accum F'
    (lin := baseLin) (h := cy) (b := cz)
    ⟨hbase.1, by omega⟩ ⟨hcy.1, by rw [hHq_eq]; exact hcy.2⟩ ⟨hcz.1, by omega⟩
  have hmem0 := outputBufferCell_inMem hobp' hbc0
  have hw4 : Width.w32.bytes = 4 := rfl
  rw [hw4] at hmem0 ⊢
  set pBase : ℤ := paramInt L 64 .w64 + (cy * signedBits .w64 (paramInt L 88 .w64) +
      cz * signedBits .w64 (paramInt L 96 .w64) + baseLin) * 4
  have hpZ_eq : pZ = pBase := by
    rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) cy cz baseLin]
    exact Int.emod_eq_of_lt hmem0.1 (by omega)
  have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
      paramInt L 64 .w64 + (cy * signedBits .w64 (paramInt L 88 .w64) +
        cz * signedBits .w64 (paramInt L 96 .w64) + (baseLin + (j : ℤ))) * 4 := by
    rw [hpZ_eq]; push_cast
    rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
  rw [haddr_eq]
  exact outputBufferCell_dq_accum F'
    (lin := baseLin + (j : ℤ)) (h := cy) (b := cz)
    ⟨by omega, by omega⟩ ⟨hcy.1, by rw [hHq_eq]; exact hcy.2⟩ ⟨hcz.1, by omega⟩

private theorem dkv_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (isV : Bool)
    {cx hk cz : ℤ}
    (hG_pos : 0 < sz₀.G)
    (hcx : 0 ≤ cx ∧ cx < (sz₀.NN : ℤ))
    (hhk : 0 ≤ hk ∧ hk < (sz₀.Hk : ℤ))
    (hcz : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L (if isV then 1128 else 1088) .w64 +
      (cz * paramInt L (if isV then 1160 else 1120) .w64 +
       hk * paramInt L (if isV then 1152 else 1112) .w64 + cx * 16384) * 4) % 2 ^ 64) :
    ∀ j < 16384, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 16384 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' := (hpre_all sz' s' i' hpre').2
  have hNN_eq : sz'.NN = sz₀.NN := by have h1 := F'.hgx; have h2 := F₀.hgx; omega
  have hG_eq : sz'.G = sz₀.G := by have h1 := F'.hp1168_eq; have h2 := F₀.hp1168_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by
    have hmul : sz'.Hk * sz₀.G = sz₀.Hk * sz₀.G := by
      have h1 := F'.hgy; have h2 := F₀.hgy; rw [hG_eq] at h1; omega
    exact Nat.mul_right_cancel hG_pos hmul
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hgz; have h2 := F₀.hgz; omega
  have hw4 : Width.w32.bytes = 4 := rfl
  cases isV with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dk_accum F'
      (lin := cx * 16384) (h := hk) (b := cz)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hcz.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
        cz * signedBits .w64 (paramInt L 1120 .w64) + cx * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1088 .w64) (paramInt L 1112 .w64) (paramInt L 1120 .w64) hk cz (cx * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
          cz * signedBits .w64 (paramInt L 1120 .w64) + (cx * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dk_accum F'
      (lin := cx * 16384 + (j : ℤ)) (h := hk) (b := cz)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hcz.1, by omega⟩
  | true =>
    simp only [↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dv_accum F'
      (lin := cx * 16384) (h := hk) (b := cz)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hcz.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
        cz * signedBits .w64 (paramInt L 1160 .w64) + cx * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1128 .w64) (paramInt L 1152 .w64) (paramInt L 1160 .w64) hk cz (cx * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
          cz * signedBits .w64 (paramInt L 1160 .w64) + (cx * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dv_accum F'
      (lin := cx * 16384 + (j : ℤ)) (h := hk) (b := cz)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hcz.1, by omega⟩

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
  have hHq_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by have h1 := F'.hgy; have h2 := F₀.hgy; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hgz; have h2 := F₀.hgz; omega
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
    (isV : Bool) (hG_pos : 0 < sz₀.G)
    {idx : ℤ} (hidx : 0 ≤ idx ∧ idx < (sz₀.NN : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ))
    {pZ : ℤ} (hpZ : pZ = (paramInt L (if isV then 1192 else 1184) .w64 + idx * 4) % 2 ^ 64) :
    ∀ j < 1, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
  refine ⟨rfl, fun sz' s' i' hpre' => Or.inl ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hvm' := (hpre_all sz' s' i' hpre').1
  have hNN_eq : sz'.NN = sz₀.NN := by have h1 := F'.hgx; have h2 := F₀.hgx; omega
  have hG_eq : sz'.G = sz₀.G := by have h1 := F'.hp1168_eq; have h2 := F₀.hp1168_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by
    have hmul : sz'.Hk * sz₀.G = sz₀.Hk * sz₀.G := by
      have h1 := F'.hgy; have h2 := F₀.hgy; rw [hG_eq] at h1; omega
    exact Nat.mul_right_cancel hG_pos hmul
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hgz; have h2 := F₀.hgz; omega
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
    {env : Var → Option ℤ} {cx cy cz : ℤ}
    (hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32))
    (hp8 : env (.param 8 .w32) = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64))
    (hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64))
    (hp992 : env (.param 992 .w32) = some (sz₀.B : ℤ))
    (hp1000 : env (.param 1000 .w64) = some (paramInt L 1000 .w64))
    (hp1088 : env (.param 1088 .w64) = some (paramInt L 1088 .w64))
    (hp1100 : env (.param 1100 .w32) = some (sz₀.Hk : ℤ))
    (hp1112 : env (.param 1112 .w64) = some (paramInt L 1112 .w64))
    (hp1120 : env (.param 1120 .w64) = some (paramInt L 1120 .w64))
    (hp1128 : env (.param 1128 .w64) = some (paramInt L 1128 .w64))
    (hp1152 : env (.param 1152 .w64) = some (paramInt L 1152 .w64))
    (hp1160 : env (.param 1160 .w64) = some (paramInt L 1160 .w64))
    (hp1168 : env (.param 1168 .w32) = some (sz₀.G : ℤ))
    (hp1172 : env (.param 1172 .w32) = some (paramInt L 1172 .w32))
    (hp1176 : env (.param 1176 .w32) = some (paramInt L 1176 .w32))
    (hp1184 : env (.param 1184 .w64) = some (paramInt L 1184 .w64))
    (hp1192 : env (.param 1192 .w64) = some (paramInt L 1192 .w64))
    (hp1200 : env (.param 1200 .w32) = some (sz₀.B : ℤ))
    (hcx_env : env (.sreg .ctaidX) = some cx)
    (hcy_env : env (.sreg .ctaidY) = some cy)
    (hcz_env : env (.sreg .ctaidZ) = some cz)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hcx_NN : 0 ≤ cx ∧ cx < (sz₀.NN : ℤ))
    (hcy_Hq : 0 ≤ cy ∧ cy < ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hcz_B : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  have hNM_pos : 1 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; have := F₀.hseqq_pos; omega
  have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
  have hNMBH_le : (sz₀.NM : ℤ) * (sz₀.B : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNM_B_H_le
  have hNNBHk_le : (sz₀.NN : ℤ) * (sz₀.B : ℤ) * (sz₀.Hk : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNN_B_Hk_le
  have hG_pos_nat : 0 < sz₀.G := by
    by_contra h
    have h0 : sz₀.G = 0 := by omega
    rw [h0, Nat.mul_zero] at hcy_Hq; omega
  have hG_pos : (0 : ℤ) < (sz₀.G : ℤ) := by exact_mod_cast hG_pos_nat
  have hHk_pos : (0 : ℤ) < (sz₀.Hk : ℤ) := by exact_mod_cast F₀.hHk_pos
  have hHq_pos : (0 : ℤ) < ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by omega
  have hB_pos : (0 : ℤ) < (sz₀.B : ℤ) := by exact_mod_cast F₀.hB_pos
  have hHq16 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) < 2 ^ 16 := by
    have := hC.2.2.1; rw [F₀.hgy] at this; exact_mod_cast this
  have hHk16 : (sz₀.Hk : ℤ) < 2 ^ 16 := by
    have : sz₀.Hk * 1 ≤ sz₀.Hk * sz₀.G := Nat.mul_le_mul_left sz₀.Hk hG_pos_nat
    omega
  have hB16 : (sz₀.B : ℤ) < 2 ^ 16 := by
    have := hC.2.2.2.1; rw [F₀.hgz] at this; exact_mod_cast this
  have hcx_8192 : 0 ≤ cx ∧ cx < 8192 := by
    have h1 := F₀.hNN_eq; have h2 := F₀.hseqk_le; omega
  have hdiv_nn : 0 ≤ cy / (sz₀.G : ℤ) := Int.ediv_nonneg hcy_Hq.1 (by omega)
  have hdiv_lt : cy / (sz₀.G : ℤ) < (sz₀.Hk : ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul hG_pos]; push_cast at hcy_Hq; linarith
  have eval_nmOdd : ∀ pc1, isNmOddPc pc1 = true → pc1.eval env ≠ some 0 → (sz₀.NM : ℤ) % 2 = 1 := by
    intro pc1 hodd_chk hpc1
    unfold isNmOddPc at hodd_chk; split at hodd_chk
    · next nmT =>
      have hnm_ev := eval_isNmTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hodd_chk
      have hnm0 : 0 ≤ (sz₀.NM : ℤ) := Int.natCast_nonneg _
      have hnmlt : (sz₀.NM : ℤ) < 2 ^ 32 := by omega
      have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
          (.app2 (.ibin .and { basic := .b, width := .w32 }) nmT (.const 1)) (.const 0))).eval env =
          some (if (sz₀.NM : ℤ) % 2 = 0 then 0 else 1) := by
        simp only [SymTerm.eval, hnm_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval,
          Cmp.eval, ITy.read, Fn1.evalIn, Fn1.eval, ↓reduceIte, reduceCtorEq,
          bitsOf_w32_and_one hnm0 hnmlt]
        have hmod_m : ((sz₀.NM : ℤ) % 2) % 2 ^ Width.w32.bits = (sz₀.NM : ℤ) % 2 :=
          Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        rw [hmod_m, toSigned_w32_eq (x := (sz₀.NM : ℤ) % 2) (by omega) (by omega),
          toSigned_w32_eq (x := 0) (by omega) (by omega)]
        by_cases heq0 : (sz₀.NM : ℤ) % 2 = 0 <;> simp [heq0]
      rw [hev] at hpc1; split_ifs at hpc1
      · exact absurd rfl hpc1
      · omega
    · cases hodd_chk
  have eval_postMB : (sz₀.NM : ℤ) % 2 = 1 → ∀ mb, isPostMBlock mb = true → mb.eval env = some ((sz₀.NM : ℤ) - 1) := by
    intro hodd mb hmb
    unfold isPostMBlock at hmb; split at hmb
    · next ev =>
      have hev := eval_isNmEvenTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hmb
      have hp0_lt31 : paramInt L 0 .w32 < 2 ^ 31 := by have := F₀.hseqq_le; omega
      have hp0_pos : 0 < paramInt L 0 .w32 := F₀.hseqq_pos
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · have hNM1 : (sz₀.NM : ℤ) = 1 := by have := F₀.hNM_eq; omega
        simp only [SymTerm.eval, hp0, hev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, Cmp.eval, Fn3.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (x := paramInt L 0 .w32) (by omega) hp0_lt31,
          toSigned_w32_eq (x := 81) (by omega) (by omega), hlt81, decide_true, hNM1]
        norm_num
      · simp only [SymTerm.eval, hp0, hev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, Cmp.eval, Fn3.eval, ITy.read, ↓reduceIte, Bool.false_eq_true, show (0 : ℤ) ≠ 1 by decide,
          toSigned_w32_eq (x := paramInt L 0 .w32) (by omega) hp0_lt31,
          toSigned_w32_eq (x := 81) (by omega) (by omega), hlt81, decide_false]
        congr 1; omega
    · cases hmb
  unfold checkTopOp at hchk_op
  split at hchk_op
  · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · -- Epilogue `bulkReduce` to `dKaccum` (`1551`) or `dVaccum` (`1448`), `cnt = 16384`
    next s pc addr =>
    intro _
    simp only [Bool.or_eq_true] at hchk_op
    rcases hchk_op with hdk | hdv
    · have haddr_ev := eval_isDkvAccumAddr hp1088 hp1112 hp1120 hp1168 hp1172 hp1176 hcx_env hcy_env hcz_env
        F₀.hp1088_rng F₀.hp1112_rng F₀.hp1120_rng hG_pos F₀.hG_lt31 F₀.hp1172_rng F₀.hp1176_rng.1 F₀.hfd_ep_s
        hcx_8192 hcy_r hcz_r F₀.hfd_ep hdk
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ false hG_pos_nat hcx_NN ⟨hdiv_nn, hdiv_lt⟩ hcz_B rfl⟩
    · have haddr_ev := eval_isDkvAccumAddr hp1128 hp1152 hp1160 hp1168 hp1172 hp1176 hcx_env hcy_env hcz_env
        F₀.hp1128_rng F₀.hp1152_rng F₀.hp1160_rng hG_pos F₀.hG_lt31 F₀.hp1172_rng F₀.hp1176_rng.1 F₀.hfd_ep_s
        hcx_8192 hcy_r hcz_r F₀.hfd_ep hdv
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ true hG_pos_nat hcx_NN ⟨hdiv_nn, hdiv_lt⟩ hcz_B rfl⟩
  · -- Post-loop odd-tile `bulkReduce` to `dQaccum` (sites `1747`, `1761`), `cnt = 5120`
    next s pc0 pc1 pcTail addr =>
    simp only [Bool.and_eq_true] at hchk_op
    obtain ⟨hodd_chk, haddr_chk⟩ := hchk_op
    intro hpc
    have hNM_odd := eval_nmOdd pc1 hodd_chk (hpc pc1 (List.Mem.tail _ (List.Mem.head _)))
    unfold isPostDqAddr at haddr_chk; split at haddr_chk
    · next hb idxT =>
      simp only [Bool.and_eq_true] at haddr_chk
      obtain ⟨hhb_chk, hidx_chk⟩ := haddr_chk
      have hhb_ev := eval_isHeadBatchSumZY hp88 hp96 hcy_env hcz_env F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hhb_chk
      have hidx_cases : ∃ δ : ℤ, (δ = 0 ∨ δ = 5120) ∧
          idxT.eval env = some (((sz₀.NM : ℤ) - 1) * 10240 + δ) := by
        unfold isPostDqIdx at hidx_chk; split at hidx_chk
        · next mb =>
          have hmb := eval_postMB hNM_odd mb hidx_chk
          refine ⟨0, Or.inl rfl, ?_⟩
          simp only [SymTerm.eval, hmb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (x := (sz₀.NM : ℤ) - 1) (by omega) (by omega),
            toSigned_w32_eq (x := 10240) (by omega) (by omega)]
          congr 1; rw [add_zero]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · next mb =>
          have hmb := eval_postMB hNM_odd mb hidx_chk
          refine ⟨5120, Or.inr rfl, ?_⟩
          simp only [SymTerm.eval, hmb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (x := (sz₀.NM : ℤ) - 1) (by omega) (by omega),
            toSigned_w32_eq (x := 10240) (by omega) (by omega)]
          have hm1 : (((sz₀.NM : ℤ) - 1) * 10240) % 2 ^ Width.w32.bits = ((sz₀.NM : ℤ) - 1) * 10240 :=
            Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          rw [hm1, toSigned_w32_eq (x := ((sz₀.NM : ℤ) - 1) * 10240) (by omega) (by omega),
            toSigned_w32_eq (x := 5120) (by omega) (by omega)]
          congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hidx_chk
      obtain ⟨δ, hδ, hidx_ev⟩ := hidx_cases
      set baseLin : ℤ := ((sz₀.NM : ℤ) - 1) * 10240 + δ
      have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by
        rcases hδ with rfl | rfl <;> omega
      have hbase_lt31 : baseLin < 2 ^ 31 := by omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                hb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
            cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
        have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 64 .w64) (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64)
          baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
        simp only [SymTerm.eval, hp64, hhb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hcy_Hq hcz_B hbase_rng rfl⟩
    · cases haddr_chk
  · -- Top-level `red.global.add.s32` to `dq_semaphore` (`1775`), `dk_semaphore` (`1558`), or `dv_semaphore` (`1455`)
    next s pc0 pc1 pcTail addr =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk_op
    rcases hchk_op with (⟨hodd_chk, haddr_chk⟩ | hdk_sem) | hdv_sem
    · intro hpc
      have hNM_odd := eval_nmOdd pc1 hodd_chk (hpc pc1 (List.Mem.tail _ (List.Mem.head _)))
      unfold isPostSemAddr at haddr_chk; split at haddr_chk
      · next sb hbm mb =>
        simp only [Bool.and_eq_true] at haddr_chk
        obtain ⟨⟨hsb_chk, hhbm_chk⟩, hmb_chk⟩ := haddr_chk
        have hmb_ev := eval_postMB hNM_odd mb hmb_chk
        have hsem_rng := sem_idx_lt hcy_Hq hcz_B (mBlock := (sz₀.NM : ℤ) - 1) (NM := (sz₀.NM : ℤ)) ⟨by omega, by omega⟩
        have hHq_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) < 2 ^ 31 := by omega
        have hHcz_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz < 2 ^ 31 := by nlinarith
        have hsb_ev := eval_isSemBase hp8 hcy_env hcz_env hHq_pos hHq_lt31 hcy_r hcz_r hHcz_lt31 hsb_chk
        set offM : ℤ := (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * ((sz₀.NM : ℤ) - 1)
        have hoffM_nn : 0 ≤ offM := by nlinarith
        have hoffM_lt31 : offM < 2 ^ 31 := by nlinarith
        have hmul_ev : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mb).eval env = some offM := by
          by_cases hNM1 : (sz₀.NM : ℤ) = 1
          · have hoff0 : offM = 0 := by dsimp only [offM]; rw [hNM1]; ring
            rw [hoff0]
            unfold isSemHB at hhbm_chk; split at hhbm_chk
            · simp only [SymTerm.eval, hp8, hp992, hmb_ev, hNM1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, sub_self,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), mul_zero, Int.zero_emod]
            · cases hhbm_chk
          · have hNM_ge2 : 2 ≤ (sz₀.NM : ℤ) := by omega
            have hHB_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by nlinarith
            have hhbm_ev := eval_isSemHB hp8 hp992 hHq_pos hB_pos hHq_lt31 (by omega) hHB_lt31 hhbm_chk
            simp only [SymTerm.eval, hhbm_ev, hmb_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
              toSigned_w32_eq (by nlinarith : (0 : ℤ) ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) hHB_lt31,
              toSigned_w32_eq (x := (sz₀.NM : ℤ) - 1) (by omega) (by omega)]
            congr 1; exact Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
        have haddr_ev :
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
              (.var (.param 1000 .w64))
              (.app2 (.shl { basic := .b, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  sb
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mb)))
                (.const 2))).eval env =
            some ((paramInt L 1000 .w64 + (cy + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz + offM) * 4) % 2 ^ 64) := by
          have hw32 : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
          have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
          have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (cy + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz) offM F₀.hp1000_rng ⟨hoffM_nn, hoffM_lt31⟩
          generalize SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w32 }) hbm mb = mT at hmul_ev ⊢
          simp only [SymTerm.eval, hp1000, hsb_ev, hmul_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
            Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            hw32, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
          exact hstep
        refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hpre_all F₀ hsem_rng rfl⟩
      · cases haddr_chk
    · intro _
      have hidx_rng := dkv_sem_idx_lt ⟨hdiv_nn, hdiv_lt⟩ hcz_B hcx_NN
      have haddr_ev := eval_isDkvSemAddr hp1184 hp1100 hp1200 hp1168 hp1172 hp1176 hcx_env hcy_env hcz_env
        F₀.hp1184_rng hHk_pos hB_pos hG_pos F₀.hG_lt31 F₀.hp1172_rng F₀.hp1176_rng.1 F₀.hfd_ep_s
        hcx_NN hcy_r hcz_B hNNBHk_le (by omega) (by omega) (by omega) (by omega) F₀.hfd_ep hdk_sem
      refine ⟨by decide, _, haddr_ev, dkv_sem_store_valid hC hpre_all F₀ false hG_pos_nat hidx_rng rfl⟩
    · intro _
      have hidx_rng := dkv_sem_idx_lt ⟨hdiv_nn, hdiv_lt⟩ hcz_B hcx_NN
      have haddr_ev := eval_isDkvSemAddr hp1192 hp1100 hp1200 hp1168 hp1172 hp1176 hcx_env hcy_env hcz_env
        F₀.hp1192_rng hHk_pos hB_pos hG_pos F₀.hG_lt31 F₀.hp1172_rng F₀.hp1176_rng.1 F₀.hfd_ep_s
        hcx_NN hcy_r hcz_B hNNBHk_le (by omega) (by omega) (by omega) (by omega) F₀.hfd_ep hdv_sem
      refine ⟨by decide, _, haddr_ev, dkv_sem_store_valid hC hpre_all F₀ true hG_pos_nat hidx_rng rfl⟩
  · cases hchk_op

private theorem valid_l1619 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cy cz : ℤ}
    (hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32))
    (hp8 : env (.param 8 .w32) = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64))
    (hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64))
    (hp992 : env (.param 992 .w32) = some (sz₀.B : ℤ))
    (hp1000 : env (.param 1000 .w64) = some (paramInt L 1000 .w64))
    (hcy_env : env (.sreg .ctaidY) = some cy)
    (hcz_env : env (.sreg .ctaidZ) = some cz)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hcy_Hq : 0 ≤ cy ∧ cy < ((sz₀.Hk * sz₀.G : ℕ) : ℤ)) (hcz_B : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    {vc : SymLoopVCExt} (hvc_chk : checkL1619 vc = true) :
    vc.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc0, epcTail, entryRegs, tTwo, tRem, bodyRegs, rCond, ops1, tPost, rfl,
    hge81, htTwo, htRem, hrCond, htPost, he6751, he6754, he6753,
    hb6751, hb6754, hb6753, hops1⟩ := checkL1619_elim hvc_chk
  unfold SymLoopVCExt.Valid; intro hpc_entry
  have hge81_val : 81 ≤ paramInt L 0 .w32 := by
    have h0 := hpc_entry epc0 List.mem_cons_self
    unfold isGe81Pc at hge81; split at hge81
    · have hev : (SymTerm.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
          (.var (.param 0 .w32)) (.const 81))).eval env =
          some (if paramInt L 0 .w32 < 81 then 0 else 1) := by
        have := F₀.hseqq_pos; have := F₀.hseqq_le
        simp only [SymTerm.eval, hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, Cmp.eval, ITy.read,
          Fn1.evalIn, Fn1.eval, ↓reduceIte,
          toSigned_w32_eq (x := paramInt L 0 .w32) (by omega) (by omega),
          toSigned_w32_eq (x := 81) (by omega) (by omega)]
        by_cases hlt : paramInt L 0 .w32 < 81 <;> simp [hlt]
      rw [hev] at h0
      by_cases hlt : paramInt L 0 .w32 < 81
      · simp [hlt] at h0
      · omega
    · cases hge81
  set nmEven : ℤ := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2
  have hNM_ge2 : 2 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; omega
  have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
  have hnmEven_ge2 : 2 ≤ nmEven := by omega
  have hnmEven_ev : nmEven % 2 = 0 := by omega
  have hnmEven_le : nmEven ≤ (sz₀.NM : ℤ) := by omega
  have hNMBH_le : (sz₀.NM : ℤ) * (sz₀.B : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) ≤ 2 ^ 31 := by
    exact_mod_cast F₀.hNM_B_H_le
  have hHq_pos : (0 : ℤ) < ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by omega
  have hB_pos : (0 : ℤ) < (sz₀.B : ℤ) := by exact_mod_cast F₀.hB_pos
  have hHB_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by nlinarith
  have hHq_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) < 2 ^ 31 := by nlinarith
  have hHcz_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz < 2 ^ 31 := by nlinarith
  have lookup3 : ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
      ([((3, 6751), SymTerm.var (.iter 1)), ((3, 6754), tTwo), ((3, 6753), tRem)] : List (RegKey × SymTerm)).lookup (tyCode τ, i) = some tInv →
      (τ = .bits .w32 ∧ i = 6751 ∧ tInv = .var (.iter 1)) ∨
      (τ = .bits .w32 ∧ i = 6754 ∧ tInv = tTwo) ∨
      (τ = .bits .w32 ∧ i = 6753 ∧ tInv = tRem) := by
    intro τ i tInv hlu
    have hτ3 : tyCode τ = 3 → τ = .bits .w32 := by
      cases τ with
      | pred => simp [tyCode]
      | bits w => cases w <;> simp [tyCode]
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6751)) = true
    · rw [h1] at hlu
      have h1' : tyCode τ = 3 ∧ i = 6751 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ3 h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · simp only [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6754)) = true
      · rw [h2] at hlu
        have h2' : tyCode τ = 3 ∧ i = 6754 := by simpa [BEq.beq] using h2
        exact Or.inr (Or.inl ⟨hτ3 h2'.1, h2'.2, Option.some.inj hlu.symm⟩)
      · simp only [Bool.eq_false_iff.mpr h2] at hlu
        by_cases h3 : ((tyCode τ, i) == (3, 6753)) = true
        · rw [h3] at hlu
          have h3' : tyCode τ = 3 ∧ i = 6753 := by simpa [BEq.beq] using h3
          exact Or.inr (Or.inr ⟨hτ3 h3'.1, h3'.2, Option.some.inj hlu.symm⟩)
        · simp only [Bool.eq_false_iff.mpr h3] at hlu; cases hlu
  refine ⟨fun k => 2 * (k : ℤ) < nmEven, by omega, ?_, ?_⟩
  · -- Entry invariant at `k = 0`
    intro τ i tInv hlu z hz
    rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.some.injEq] at hz; subst hz
      split at he6751
      · next hget => rw [hget]; rfl
      · cases he6751
    · unfold isTwoKTerm at htTwo; split at htTwo
      · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), Option.some.injEq] at hz
        have hz0 : z = 0 := by simp at hz; omega
        subst hz0
        split at he6754
        · next hget => rw [hget]; rfl
        · cases he6754
      · cases htTwo
    · unfold isRemKTerm at htRem; split at htRem
      · next a b =>
        simp only [Bool.and_eq_true] at htRem
        have ha0 := eval_isNmEvenTerm (env := updEnv env (.iter 1) (some 0))
          (by simp [updEnv, hp0]) F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq htRem.1
        have hb0 : b.eval (updEnv env (.iter 1) (some 0)) = some 0 := by
          unfold isTwoKTerm at htRem; split at htRem
          · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
              Option.bind_eq_bind, Option.bind_some, Option.map_some,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
            norm_num
          · cases htRem.2
        simp only [SymTerm.eval, ha0, hb0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
          toSigned_w32_eq (x := 0) (by omega) (by omega), Option.some.injEq] at hz
        have hz_eq : z = nmEven := by
          rw [sub_zero, Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hz
          exact hz.symm
        subst hz_eq
        exact eval_isNmEvenTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq he6753
      · cases htRem
  · -- Inductive step + 6 ops + exit `postModified` at iteration `k`
    intro k hk_inv
    let envK := updEnv env (.iter 1) (some (k : ℤ))
    have hK_p0 : envK (.param 0 .w32) = some (paramInt L 0 .w32) := by simp [envK, updEnv, hp0]
    have hK_p8 : envK (.param 8 .w32) = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by simp [envK, updEnv, hp8]
    have hK_p64 : envK (.param 64 .w64) = some (paramInt L 64 .w64) := by simp [envK, updEnv, hp64]
    have hK_p88 : envK (.param 88 .w64) = some (paramInt L 88 .w64) := by simp [envK, updEnv, hp88]
    have hK_p96 : envK (.param 96 .w64) = some (paramInt L 96 .w64) := by simp [envK, updEnv, hp96]
    have hK_p992 : envK (.param 992 .w32) = some (sz₀.B : ℤ) := by simp [envK, updEnv, hp992]
    have hK_p1000 : envK (.param 1000 .w64) = some (paramInt L 1000 .w64) := by simp [envK, updEnv, hp1000]
    have hK_cy : envK (.sreg .ctaidY) = some cy := by simp [envK, updEnv, hcy_env]
    have hK_cz : envK (.sreg .ctaidZ) = some cz := by simp [envK, updEnv, hcz_env]
    have hK_it : envK (.iter 1) = some (k : ℤ) := by simp [envK, updEnv]
    have hk_lt : (k : ℤ) ≤ 6553 := by omega
    have eval_twoK : ∀ t, isTwoKTerm t = true → t.eval envK = some (2 * (k : ℤ)) := by
      intro t ht; unfold isTwoKTerm at ht; split at ht
      · simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
        congr 1; rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · cases ht
    have eval_remK : ∀ t, isRemKTerm t = true → t.eval envK = some (nmEven - 2 * (k : ℤ)) := by
      intro t ht; unfold isRemKTerm at ht; split at ht
      · next a b =>
        simp only [Bool.and_eq_true] at ht
        have ha := eval_isNmEvenTerm hK_p0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq ht.1
        have hb := eval_twoK b ht.2
        simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
          toSigned_w32_eq (x := 2 * (k : ℤ)) (by omega) (by omega)]
        congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · cases ht
    have hcond_ev : (SymTerm.app2 (.setp .ne { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
        (.const 0)).eval envK = some (if nmEven - 2 * (k : ℤ) = 2 then 0 else 1) := by
      have hr := eval_remK rCond hrCond
      simp only [SymTerm.eval, hr, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, Cmp.eval, ITy.read,
        ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ)) (by omega),
        toSigned_w32_neg2]
      have hsub2 : ((nmEven - 2 * (k : ℤ)) + (-2)) % 2 ^ Width.w32.bits = nmEven - 2 * (k : ℤ) - 2 := by
        have : 2 ≤ nmEven - 2 * (k : ℤ) := by omega
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      rw [hsub2, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ) - 2) (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
      by_cases h2 : nmEven - 2 * (k : ℤ) = 2
      · simp [h2]
      · have hne0 : nmEven - 2 * (k : ℤ) - 2 ≠ 0 := by omega
        simp [h2, hne0]
    refine ⟨envK, fun v hv => by simp [envK, updEnv, hv 1 List.mem_cons_self], hK_it,
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_, ?_⟩
    · -- All 6 loop-body writes: 4 `dQaccum` bulkReduce + 2 `dq_semaphore` red.global
      intro op hop
      have hop_chk := hops1 op hop
      unfold checkL1619Op at hop_chk; split at hop_chk
      · next s pc addr =>
        intro _
        unfold isLoopDqAddr at hop_chk; split at hop_chk
        · next hb tk =>
          simp only [Bool.and_eq_true] at hop_chk
          have hhb_ev := eval_isHeadBatchSumZY hK_p88 hK_p96 hK_cy hK_cz F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hop_chk.1
          have htk_ev := eval_twoK tk hop_chk.2
          set baseLin : ℤ := (2 * (k : ℤ)) * 10240
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by omega
          have hbase_lt31 : baseLin < 2 ^ 31 := by omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 64 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    hb (.app1 (.cvt true .w32 true .w64 .w64)
                      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) tk (.const 10240))))
                  (.const 2))).eval envK =
              some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
                cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hm_eq : (2 * (k : ℤ) * 10240) % 2 ^ Width.w32.bits = baseLin :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 64 .w64) (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64)
              baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
            simp only [SymTerm.eval, hK_p64, hhb_ev, htk_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.bind_assoc,
              Fn2.eval, IBin.eval, ITy.read, Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 10240) (by omega),
              hm_eq, hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
            simpa only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, hw64] using hstep
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hcy_Hq hcz_B hbase_rng rfl⟩
        · next hb c =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hop_chk
          obtain ⟨hhb_chk, hc_cases⟩ := hop_chk
          have hhb_ev := eval_isHeadBatchSumYZ hK_p88 hK_p96 hK_cy hK_cz F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hhb_chk
          have hc_div : (c = 20480 ∧ c / 4 = 5120) ∨ (c = 40960 ∧ c / 4 = 10240) ∨ (c = 61440 ∧ c / 4 = 15360) := by
            rcases hc_cases with (rfl | rfl) | rfl <;> omega
          set baseLin : ℤ := (2 * (k : ℤ)) * 10240 + c / 4
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by
            rcases hc_div with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.var (.param 64 .w64))
                    (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                  (.const c))
                (.app2 (.mulWide { basic := .s, width := .w32 })
                  (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                  (.const 4))).eval envK =
              some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
                cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                (.const 4)).eval envK = some (((k : ℤ) * 20480 * 4) % 2 ^ 64) := by
              simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
                ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 20480) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4) (by omega)]
              have hk20 : ((k : ℤ) * 20480) % 2 ^ Width.w32.bits = (k : ℤ) * 20480 :=
                Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
              rw [hk20, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ) * 20480) (by omega)]
              rfl
            have hstep := add_shl2_c_mw_mod64 (paramInt L 64 .w64)
              (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) c (k : ℤ)
              F₀.hp64_rng (by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) ⟨Int.natCast_nonneg _, by omega⟩
            have hstep' : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb (((k : ℤ) * 20480 * 4) % 2 ^ 64)) =
                some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) * 4 + c + (k : ℤ) * 20480 * 4) % 2 ^ 64) := by
              simpa only [Option.bind_assoc] using hstep
            have hrew : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb (((k : ℤ) * 20480 * 4) % 2 ^ 64)) =
                some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
              rw [hstep']; congr 1; congr 1
              have hc4 : c / 4 * 4 = c := by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              dsimp only [baseLin]; linarith
            change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.var (.param 64 .w64))
                  (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                (.const c)).eval envK).bind (fun vb =>
              ((SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                (.const 4)).eval envK).bind fun vmw =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb vmw) = _
            rw [hmw]
            simp only [SymTerm.eval, hK_p64, hhb_ev, Option.bind_eq_bind, Option.bind_some]
            exact hrew
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hcy_Hq hcz_B hbase_rng rfl⟩
        · cases hop_chk
      · -- Loop-body `red.global.add.s32` to `dq_semaphore` (sites `1672`, `1714`)
        next s pc addr =>
        intro _
        unfold isLoopSemAddr at hop_chk; split at hop_chk
        · next sb idxT =>
          simp only [Bool.and_eq_true] at hop_chk
          obtain ⟨hsb_chk, hidx_chk⟩ := hop_chk
          have hsb_ev := eval_isSemBase hK_p8 hK_cy hK_cz hHq_pos hHq_lt31 hcy_r hcz_r hHcz_lt31 hsb_chk
          have hHB_nn : 0 ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          have hidx_cases : ∃ mB : ℤ, (mB = 2 * (k : ℤ) ∨ mB = 2 * (k : ℤ) + 1) ∧
              idxT.eval envK = some ((((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * mB) := by
            unfold isLoopSemIdx at hidx_chk; split at hidx_chk
            · next hbm tk =>
              simp only [Bool.and_eq_true] at hidx_chk
              have hhbm := eval_isSemHB hK_p8 hK_p992 hHq_pos hB_pos hHq_lt31 (by nlinarith) hHB_lt31 hidx_chk.1
              have htk := eval_twoK tk hidx_chk.2
              have hprod_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ)) < 2 ^ 31 := by
                have := sem_idx_lt hcy_Hq hcz_B (mBlock := 2 * (k : ℤ)) (NM := (sz₀.NM : ℤ)) ⟨by omega, by omega⟩
                nlinarith
              refine ⟨2 * (k : ℤ), Or.inl rfl, ?_⟩
              simp only [SymTerm.eval, hhbm, htk, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq hHB_nn hHB_lt31,
                toSigned_w32_eq (x := 2 * (k : ℤ)) (by omega) (by omega)]
              congr 1; exact Int.emod_eq_of_lt (Int.mul_nonneg hHB_nn (by omega)) (by simp only [Width.bits]; omega)
            · next hbm1 tk hbm2 =>
              simp only [Bool.and_eq_true] at hidx_chk
              have hhbm1 := eval_isSemHB hK_p8 hK_p992 hHq_pos hB_pos hHq_lt31 (by nlinarith) hHB_lt31 hidx_chk.1.1
              have htk := eval_twoK tk hidx_chk.1.2
              have hhbm2 := eval_isSemHB hK_p8 hK_p992 hHq_pos hB_pos hHq_lt31 (by nlinarith) hHB_lt31 hidx_chk.2
              have hprod1_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ) + 1) < 2 ^ 31 := by
                have := sem_idx_lt hcy_Hq hcz_B (mBlock := 2 * (k : ℤ) + 1) (NM := (sz₀.NM : ℤ)) ⟨by omega, by omega⟩
                nlinarith
              have hprod0_nn : 0 ≤ (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ)) :=
                Int.mul_nonneg hHB_nn (by omega)
              have hprod0_lt31 : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ)) < 2 ^ 31 := by nlinarith
              have hm0 : ((((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ))) % 2 ^ Width.w32.bits =
                  (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ)) :=
                Int.emod_eq_of_lt hprod0_nn (by simp only [Width.bits]; omega)
              refine ⟨2 * (k : ℤ) + 1, Or.inr rfl, ?_⟩
              simp only [SymTerm.eval, hhbm1, htk, hhbm2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
                toSigned_w32_eq hHB_nn hHB_lt31,
                toSigned_w32_eq (x := 2 * (k : ℤ)) (by omega) (by omega),
                hm0, toSigned_w32_eq hprod0_nn hprod0_lt31]
              congr 1
              rw [show (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ)) + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) =
                  (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * (2 * (k : ℤ) + 1) by ring]
              exact Int.emod_eq_of_lt (Int.mul_nonneg hHB_nn (by omega)) (by simp only [Width.bits]; omega)
            · cases hidx_chk
          obtain ⟨mB, hmB_cases, hidx_ev⟩ := hidx_cases
          have hmB_rng : 0 ≤ mB ∧ mB < (sz₀.NM : ℤ) := by rcases hmB_cases with rfl | rfl <;> omega
          have hsem_rng := sem_idx_lt hcy_Hq hcz_B hmB_rng
          set offM : ℤ := (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) * mB
          have hoffM_nn : 0 ≤ offM := Int.mul_nonneg hHB_nn hmB_rng.1
          have hoffM_lt31 : offM < 2 ^ 31 := by nlinarith
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 1000 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    sb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
                  (.const 2))).eval envK =
              some ((paramInt L 1000 .w64 + (cy + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz + offM) * 4) % 2 ^ 64) := by
            have hw32 : offM % 2 ^ Width.w32.bits = offM := Int.emod_eq_of_lt hoffM_nn (by simp only [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 1000 .w64) (cy + ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * cz) offM F₀.hp1000_rng ⟨hoffM_nn, hoffM_lt31⟩
            simp only [SymTerm.eval, hK_p1000, hsb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
              Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, toSigned_w32_eq hoffM_nn hoffM_lt31, Int.emod_emod]
            exact hstep
          refine ⟨by decide, _, haddr_ev, dq_sem_store_valid hC hpre_all F₀ hsem_rng rfl⟩
        · cases hop_chk
      · cases hop_chk
    · -- Back-edge
      intro _ hne0
      rw [hcond_ev] at hne0
      have hne2 : nmEven - 2 * (k : ℤ) ≠ 2 := by intro heq; simp [heq] at hne0
      have hk1_inv : 2 * ((k + 1 : Nat) : ℤ) < nmEven := by push_cast; omega
      refine ⟨hk1_inv, fun τ i tInv hlu z hz => ?_⟩
      rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.some.injEq] at hz; subst hz
        split at hb6751
        · next hget =>
          rw [hget]
          simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega)]
          congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hb6751
      · unfold isTwoKTerm at htTwo; split at htTwo
        · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((k + 1 : Nat) : ℤ)) (by push_cast; omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), Option.some.injEq] at hz
          have hz_eq : z = 2 * (k : ℤ) + 2 := by
            rw [Int.emod_eq_of_lt (by push_cast; omega) (by simp [Width.bits]; omega)] at hz
            push_cast at hz; omega
          subst hz_eq
          split at hb6754
          · next t hget =>
            rw [hget]
            have ht := eval_twoK t hb6754
            simp only [SymTerm.eval, ht, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
              ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
            congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          · cases hb6754
        · cases htTwo
      · unfold isRemKTerm at htRem; split at htRem
        · next a b =>
          simp only [Bool.and_eq_true] at htRem
          have ha1 := eval_isNmEvenTerm (env := updEnv env (.iter 1) (some ((k + 1 : Nat) : ℤ)))
            (by simp [updEnv, hp0]) F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq htRem.1
          have hb1 : b.eval (updEnv env (.iter 1) (some ((k + 1 : Nat) : ℤ))) = some (2 * (k : ℤ) + 2) := by
            unfold isTwoKTerm at htRem; split at htRem
            · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((k + 1 : Nat) : ℤ)) (by push_cast; omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
              congr 1; push_cast
              rw [show ((k : ℤ) + 1) * 2 = 2 * (k : ℤ) + 2 by ring]
              exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            · cases htRem.2
          simp only [SymTerm.eval, ha1, hb1, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
            toSigned_w32_eq (x := 2 * (k : ℤ) + 2) (by omega) (by omega), Option.some.injEq] at hz
          have hz_eq : z = nmEven - 2 * (k : ℤ) - 2 := by
            rw [Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hz; omega
          subst hz_eq
          split at hb6753
          · next r hget =>
            rw [hget]
            have hr := eval_remK r hb6753
            simp only [SymTerm.eval, hr, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
              ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ)) (by omega),
              toSigned_w32_neg2]
            congr 1; rw [show nmEven - 2 * (k : ℤ) + -2 = nmEven - 2 * (k : ℤ) - 2 by ring]
            exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          · cases hb6753
        · cases htRem
    · -- Exit (`cond ≠ 1`): `nmEven - 2*k = 2` ⇒ `bodyRegs (3, 6754) = nmEven`
      intro _ hne1 τ i tP hlu z hz
      rw [hcond_ev] at hne1
      have heq2 : nmEven - 2 * (k : ℤ) = 2 := by
        by_contra hne; simp [hne] at hne1
      dsimp only [List.lookup] at hlu
      by_cases h1 : ((tyCode τ, i) == (3, 6754)) = true
      · rw [h1] at hlu
        have h1' : tyCode τ = 3 ∧ i = 6754 := by simpa [BEq.beq] using h1
        obtain ⟨hc, rfl⟩ := h1'
        obtain rfl : tP = tPost := Option.some.inj hlu.symm
        have hτ3 : τ = .bits .w32 := by
          cases τ with
          | pred => simp [tyCode] at hc
          | bits w => cases w <;> simp [tyCode] at hc ⊢
        subst hτ3
        have hrp := eval_isNmEvenTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq htPost
        rw [hrp, Option.some.injEq] at hz; subst hz
        split at hb6754
        · next t hget =>
          rw [hget]
          have ht := eval_twoK t hb6754
          simp only [SymTerm.eval, ht, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
          congr 1
          rw [show 2 * (k : ℤ) + 2 = (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2 by omega]
          exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hb6754
      · simp only [Bool.eq_false_iff.mpr h1] at hlu; cases hlu

/-! ## 5. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`0b2555204f`, GQA=1, non-causal, det=1):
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
                obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
                change cid.x < L.nctaid.x at hcx_lt
                change cid.y < L.nctaid.y at hcy_lt
                change cid.z < L.nctaid.z at hcz_lt
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcx_lt31 : cid.x < 2 ^ 31 := by have := hC.2.1; omega
                have hcy_lt16 : cid.y < 2 ^ 16 := by have := hC.2.2.1; omega
                have hcz_lt16 : cid.z < 2 ^ 16 := by have := hC.2.2.2.1; omega
                have hcx_NN : (cid.x : ℤ) < (sz₀.NN : ℤ) := by rw [F₀.hgx] at hcx_lt; exact_mod_cast hcx_lt
                have hcy_Hq : (cid.y : ℤ) < ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by rw [F₀.hgy] at hcy_lt; exact_mod_cast hcy_lt
                have hcz_B : (cid.z : ℤ) < (sz₀.B : ℤ) := by rw [F₀.hgz] at hcz_lt; exact_mod_cast hcz_lt
                have hHq16 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) < 2 ^ 16 := by
                  have := hC.2.2.1; rw [F₀.hgy] at this; exact_mod_cast this
                have hG_pos_nat : 0 < sz₀.G := by
                  by_contra h
                  have h0 : sz₀.G = 0 := by omega
                  rw [h0, Nat.mul_zero] at hcy_Hq; omega
                have hHk16 : (sz₀.Hk : ℤ) < 2 ^ 16 := by
                  have : sz₀.Hk * 1 ≤ sz₀.Hk * sz₀.G := Nat.mul_le_mul_left sz₀.Hk hG_pos_nat
                  omega
                have hB16 : (sz₀.B : ℤ) < 2 ^ 16 := by
                  have := hC.2.2.2.1; rw [F₀.hgz] at this; exact_mod_cast this
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .sreg .ctaidY => some (cid.y : ℤ)
                  | .sreg .ctaidZ => some (cid.z : ℤ)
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
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcx_lt31; omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcy_lt16; omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcz_lt16; omega⟩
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
                have hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32) :=
                  hparam_env F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp [Width.bits]; omega)
                have hp8 : env (.param 8 .w32) = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ) := by
                  have h := hparam_env F₀.hload_8 (by rw [F₀.hp8_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp8_eq]; simp [Width.bits]; omega)
                  rw [F₀.hp8_eq] at h; exact h
                have hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64) :=
                  hparam_env F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                have hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64) :=
                  hparam_env F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                have hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64) :=
                  hparam_env F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                have hp992 : env (.param 992 .w32) = some (sz₀.B : ℤ) := by
                  have h := hparam_env F₀.hload_992 (by rw [F₀.hp992_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp992_eq]; simp [Width.bits]; omega)
                  rw [F₀.hp992_eq] at h; exact h
                have hp1000 : env (.param 1000 .w64) = some (paramInt L 1000 .w64) :=
                  hparam_env F₀.hload_1000 F₀.hp1000_rng.1 F₀.hp1000_rng.2
                have hp1088 : env (.param 1088 .w64) = some (paramInt L 1088 .w64) :=
                  hparam_env F₀.hload_1088 F₀.hp1088_rng.1 F₀.hp1088_rng.2
                have hp1100 : env (.param 1100 .w32) = some (sz₀.Hk : ℤ) := by
                  have h := hparam_env F₀.hload_1100 (by rw [F₀.hp1100_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp1100_eq]; simp [Width.bits]; omega)
                  rw [F₀.hp1100_eq] at h; exact h
                have hp1112 : env (.param 1112 .w64) = some (paramInt L 1112 .w64) :=
                  hparam_env F₀.hload_1112 F₀.hp1112_rng.1 F₀.hp1112_rng.2
                have hp1120 : env (.param 1120 .w64) = some (paramInt L 1120 .w64) :=
                  hparam_env F₀.hload_1120 F₀.hp1120_rng.1 F₀.hp1120_rng.2
                have hp1128 : env (.param 1128 .w64) = some (paramInt L 1128 .w64) :=
                  hparam_env F₀.hload_1128 F₀.hp1128_rng.1 F₀.hp1128_rng.2
                have hp1152 : env (.param 1152 .w64) = some (paramInt L 1152 .w64) :=
                  hparam_env F₀.hload_1152 F₀.hp1152_rng.1 F₀.hp1152_rng.2
                have hp1160 : env (.param 1160 .w64) = some (paramInt L 1160 .w64) :=
                  hparam_env F₀.hload_1160 F₀.hp1160_rng.1 F₀.hp1160_rng.2
                have hp1168 : env (.param 1168 .w32) = some (sz₀.G : ℤ) := by
                  have h := hparam_env F₀.hload_1168 (by rw [F₀.hp1168_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp1168_eq]; have := F₀.hG_lt31; simp [Width.bits]; omega)
                  rw [F₀.hp1168_eq] at h; exact h
                have hp1172 : env (.param 1172 .w32) = some (paramInt L 1172 .w32) :=
                  hparam_env F₀.hload_1172 F₀.hp1172_rng.1 F₀.hp1172_rng.2
                have hp1176 : env (.param 1176 .w32) = some (paramInt L 1176 .w32) :=
                  hparam_env F₀.hload_1176 F₀.hp1176_rng.1 F₀.hp1176_rng.2
                have hp1184 : env (.param 1184 .w64) = some (paramInt L 1184 .w64) :=
                  hparam_env F₀.hload_1184 F₀.hp1184_rng.1 F₀.hp1184_rng.2
                have hp1192 : env (.param 1192 .w64) = some (paramInt L 1192 .w64) :=
                  hparam_env F₀.hload_1192 F₀.hp1192_rng.1 F₀.hp1192_rng.2
                have hp1200 : env (.param 1200 .w32) = some (sz₀.B : ℤ) := by
                  have h := hparam_env F₀.hload_1200 (by rw [F₀.hp1200_eq]; exact Nat.cast_nonneg _)
                    (by rw [F₀.hp1200_eq]; simp [Width.bits]; omega)
                  rw [F₀.hp1200_eq] at h; exact h
                have hcx_env : env (.sreg .ctaidX) = some (cid.x : ℤ) := rfl
                have hcy_env : env (.sreg .ctaidY) = some (cid.y : ℤ) := rfl
                have hcz_env : env (.sreg .ctaidZ) = some (cid.z : ℤ) := rfl
                have hcy_r : 0 ≤ (cid.y : ℤ) ∧ (cid.y : ℤ) < 2 ^ 16 := ⟨Int.natCast_nonneg _, by exact_mod_cast hcy_lt16⟩
                have hcz_r : 0 ≤ (cid.z : ℤ) ∧ (cid.z : ℤ) < 2 ^ 16 := ⟨Int.natCast_nonneg _, by exact_mod_cast hcz_lt16⟩
                refine ⟨env, hok, (fun _ h => nomatch h), ?_,
                  (by rw [hroNil]; intro _ h; cases h),
                  (by rw [hshNil]; intro _ h; cases h), ?_⟩
                · exact fun op hop => valid_top_op hC hpre_all F₀
                    hp0 hp8 hp64 hp88 hp96 hp992 hp1000 hp1088 hp1100 hp1112 hp1120 hp1128 hp1152 hp1160
                    hp1168 hp1172 hp1176 hp1184 hp1192 hp1200 hcx_env hcy_env hcz_env hcy_r hcz_r
                    ⟨Int.natCast_nonneg _, hcx_NN⟩ ⟨Int.natCast_nonneg _, hcy_Hq⟩ ⟨Int.natCast_nonneg _, hcz_B⟩
                    (hops_chk op hop)
                · rw [hl]
                  intro vc' hvc_mem
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc_mem
                  rcases hvc_mem with rfl | rfl
                  · obtain ⟨epc, er, br, cnd, ops0, rfl, hops0⟩ := checkL1878_elim hvc0_chk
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
                  · exact valid_l1619 hC hpre_all F₀
                      hp0 hp8 hp64 hp88 hp96 hp992 hp1000 hcy_env hcz_env hcy_r hcz_r
                      ⟨Int.natCast_nonneg _, hcy_Hq⟩ ⟨Int.natCast_nonneg _, hcz_B⟩ hvc1_chk)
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

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdSm90.«0b2555204f».Concrete
