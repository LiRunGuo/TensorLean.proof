import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits.sm90.sm90_fp8_mqa_logits
import Reconstruct.StmtElab
import Reconstruct.StructuralCert
import Reconstruct.FootprintCertExt
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `sm90_fp8_mqa_logits` (`eaf9e9d8fe`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`) concrete operational proof connecting
the compiled PTX (`stmt_of% ptx` → `SGridStep*`) of
`deep_gemm::sm90_fp8_mqa_logits<64, 128, 2, 256, 3, 3, 132, 128, 512, float>` (`ntid = 640`,
16 math warps `tid < 512` + 4 TMA warps `tid ≥ 512`) directly to:

1. `sgrid_frame`: **Unconditional global memory frame** `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
   under `sz.Sq < 2 ^ 31 ∧ sz.Skv < 2 ^ 31` — **no** `Skv % 4 = 0` needed (even when the
   verified `mqa_kv_scales_overread` TMA read bug occurs, all global stores are confined to the
   math warps' 4 guarded `st.global.f32` instructions landing strictly in `OutputBufferCellOf`).
2. `sgrid_frame_and_footprint_safe`: Under `SafeMqaLaunch` (`sz.Skv % 4 = 0 ∧ sz.Sq * 64 < 2 ^ 31 ∧ sz.Skv < 2 ^ 31`,
   matching `Structural.SafeMqaLaunch` & `Disproof.SafeFromKvScalesOverread`), proves **both**
   `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` **and**
   `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (OutputBufferCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op`.

Uses `Reconstruct.FootprintCertExt` (`sgrid_ext_sound` + `fpExecStmtExt_sound`) with per-warp
phase counts (`Kw c w = 1` at site `404` for math warps `w < 16`, `Kw c w = 0` for TMA warps
`w ≥ 16`), tracking the 4 read-only `cu_seq_len_k_start` / `cu_seq_len_k_end` global loads
(`sites 428, 431, 437, 441`) inside outer Q-block loop `L422` and discharging the 4 guarded
`logits` stores (`sites 757, 766, 872, 877`) inside inner KV-block loop `L569` into
`OutputBufferCellOf` (`logits.allocated = ((Sq + 1) / 2 * 2) * stride_logits`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open _ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
  (sm90_fp8_mqa_logits_spec MqaLogitsIn)

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Concrete

private def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete PTX statement elaborated directly from the compiled PTX binary. -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_"

/-! ## 1. Kernel-Checked `fpExecStmtExt` Certificates (Math Warps & TMA Warps) -/

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def tidGt511 : SymTerm :=
  .app2 (.setp .gt { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 511)

private def qBlk : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.sreg .ctaidX))
    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 2)) (.const 132))

private def hintsMath : List FpLoopHintExt := [
  { site := 118, iterVar := 0, invModified := [] },
  { site := 185, iterVar := 1, invModified := [] },
  { site := 422, iterVar := 2, extraVars := [10, 11, 12, 13], invModified := [((tyCode B32, 1949), qBlk)] },
  { site := 569, iterVar := 3, invModified := [((tyCode B32, 1950), .var (.iter 3))] }
]

private def roHintsMath : List FpRoLoadHint := [
  { site := 428, varIds := [10] },
  { site := 431, varIds := [11] },
  { site := 437, varIds := [12] },
  { site := 441, varIds := [13] }
]

private def shflSitesMath : List Nat := [404]

private def hintsTma : List FpLoopHintExt := [
  { site := 118, iterVar := 0, invModified := [] },
  { site := 185, iterVar := 1, invModified := [] }
]

/-! ### 1a. Expected Symbolic Terms for Math Warps (`tid < 512`) -/

private def tNumQBlocks : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 1))
    (.const 1)

private def tCtaGeQBlocks : SymTerm :=
  .app2 (.setp .ge { basic := .u, width := .w32 }) (.var (.sreg .ctaidX)) tNumQBlocks

private def tWarpId : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 })
    (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.sreg .tidX)) (.const 480))
    (.const 5)

private def tQBlkNext : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) qBlk (.const 132)

private def tRow0 : SymTerm :=
  .app2 (.shl { basic := .b, width := .w32 }) qBlk (.const 1)

private def tRow1 : SymTerm :=
  .app2 (.ibin .or { basic := .b, width := .w32 }) tRow0 (.const 1)

private def tSqMinus1 : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 4294967295)

private def tRoAddr (paramOff : Addr) (tRow : SymTerm) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.var (.param paramOff .w64))
    (.app2 (.mulWide { basic := .u, width := .w32 })
      (.app2 (.ibin .min { basic := .u, width := .w32 }) tRow tSqMinus1)
      (.const 4))

private def tKvStart : SymTerm :=
  .app2 (.ibin .and { basic := .b, width := .w32 })
    (.app2 (.ibin .min { basic := .u, width := .w32 })
      (.app2 (.ibin .min { basic := .u, width := .w32 }) (.var (.iter 10)) (.var (.param 4 .w32)))
      (.var (.iter 12)))
    (.const 4294967292)

private def tMaxEnd : SymTerm :=
  .app2 (.ibin .max { basic := .u, width := .w32 })
    (.app2 (.ibin .min { basic := .u, width := .w32 }) (.var (.iter 11)) (.var (.param 4 .w32)))
    (.app2 (.ibin .min { basic := .u, width := .w32 }) (.var (.iter 13)) (.var (.param 4 .w32)))

private def tNumKvBlocks : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 }) (.const 255) tKvStart)
      tMaxEnd)
    (.const 8)

private def tColBase32 : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 })
      tKvStart
      (.app2 (.shl { basic := .b, width := .w32 }) tWarpId (.const 4)))
    (.app2 (.shl { basic := .b, width := .w32 }) (.var (.iter 3)) (.const 8))

private def tLaneDiv4 : SymTerm :=
  .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .laneid)) (.const 2)

private def tCol0 : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) tColBase32 tLaneDiv4

private def tCol8 : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 }) tCol0 (.const 8)

private def tStoreGuard (ksVar keVar : Nat) (tCol : SymTerm) : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .gt { basic := .u, width := .w32 })
        (.app1 (.cvt false .w64 false .w32 .w32)
          (.app1 (.cvt false .w32 false .w64 .w64) (.var (.iter ksVar))))
        tCol)
      (.app2 (.setp .ge { basic := .u, width := .w32 }) tCol (.var (.iter keVar))))

private def tStoreAddrBase (tRow : SymTerm) (ksVar : Nat) : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.var (.param 32 .w64))
    (.app2 (.shl { basic := .b, width := .w64 })
      (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app1 (.cvt false .w32 false .w64 .w64) tColBase32)
            (.app1 (.cvt false .w32 false .w64 .w64) tLaneDiv4))
          (.app2 (.mulWide { basic := .u, width := .w32 }) tRow (.var (.param 8 .w32))))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.iter ksVar))))
      (.const 2))

private def tStoreAddrPlus32 (tRow : SymTerm) (ksVar : Nat) : SymTerm :=
  .app2 (.ibin .add { basic := .b, width := .w64 }) (tStoreAddrBase tRow ksVar) (.const 32)

private abbrev RoProj := SymTerm × ITy × Width × List Nat
private abbrev StoreProj := Option SymTerm × SymTerm × Width × Nat

private def projectRo (ro : SymRoLoad) : RoProj :=
  (ro.addr, ro.loadTy, ro.dstWidth, ro.varIds)

private def projectStore : SymTmaOp → Option StoreProj
  | .memStore _ pc addr w cnt => some (pc[0]?, addr, w, cnt)
  | _ => none

private structure ExtractedMathFp where
  exited     : Bool
  topOpsNil  : Bool
  topRoNil   : Bool
  shflSite   : Nat
  shflPhase  : Nat
  shflSrc    : SymTerm
  -- Outer loop L422
  l422Iv     : Nat
  l422Ev     : List Nat
  l422Pc0    : Option SymTerm
  l422Entry  : SymTerm
  l422InvM   : List (RegKey × SymTerm)
  l422Body   : SymTerm
  l422Cond   : SymTerm
  l422OpsNil : Bool
  l422Ros    : List RoProj
  -- Inner loop L569
  l569Iv     : Nat
  l569Ev     : List Nat
  l569Pc0    : Option SymTerm
  l569Entry  : SymTerm
  l569InvM   : List (RegKey × SymTerm)
  l569Body   : SymTerm
  l569Cond   : SymTerm
  l569RoNil  : Bool
  l569SubNil : Bool
  l569Stores : Option (List StoreProj)

private def extractMathFp : Option FpExecOutExt → Option ExtractedMathFp
  | some out =>
    match out.shfls, out.loops with
    | [sh], [.mk _ iv2 ev2 pc2 er2 inv2 br2 cond2 _ ops2 ros2 [.mk _ iv3 ev3 pc3 er3 inv3 br3 cond3 _ ops3 ros3 subs3]] =>
      some {
        exited     := out.exited
        topOpsNil  := out.ops.isEmpty
        topRoNil   := out.roLoads.isEmpty
        shflSite   := sh.site
        shflPhase  := sh.phase
        shflSrc    := sh.src
        l422Iv     := iv2
        l422Ev     := ev2
        l422Pc0    := pc2[0]?
        l422Entry  := er2.get B32 1949
        l422InvM   := inv2
        l422Body   := br2.get B32 1949
        l422Cond   := cond2
        l422OpsNil := ops2.isEmpty
        l422Ros    := ros2.map projectRo
        l569Iv     := iv3
        l569Ev     := ev3
        l569Pc0    := pc3[0]?
        l569Entry  := er3.get B32 1950
        l569InvM   := inv3
        l569Body   := br3.get B32 1950
        l569Cond   := cond3
        l569RoNil  := ros3.isEmpty
        l569SubNil := subs3.isEmpty
        l569Stores := ops3.mapM projectStore
      }
    | _, _ => none
  | none => none

private def expectedMathRos : List RoProj := [
  (tRoAddr 16 tRow0, { basic := .u, width := .w32 }, .w32, [10]),
  (tRoAddr 24 tRow0, { basic := .u, width := .w32 }, .w32, [11]),
  (tRoAddr 16 tRow1, { basic := .u, width := .w32 }, .w32, [12]),
  (tRoAddr 24 tRow1, { basic := .u, width := .w32 }, .w32, [13])
]

private def expectedMathStores : List StoreProj := [
  (some (tStoreGuard 10 11 tCol0), tStoreAddrBase   tRow0 10, .w32, 1),
  (some (tStoreGuard 10 11 tCol8), tStoreAddrPlus32 tRow0 10, .w32, 1),
  (some (tStoreGuard 12 13 tCol0), tStoreAddrBase   tRow1 12, .w32, 1),
  (some (tStoreGuard 12 13 tCol8), tStoreAddrPlus32 tRow1 12, .w32, 1)
]

private def expectedMathFp : ExtractedMathFp := {
  exited     := true
  topOpsNil  := true
  topRoNil   := true
  shflSite   := 404
  shflPhase  := 0
  shflSrc    := tWarpId
  l422Iv     := 2
  l422Ev     := [10, 11, 12, 13]
  l422Pc0    := some (.app1 .pnot tCtaGeQBlocks)
  l422Entry  := .var (.sreg .ctaidX)
  l422InvM   := [((tyCode B32, 1949), qBlk)]
  l422Body   := tQBlkNext
  l422Cond   := .app2 (.setp .lt { basic := .u, width := .w32 }) tQBlkNext tNumQBlocks
  l422OpsNil := true
  l422Ros    := expectedMathRos
  l569Iv     := 3
  l569Ev     := []
  l569Pc0    := some (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) tNumKvBlocks (.const 0)))
  l569Entry  := .const 0
  l569InvM   := [((tyCode B32, 1950), .var (.iter 3))]
  l569Body   := .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 3)) (.const 1)
  l569Cond   := .app2 (.setp .ne { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 3)) (.const 1))
                  tNumKvBlocks
  l569RoNil  := true
  l569SubNil := true
  l569Stores := some expectedMathStores
}

set_option maxHeartbeats 8000000 in
private theorem mathFp_extracted :
    extractMathFp (fpExecStmtExt adList hintsMath [(tidGt511, false)] roHintsMath shflSitesMath .empty [] 0 body) =
      some expectedMathFp := rfl

/-! ### 1b. Kernel-Checked TMA Warp Certificate (`tid ≥ 512`) -/

private def isAllowedTmaOp : SymTmaOp → Bool
  | .load _ _ (.const 64)  [_, _] false => true
  | .load _ _ (.const 192) [_, _] false => true
  | .load _ _ (.const 320) [_, _] false => true
  | .load _ _ (.const 448) [_, _] false => true
  | _ => false

private def checkTmaSubLoop : SymLoopVCExt → Bool
  | .mk _ _ [] _ _ [] _ _ _ ops [] [] => ops.all isAllowedTmaOp
  | _ => false

private def checkTmaLoop : SymLoopVCExt → Bool
  | .mk _ _ [] _ _ [] _ _ _ ops [] subs => ops.all isAllowedTmaOp && subs.all checkTmaSubLoop
  | _ => false

private def checkTmaOut : Option FpExecOutExt → Bool
  | some o =>
    o.exited && o.roLoads.isEmpty && o.shfls.isEmpty &&
    o.ops.all isAllowedTmaOp && o.loops.all checkTmaLoop
  | none => false

set_option maxHeartbeats 8000000 in
private theorem checkTmaOut_eq :
    checkTmaOut (fpExecStmtExt adList hintsTma [(tidGt511, true)] [] [] .empty [] 0 body) = true := rfl

/-! ### 1c. Kernel-Checked TMA `Sq = 0` Prefix Split (Dead TMA Loads When `Sq = 0`) -/

private def splitLast : Stmt → Option (Stmt × GInstr)
  | .seq a (.instr gi) => some (a, gi)
  | .seq a b => do
    let (b', gi) ← splitLast b
    some (.seq a b', gi)
  | _ => none

private def isOrWithP33 (dstIdx : Nat) (gi : GInstr) : Bool :=
  match gi.guard, gi.instr with
  | none, .pbin .or d (.reg a) _ => d.idx == dstIdx && a.idx == 33
  | _, _ => false

private def isCleanNoGlobal (o : Option FpExecOutExt) (wantExit : Bool) : Bool :=
  match o with
  | some out =>
    out.exited == wantExit && out.ops.isEmpty && out.roLoads.isEmpty &&
    out.shfls.isEmpty && out.loops.isEmpty
  | none => false

private structure TmaSq0Cert where
  o5p5  : SymTerm
  o87p33 : SymTerm
  ok    : Bool

private def checkTmaSq0 (s : Stmt) : Option TmaSq0Cert :=
  match s with
  | .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4
      (.seq (.ite c5 (.seq s76 (.ite c31 .skip (.seq s79 (.seq (.ite c34 .skip _) (.seq s102 (.ite c37 .skip _)))))) _) sRet))))) =>
    let sPre5 := Stmt.seq s0 (.seq s1 (.seq s2 (.seq s3 s4)))
    match splitLast s79, splitLast s102 with
    | some (s79Pre, gi88), some (s102Pre, gi107) =>
      match fpExecStmtExt adList [] [] [] [] .empty [] 0 sPre5 with
      | some o5 =>
        match fpExecStmtExt adList [] [] [] [] o5.regs [] 0 (.seq s76 s79Pre) with
        | some o87 =>
          let o106 := fpExecStmtExt adList [] [] [] [] .empty [] 0 s102Pre
          let oR   := fpExecStmtExt adList [] [] [] [] .empty [] 0 sRet
          let ok :=
            (c5.pred.idx == 5) && !c5.neg &&
            (c34.pred.idx == 34) && !c34.neg &&
            (c37.pred.idx == 37) && !c37.neg &&
            isOrWithP33 34 gi88 && isOrWithP33 37 gi107 &&
            isCleanNoGlobal (some o5) false &&
            isCleanNoGlobal (some o87) false &&
            isCleanNoGlobal o106 false &&
            isCleanNoGlobal oR true &&
            o5.pc.isEmpty && o87.pc.isEmpty &&
            !(stmtDsts s102Pre).contains (.pred, 33)
          some { o5p5 := o5.regs.get .pred 5, o87p33 := o87.regs.get .pred 33, ok := ok }
        | none => none
      | none => none
    | _, _ => none
  | _ => none

set_option maxHeartbeats 8000000 in
private theorem checkTmaSq0_eq :
    checkTmaSq0 body = some { o5p5 := tidGt511, o87p33 := tCtaGeQBlocks, ok := true } := rfl

/-! ## 2. Pure Bitwise & `SymTerm.eval` Arithmetic Lemmas -/

private theorem nat_and_480_div32 (t : Nat) (ht : t < 512) :
    (t &&& 480) / 32 = t / 32 := by
  have h480 : t &&& 480 = t / 32 * 32 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    have hR : (t / 32 * 32).testBit i = if i < 5 then false else t.testBit i := by
      have h1 : t / 32 * 32 = 2 ^ 5 * (t / 32) + 0 := by omega
      rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 5)]
      by_cases hi5 : i < 5
      · simp [hi5]
      · simp only [hi5, ↓reduceIte]
        rw [show (32 : Nat) = 2 ^ 5 by decide, Nat.testBit_div_two_pow, show i - 5 + 5 = i by omega]
    rw [hR]
    by_cases hi5 : i < 5
    · have hm : (480 : Nat).testBit i = false := by interval_cases i <;> decide
      simp [hi5, hm]
    · by_cases hi9 : i < 9
      · have hm : (480 : Nat).testBit i = true := by interval_cases i <;> decide
        simp [hi5, hm]
      · have htb : t.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ht
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))
        simp [hi5, htb]
  rw [h480, Nat.mul_div_cancel _ (by decide)]

private theorem nat_and_4294967292 (x : Nat) (hx : x < 2 ^ 32) :
    x &&& 4294967292 = x / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : (x / 4 * 4).testBit i = if i < 2 then false else x.testBit i := by
    have h1 : x / 4 * 4 = 2 ^ 2 * (x / 4) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
    by_cases hi2 : i < 2
    · simp [hi2]
    · simp only [hi2, ↓reduceIte]
      rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega]
  rw [hR]
  by_cases hi2 : i < 2
  · have hm : (4294967292 : Nat).testBit i = false := by interval_cases i <;> decide
    simp [hi2, hm]
  · by_cases hi32 : i < 32
    · have hm : (4294967292 : Nat).testBit i = true := by
        rw [show (4294967292 : Nat) = 2 ^ 2 * (2 ^ 30 - 1) + 0 by decide,
          Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
        simp only [hi2, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi2, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
      simp [hi2, hxb]

private theorem nat_or_1_even (x : Nat) : (2 * x) ||| 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1 : 2 * x = 2 ^ 1 * x + 0 := by omega
  have h2 : 2 * x + 1 = 2 ^ 1 * x + 1 := by omega
  rw [h2, h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 1),
    Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2 ^ 1)]
  cases i with
  | zero => simp
  | succ i' =>
    have h1b : (1 : Nat).testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i' + 1)))
    simp [h1b]

private theorem ity_read_mod_32 (bas : Basic) (x : ℤ) :
    ITy.read ⟨bas, .w32⟩ x % 2 ^ 32 = x % 2 ^ 32 := by
  cases bas <;> simp only [ITy.read, toSigned, Width.bits, reduceCtorEq, ↓reduceIte]
  · split_ifs <;> omega

private theorem ity_read_mod_64 (bas : Basic) (x : ℤ) :
    ITy.read ⟨bas, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := by
  cases bas <;> simp only [ITy.read, toSigned, Width.bits, reduceCtorEq, ↓reduceIte]
  · split_ifs <;> omega

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_sub_l (a b m : ℤ) : (a % m - b) % m = (a - b) % m := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
private theorem emod_mul_l (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem eval_add32 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w32⟩) a b).eval env = some ((va + vb) % 2 ^ 32) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_32, ity_read_mod_32, ← Int.add_emod]

private theorem eval_sub32 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.ibin .sub ⟨bas, .w32⟩) a b).eval env = some ((va - vb) % 2 ^ 32) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, ity_read_mod_32, ity_read_mod_32, ← Int.sub_emod]

private theorem eval_mulLo32 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b).eval env = some ((va * vb) % 2 ^ 32) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, ity_read_mod_32, ity_read_mod_32, ← Int.mul_emod]

private theorem eval_add64 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w64⟩) a b).eval env = some ((va + vb) % 2 ^ 64) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_64, ity_read_mod_64, ← Int.add_emod]

private theorem eval_sub64 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.ibin .sub ⟨bas, .w64⟩) a b).eval env = some ((va - vb) % 2 ^ 64) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, ity_read_mod_64, ity_read_mod_64, ← Int.sub_emod]

private theorem eval_shl32 {env : Var → Option ℤ} {bas : Basic} {a : SymTerm} {va : ℤ} {kc : ℤ} {k : ℕ}
    (hkc : kc = k) (hk : k ≤ 32) (ha : a.eval env = some va) :
    (SymTerm.app2 (.shl ⟨bas, .w32⟩) a (.const kc)).eval env = some ((va * 2 ^ k) % 2 ^ 32) := by
  subst hkc
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn2.eval, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hk]

private theorem eval_shl64 {env : Var → Option ℤ} {bas : Basic} {a : SymTerm} {va : ℤ} {kc : ℤ} {k : ℕ}
    (hkc : kc = k) (hk : k ≤ 64) (ha : a.eval env = some va) :
    (SymTerm.app2 (.shl ⟨bas, .w64⟩) a (.const kc)).eval env = some ((va * 2 ^ k) % 2 ^ 64) := by
  subst hkc
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn2.eval, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hk]

private theorem eval_shr_u32 {env : Var → Option ℤ} {a : SymTerm} {va : ℕ} {kc : ℤ} {k : ℕ}
    (hkc : kc = k) (hk : k ≤ 32) (hva : va < 2 ^ 32) (ha : a.eval env = some (va : ℤ)) :
    (SymTerm.app2 (.shr ⟨.u, .w32⟩) a (.const kc)).eval env = some ((va / 2 ^ k : ℕ) : ℤ) := by
  subst hkc
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn2.eval, ITy.read,
    reduceCtorEq, ↓reduceIte, Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.some.injEq]
  have hlt : va / 2 ^ k < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem eval_and_b32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) a b).eval env = some ((va &&& vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hva : (va : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hvb : (vb : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq]
  have hlt : va &&& vb < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem eval_or_b32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .or ⟨.b, .w32⟩) a b).eval env = some ((va ||| vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hva : (va : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hvb : (vb : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq]
  have hlt : va ||| vb < 2 ^ 32 := Nat.or_lt_two_pow hva hvb
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem eval_min_u32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .min ⟨.u, .w32⟩) a b).eval env = some ((min va vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hlt : min va vb < 2 ^ 32 := lt_of_le_of_lt (Nat.min_le_left _ _) hva
  rw [show min (va : ℤ) (vb : ℤ) = ((min va vb : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_max_u32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .max ⟨.u, .w32⟩) a b).eval env = some ((max va vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hlt : max va vb < 2 ^ 32 := max_lt hva hvb
  rw [show max (va : ℤ) (vb : ℤ) = ((max va vb : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_mulWide_u32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.mulWide ⟨.u, .w32⟩) a b).eval env = some (((va : ℤ) * (vb : ℤ)) % 2 ^ 64) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, ITy.read,
    Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte]

private theorem eval_cvt_u32_u64 {env : Var → Option ℤ} {a : SymTerm} {va : ℕ}
    (hva : va < 2 ^ 32) (ha : a.eval env = some (va : ℤ)) :
    (SymTerm.app1 (.cvt false .w32 false .w64 .w64) a).eval env = some (va : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalIn, Fn1.eval,
    Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
  omega

private theorem eval_cvt_u64_u32 {env : Var → Option ℤ} {a : SymTerm} {va : ℕ}
    (hva : va < 2 ^ 32) (ha : a.eval env = some (va : ℤ)) :
    (SymTerm.app1 (.cvt false .w64 false .w32 .w32) a).eval env = some (va : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalIn, Fn1.eval,
    Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
  omega

private theorem eval_setp_u32 {env : Var → Option ℤ} {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.setp c ⟨.u, .w32⟩) a b).eval env = some (if c.eval va vb then 1 else 0) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval,
    reduceCtorEq, ↓reduceIte]

private theorem eval_setp_s32 {env : Var → Option ℤ} {c : Cmp} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 31) (hvb : vb < 2 ^ 31)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.setp c ⟨.s, .w32⟩) a b).eval env = some (if c.eval (va : ℤ) (vb : ℤ) then 1 else 0) := by
  have hsa : toSigned .w32 (va : ℤ) = (va : ℤ) :=
    toSigned_eq_self (w := .w32) (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
  have hsb : toSigned .w32 (vb : ℤ) = (vb : ℤ) :=
    toSigned_eq_self (w := .w32) (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval,
    ↓reduceIte, hsa, hsb]

private theorem eval_pnot_setp_elim {env : Var → Option ℤ} {a : SymTerm} {p : Prop} [Decidable p]
    (h : (SymTerm.app1 .pnot a).eval env ≠ some 0)
    (ha : a.eval env = some (if p then 1 else 0)) : ¬ p := by
  intro hp
  apply h
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hp, ↓reduceIte, Option.bind_some,
    Fn1.evalIn, Fn1.eval]; rfl

private theorem eval_pnot_or_elim {env : Var → Option ℤ} {a b : SymTerm} {p q : Prop}
    [Decidable p] [Decidable q]
    (h : (SymTerm.app1 .pnot (.app2 (.pbin .or) a b)).eval env ≠ some 0)
    (ha : a.eval env = some (if p then 1 else 0))
    (hb : b.eval env = some (if q then 1 else 0)) : ¬ p ∧ ¬ q := by
  constructor
  · intro hp; apply h
    simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, hp, ↓reduceIte, Option.bind_some,
      Fn2.eval, Fn1.evalIn, Fn1.eval]
    split_ifs <;> simp_all
  · intro hq; apply h
    simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, hq, ↓reduceIte, Option.bind_some,
      Fn2.eval, Fn1.evalIn, Fn1.eval]
    split_ifs <;> simp_all

/-! ## 3. Safe Launch Domain, Spec Footprint Predicates & Precondition Extraction -/

/-- Exact safe launch domain for `sm90_fp8_mqa_logits` (`eaf9e9d8fe`), matching
`Structural.SafeMqaLaunch` and `Disproof.SafeFromKvScalesOverread`:
1. `sz.Skv % 4 = 0`: makes `tensor_map_kv_scales`'s 16-byte-aligned extent `((Skv + 3) / 4 * 4, 1)`
   equal `(Skv, 1)`, eliminating the `mqa_kv_scales_overread` TMA OOB read past `kv_sf`.
2. `sz.Sq * 64 < 2 ^ 31` and `sz.Skv < 2 ^ 31`: signed 32-bit coordinate bounds. -/
def SafeMqaLaunch (sz : Sizes) : Prop :=
  sz.Skv % 4 = 0 ∧ sz.Sq * 64 < 2 ^ 31 ∧ sz.Skv < 2 ^ 31

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Every output buffer cell allowed by `memSpec` (across all valid sizes/states/inputs), covering
`logits`'s `BLOCK_Q`-aligned host allocation `((Sq + 1) / 2 * 2) * stride_logits`. -/
def OutputBufferCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L (b : ℤ) w

/-- Every input cell of a spec layout: either an element cell (`f_layout = some _`, covering
`input.q`, `input.weights`, `cu_seq_len_k_start`, `cu_seq_len_k_end`, `logits`) or a cell in
`cellsRead` of an input view's expression (`view.expr`, covering `tensor_map_kv` and
`tensor_map_kv_scales` inside `input.kv[j, d]`). -/
def InputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.inputs,
    (∃ f_layout, view.f_layout = some f_layout ∧
      ∃ (e : view.shape.Index) (target : SrcType),
        eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
        target.ptxWidth = some w) ∨
    (∃ (e : view.shape.Index), (p, w) ∈ cellsRead binding params L M₀ (view.expr e))

/-- Every input cell allowed by `memSpec` (across all valid sizes/states/inputs). -/
def InputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

private def pBase (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w64).toNat
private def pU32  (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w32).toNat

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) : Prop where
  hH          : sz.H = 64
  hD          : sz.D = 128
  hValid      : MqaLogitsIn.Valid sz.L i
  hSq_lt32    : sz.Sq < 2 ^ 32
  hSkv_lt32   : sz.Skv < 2 ^ 32
  hStr_lt     : pU32 L 8 < 2 ^ 32
  hL_le_str   : sz.L ≤ pU32 L 8
  hload_0     : L.param.load 0 .w32 = some (.int (sz.Sq : ℤ))
  hint_0      : MemRead.intAt? L.param 0 .w32 = some (sz.Sq : ℤ)
  hload_4     : L.param.load 4 .w32 = some (.int (sz.Skv : ℤ))
  hint_4      : MemRead.intAt? L.param 4 .w32 = some (sz.Skv : ℤ)
  hload_8     : L.param.load 8 .w32 = some (.int (pU32 L 8 : ℤ))
  hint_8      : MemRead.intAt? L.param 8 .w32 = some (pU32 L 8 : ℤ)
  hload_16    : L.param.load 16 .w64 = some (.int (pBase L 16 : ℤ))
  hint_16     : MemRead.intAt? L.param 16 .w64 = some (pBase L 16 : ℤ)
  hb16_lt     : pBase L 16 < 2 ^ 64
  hload_24    : L.param.load 24 .w64 = some (.int (pBase L 24 : ℤ))
  hint_24     : MemRead.intAt? L.param 24 .w64 = some (pBase L 24 : ℤ)
  hb24_lt     : pBase L 24 < 2 ^ 64
  hload_32    : L.param.load 32 .w64 = some (.int (pBase L 32 : ℤ))
  hint_32     : MemRead.intAt? L.param 32 .w64 = some (pBase L 32 : ℤ)
  hb32_lt     : pBase L 32 < 2 ^ 64
  hgx         : L.nctaid.x = 132
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hks         : ∀ r : Fin sz.Sq,
    pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ))
  hke         : ∀ r : Fin sz.Sq,
    pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ))
  hlogits_buf : ∀ c : ℕ, c < (sz.Sq + 1) / 2 * 2 * pU32 L 8 →
    pBase L 32 + c * 4 + 4 ≤ 2 ^ 64

private structure ConcreteTmaFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hmq   : 0 < sz.Sq → ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧
    mq.dims = [128, sz.Sq * 64] ∧ (∃ b0 b1, mq.box = [b0, b1]) ∧ mq.wellFormed = true ∧
    ∃ sq : Nat, mq.strides = [sq] ∧ sq % 16 = 0
  hmw   : 0 < sz.Sq → ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧
    mw.dims = [64, sz.Sq] ∧ (∃ b0 b1, mw.box = [b0, b1]) ∧ mw.wellFormed = true ∧
    ∃ sw : Nat, mw.strides = [sw] ∧ sw % 16 = 0
  hmkv  : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧
    mkv.dims = [128, sz.Skv] ∧ (∃ b0 b1, mkv.box = [b0, b1]) ∧ mkv.wellFormed = true ∧
    ∃ skv : Nat, mkv.strides = [skv] ∧ skv % 16 = 0
  hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧
    mkvs.dims = [(sz.Skv + 3) / 4 * 4, 1] ∧ (∃ b0 b1, mkvs.box = [b0, b1]) ∧ mkvs.wellFormed = true ∧
    ∃ skvs : Nat, mkvs.strides = [skvs] ∧ skvs % 16 = 0

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (p : Param) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param p.name off ty))
    (hpmem : p ∈ params)
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    L.param.load (p.offset + off) w = some (.int (paramInt L (p.offset + off) w)) ∧
    MemRead.intAt? L.param (p.offset + off) w = some (paramInt L (p.offset + off) w) ∧
    0 ≤ paramInt L (p.offset + off) w ∧ paramInt L (p.offset + off) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm p.name off ty hbind p hpmem rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hcell, hz0, hzlt⟩ := h w hpw
    have hld : L.param.load (p.offset + off) w = some (.int z) := by
      change MemRead.load L.param (p.offset + off) w = some (.int z)
      simp [MemRead.load, hcell]
    have hint : MemRead.intAt? L.param (p.offset + off) w = some z := by
      simp [MemRead.intAt?, hld]
    have hpz : paramInt L (p.offset + off) w = z := by
      simp [paramInt, hint]
    rw [hpz]
    exact ⟨hld, hint, hz0, hzlt⟩

private theorem tma_wellFormed_2d {m : TensorMap} {d0 d1 : Nat}
    (hwf : m.wellFormed = true) (hdims : m.dims = [d0, d1]) :
    (∃ b0 b1 : Nat, m.box = [b0, b1]) ∧ ∃ s : Nat, m.strides = [s] ∧ s % 16 = 0 := by
  dsimp only [TensorMap.wellFormed] at hwf
  simp only [hdims, List.length_cons, List.length_nil, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at hwf
  have hbl : m.box.length = 2 := hwf.1.1.1.1.1.1.2
  have hsl : m.strides.length + 1 = 2 := hwf.1.1.1.1.1.2
  have hsf := hwf.1.2
  constructor
  · cases hb : m.box with
    | nil => simp [hb] at hbl
    | cons b0 bs => cases bs with
      | nil => simp [hb] at hbl
      | cons b1 bs2 => cases bs2 with
        | nil => exact ⟨b0, b1, rfl⟩
        | cons _ _ => simp [hb] at hbl
  · cases hs : m.strides with
    | nil => simp [hs] at hsl
    | cons s ss => cases ss with
      | nil => exact ⟨s, rfl, (hsf s (by simp [hs])).1⟩
      | cons _ _ => simp [hs] at hsl

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz i := by
  have hp0 := cuda_param_facts hL "seq_len" (params[0]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp4 := cuda_param_facts hL "seq_len_kv" (params[1]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp8 := cuda_param_facts hL "stride_logits" (params[2]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp16 := cuda_param_facts hL "cu_seq_len_k_start" (params[3]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp24 := cuda_param_facts hL "cu_seq_len_k_end" (params[4]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp32 := cuda_param_facts hL "logits" (params[5]'(by decide)) 0 (.pointer (.float .fp32)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  rw [show (params[0]'(by decide)).offset + 0 = 0  from rfl] at hp0
  rw [show (params[1]'(by decide)).offset + 0 = 4  from rfl] at hp4
  rw [show (params[2]'(by decide)).offset + 0 = 8  from rfl] at hp8
  rw [show (params[3]'(by decide)).offset + 0 = 16 from rfl] at hp16
  rw [show (params[4]'(by decide)).offset + 0 = 24 from rfl] at hp24
  rw [show (params[5]'(by decide)).offset + 0 = 32 from rfl] at hp32
  obtain ⟨hld0, hint0, hlo0, hhi0⟩ := hp0
  obtain ⟨hld4, hint4, hlo4, hhi4⟩ := hp4
  obtain ⟨hld8, hint8, hlo8, hhi8⟩ := hp8
  obtain ⟨hld16, hint16, hlo16, hhi16⟩ := hp16
  obtain ⟨hld24, hint24, hlo24, hhi24⟩ := hp24
  obtain ⟨hld32, hint32, hlo32, hhi32⟩ := hp32
  simp only [Width.bits] at hhi0 hhi4 hhi8 hhi16 hhi24 hhi32
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i
  rcases sz with ⟨Sq, H, D, Skv, L_s⟩
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, _, _⟩, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hks_in, hke_in, _, hSq_in, hSkv_in, hH_in, hD_in, _, hLstr_in, _, hGrid_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hH_in hD_in hGrid_in
  have hH_eq : H = 64 := by omega
  have hD_eq : D = 128 := by omega
  have hgx : L.nctaid.x = 132 := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hSq_eq : (Sq : ℤ) = paramInt L 0 .w32 := by
    have h := hSq_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at h
    exact h.symm
  have hSkv_eq : (Skv : ℤ) = paramInt L 4 .w32 := by
    have h := hSkv_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint4] at h
    exact h.symm
  have hstr_eq : (pU32 L 8 : ℤ) = paramInt L 8 .w32 := Int.toNat_of_nonneg hlo8
  have hb16_eq : (pBase L 16 : ℤ) = paramInt L 16 .w64 := Int.toNat_of_nonneg hlo16
  have hb24_eq : (pBase L 24 : ℤ) = paramInt L 24 .w64 := Int.toNat_of_nonneg hlo24
  have hb32_eq : (pBase L 32 : ℤ) = paramInt L 32 .w64 := Int.toNat_of_nonneg hlo32
  have hL_le_str : L_s ≤ pU32 L 8 := by
    have h := hLstr_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at h
    omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨hmem, _, _, _, _, _, houtbuf⟩ := hall { Sq, H, D, Skv, L := L_s } s i hpre_orig
  have hks : ∀ r : Fin Sq,
      pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ)) := by
    intro r
    have hv := hks_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 16 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, ← hb16_eq]) rfl
    simp only [Width.bytes] at hmr
    have h_addr : (pBase L 16 + (r.val : ℤ) * 4).toNat = pBase L 16 + r.val * 4 := by omega
    refine ⟨by omega, ?_⟩
    cases hld : M₀.load (pBase L 16 + r.val * 4) .w32 with
    | none =>
      rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ _ | pair _ _ =>
        rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb16_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_start r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hke : ∀ r : Fin Sq,
      pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ)) := by
    intro r
    have hv := hke_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 24 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24, ← hb24_eq]) rfl
    simp only [Width.bytes] at hmr
    have h_addr : (pBase L 24 + (r.val : ℤ) * 4).toNat = pBase L 24 + r.val * 4 := by omega
    refine ⟨by omega, ?_⟩
    cases hld : M₀.load (pBase L 24 + r.val * 4) .w32 with
    | none =>
      rw [← hb24_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ _ | pair _ _ =>
        rw [← hb24_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb24_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_end r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hlogits_buf : ∀ c : ℕ, c < (Sq + 1) / 2 * 2 * pU32 L 8 →
      pBase L 32 + c * 4 + 4 ≤ 2 ^ 64 := by
    intro c hc
    have hob := houtbuf _ rfl
    dsimp only [sm90_fp8_mqa_logits_spec] at hob
    have hcell := (hob 0 _ rfl).1 (pBase L 32 + (c : ℤ) * 4) .w32 (Or.inr ⟨pBase L 32, .float .fp32,
      ((Sq + 1) / 2 * 2 * pU32 L 8 : ℕ), ?_, rfl, (c : ℤ), Int.natCast_nonneg _,
      by exact_mod_cast hc, rfl⟩)
    · simp only [Width.bytes] at hcell; omega
    · dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.sub, SrcValue.mul, SrcValue.toInt,
        hint0, hint8, hint32, ← hSq_eq, ← hstr_eq, ← hb32_eq]
      congr 1
      have hdiv : ((Sq : ℤ) + 2 - 1).tdiv 2 = ((Sq + 1) / 2 : ℕ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      rw [hdiv]; push_cast; rfl
  exact {
    hH := hH_eq
    hD := hD_eq
    hValid := hValid
    hSq_lt32 := by dsimp; omega
    hSkv_lt32 := by dsimp; omega
    hStr_lt := by omega
    hL_le_str := hL_le_str
    hload_0 := hSq_eq ▸ hld0
    hint_0 := hSq_eq ▸ hint0
    hload_4 := hSkv_eq ▸ hld4
    hint_4 := hSkv_eq ▸ hint4
    hload_8 := hstr_eq ▸ hld8
    hint_8 := hstr_eq ▸ hint8
    hload_16 := hb16_eq ▸ hld16
    hint_16 := hb16_eq ▸ hint16
    hb16_lt := by omega
    hload_24 := hb24_eq ▸ hld24
    hint_24 := hb24_eq ▸ hint24
    hb24_lt := by omega
    hload_32 := hb32_eq ▸ hld32
    hint_32 := hb32_eq ▸ hint32
    hb32_lt := by omega
    hgx := hgx
    hgy := hgy
    hgz := hgz
    hks := hks
    hke := hke
    hlogits_buf := hlogits_buf
  }

private theorem extract_concrete_tma {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) :
    ConcreteTmaFacts L sz := by
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_fp8_mqa_logits_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨hq_map, _, hkv_map, hkvs_map, hw_map, _⟩
  have hmq : 0 < sz.Sq → ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧
      mq.dims = [128, sz.Sq * 64] ∧ (∃ b0 b1, mq.box = [b0, b1]) ∧ mq.wellFormed = true ∧
      ∃ sq : Nat, mq.strides = [sq] ∧ sq % 16 = 0 := by
    intro hSq_pos
    have hv := hq_map.1 _ rfl ⟨⟨0, hSq_pos⟩, ⟨0, by rw [F.hH]; decide⟩, ⟨0, by rw [F.hD]; decide⟩, ⟨⟩⟩
      "tensor_map_q" rfl _ 0 (.float .e4m3fn) rfl (params[6]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mq, hmq_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mq.dims = [128, sz.Sq * 64] := by
      cases hd0 : mq.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.mul, SrcValue.toInt, Option.bind_some, F.hint_0] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 64 mq hmq_eq
    obtain ⟨hbox, hstr⟩ := tma_wellFormed_2d hmwf.1 hdims
    exact ⟨mq, hmq_eq, (Option.some.inj helem).symm, hdims, hbox, hmwf.1, hstr⟩
  have hmw : 0 < sz.Sq → ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧
      mw.dims = [64, sz.Sq] ∧ (∃ b0 b1, mw.box = [b0, b1]) ∧ mw.wellFormed = true ∧
      ∃ sw : Nat, mw.strides = [sw] ∧ sw % 16 = 0 := by
    intro hSq_pos
    have hv := hw_map.1 _ rfl ⟨⟨0, hSq_pos⟩, ⟨0, by rw [F.hH]; decide⟩, ⟨⟩⟩
      "tensor_map_weights" rfl _ 0 (.float .fp32) rfl (params[9]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mw, hmw_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mw.dims = [64, sz.Sq] := by
      cases hd0 : mw.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.toInt, Option.bind_some, F.hint_0] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 448 mw hmw_eq
    obtain ⟨hbox, hstr⟩ := tma_wellFormed_2d hmwf.1 hdims
    exact ⟨mw, hmw_eq, (Option.some.inj helem).symm, hdims, hbox, hmwf.1, hstr⟩
  have hmkv : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧
      mkv.dims = [128, sz.Skv] ∧ (∃ b0 b1, mkv.box = [b0, b1]) ∧ mkv.wellFormed = true ∧
      ∃ skv : Nat, mkv.strides = [skv] ∧ skv % 16 = 0 := by
    have hv := hkv_map.1 _ rfl PUnit.unit "tensor_map_kv" rfl
      _ 0 (.float .e4m3fn) rfl (params[7]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkv, hmkv_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mkv.dims = [128, sz.Skv] := by
      cases hd0 : mkv.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.toInt, Option.bind_some, F.hint_4] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 192 mkv hmkv_eq
    obtain ⟨hbox, hstr⟩ := tma_wellFormed_2d hmwf.1 hdims
    exact ⟨mkv, hmkv_eq, (Option.some.inj helem).symm, hdims, hbox, hmwf.1, hstr⟩
  have hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧
      mkvs.dims = [(sz.Skv + 3) / 4 * 4, 1] ∧ (∃ b0 b1, mkvs.box = [b0, b1]) ∧ mkvs.wellFormed = true ∧
      ∃ skvs : Nat, mkvs.strides = [skvs] ∧ skvs % 16 = 0 := by
    have hv := hkvs_map.1 _ rfl PUnit.unit "tensor_map_kv_scales" rfl
      _ 0 (.float .fp32) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkvs, hmkvs_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mkvs.dims = [(sz.Skv + 3) / 4 * 4, 1] := by
      cases hd0 : mkvs.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds => cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 => cases ds2 with
          | nil =>
            rw [hd0] at hext'
            simp only [List.map_cons, List.map_nil] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.mul, SrcValue.toInt,
              Option.bind_some, F.hint_4] at hext'
            have hdiv : ((sz.Skv : ℤ) + 3).tdiv 4 = ((sz.Skv + 3) / 4 : ℕ) := by
              rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
            rw [hdiv] at hext'
            injection hext' with h0 htail
            injection htail with h1 _
            injection h0 with h0
            injection h1 with h1
            have hd0' : d0 = (sz.Skv + 3) / 4 * 4 := by omega
            have hd1' : d1 = 1 := by omega
            subst hd0' hd1'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 320 mkvs hmkvs_eq
    obtain ⟨hbox, hstr⟩ := tma_wellFormed_2d hmwf.1 hdims
    exact ⟨mkvs, hmkvs_eq, (Option.some.inj helem).symm, hdims, hbox, hmwf.1, hstr⟩
  exact ⟨hmq, hmw, hmkv, hmkvs⟩

/-! ### 3a. Spec Cell Membership & Disjointness Lemmas -/

private theorem outputBufferCell_logits {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (F : ConcretePreFacts L M₀ sz i) {c : ℕ} (hc : c < (sz.Sq + 1) / 2 * 2 * pU32 L 8) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (pBase L 32 + (c : ℤ) * 4) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_self, Or.inr ⟨pBase L 32, .float .fp32,
    ((sz.Sq + 1) / 2 * 2 * pU32 L 8 : ℕ), ?_, rfl, (c : ℤ), Int.natCast_nonneg _,
    by exact_mod_cast hc, rfl⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec, Spec.TensorLayout.allocation,
    Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.sub, SrcValue.mul, SrcValue.toInt,
    F.hint_0, F.hint_8, F.hint_32]
  congr 1
  have hdiv : ((sz.Sq : ℤ) + 2 - 1).tdiv 2 = ((sz.Sq + 1) / 2 : ℕ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  rw [hdiv]; push_cast; rfl

private theorem outputBufferCell_disjoint_ks {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) (r : Fin sz.Sq)
    {b : Addr} {wb : Width} (hob : OutputBufferCellOf L M₀ b wb) :
    b + wb.bytes ≤ pBase L 16 + r.val * 4 ∨ pBase L 16 + r.val * 4 + 4 ≤ b := by
  have hcell := hob sz s i hpre
  obtain ⟨lay, hlay, view, hv, hbc⟩ := hcell
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
  injection hlay with hlay; subst hlay
  cases hv with
  | tail _ h => cases h
  | head =>
    dsimp only [memSpec, MemSpec.of] at hSp
    obtain ⟨_, _, _, _, _, hall⟩ := hSp
    have houtbuf := (hall sz s i hpre).2.2.2.2.2.2 _ rfl
    have h1 := (houtbuf 0 _ rfl).1 (b : ℤ) wb hbc
    have h2 := h1.2.1 5 _ rfl (by simp [stateViews])
    have hdisj := h2.1 ⟨r, ⟨⟩⟩ (pBase L 16 + (r.val : ℤ) * 4) .w32 ⟨_, rfl, .int .w32 false, ?_, rfl⟩
    · rcases hdisj with h | h
      · left; exact_mod_cast h
      · right; rw [show Width.w32.bytes = 4 from rfl] at h; exact_mod_cast h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, F.hint_16]

private theorem outputBufferCell_disjoint_ke {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) (r : Fin sz.Sq)
    {b : Addr} {wb : Width} (hob : OutputBufferCellOf L M₀ b wb) :
    b + wb.bytes ≤ pBase L 24 + r.val * 4 ∨ pBase L 24 + r.val * 4 + 4 ≤ b := by
  have hcell := hob sz s i hpre
  obtain ⟨lay, hlay, view, hv, hbc⟩ := hcell
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
  injection hlay with hlay; subst hlay
  cases hv with
  | tail _ h => cases h
  | head =>
    dsimp only [memSpec, MemSpec.of] at hSp
    obtain ⟨_, _, _, _, _, hall⟩ := hSp
    have houtbuf := (hall sz s i hpre).2.2.2.2.2.2 _ rfl
    have h1 := (houtbuf 0 _ rfl).1 (b : ℤ) wb hbc
    have h2 := h1.2.1 6 _ rfl (by simp [stateViews])
    have hdisj := h2.1 ⟨r, ⟨⟩⟩ (pBase L 24 + (r.val : ℤ) * 4) .w32 ⟨_, rfl, .int .w32 false, ?_, rfl⟩
    · rcases hdisj with h | h
      · left; exact_mod_cast h
      · right; rw [show Width.w32.bytes = 4 from rfl] at h; exact_mod_cast h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, F.hint_24]

private theorem inputCell_q {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mq : TensorMap} {sq d y : Nat}
    (hH : sz.H = 64) (hD : sz.D = 128)
    (hmq : L.tmaps 64 = some mq) (hsq : mq.strides = [sq])
    (hy : y < sz.Sq * 64) (hd : d < 128) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mq.base + (d : ℤ) * 1 + (y : ℤ) * (sq : ℤ)) .w8 := by
  refine ⟨_, rfl, _, List.mem_cons_self, Or.inl ⟨_, rfl,
    ⟨⟨y / 64, by omega⟩, ⟨y % 64, by omega⟩, ⟨d, by omega⟩, ⟨⟩⟩, .float .e4m3fn, ?_, rfl⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6" 0 (.stride 0 1) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmq, hsq, hH]
  have hy_eq : ((y / 64 : ℕ) : ℤ) * 64 + ((y % 64 : ℕ) : ℤ) = (y : ℤ) := by omega
  rw [hy_eq]; simp only [Nat.div_one]; ring

private theorem inputCell_weights {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mw : TensorMap} {sw h q : Nat}
    (hH : sz.H = 64)
    (hmw : L.tmaps 448 = some mw) (hsw : mw.strides = [sw]) (hsw16 : sw % 16 = 0)
    (hq : q < sz.Sq) (hh : h < 64) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mw.base + (h : ℤ) * 4 + (q : ℤ) * (sw : ℤ)) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))), Or.inl ⟨_, rfl,
    ⟨⟨q, hq⟩, ⟨h, by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmw, hsw]
  have hsw_div : ((sw / 4 : ℕ) : ℤ) * 4 = (sw : ℤ) := by omega
  calc (mw.base : ℤ) + ((q : ℤ) * ((sw / 4 : ℕ) : ℤ) + (h : ℤ)) * 4
      = (mw.base : ℤ) + (h : ℤ) * 4 + (q : ℤ) * (((sw / 4 : ℕ) : ℤ) * 4) := by ring
    _ = (mw.base : ℤ) + (h : ℤ) * 4 + (q : ℤ) * (sw : ℤ) := by rw [hsw_div]

private theorem inputCell_kv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mkv : TensorMap} {skv d j : Nat}
    (hD : sz.D = 128)
    (hmkv : L.tmaps 192 = some mkv) (hskv : mkv.strides = [skv])
    (hj : j < sz.Skv) (hd : d < 128) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mkv.base + (d : ℤ) * 1 + (j : ℤ) * (skv : ℤ)) .w8 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr ⟨⟨⟨j, hj⟩, ⟨d, by omega⟩, ⟨⟩⟩, ?_⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec, Spec.Layout.inputs,
    Spec.TensorLayout.expr, Spec.TensorLayout.of, Spec.Shape.at]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_7" 0 (.stride 0 1) (.int .w64 true)) := rfl
  change ((mkv.base : ℤ) + (d : ℤ) * 1 + (j : ℤ) * (skv : ℤ), Width.w8) ∈
    cellsRead binding params L M₀
      ((Layout.Expr.var "tensor_map_kv").get
          ((j : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (1 : Layout.Expr) + (d : Layout.Expr)) *
        (Layout.Expr.var "tensor_map_kv_scales").get (j : Layout.Expr))
  simp only [cellsRead, List.mem_append]
  left
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hmkv, hskv]
  simp only [List.mem_append, Option.toList, List.mem_singleton, Prod.mk.injEq, and_true, Nat.div_one]
  right; ring

private theorem inputCell_kv_scales {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mkvs : TensorMap} {j : Nat}
    (hD : sz.D = 128)
    (hmkvs : L.tmaps 320 = some mkvs)
    (hj : j < sz.Skv) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mkvs.base + (j : ℤ) * 4) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr ⟨⟨⟨j, hj⟩, ⟨0, by omega⟩, ⟨⟩⟩, ?_⟩⟩
  change ((mkvs.base : ℤ) + (j : ℤ) * 4, Width.w32) ∈
    cellsRead binding params L M₀
      ((Layout.Expr.var "tensor_map_kv").get
          ((j : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (1 : Layout.Expr) + (0 : Layout.Expr)) *
        (Layout.Expr.var "tensor_map_kv_scales").get (j : Layout.Expr))
  simp only [cellsRead, List.mem_append]
  right
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, hmkvs]
  simp only [List.mem_append, Option.toList, List.mem_singleton, Prod.mk.injEq, and_true]
  right; trivial

private theorem tyCode_eq_b32 {τ : Ty} (h : tyCode τ = tyCode B32) : τ = B32 := by
  cases τ with
  | bits w => cases w <;> simp [tyCode, B32] at h; rfl
  | _ => simp [tyCode, B32] at h

/-! ## 4. Math-Warp `SafeStmtExt` Soundness (`tid < 512`, Arbitrary `AR`) -/

private theorem math_warp_safe_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {AR : Addr → Width → Prop}
    (st : Stmt)
    (hb32 : ∀ p ∈ adList, p.1 = B32)
    (had : ∀ p ∈ stmtAsyncDsts st, p ∈ adList)
    (hchk : extractMathFp
      (fpExecStmtExt adList hintsMath [(tidGt511, false)] roHintsMath shflSitesMath .empty [] 0 st) =
      some expectedMathFp)
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSq_lt31 : sz₀.Sq < 2 ^ 31)
    (hSkv_lt31 : sz₀.Skv < 2 ^ 31)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hKsCells : ∀ r : Fin sz₀.Sq, ∃ v, M₀.rd (pBase L 16 + r.val * 4) = some ⟨.w32, v⟩)
    (hKeCells : ∀ r : Fin sz₀.Sq, ∃ v, M₀.rd (pBase L 24 + r.val * 4) = some ⟨.w32, v⟩)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : tid.val < 512) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
      1 (fun φ => shflSitesMath[φ]?.getD 0)
      (fun _ v => v.bits? .w32 = some ((tid.val / 32 % 16 : Nat) : ℤ) ∧ v.Fits .w32)
      (fun φ _ => φ = 0) st (fun φ _ => 1 ≤ φ) := by
  have hntid : L.ntid = some ⟨640, 1, 1⟩ := hSp.1
  have hcluster : L.cluster = ⟨1, 1, 1⟩ := hSp.2.1
  have hcx_lt : c.val < 132 := by
    have hlt := c.isLt
    simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mul_one] at hlt
    exact hlt
  have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
  have hcta_param : (L.cta c.val).param = L.param := by simp [Launch.cta, hcsz]
  have hcta_sreg_tidX : (L.cta c.val).sreg tid.val .tidX = some tid.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster,
      Dim3.size, hntid, Nat.mod_eq_of_lt tid.isLt]
  have hcta_sreg_ctaidX : (L.cta c.val).sreg tid.val .ctaidX = some c.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.rankOf, Launch.clustered, hcluster,
      Dim3.size, Dim3.pos, hntid, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mod_eq_of_lt hcx_lt]
  have hcta_sreg_laneid : (L.cta c.val).sreg tid.val .laneid = some (tid.val % 32) := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster,
      Dim3.size, hntid]
  let env : Var → Option ℤ := fun
    | .sreg .tidX   => some (tid.val : ℤ)
    | .sreg .ctaidX => some (c.val : ℤ)
    | .sreg .laneid => some ((tid.val % 32 : ℕ) : ℤ)
    | .param 0  .w32 => some (sz₀.Sq : ℤ)
    | .param 4  .w32 => some (sz₀.Skv : ℤ)
    | .param 8  .w32 => some (pU32 L 8 : ℤ)
    | .param 16 .w64 => some (pBase L 16 : ℤ)
    | .param 24 .w64 => some (pBase L 24 : ℤ)
    | .param 32 .w64 => some (pBase L 32 : ℤ)
    | _ => none
  have henv_ok : FpEnvOk (L.cta c.val) tid.val env := {
    noInit := fun _ _ => rfl
    sreg32 := fun sr _ v hv z hz => by
      cases sr <;> simp [env] at hz
      · subst hz; rw [hcta_sreg_tidX, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by omega⟩
      · subst hz; rw [hcta_sreg_ctaidX, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by omega⟩
      · subst hz; rw [hcta_sreg_laneid, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by omega⟩
    sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env] at hz <;> cases hw
    param := fun off w v hv z hz => by
      rw [hcta_param] at hv
      by_cases h0 : off = 0 ∧ w = .w32
      · obtain ⟨rfl, rfl⟩ := h0; simp only [env, Option.some.injEq] at hz; subst hz
        rw [F₀.hload_0, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by simp [Val.Fits, Width.bits]; omega⟩
      · by_cases h4 : off = 4 ∧ w = .w32
        · obtain ⟨rfl, rfl⟩ := h4; simp only [env, Option.some.injEq] at hz; subst hz
          rw [F₀.hload_4, Option.some.injEq] at hv; subst hv
          exact ⟨rfl, by simp [Val.Fits, Width.bits]; omega⟩
        · by_cases h8 : off = 8 ∧ w = .w32
          · obtain ⟨rfl, rfl⟩ := h8; simp only [env, Option.some.injEq] at hz; subst hz
            rw [F₀.hload_8, Option.some.injEq] at hv; subst hv
            exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact F₀.hStr_lt⟩
          · by_cases h16 : off = 16 ∧ w = .w64
            · obtain ⟨rfl, rfl⟩ := h16; simp only [env, Option.some.injEq] at hz; subst hz
              rw [F₀.hload_16, Option.some.injEq] at hv; subst hv
              exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact F₀.hb16_lt⟩
            · by_cases h24 : off = 24 ∧ w = .w64
              · obtain ⟨rfl, rfl⟩ := h24; simp only [env, Option.some.injEq] at hz; subst hz
                rw [F₀.hload_24, Option.some.injEq] at hv; subst hv
                exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact F₀.hb24_lt⟩
              · by_cases h32 : off = 32 ∧ w = .w64
                · obtain ⟨rfl, rfl⟩ := h32; simp only [env, Option.some.injEq] at hz; subst hz
                  rw [F₀.hload_32, Option.some.injEq] at hv; subst hv
                  exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact F₀.hb32_lt⟩
                · exfalso; dsimp only [env] at hz; split at hz <;> simp_all
  }
  cases hfp : fpExecStmtExt adList hintsMath [(tidGt511, false)] roHintsMath shflSitesMath .empty [] 0 st with
  | none => rw [hfp] at hchk; cases hchk
  | some out =>
    rw [hfp] at hchk
    unfold extractMathFp at hchk
    dsimp only at hchk
    cases hsh : out.shfls with
    | nil => rw [hsh] at hchk; simp at hchk
    | cons sh shRest =>
      cases shRest with
      | cons _ _ => rw [hsh] at hchk; simp at hchk
      | nil =>
        cases hlp : out.loops with
        | nil => rw [hsh, hlp] at hchk; simp at hchk
        | cons l2 l2Rest =>
          cases l2Rest with
          | cons _ _ => rw [hsh, hlp] at hchk; simp at hchk
          | nil =>
            cases l2 with
            | mkPost _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hsh, hlp] at hchk; simp at hchk
            | mk s2 iv2 ev2 pc2 er2 inv2 br2 cond2 ex2 ops2 ros2 subs2 =>
              cases subs2 with
              | nil => rw [hsh, hlp] at hchk; simp at hchk
              | cons l3 l3Rest =>
                cases l3Rest with
                | cons _ _ => rw [hsh, hlp] at hchk; simp at hchk
                | nil =>
                  cases l3 with
                  | mkPost _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hsh, hlp] at hchk; simp at hchk
                  | mk s3 iv3 ev3 pc3 er3 inv3 br3 cond3 ex3 ops3 ros3 subs3 =>
                    rw [hsh, hlp] at hchk; dsimp only at hchk
                    injection hchk with hchk
                    have hexOut : out.exited = true := congrArg ExtractedMathFp.exited hchk
                    have htopOps : out.ops = [] := List.isEmpty_iff.mp (congrArg ExtractedMathFp.topOpsNil hchk)
                    have htopRo  : out.roLoads = [] := List.isEmpty_iff.mp (congrArg ExtractedMathFp.topRoNil hchk)
                    have hshSite : sh.site = 404 := congrArg ExtractedMathFp.shflSite hchk
                    have hshPh   : sh.phase = 0 := congrArg ExtractedMathFp.shflPhase hchk
                    have hshSrc  : sh.src = tWarpId := congrArg ExtractedMathFp.shflSrc hchk
                    have hiv2    : iv2 = 2 := congrArg ExtractedMathFp.l422Iv hchk
                    have hev2    : ev2 = [10, 11, 12, 13] := congrArg ExtractedMathFp.l422Ev hchk
                    have hpc2    : pc2[0]? = some (.app1 .pnot tCtaGeQBlocks) := congrArg ExtractedMathFp.l422Pc0 hchk
                    have her2    : er2.get B32 1949 = .var (.sreg .ctaidX) := congrArg ExtractedMathFp.l422Entry hchk
                    have hinv2   : inv2 = [((tyCode B32, 1949), qBlk)] := congrArg ExtractedMathFp.l422InvM hchk
                    have hbr2    : br2.get B32 1949 = tQBlkNext := congrArg ExtractedMathFp.l422Body hchk
                    have hcond2  : cond2 = .app2 (.setp .lt { basic := .u, width := .w32 }) tQBlkNext tNumQBlocks :=
                      congrArg ExtractedMathFp.l422Cond hchk
                    have hops2   : ops2 = [] := List.isEmpty_iff.mp (congrArg ExtractedMathFp.l422OpsNil hchk)
                    have hros2   : ros2.map projectRo = expectedMathRos := congrArg ExtractedMathFp.l422Ros hchk
                    have hiv3    : iv3 = 3 := congrArg ExtractedMathFp.l569Iv hchk
                    have hev3    : ev3 = [] := congrArg ExtractedMathFp.l569Ev hchk
                    have hpc3    : pc3[0]? = some (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 }) tNumKvBlocks (.const 0))) :=
                      congrArg ExtractedMathFp.l569Pc0 hchk
                    have her3    : er3.get B32 1950 = .const 0 := congrArg ExtractedMathFp.l569Entry hchk
                    have hinv3   : inv3 = [((tyCode B32, 1950), .var (.iter 3))] := congrArg ExtractedMathFp.l569InvM hchk
                    have hbr3    : br3.get B32 1950 = .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 3)) (.const 1) :=
                      congrArg ExtractedMathFp.l569Body hchk
                    have hcond3  : cond3 = .app2 (.setp .ne { basic := .s, width := .w32 })
                      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 3)) (.const 1)) tNumKvBlocks :=
                      congrArg ExtractedMathFp.l569Cond hchk
                    have hros3   : ros3 = [] := List.isEmpty_iff.mp (congrArg ExtractedMathFp.l569RoNil hchk)
                    have hsubs3  : subs3 = [] := List.isEmpty_iff.mp (congrArg ExtractedMathFp.l569SubNil hchk)
                    have hst3    : ops3.mapM projectStore = some expectedMathStores :=
                      congrArg ExtractedMathFp.l569Stores hchk
                    -- Shared evaluation of `tNumQBlocks` under any env agreeing on `param 0`
                    have eval_numQBlocks : ∀ (e : Var → Option ℤ),
                        e (.param 0 .w32) = some (sz₀.Sq : ℤ) →
                        tNumQBlocks.eval e = some (((sz₀.Sq + 1) / 2 : ℕ) : ℤ) := by
                      intro e hp0
                      have hadd : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 1)).eval e =
                          some ((sz₀.Sq + 1 : ℕ) : ℤ) := by
                        rw [eval_add32 (a := .var (.param 0 .w32)) (b := .const 1) (va := (sz₀.Sq : ℤ)) (vb := 1) hp0 rfl]
                        apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                      exact eval_shr_u32 (kc := 1) (k := 1) rfl (by decide) (by omega) hadd
                    -- Shared evaluation of `tWarpId`
                    have eval_warpId : ∀ (e : Var → Option ℤ),
                        e (.sreg .tidX) = some (tid.val : ℤ) →
                        tWarpId.eval e = some ((tid.val / 32 : ℕ) : ℤ) := by
                      intro e htx
                      have hand := eval_and_b32 (a := .var (.sreg .tidX)) (b := .const 480)
                        (va := tid.val) (vb := 480) (by omega) (by decide) htx rfl
                      have hshr := eval_shr_u32 (kc := 5) (k := 5) rfl (by decide) (lt_of_le_of_lt Nat.and_le_left (by omega)) hand
                      simpa [tWarpId, nat_and_480_div32 tid.val htid512] using hshr
                    -- Soundness call to `fpExecStmtExt_sound`
                    have hsafe := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputBufferCellOf L M₀) (AR := AR)
                      (sp := fun _ v => v.bits? .w32 = some ((tid.val / 32 % 16 : Nat) : ℤ) ∧ v.Fits .w32)
                      hb32 st henv_ok
                      (by
                        intro p hp; simp only [List.mem_singleton] at hp; subst hp
                        have := eval_setp_u32 (c := .gt) (env := env) (a := .var (.sreg .tidX)) (b := .const 511) rfl rfl
                        simpa [tidGt511, Cmp.eval, show ¬ ((tid.val : ℤ) > 511) by omega] using this)
                      (FpTree.disjoint_empty adList) had hfp
                      (by rw [htopOps]; intro _ h; cases h)
                      (by rw [htopRo]; intro _ h; cases h)
                      (by
                        rw [hsh]; intro sh' hmem; rw [List.mem_singleton] at hmem; subst hmem
                        have hw_mod : tid.val / 32 % 16 = tid.val / 32 := Nat.mod_eq_of_lt (by omega)
                        exact SymShflVC.valid_of_eval_eq (z := (tid.val / 32 : ℕ))
                          (fun _ => by rw [hshSrc]; exact eval_warpId env rfl)
                          (fun v => by rw [hw_mod]))
                      (by
                        rw [hlp]; intro vc hmem; rw [List.mem_singleton] at hmem; subst hmem
                        subst hiv2; subst hev2; subst hinv2; subst hcond2; subst hops2
                        unfold SymLoopVCExt.Valid
                        intro hpc2_holds
                        have hpc2_0 : (SymTerm.app1 .pnot tCtaGeQBlocks).eval env ≠ some 0 :=
                          hpc2_holds _ (List.mem_of_getElem? hpc2)
                        have hcx_lt_qb : c.val < (sz₀.Sq + 1) / 2 := by
                          have hsetp := eval_setp_u32 (c := .ge) (env := env)
                            (a := .var (.sreg .ctaidX)) (b := tNumQBlocks) rfl (eval_numQBlocks env rfl)
                          have hnot := eval_pnot_setp_elim hpc2_0 hsetp
                          simp [Cmp.eval] at hnot; omega
                        have hSq_pos : 0 < sz₀.Sq := by omega
                        -- Outer loop invariant: `c.val + k * 132 < (sz₀.Sq + 1) / 2`
                        refine ⟨fun k => c.val + k * 132 < (sz₀.Sq + 1) / 2, by simpa using hcx_lt_qb, ?_, ?_⟩
                        · -- Initial register check for `(B32, 1949)`
                          intro τ idx tInv hlk z hz
                          simp only [List.lookup] at hlk
                          split at hlk
                          · rename_i hkey
                            simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                            injection hlk with htInv; subst htInv
                            have hτ : τ = B32 := tyCode_eq_b32 hkey.1
                            subst hτ; have hidx : idx = 1949 := hkey.2; subst hidx
                            rw [her2]
                            have hq0 : qBlk.eval (updEnv env (.iter 2) (some 0)) = some (c.val : ℤ) := by
                              have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 2)) (.const 132)).eval
                                  (updEnv env (.iter 2) (some 0)) = some 0 := by
                                rw [eval_mulLo32 (a := .var (.iter 2)) (b := .const 132) (va := 0) (vb := 132)
                                  (by simp [SymTerm.eval, updEnv]) rfl]; rfl
                              rw [qBlk, eval_add32 (a := .var (.sreg .ctaidX)) (va := (c.val : ℤ)) (vb := 0)
                                (by simp [SymTerm.eval, updEnv, env]) hmul]
                              congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
                            rw [hq0] at hz; exact hz
                          · cases hlk
                        · -- Inductive step of outer loop `L422` at iteration `k`
                          intro k hk
                          set qBlkVal : Nat := c.val + k * 132
                          have hqBlk_lt : qBlkVal < (sz₀.Sq + 1) / 2 := hk
                          have hr0_lt : 2 * qBlkVal < sz₀.Sq := by omega
                          set r0 : Fin sz₀.Sq := ⟨2 * qBlkVal, hr0_lt⟩
                          set r1Nat : Nat := min (2 * qBlkVal + 1) (sz₀.Sq - 1)
                          have hr1_lt : r1Nat < sz₀.Sq := by omega
                          set r1 : Fin sz₀.Sq := ⟨r1Nat, hr1_lt⟩
                          set ks0 : Nat := i₀.cu_seq_len_k_start r0
                          set ke0 : Nat := i₀.cu_seq_len_k_end r0
                          set ks1 : Nat := i₀.cu_seq_len_k_start r1
                          set ke1 : Nat := i₀.cu_seq_len_k_end r1
                          have hval0 := F₀.hValid r0
                          have hval1 := F₀.hValid r1
                          simp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at] at hval0 hval1
                          have hks0_le_ke0 : ks0 ≤ ke0 := hval0.1
                          have hke0_le_Skv : ke0 ≤ sz₀.Skv := hval0.2.1
                          have hdiff0_le_L : ke0 - ks0 ≤ sz₀.L := hval0.2.2
                          have hks1_le_ke1 : ks1 ≤ ke1 := hval1.1
                          have hke1_le_Skv : ke1 ≤ sz₀.Skv := hval1.2.1
                          have hdiff1_le_L : ke1 - ks1 ≤ sz₀.L := hval1.2.2
                          let envK : Var → Option ℤ := fun v =>
                            if v = .iter 2 then some (k : ℤ)
                            else if v = .iter 10 then some (ks0 : ℤ)
                            else if v = .iter 11 then some (ke0 : ℤ)
                            else if v = .iter 12 then some (ks1 : ℤ)
                            else if v = .iter 13 then some (ke1 : ℤ)
                            else env v
                          have hqBlk_ev : qBlk.eval envK = some (qBlkVal : ℤ) := by
                            have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 2)) (.const 132)).eval envK =
                                some ((k * 132 : ℕ) : ℤ) := by
                              rw [eval_mulLo32 (a := .var (.iter 2)) (b := .const 132) (va := (k : ℤ)) (vb := 132)
                                (by simp [SymTerm.eval, envK]) rfl]
                              congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                            rw [qBlk, eval_add32 (a := .var (.sreg .ctaidX)) (va := (c.val : ℤ)) (vb := ((k * 132 : ℕ) : ℤ))
                              (by simp [SymTerm.eval, envK, env]) hmul]
                            congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                          have hRow0_ev : tRow0.eval envK = some ((2 * qBlkVal : ℕ) : ℤ) := by
                            rw [tRow0, eval_shl32 (kc := 1) (k := 1) rfl (by decide) hqBlk_ev]
                            apply congrArg some; push_cast; rw [show (qBlkVal : ℤ) * 2 = 2 * (qBlkVal : ℤ) by ring]
                            exact Int.emod_eq_of_lt (by omega) (by omega)
                          have hRow1_ev : tRow1.eval envK = some ((2 * qBlkVal + 1 : ℕ) : ℤ) := by
                            rw [tRow1, eval_or_b32 (b := .const 1) (va := 2 * qBlkVal) (vb := 1) (by omega) (by decide) hRow0_ev rfl,
                              nat_or_1_even]
                          have hSqM1_ev : tSqMinus1.eval envK = some ((sz₀.Sq - 1 : ℕ) : ℤ) := by
                            rw [tSqMinus1, eval_add32 (a := .var (.param 0 .w32)) (b := .const 4294967295)
                              (va := (sz₀.Sq : ℤ)) (vb := 4294967295) (by simp [SymTerm.eval, envK, env]) rfl]
                            apply congrArg some
                            have h1 : (sz₀.Sq : ℤ) + 4294967295 = 2 ^ 32 + ((sz₀.Sq - 1 : ℕ) : ℤ) := by omega
                            rw [h1, Int.add_emod_left]
                            exact Int.emod_eq_of_lt (by omega) (by omega)
                          -- Helper to discharge a read-only `ks` or `ke` load
                          have hro_ks : ∀ {tRow : SymTerm} {rRow : Nat} {rFin : Fin sz₀.Sq} {vid : Nat}
                              (hrow_ev : tRow.eval envK = some (rRow : ℤ)) (hrow_lt : rRow < 2 ^ 32)
                              (hmin_eq : min rRow (sz₀.Sq - 1) = rFin.val)
                              (hvid_ev : envK (.iter vid) = some (i₀.cu_seq_len_k_start rFin : ℤ))
                              (hvid_lt : i₀.cu_seq_len_k_start rFin < 2 ^ 32),
                              ∀ (ro : SymRoLoad),
                                projectRo ro = (tRoAddr 16 tRow, { basic := .u, width := .w32 }, .w32, [vid]) →
                                ro.Valid envK M₀ (OutputBufferCellOf L M₀) := by
                            intro tRow rRow rFin vid hrow_ev hrow_lt hmin_eq hvid_ev hvid_lt ro hproj
                            rcases ro with ⟨_, _, addr, lt, dw, vids⟩
                            dsimp only [projectRo] at hproj
                            simp only [Prod.mk.injEq] at hproj
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := hproj
                            intro _
                            have ⟨hbound, hload⟩ := F₀.hks rFin
                            have hmin_ev := eval_min_u32 hrow_lt (by omega) hrow_ev hSqM1_ev
                            rw [hmin_eq] at hmin_ev
                            have hmul_ev := eval_mulWide_u32 hmin_ev (b := .const 4) rfl
                            have hadd_ev := eval_add64 (bas := .s) (env := envK)
                              (a := .var (.param 16 .w64)) (va := (pBase L 16 : ℤ))
                              (by simp [SymTerm.eval, envK, env]) hmul_ev
                            rw [emod_add_r] at hadd_ev
                            have haddr_ev : (tRoAddr 16 tRow).eval envK = some ((pBase L 16 + rFin.val * 4 : ℕ) : ℤ) := by
                              rw [tRoAddr, hadd_ev]; congr 1
                              push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                            refine ⟨pBase L 16 + rFin.val * 4, haddr_ev, fun idx vid' hget => ?_⟩
                            cases idx with
                            | succ _ => simp at hget
                            | zero =>
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                              simp only [Nat.zero_mul, Nat.add_zero]
                              obtain ⟨v0, hv0⟩ := hKsCells rFin
                              have hv0_eq : v0 = .int (i₀.cu_seq_len_k_start rFin : ℤ) := by
                                have hld' : M₀.load (pBase L 16 + rFin.val * 4) .w32 = some v0 := by
                                  simp [MemRead.load, MemRead.cellAt?, MemRead.rd, hv0]
                                rw [hld'] at hload; exact Option.some.inj hload
                              subst hv0_eq
                              refine ⟨fun b wb hob => outputBufferCell_disjoint_ks hSp hpre₀ F₀ rFin hob,
                                fun base d lo hi => hNoStraddle _ base d lo hi,
                                .int (i₀.cu_seq_len_k_start rFin : ℤ), .int (i₀.cu_seq_len_k_start rFin : ℤ),
                                hv0, rfl, ?_⟩
                              intro z hz
                              simp only [SymTerm.eval, hvid_ev, Option.some.injEq] at hz; subst hz
                              exact ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                                  (show ((i₀.cu_seq_len_k_start rFin : ℕ) : ℤ) < 2 ^ 32 by exact_mod_cast hvid_lt)],
                                by simp [Val.Fits, Width.bits]; exact hvid_lt⟩
                          have hro_ke : ∀ {tRow : SymTerm} {rRow : Nat} {rFin : Fin sz₀.Sq} {vid : Nat}
                              (hrow_ev : tRow.eval envK = some (rRow : ℤ)) (hrow_lt : rRow < 2 ^ 32)
                              (hmin_eq : min rRow (sz₀.Sq - 1) = rFin.val)
                              (hvid_ev : envK (.iter vid) = some (i₀.cu_seq_len_k_end rFin : ℤ))
                              (hvid_lt : i₀.cu_seq_len_k_end rFin < 2 ^ 32),
                              ∀ (ro : SymRoLoad),
                                projectRo ro = (tRoAddr 24 tRow, { basic := .u, width := .w32 }, .w32, [vid]) →
                                ro.Valid envK M₀ (OutputBufferCellOf L M₀) := by
                            intro tRow rRow rFin vid hrow_ev hrow_lt hmin_eq hvid_ev hvid_lt ro hproj
                            rcases ro with ⟨_, _, addr, lt, dw, vids⟩
                            dsimp only [projectRo] at hproj
                            simp only [Prod.mk.injEq] at hproj
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := hproj
                            intro _
                            have ⟨hbound, hload⟩ := F₀.hke rFin
                            have hmin_ev := eval_min_u32 hrow_lt (by omega) hrow_ev hSqM1_ev
                            rw [hmin_eq] at hmin_ev
                            have hmul_ev := eval_mulWide_u32 hmin_ev (b := .const 4) rfl
                            have hadd_ev := eval_add64 (bas := .s) (env := envK)
                              (a := .var (.param 24 .w64)) (va := (pBase L 24 : ℤ))
                              (by simp [SymTerm.eval, envK, env]) hmul_ev
                            rw [emod_add_r] at hadd_ev
                            have haddr_ev : (tRoAddr 24 tRow).eval envK = some ((pBase L 24 + rFin.val * 4 : ℕ) : ℤ) := by
                              rw [tRoAddr, hadd_ev]; congr 1
                              push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                            refine ⟨pBase L 24 + rFin.val * 4, haddr_ev, fun idx vid' hget => ?_⟩
                            cases idx with
                            | succ _ => simp at hget
                            | zero =>
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                              simp only [Nat.zero_mul, Nat.add_zero]
                              obtain ⟨v0, hv0⟩ := hKeCells rFin
                              have hv0_eq : v0 = .int (i₀.cu_seq_len_k_end rFin : ℤ) := by
                                have hld' : M₀.load (pBase L 24 + rFin.val * 4) .w32 = some v0 := by
                                  simp [MemRead.load, MemRead.cellAt?, MemRead.rd, hv0]
                                rw [hld'] at hload; exact Option.some.inj hload
                              subst hv0_eq
                              refine ⟨fun b wb hob => outputBufferCell_disjoint_ke hSp hpre₀ F₀ rFin hob,
                                fun base d lo hi => hNoStraddle _ base d lo hi,
                                .int (i₀.cu_seq_len_k_end rFin : ℤ), .int (i₀.cu_seq_len_k_end rFin : ℤ),
                                hv0, rfl, ?_⟩
                              intro z hz
                              simp only [SymTerm.eval, hvid_ev, Option.some.injEq] at hz; subst hz
                              exact ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                                  (show ((i₀.cu_seq_len_k_end rFin : ℕ) : ℤ) < 2 ^ 32 by exact_mod_cast hvid_lt)],
                                by simp [Val.Fits, Width.bits]; exact hvid_lt⟩
                          refine ⟨envK,
                            fun v hv => by
                              have h2  : v ≠ .iter 2  := hv 2  (by decide)
                              have h10 : v ≠ .iter 10 := hv 10 (by decide)
                              have h11 : v ≠ .iter 11 := hv 11 (by decide)
                              have h12 : v ≠ .iter 12 := hv 12 (by decide)
                              have h13 : v ≠ .iter 13 := hv 13 (by decide)
                              simp [envK, h2, h10, h11, h12, h13],
                            by simp [envK],
                            (fun _ h => (List.not_mem_nil h).elim),
                            ?_, ?_, ?_⟩
                          · -- 4 read-only loads (`sites 428, 431, 437, 441`)
                            intro ro hro_mem
                            have hpm : projectRo ro ∈ expectedMathRos := hros2 ▸ List.mem_map_of_mem hro_mem
                            simp only [expectedMathRos, List.mem_cons, List.not_mem_nil, or_false] at hpm
                            rcases hpm with h | h | h | h
                            · exact hro_ks (rFin := r0) hRow0_ev (by omega)
                                (show min (2 * qBlkVal) (sz₀.Sq - 1) = 2 * qBlkVal by omega)
                                (by simp [envK, ks0]) (by change ks0 < 2 ^ 32; omega) ro h
                            · exact hro_ke (rFin := r0) hRow0_ev (by omega)
                                (show min (2 * qBlkVal) (sz₀.Sq - 1) = 2 * qBlkVal by omega)
                                (by simp [envK, ke0]) (by change ke0 < 2 ^ 32; omega) ro h
                            · exact hro_ks (rFin := r1) hRow1_ev (by omega) rfl
                                (by simp [envK, ks1]) (by change ks1 < 2 ^ 32; omega) ro h
                            · exact hro_ke (rFin := r1) hRow1_ev (by omega) rfl
                                (by simp [envK, ke1]) (by change ke1 < 2 ^ 32; omega) ro h
                          · -- Subloop `L569` (inner KV-block loop with 4 `memStore`s)
                            intro sl hsl_mem
                            rw [List.mem_singleton] at hsl_mem; subst hsl_mem
                            subst hiv3; subst hev3; subst hinv3; subst hcond3; subst hros3; subst hsubs3
                            unfold SymLoopVCExt.Valid
                            intro hpc3_holds
                            -- Evaluate `tKvStart`, `tMaxEnd`, `tNumKvBlocks` under any env agreeing on `iter 10..13, param 4`
                            set kvStart : Nat := min ks0 ks1 / 4 * 4
                            set maxEnd  : Nat := max ke0 ke1
                            set numKvBlocks : Nat := (255 + maxEnd - kvStart) / 256
                            have hkvStart_le : kvStart ≤ maxEnd := by omega
                            have hmaxEnd_lt  : maxEnd < 2 ^ 31 := by omega
                            have hkvStart_ev : ∀ (e : Var → Option ℤ),
                                e (.iter 10) = some (ks0 : ℤ) → e (.iter 12) = some (ks1 : ℤ) →
                                e (.param 4 .w32) = some (sz₀.Skv : ℤ) →
                                tKvStart.eval e = some (kvStart : ℤ) := by
                              intro e h10 h12 hp4
                              have hm1 := eval_min_u32 (a := .var (.iter 10)) (b := .var (.param 4 .w32))
                                (va := ks0) (vb := sz₀.Skv) (by omega) (by omega) h10 hp4
                              rw [Nat.min_eq_left (by omega : ks0 ≤ sz₀.Skv)] at hm1
                              have hm2 := eval_min_u32 (b := .var (.iter 12))
                                (va := ks0) (vb := ks1) (by omega) (by omega) hm1 h12
                              have hand := eval_and_b32 (b := .const 4294967292)
                                (va := min ks0 ks1) (vb := 4294967292) (by omega) (by decide) hm2 rfl
                              rw [nat_and_4294967292 (min ks0 ks1) (by omega)] at hand
                              exact hand
                            have hmaxEnd_ev : ∀ (e : Var → Option ℤ),
                                e (.iter 11) = some (ke0 : ℤ) → e (.iter 13) = some (ke1 : ℤ) →
                                e (.param 4 .w32) = some (sz₀.Skv : ℤ) →
                                tMaxEnd.eval e = some (maxEnd : ℤ) := by
                              intro e h11 h13 hp4
                              have hm1 := eval_min_u32 (a := .var (.iter 11)) (b := .var (.param 4 .w32))
                                (va := ke0) (vb := sz₀.Skv) (by omega) (by omega) h11 hp4
                              rw [Nat.min_eq_left hke0_le_Skv] at hm1
                              have hm2 := eval_min_u32 (a := .var (.iter 13)) (b := .var (.param 4 .w32))
                                (va := ke1) (vb := sz₀.Skv) (by omega) (by omega) h13 hp4
                              rw [Nat.min_eq_left hke1_le_Skv] at hm2
                              exact eval_max_u32 (by omega) (by omega) hm1 hm2
                            have hnumKv_ev : ∀ (e : Var → Option ℤ),
                                e (.iter 10) = some (ks0 : ℤ) → e (.iter 11) = some (ke0 : ℤ) →
                                e (.iter 12) = some (ks1 : ℤ) → e (.iter 13) = some (ke1 : ℤ) →
                                e (.param 4 .w32) = some (sz₀.Skv : ℤ) →
                                tNumKvBlocks.eval e = some (numKvBlocks : ℤ) := by
                              intro e h10 h11 h12 h13 hp4
                              have hsub := eval_sub32 (bas := .s) (env := e) (a := .const 255) rfl (hkvStart_ev e h10 h12 hp4)
                              have hadd := eval_add32 (bas := .s) hsub (hmaxEnd_ev e h11 h13 hp4)
                              rw [emod_add_l] at hadd
                              have hadd' : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
                                  (.app2 (.ibin .sub ⟨.s, .w32⟩) (.const 255) tKvStart) tMaxEnd).eval e =
                                  some ((255 + maxEnd - kvStart : ℕ) : ℤ) := by
                                rw [hadd]; congr 1
                                rw [show (255 : ℤ) - (kvStart : ℤ) + (maxEnd : ℤ) = ((255 + maxEnd - kvStart : ℕ) : ℤ) by omega]
                                exact Int.emod_eq_of_lt (by omega) (by omega)
                              exact eval_shr_u32 (kc := 8) (k := 8) rfl (by decide) (by omega) hadd'
                            have hpc3_0 := hpc3_holds _ (List.mem_of_getElem? hpc3)
                            have hnumKv_pos : 0 < numKvBlocks := by
                              have hsetp := eval_setp_s32 (c := .eq) (b := .const 0) (va := numKvBlocks) (vb := 0)
                                (by omega) (by decide)
                                (hnumKv_ev envK (by simp [envK]) (by simp [envK]) (by simp [envK]) (by simp [envK]) (by simp [envK, env]))
                                rfl
                              have hne := eval_pnot_setp_elim hpc3_0 hsetp
                              simp [Cmp.eval] at hne; omega
                            -- Inner loop invariant: `j < numKvBlocks`
                            refine ⟨fun j => j < numKvBlocks, hnumKv_pos, ?_, ?_⟩
                            · -- Initial register check for `(B32, 1950)`
                              intro τ idx tInv hlk z hz
                              simp only [List.lookup] at hlk
                              split at hlk
                              · rename_i hkey
                                simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                                injection hlk with htInv; subst htInv
                                have hτ : τ = B32 := tyCode_eq_b32 hkey.1
                                subst hτ; have hidx : idx = 1950 := hkey.2; subst hidx
                                rw [her3]; simp [SymTerm.eval, updEnv] at hz ⊢; exact hz
                              · cases hlk
                            · -- Inner loop body at iteration `j < numKvBlocks`
                              intro j hj
                              let envJ : Var → Option ℤ := updEnv envK (.iter 3) (some (j : ℤ))
                              have hj_kv : kvStart + j * 256 < maxEnd := by omega
                              have hev_base32 : tColBase32.eval envJ =
                                  some ((kvStart + tid.val / 32 * 16 + j * 256 : ℕ) : ℤ) := by
                                have hkvs := hkvStart_ev envJ (by simp [envJ, updEnv, envK])
                                  (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK, env])
                                have hw := eval_warpId envJ (by simp [envJ, updEnv, envK, env])
                                have hw16 : (SymTerm.app2 (.shl ⟨.b, .w32⟩) tWarpId (.const 4)).eval envJ =
                                    some ((tid.val / 32 * 16 : ℕ) : ℤ) := by
                                  rw [eval_shl32 (kc := 4) (k := 4) rfl (by decide) hw]
                                  apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                have hj256 : (SymTerm.app2 (.shl ⟨.b, .w32⟩) (.var (.iter 3)) (.const 8)).eval envJ =
                                    some ((j * 256 : ℕ) : ℤ) := by
                                  rw [eval_shl32 (a := .var (.iter 3)) (va := (j : ℤ)) (kc := 8) (k := 8) rfl (by decide)
                                    (by simp [SymTerm.eval, envJ, updEnv])]
                                  apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                have ha1 : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tKvStart
                                    (.app2 (.shl ⟨.b, .w32⟩) tWarpId (.const 4))).eval envJ =
                                    some ((kvStart + tid.val / 32 * 16 : ℕ) : ℤ) := by
                                  rw [eval_add32 hkvs hw16]
                                  apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                rw [tColBase32, eval_add32 ha1 hj256]
                                apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                              have hev_lane4 : tLaneDiv4.eval envJ = some ((tid.val % 32 / 4 : ℕ) : ℤ) :=
                                eval_shr_u32 (a := .var (.sreg .laneid)) (va := tid.val % 32) (kc := 2) (k := 2) rfl (by decide) (by omega)
                                  (by simp [SymTerm.eval, envJ, updEnv, envK, env])
                              set col0 : Nat := kvStart + tid.val / 32 * 16 + j * 256 + tid.val % 32 / 4
                              have hcol0_lt : col0 + 8 < 2 ^ 32 := by omega
                              have hev_col0 : tCol0.eval envJ = some (col0 : ℤ) := by
                                rw [tCol0, eval_add32 hev_base32 hev_lane4]
                                apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                              have hev_col8 : tCol8.eval envJ = some ((col0 + 8 : ℕ) : ℤ) := by
                                rw [tCol8, eval_add32 (b := .const 8) hev_col0 rfl]
                                apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                              -- Modular evaluation of `tStoreAddrBase tRow ksVar` (works even if `col0 < ks`, for `+ 32`!)
                              have hev_addrBase : ∀ {tRow : SymTerm} {rowVal ksVar ksVal : Nat},
                                  tRow.eval envJ = some (rowVal : ℤ) →
                                  envJ (.iter ksVar) = some (ksVal : ℤ) →
                                  ksVal < 2 ^ 32 →
                                  (tStoreAddrBase tRow ksVar).eval envJ =
                                    some (((pBase L 32 : ℤ) +
                                      ((col0 : ℤ) + (rowVal : ℤ) * (pU32 L 8 : ℤ) - (ksVal : ℤ)) * 4) % 2 ^ 64) := by
                                intro tRow rowVal ksVar ksVal hrow_ev hks_ev hks_lt
                                have hc1 := eval_cvt_u32_u64 (va := kvStart + tid.val / 32 * 16 + j * 256) (by omega) hev_base32
                                have hc2 := eval_cvt_u32_u64 (va := tid.val % 32 / 4) (by omega) hev_lane4
                                have ha1 := eval_add64 (bas := .s) hc1 hc2
                                have hmw := eval_mulWide_u32 hrow_ev (b := .var (.param 8 .w32)) (vb := pU32 L 8)
                                  (by simp [SymTerm.eval, envJ, updEnv, envK, env])
                                have ha2 := eval_add64 (bas := .s) ha1 hmw
                                rw [emod_add_l, emod_add_r] at ha2
                                have hcks := eval_cvt_u32_u64 (env := envJ) (a := .var (.iter ksVar)) hks_lt hks_ev
                                have hsub := eval_sub64 (bas := .s) ha2 hcks
                                rw [emod_sub_l] at hsub
                                have hsh := eval_shl64 (bas := .b) (kc := 2) (k := 2) rfl (by decide) hsub
                                rw [emod_mul_l] at hsh
                                have htot := eval_add64 (bas := .s) (a := .var (.param 32 .w64)) (va := (pBase L 32 : ℤ))
                                  (by simp [SymTerm.eval, envJ, updEnv, envK, env]) hsh
                                rw [emod_add_r] at htot
                                rw [tStoreAddrBase, htot]
                                apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [col0]; push_cast; ring
                              -- Helper to discharge any of the 4 `memStore` ops
                              have hstore_valid : ∀ {tRow : SymTerm} {rowVal ksVar keVar ksVal keVal offCol : Nat}
                                  {tCol tAddr : SymTerm} {site : Nat} {pc : List SymTerm}
                                  (hrow_lt : rowVal < (sz₀.Sq + 1) / 2 * 2)
                                  (hdiff_le : keVal - ksVal ≤ sz₀.L)
                                  (hks_lt : ksVal < 2 ^ 32) (hke_lt : keVal < 2 ^ 32)
                                  (hks_ev : envJ (.iter ksVar) = some (ksVal : ℤ))
                                  (hke_ev : envJ (.iter keVar) = some (keVal : ℤ))
                                  (hcol_ev : tCol.eval envJ = some ((col0 + offCol : ℕ) : ℤ))
                                  (haddr_mod : tAddr.eval envJ =
                                    some (((pBase L 32 : ℤ) +
                                      (((col0 + offCol : ℕ) : ℤ) + (rowVal : ℤ) * (pU32 L 8 : ℤ) - (ksVal : ℤ)) * 4) % 2 ^ 64))
                                  (hpc0 : pc[0]? = some (tStoreGuard ksVar keVar tCol)),
                                  (SymTmaOp.memStore site pc tAddr .w32 1).Valid envJ (L.cta c.val)
                                    (OutputBufferCellOf L M₀) AR := by
                                intro tRow rowVal ksVar keVar ksVal keVal offCol tCol tAddr site pc
                                  hrow_lt hdiff_le hks_lt hke_lt hks_ev hke_ev hcol_ev haddr_mod hpc0 hpc_holds
                                have hgd := hpc_holds _ (List.mem_of_getElem? hpc0)
                                have hcvt1 := eval_cvt_u32_u64 (env := envJ) (a := .var (.iter ksVar)) hks_lt hks_ev
                                have hcvt2 := eval_cvt_u64_u32 hks_lt hcvt1
                                have hgt := eval_setp_u32 (c := .gt) hcvt2 hcol_ev
                                have hge := eval_setp_u32 (c := .ge) (b := .var (.iter keVar)) hcol_ev hke_ev
                                obtain ⟨hnot_gt, hnot_ge⟩ := eval_pnot_or_elim hgd hgt hge
                                simp only [Cmp.eval, decide_eq_true_eq] at hnot_gt hnot_ge
                                have hks_le : ksVal ≤ col0 + offCol := by omega
                                have hcol_lt : col0 + offCol < keVal := by omega
                                set cCol : Nat := col0 + offCol - ksVal
                                have hcCol_lt : cCol < pU32 L 8 := by have := F₀.hL_le_str; omega
                                set cellIdx : Nat := rowVal * pU32 L 8 + cCol
                                have hcellIdx_lt : cellIdx < (sz₀.Sq + 1) / 2 * 2 * pU32 L 8 := by
                                  have h1 : (rowVal + 1) * pU32 L 8 ≤ (sz₀.Sq + 1) / 2 * 2 * pU32 L 8 :=
                                    Nat.mul_le_mul_right (pU32 L 8) (by omega)
                                  have h2 : (rowVal + 1) * pU32 L 8 = rowVal * pU32 L 8 + pU32 L 8 := by ring
                                  omega
                                have hbound64 := F₀.hlogits_buf cellIdx hcellIdx_lt
                                have haddr_exact : tAddr.eval envJ = some ((pBase L 32 + cellIdx * 4 : ℕ) : ℤ) := by
                                  rw [haddr_mod]; congr 1
                                  have heqZ : (pBase L 32 : ℤ) + (((col0 + offCol : ℕ) : ℤ) + (rowVal : ℤ) * (pU32 L 8 : ℤ) - (ksVal : ℤ)) * 4 =
                                      ((pBase L 32 + cellIdx * 4 : ℕ) : ℤ) := by
                                    dsimp only [cellIdx, cCol]
                                    have : (((col0 + offCol - ksVal : ℕ) : ℤ)) = ((col0 + offCol : ℕ) : ℤ) - (ksVal : ℤ) := by omega
                                    push_cast [this]; ring
                                  rw [heqZ]
                                  exact Int.emod_eq_of_lt (by omega) (by omega)
                                refine ⟨by decide, _, haddr_exact, fun idx hidx => ?_⟩
                                have hidx0 : idx = 0 := by omega
                                subst hidx0
                                simp only [Nat.zero_mul, Nat.add_zero, Int.toNat_natCast]
                                intro sz' s' i' hpre'
                                have F' := extract_concrete_pre hL hSp hpre'
                                have hSq_eq : sz'.Sq = sz₀.Sq := by
                                  have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                                  injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                                exact outputBufferCell_logits F' (hSq_eq ▸ hcellIdx_lt)
                              -- Check that `ops3` has the 4 expected `memStore`s via `mapM`
                              have hops3_mem : ∀ op ∈ ops3, ∃ sp ∈ expectedMathStores, projectStore op = some sp := by
                                intro op hop
                                have hmem_mapM : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
                                    xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
                                  intro α β f xs
                                  induction xs with
                                  | nil => intro _ _ _ h; cases h
                                  | cons a as ih =>
                                    intro ys hm x hx
                                    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def,
                                      Option.some.injEq] at hm
                                    obtain ⟨y, hy, ys', hrest, rfl⟩ := hm
                                    rcases List.mem_cons.mp hx with rfl | hxt
                                    · exact ⟨y, List.mem_cons_self, hy⟩
                                    · obtain ⟨y', hy', hf⟩ := ih hrest x hxt
                                      exact ⟨y', List.mem_cons_of_mem _ hy', hf⟩
                                exact hmem_mapM hst3 op hop
                              have hRow0_evJ : tRow0.eval envJ = some ((2 * qBlkVal : ℕ) : ℤ) := by
                                have hqJ : qBlk.eval envJ = some (qBlkVal : ℤ) := by
                                  have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 2)) (.const 132)).eval envJ =
                                      some ((k * 132 : ℕ) : ℤ) := by
                                    rw [eval_mulLo32 (a := .var (.iter 2)) (b := .const 132) (va := (k : ℤ)) (vb := 132)
                                      (by simp [SymTerm.eval, envJ, updEnv, envK]) rfl]
                                    congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                  rw [qBlk, eval_add32 (a := .var (.sreg .ctaidX)) (va := (c.val : ℤ)) (vb := ((k * 132 : ℕ) : ℤ))
                                    (by simp [SymTerm.eval, envJ, updEnv, envK, env]) hmul]
                                  apply congrArg some; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                rw [tRow0, eval_shl32 (kc := 1) (k := 1) rfl (by decide) hqJ]
                                apply congrArg some; push_cast; rw [show (qBlkVal : ℤ) * 2 = 2 * (qBlkVal : ℤ) by ring]
                                exact Int.emod_eq_of_lt (by omega) (by omega)
                              have hRow1_evJ : tRow1.eval envJ = some ((2 * qBlkVal + 1 : ℕ) : ℤ) := by
                                rw [tRow1, eval_or_b32 (b := .const 1) (va := 2 * qBlkVal) (vb := 1) (by omega) (by decide) hRow0_evJ rfl,
                                  nat_or_1_even]
                              refine ⟨envJ,
                                fun v hv => by simp [envJ, updEnv, hv 3 List.mem_cons_self],
                                by simp [envJ, updEnv],
                                ?_,
                                (fun _ h => (List.not_mem_nil h).elim),
                                (fun _ h => (List.not_mem_nil h).elim),
                                ?_⟩
                              · -- Discharge the 4 `memStore` ops (`757, 766, 872, 877`)
                                intro op hop
                                obtain ⟨sp, hsp_mem, hproj⟩ := hops3_mem op hop
                                cases op with
                                | load _ _ _ _ _ | store _ _ _ _ _ => simp [projectStore] at hproj
                                | memStore site pc addr w cnt =>
                                  simp only [projectStore, Option.some.injEq] at hproj
                                  simp only [expectedMathStores, List.mem_cons, List.not_mem_nil, or_false] at hsp_mem
                                  rcases hsp_mem with rfl | rfl | rfl | rfl
                                  · simp only [Prod.mk.injEq] at hproj
                                    obtain ⟨hpc0, rfl, rfl, rfl⟩ := hproj
                                    exact hstore_valid (tRow := tRow0) (rowVal := 2 * qBlkVal) (offCol := 0)
                                      (by omega) hdiff0_le_L (by omega) (by omega)
                                      (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK])
                                      (by simpa using hev_col0)
                                      (by simpa using hev_addrBase hRow0_evJ (by simp [envJ, updEnv, envK]) (by omega))
                                      hpc0
                                  · simp only [Prod.mk.injEq] at hproj
                                    obtain ⟨hpc0, rfl, rfl, rfl⟩ := hproj
                                    have hbase := hev_addrBase (ksVar := 10) (ksVal := ks0) hRow0_evJ (by simp [envJ, updEnv, envK]) (by omega)
                                    have hplus := eval_add64 (bas := .b) (b := .const 32) hbase rfl
                                    rw [emod_add_l] at hplus
                                    have hmod8 : (tStoreAddrPlus32 tRow0 10).eval envJ =
                                        some (((pBase L 32 : ℤ) +
                                          (((col0 + 8 : ℕ) : ℤ) + ((2 * qBlkVal : ℕ) : ℤ) * (pU32 L 8 : ℤ) - (ks0 : ℤ)) * 4) % 2 ^ 64) := by
                                      rw [tStoreAddrPlus32, hplus]; apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
                                    exact hstore_valid (tRow := tRow0) (rowVal := 2 * qBlkVal) (offCol := 8)
                                      (by omega) hdiff0_le_L (by omega) (by omega)
                                      (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK])
                                      hev_col8 hmod8 hpc0
                                  · simp only [Prod.mk.injEq] at hproj
                                    obtain ⟨hpc0, rfl, rfl, rfl⟩ := hproj
                                    exact hstore_valid (tRow := tRow1) (rowVal := 2 * qBlkVal + 1) (offCol := 0)
                                      (by omega) hdiff1_le_L (by omega) (by omega)
                                      (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK])
                                      (by simpa using hev_col0)
                                      (by simpa using hev_addrBase (ksVar := 12) (ksVal := ks1) hRow1_evJ (by simp [envJ, updEnv, envK]) (by omega))
                                      hpc0
                                  · simp only [Prod.mk.injEq] at hproj
                                    obtain ⟨hpc0, rfl, rfl, rfl⟩ := hproj
                                    have hbase := hev_addrBase (ksVar := 12) (ksVal := ks1) hRow1_evJ (by simp [envJ, updEnv, envK]) (by omega)
                                    have hplus := eval_add64 (bas := .b) (b := .const 32) hbase rfl
                                    rw [emod_add_l] at hplus
                                    have hmod8 : (tStoreAddrPlus32 tRow1 12).eval envJ =
                                        some (((pBase L 32 : ℤ) +
                                          (((col0 + 8 : ℕ) : ℤ) + ((2 * qBlkVal + 1 : ℕ) : ℤ) * (pU32 L 8 : ℤ) - (ks1 : ℤ)) * 4) % 2 ^ 64) := by
                                      rw [tStoreAddrPlus32, hplus]; apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
                                    exact hstore_valid (tRow := tRow1) (rowVal := 2 * qBlkVal + 1) (offCol := 8)
                                      (by omega) hdiff1_le_L (by omega) (by omega)
                                      (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK])
                                      hev_col8 hmod8 hpc0
                              · -- Inner loop back-edge (`j + 1 ≠ numKvBlocks → j + 1 < numKvBlocks`)
                                intro _ hcond
                                have hj1_ev : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 3)) (.const 1)).eval envJ =
                                    some ((j + 1 : ℕ) : ℤ) := by
                                  rw [eval_add32 (a := .var (.iter 3)) (b := .const 1) (va := (j : ℤ)) (vb := 1)
                                    (by simp [SymTerm.eval, envJ, updEnv]) rfl]
                                  congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                have hnk_ev := hnumKv_ev envJ (by simp [envJ, updEnv, envK])
                                  (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK])
                                  (by simp [envJ, updEnv, envK]) (by simp [envJ, updEnv, envK, env])
                                have hne_ev := eval_setp_s32 (c := .ne) (va := j + 1) (vb := numKvBlocks)
                                  (by omega) (by omega) hj1_ev hnk_ev
                                have hj1_lt : j + 1 < numKvBlocks := by
                                  rw [hne_ev] at hcond
                                  have hne : ((j + 1 : ℕ) : ℤ) ≠ (numKvBlocks : ℤ) := by
                                    by_contra heq; simp [Cmp.eval, heq] at hcond
                                  omega
                                refine ⟨hj1_lt, fun τ idx tInv hlk z hz => ?_⟩
                                simp only [List.lookup] at hlk
                                split at hlk
                                · rename_i hkey
                                  simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                                  injection hlk with htInv; subst htInv
                                  have hτ : τ = B32 := tyCode_eq_b32 hkey.1
                                  subst hτ; have hidx : idx = 1950 := hkey.2; subst hidx
                                  rw [hbr3, hj1_ev]
                                  simp [SymTerm.eval, updEnv] at hz; rw [← hz]; push_cast; rfl
                                · cases hlk
                          · -- Outer loop `L422` back-edge (`qBlkVal + 132 < (Sq + 1) / 2`)
                            intro _ hcond
                            have hqn_ev : tQBlkNext.eval envK = some ((qBlkVal + 132 : ℕ) : ℤ) := by
                              rw [tQBlkNext, eval_add32 (b := .const 132) hqBlk_ev rfl]
                              congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                            have hlt_ev := eval_setp_u32 (c := .lt) hqn_ev (eval_numQBlocks envK (by simp [envK, env]))
                            have hk1_lt : c.val + (k + 1) * 132 < (sz₀.Sq + 1) / 2 := by
                              rw [hlt_ev] at hcond
                              have hlt : ((qBlkVal + 132 : ℕ) : ℤ) < (((sz₀.Sq + 1) / 2 : ℕ) : ℤ) := by
                                by_contra hge
                                have : ¬ Cmp.eval .lt ((qBlkVal + 132 : ℕ) : ℤ) (((sz₀.Sq + 1) / 2 : ℕ) : ℤ) := by
                                  simp [Cmp.eval]; omega
                                simp only [this, ↓reduceIte] at hcond
                                exact hcond rfl
                              dsimp only [qBlkVal] at hlt; omega
                            refine ⟨hk1_lt, fun τ idx tInv hlk z hz => ?_⟩
                            simp only [List.lookup] at hlk
                            split at hlk
                            · rename_i hkey
                              simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                              injection hlk with htInv; subst htInv
                              have hτ : τ = B32 := tyCode_eq_b32 hkey.1
                              subst hτ; have hidx : idx = 1949 := hkey.2; subst hidx
                              rw [hbr2, hqn_ev]
                              have hq1 : qBlk.eval (updEnv env (.iter 2) (some ((k + 1 : ℕ) : ℤ))) =
                                  some ((qBlkVal + 132 : ℕ) : ℤ) := by
                                have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 2)) (.const 132)).eval
                                    (updEnv env (.iter 2) (some ((k + 1 : ℕ) : ℤ))) =
                                    some (((k + 1) * 132 : ℕ) : ℤ) := by
                                  rw [eval_mulLo32 (a := .var (.iter 2)) (b := .const 132)
                                    (va := ((k + 1 : ℕ) : ℤ)) (vb := 132) (by simp [SymTerm.eval, updEnv]) rfl]
                                  congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
                                rw [qBlk, eval_add32 (a := .var (.sreg .ctaidX))
                                  (va := (c.val : ℤ)) (vb := (((k + 1) * 132 : ℕ) : ℤ))
                                  (by simp [SymTerm.eval, updEnv, env]) hmul]
                                congr 1
                                have heqN : (c.val : ℤ) + (((k + 1) * 132 : ℕ) : ℤ) = ((qBlkVal + 132 : ℕ) : ℤ) := by
                                  dsimp only [qBlkVal]; push_cast; ring
                                rw [heqN]; exact Int.emod_eq_of_lt (by omega) (by omega)
                              rw [hq1, Option.some.injEq] at hz; rw [hz]
                            · cases hlk)
                    refine .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
                      (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hsafe ?_
                    intro φ rf hpost
                    rw [hexOut] at hpost; cases hpost

private theorem math_warp_safe
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {AR : Addr → Width → Prop}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSq_lt31 : sz₀.Sq < 2 ^ 31)
    (hSkv_lt31 : sz₀.Skv < 2 ^ 31)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hKsCells : ∀ r : Fin sz₀.Sq, ∃ v, M₀.rd (pBase L 16 + r.val * 4) = some ⟨.w32, v⟩)
    (hKeCells : ∀ r : Fin sz₀.Sq, ∃ v, M₀.rd (pBase L 24 + r.val * 4) = some ⟨.w32, v⟩)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : tid.val < 512) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
      1 (fun φ => shflSitesMath[φ]?.getD 0)
      (fun _ v => v.bits? .w32 = some ((tid.val / 32 % 16 : Nat) : ℤ) ∧ v.Fits .w32)
      (fun φ _ => φ = 0) body (fun φ _ => 1 ≤ φ) :=
  math_warp_safe_aux body
    (fun p hp => stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp))
    (fun p hp => List.mem_eraseDups.mpr hp) mathFp_extracted
    hL hSp hpre₀ F₀ hSq_lt31 hSkv_lt31 hNoStraddle hKsCells hKeCells c tid htid512

/-! ## 5. TMA-Warp `SafeStmtExt` Soundness (`tid ≥ 512`) -/

private theorem tma_env_of_cta {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : MqaLogitsIn 𝕜 sz₀.Sq sz₀.H sz₀.D sz₀.Skv}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀) (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (c : Fin L.nctaid.size) (tid : Fin 640) :
    let env : Var → Option ℤ := fun
      | .sreg .tidX   => some (tid.val : ℤ)
      | .sreg .ctaidX => some (c.val : ℤ)
      | .param 0 .w32 => some (sz₀.Sq : ℤ)
      | _ => none
    FpEnvOk (L.cta c.val) tid.val env := by
  have hntid : L.ntid = some ⟨640, 1, 1⟩ := hSp.1
  have hcluster : L.cluster = ⟨1, 1, 1⟩ := hSp.2.1
  have hcx_lt : c.val < 132 := by
    have hlt := c.isLt
    simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mul_one] at hlt
    exact hlt
  have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
  have hcta_param : (L.cta c.val).param = L.param := by simp [Launch.cta, hcsz]
  have hcta_sreg_tidX : (L.cta c.val).sreg tid.val .tidX = some tid.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster,
      Dim3.size, hntid, Nat.mod_eq_of_lt tid.isLt]
  have hcta_sreg_ctaidX : (L.cta c.val).sreg tid.val .ctaidX = some c.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.rankOf, Launch.clustered, hcluster,
      Dim3.size, Dim3.pos, hntid, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mod_eq_of_lt hcx_lt]
  refine {
    noInit := fun _ _ => rfl
    sreg32 := fun sr _ v hv z hz => by
      cases sr <;> simp at hz
      · subst hz; rw [hcta_sreg_tidX, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by have := tid.isLt; omega⟩
      · subst hz; rw [hcta_sreg_ctaidX, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by omega⟩
    sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp at hz <;> cases hw
    param := fun off w v hv z hz => by
      rw [hcta_param] at hv
      by_cases h0 : off = 0 ∧ w = .w32
      · obtain ⟨rfl, rfl⟩ := h0; simp only [Option.some.injEq] at hz; subst hz
        rw [F₀.hload_0, Option.some.injEq] at hv; subst hv
        exact ⟨rfl, by simp [Val.Fits, Width.bits]; exact F₀.hSq_lt32⟩
      · exfalso; split at hz <;> simp_all
  }

/-- Shared TMA-warp driver using `checkTmaOut_eq` for any `AR` satisfied by all 4 TMA maps. -/
private theorem tma_warp_safe_of_op_valid
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : MqaLogitsIn 𝕜 sz₀.Sq sz₀.H sz₀.D sz₀.Skv}
    {AR : Addr → Width → Prop}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀) (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val)
    (hopValid : ∀ (env' : Var → Option ℤ) (op : SymTmaOp),
      isAllowedTmaOp op = true →
      op.Valid env' (L.cta c.val) (OutputBufferCellOf L M₀) AR) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
      0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) body (fun φ _ => 0 ≤ φ) := by
  let env : Var → Option ℤ := fun
    | .sreg .tidX   => some (tid.val : ℤ)
    | .sreg .ctaidX => some (c.val : ℤ)
    | .param 0 .w32 => some (sz₀.Sq : ℤ)
    | _ => none
  have henv_ok : FpEnvOk (L.cta c.val) tid.val env := tma_env_of_cta hSp F₀ c tid
  have hb32 : ∀ p ∈ adList, p.1 = B32 := fun p hp =>
    stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp)
  have had : ∀ p ∈ stmtAsyncDsts body, p ∈ adList := fun p hp => List.mem_eraseDups.mpr hp
  have hchk := checkTmaOut_eq
  cases hfp : fpExecStmtExt adList hintsTma [(tidGt511, true)] [] [] .empty [] 0 body with
  | none => rw [hfp] at hchk; cases hchk
  | some out =>
    rw [hfp] at hchk
    simp only [checkTmaOut, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨hexOut, hroNil⟩, hshNil⟩, hopsOk⟩, hloopsOk⟩ := hchk
    have hsafe := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputBufferCellOf L M₀) (AR := AR)
      (sp := fun _ _ => False) hb32 body henv_ok
      (by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp
        have := eval_setp_u32 (c := .gt) (env := env) (a := .var (.sreg .tidX)) (b := .const 511) rfl rfl
        simpa [tidGt511, Cmp.eval, show (tid.val : ℤ) > 511 by omega] using this)
      (FpTree.disjoint_empty adList) had hfp
      (fun op hop => hopValid env op (hopsOk op hop))
      (by rw [hroNil]; intro _ h; cases h)
      (by rw [hshNil]; intro _ h; cases h)
      (by
        intro vc hvc
        have hvcOk := hloopsOk vc hvc
        unfold checkTmaLoop at hvcOk
        split at hvcOk
        · rename_i site iv pc er br cond ex ops subs
          simp only [Bool.and_eq_true, List.all_eq_true] at hvcOk
          obtain ⟨hOps, hSubs⟩ := hvcOk
          unfold SymLoopVCExt.Valid; intro _
          refine ⟨fun _ => True, trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk, fun k _ => ?_⟩
          refine ⟨updEnv env (.iter iv) (some (k : ℤ)),
            fun v hv => by simp [updEnv, hv iv List.mem_cons_self],
            by simp [updEnv],
            fun op hop => hopValid _ op (hOps op hop),
            (fun _ h => nomatch h),
            ?_,
            fun _ _ => ⟨trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk⟩⟩
          intro sl hsl
          have hslOk := hSubs sl hsl
          unfold checkTmaSubLoop at hslOk
          split at hslOk
          · rename_i site' iv' pc' er' br' cond' ex' ops'
            simp only [List.all_eq_true] at hslOk
            unfold SymLoopVCExt.Valid; intro _
            refine ⟨fun _ => True, trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk, fun k' _ => ?_⟩
            refine ⟨updEnv (updEnv env (.iter iv) (some (k : ℤ))) (.iter iv') (some (k' : ℤ)),
              fun v hv => by simp [updEnv, hv iv' List.mem_cons_self],
              by simp [updEnv],
              fun op hop => hopValid _ op (hslOk op hop),
              (fun _ h => nomatch h),
              (fun _ h => nomatch h),
              fun _ _ => ⟨trivial, fun _ _ _ hlk => by simp [List.lookup] at hlk⟩⟩
          · cases hslOk
        · cases hvcOk)
    refine .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hsafe ?_
    intro φ rf hpost; rw [hexOut] at hpost; cases hpost

/-- Unconditional TMA-warp safety with `AR := fun _ _ => True` (for `sgrid_frame`). -/
private theorem tma_warp_safe_trivial
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : MqaLogitsIn 𝕜 sz₀.Sq sz₀.H sz₀.D sz₀.Skv}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀) (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) (fun _ _ => True) adList
      0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) body (fun φ _ => 0 ≤ φ) :=
  tma_warp_safe_of_op_valid hSp F₀ c tid htid512 fun _ op hop => by
    cases op with
    | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedTmaOp] at hop
    | load _ _ tm cs g4 =>
      cases tm <;> simp [isAllowedTmaOp] at hop
      rename_i pval
      exact fun _ => ⟨pval, rfl, fun _ _ _ _ _ _ => by split_ifs <;> intro _ _ _ _ <;> trivial⟩

private theorem fpExecStmtExt_shflIdx_zero {ad : List (Ty × Nat)} :
    ∀ (st : Stmt) (r0 : FpTree) (pc0 : List SymTerm) (si : Nat) (o : FpExecOutExt),
      fpExecStmtExt ad [] [] [] [] r0 pc0 si st = some o → si = 0 → o.shflIdx = 0 := by
  intro st
  induction st with
  | skip => intro _ _ _ _ h h0; cases h; exact h0
  | seq x y ihx ihy =>
    intro r0 pc0 si o h h0
    simp only [fpExecStmtExt, fpExecStmtExtP, bind, Option.bind_eq_some_iff] at h
    obtain ⟨oa, ha, hb⟩ := h
    have hoa := ihx _ _ _ _ ha h0
    split_ifs at hb with hea
    · injection hb with hb; subst hb; exact hoa
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hb
      obtain ⟨ob, hba, rfl⟩ := hb; exact ihy _ _ _ ob hba hoa
  | ite _ x y ihx ihy =>
    intro r0 pc0 si o h h0
    simp only [fpExecStmtExt, fpExecStmtExtP, lookupAssume, List.find?_nil,
      bind, Option.bind_eq_some_iff] at h
    obtain ⟨oa, ha, ob, hb, hc⟩ := h
    have hoa := ihx _ _ _ _ ha h0
    have hob := ihy _ _ _ _ hb h0
    split_ifs at hc <;> (try cases hc) <;> first | rfl | exact hoa | exact hob
  | doWhile body' _ =>
    intro r0 pc0 si o h h0
    simp only [fpExecStmtExt, fpExecStmtExtP] at h
    by_cases hng : stmtIsFootprintNonGlobal body' = true
    · simp only [hng, ↓reduceIte, h0, List.length_nil, Nat.not_lt_zero, decide_false,
        Bool.false_and, Bool.false_eq_true, Option.some.injEq] at h
      subst h; rfl
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, hfind, _⟩ := h
      simp at hfind
  | instr gi0 =>
    intro r0 pc0 si o h h0
    subst h0
    rcases gi0 with ⟨site, gd, ins⟩
    simp only [fpExecStmtExt, fpExecStmtExtP, lookupAssume, List.find?_nil, beq_iff_eq,
      Option.some_ne_none, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    cases ins <;>
      (try cases gd) <;>
      simp only [Option.any, List.find?_nil, Nat.not_lt_zero, ↓reduceIte,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, Option.some.injEq] at h <;>
      (repeat' split at h) <;>
      (try cases h) <;>
      rfl

private theorem fpExec_seq_split {ad : List (Ty × Nat)} {a b : Stmt} {r : FpTree}
    {pc : List SymTerm} {o : FpExecOutExt}
    (hfp : fpExecStmtExt ad [] [] [] [] r pc 0 (.seq a b) = some o)
    (hex : o.exited = false) (hops : o.ops = []) (hros : o.roLoads = [])
    (hshs : o.shfls = []) (hlps : o.loops = []) :
    ∃ o1 o2 : FpExecOutExt,
      fpExecStmtExt ad [] [] [] [] r pc 0 a = some o1 ∧
      fpExecStmtExt ad [] [] [] [] o1.regs o1.pc 0 b = some o2 ∧
      o1.exited = false ∧ o1.ops = [] ∧ o1.roLoads = [] ∧ o1.shfls = [] ∧ o1.loops = [] ∧
      o2.exited = false ∧ o2.ops = [] ∧ o2.roLoads = [] ∧ o2.shfls = [] ∧ o2.loops = [] ∧
      o2.regs = o.regs ∧ o2.pc = o.pc := by
  simp only [fpExecStmtExt, fpExecStmtExtP, bind, Option.bind_eq_some_iff] at hfp
  obtain ⟨o1, h1, h2⟩ := hfp
  have he1 : o1.exited = false := by
    cases h : o1.exited with
    | false => rfl
    | true => simp [h] at h2; subst h2; rw [h] at hex; cases hex
  simp only [he1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h2
  obtain ⟨o2, h2', rfl⟩ := h2
  have hsi1 := fpExecStmtExt_shflIdx_zero a r pc 0 o1 h1 rfl
  simp only [List.append_eq_nil_iff] at hops hros hshs hlps
  exact ⟨o1, o2, h1, hsi1 ▸ h2', he1, hops.1, hros.1, hshs.1, hlps.1,
    hex, hops.2, hros.2, hshs.2, hlps.2, rfl, rfl⟩

private theorem safeStmtExt_seq_fp_cont
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    (hb32 : ∀ p ∈ ad, p.1 = B32) (henv : FpEnvOk L tid env)
    {s1 s2 : Stmt} {r : FpTree} {pc : List SymTerm} {o : FpExecOutExt} {Q : Nat → RegFile 𝕜 → Prop}
    (hdisj : r.Disjoint ad) (had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad)
    (hfp : fpExecStmtExt ad [] [] [] [] r pc 0 s1 = some o)
    (hex : o.exited = false) (hops : o.ops = []) (hros : o.roLoads = [])
    (hshs : o.shfls = []) (hlps : o.loops = [])
    (h2 : SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
      (fun φ rf => φ = 0 ∧ pcHolds env o.pc ∧ o.regs.Describes env rf) s2 Q) :
    SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
      (fun φ rf => φ = 0 ∧ pcHolds env pc ∧ r.Describes env rf) (.seq s1 s2) Q := by
  have hs1 := fpExecStmtExt_sound (M₀ := M₀) (AW := AW) (AR := AR) (sp := fun _ _ => False)
    hb32 s1 henv (fun _ h => (List.not_mem_nil h).elim) hdisj had1 hfp
    (by rw [hops]; intro _ h; cases h) (by rw [hros]; intro _ h; cases h)
    (by rw [hshs]; intro _ h; cases h) (by rw [hlps]; intro _ h; cases h)
  have hsi := fpExecStmtExt_shflIdx_zero s1 r pc 0 o hfp rfl
  refine .seq (.conseq hs1.regInv_pre h2.regInv_pre (fun _ _ h => h) hs1 ?_) h2
  intro φ rf hpost; simp only [hex, Bool.false_eq_true, ↓reduceIte, hsi] at hpost; exact hpost

/-- Helper for `splitLast` inside `tma_warp_safe_sq0`: executes the prefix `sPre` via
`fpExecStmtExt_sound` and chains the final instruction `gi`. -/
private theorem safeStmtExt_splitLast_fp
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    (hb32 : ∀ p ∈ ad, p.1 = B32) (henv : FpEnvOk L tid env) :
    ∀ {s sPre : Stmt} {gi : GInstr} {r : FpTree} {pc : List SymTerm} {out : FpExecOutExt}
      {Q : Nat → RegFile 𝕜 → Prop},
      splitLast s = some (sPre, gi) →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecStmtExt ad [] [] [] [] r pc 0 sPre = some out →
      out.exited = false → out.ops = [] → out.roLoads = [] → out.shfls = [] → out.loops = [] →
      SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
        (fun φ rf => φ = 0 ∧ pcHolds env out.pc ∧ out.regs.Describes env rf) (.instr gi) Q →
      SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
        (fun φ rf => φ = 0 ∧ pcHolds env pc ∧ r.Describes env rf) s Q := by
  intro s
  induction s with
  | skip | ite _ _ _ | doWhile _ _ | instr _ => intro _ _ _ _ _ _ hsp; simp [splitLast] at hsp
  | seq a b _ ihb =>
    intro sPre gi r pc out Q hsp hdisj had hfp hex hops hros hshs hloops hgi
    cases b with
    | instr gi' =>
      simp only [splitLast, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      exact safeStmtExt_seq_fp_cont hb32 henv hdisj (fun p hp => had p (List.mem_append_left _ hp))
        hfp hex hops hros hshs hloops hgi
    | skip | seq _ _ | ite _ _ _ | doWhile _ _ =>
      simp only [splitLast, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨⟨b', gi'⟩, hspB, rfl, rfl⟩ := hsp
      obtain ⟨o1, o2, hfp1, hfp2, h1ex, h1ops, h1ros, h1shs, h1lps, h2ex, h2ops, h2ros, h2shs, h2lps, h2regs, h2pc⟩ :=
        fpExec_seq_split hfp hex hops hros hshs hloops
      have hdisj1 : o1.regs.Disjoint ad := fpExecStmtExt_disjoint hdisj hfp1
      have hgi' : SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
          (fun φ rf => φ = 0 ∧ pcHolds env o2.pc ∧ o2.regs.Describes env rf) (.instr gi') Q := by
        rw [h2regs, h2pc]; exact hgi
      have hsb := ihb hspB hdisj1 (fun p hp => had p (List.mem_append_right _ hp)) hfp2
        h2ex h2ops h2ros h2shs h2lps hgi'
      exact safeStmtExt_seq_fp_cont hb32 henv hdisj (fun p hp => had p (List.mem_append_left _ hp))
        hfp1 h1ex h1ops h1ros h1shs h1lps hsb

/-- Framed variant of `safeStmtExt_splitLast_fp`: preserves an extra predicate `F` disjoint from
`stmtDsts sPre` (used for `%p33 = true` across `s102`). -/
private theorem safeStmtExt_splitLast_nonDst
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    (hb32 : ∀ p ∈ ad, p.1 = B32) (henv : FpEnvOk L tid env)
    {pIdx : Nat} :
    let F : RegFile 𝕜 → Prop := fun rf => rf.get (⟨pIdx⟩ : Reg .pred) = true
    ∀ {s sPre : Stmt} {gi : GInstr} {r : FpTree} {pc : List SymTerm} {out : FpExecOutExt}
      {Q : Nat → RegFile 𝕜 → Prop},
      splitLast s = some (sPre, gi) →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      (Ty.pred, pIdx) ∉ stmtDsts sPre →
      fpExecStmtExt ad [] [] [] [] r pc 0 sPre = some out →
      out.exited = false → out.ops = [] → out.roLoads = [] → out.shfls = [] → out.loops = [] →
      SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
        (fun φ rf => (φ = 0 ∧ pcHolds env out.pc ∧ out.regs.Describes env rf) ∧ F rf) (.instr gi) Q →
      SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
        (fun φ rf => (φ = 0 ∧ pcHolds env pc ∧ r.Describes env rf) ∧ F rf) s Q := by
  intro F s
  have hF_ri : RegInv ad F := fun rf rf' hag h => by
    have hnot : (Ty.pred, pIdx) ∉ ad := fun hm => by have := hb32 _ hm; cases this
    dsimp only [F] at h ⊢
    rw [hag .pred ⟨pIdx⟩ hnot]; exact h
  induction s with
  | skip | ite _ _ _ | doWhile _ _ | instr _ => intro _ _ _ _ _ _ hsp; simp [splitLast] at hsp
  | seq a b _ ihb =>
    intro sPre gi r pc out Q hsp hdisj had hnm hfp hex hops hros hshs hloops hgi
    cases b with
    | instr gi' =>
      simp only [splitLast, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      have hsa := fpExecStmtExt_sound (M₀ := M₀) (AW := AW) (AR := AR) (sp := fun _ _ => False)
        hb32 a henv (fun _ h => (List.not_mem_nil h).elim) hdisj (fun p hp => had p (List.mem_append_left _ hp)) hfp
        (by rw [hops]; intro _ h; cases h) (by rw [hros]; intro _ h; cases h)
        (by rw [hshs]; intro _ h; cases h) (by rw [hloops]; intro _ h; cases h)
      have hsi := fpExecStmtExt_shflIdx_zero a r pc 0 out hfp rfl
      have hsa' := hsa.frame_nonDst hF_ri (fun rf rf' hag h => by dsimp only [F] at h ⊢; rw [hag .pred ⟨pIdx⟩ hnm]; exact h)
      refine .seq (.conseq hsa'.regInv_pre hgi.regInv_pre (fun _ _ h => h) hsa' ?_) hgi
      intro φ rf ⟨hpost, hf⟩
      simp only [hex, Bool.false_eq_true, ↓reduceIte, hsi] at hpost
      exact ⟨hpost, hf⟩
    | skip | seq _ _ | ite _ _ _ | doWhile _ _ =>
      simp only [splitLast, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨⟨b', gi'⟩, hspB, rfl, rfl⟩ := hsp
      simp only [stmtDsts, List.mem_append, not_or] at hnm
      obtain ⟨o1, o2, hfp1, hfp2, h1ex, h1ops, h1ros, h1shs, h1lps, h2ex, h2ops, h2ros, h2shs, h2lps, h2regs, h2pc⟩ :=
        fpExec_seq_split hfp hex hops hros hshs hloops
      have hdisj1 : o1.regs.Disjoint ad := fpExecStmtExt_disjoint hdisj hfp1
      have hgi' : SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False)
          (fun φ rf => (φ = 0 ∧ pcHolds env o2.pc ∧ o2.regs.Describes env rf) ∧ F rf) (.instr gi') Q := by
        rw [h2regs, h2pc]; exact hgi
      have hsb := ihb hspB hdisj1 (fun p hp => had p (List.mem_append_right _ hp)) hnm.2 hfp2
        h2ex h2ops h2ros h2shs h2lps hgi'
      have hsa := fpExecStmtExt_sound (M₀ := M₀) (AW := AW) (AR := AR) (sp := fun _ _ => False)
        hb32 a henv (fun _ h => (List.not_mem_nil h).elim) hdisj (fun p hp => had p (List.mem_append_left _ hp)) hfp1
        (by rw [h1ops]; intro _ h; cases h) (by rw [h1ros]; intro _ h; cases h)
        (by rw [h1shs]; intro _ h; cases h) (by rw [h1lps]; intro _ h; cases h)
      have hsi1 := fpExecStmtExt_shflIdx_zero a r pc 0 o1 hfp1 rfl
      have hsa' := hsa.frame_nonDst hF_ri (fun rf rf' hag h => by dsimp only [F] at h ⊢; rw [hag .pred ⟨pIdx⟩ hnm.1]; exact h)
      refine .seq (.conseq hsa'.regInv_pre hsb.regInv_pre (fun _ _ h => h) hsa' ?_) hsb
      intro φ rf ⟨hpost, hf⟩
      simp only [h1ex, Bool.false_eq_true, ↓reduceIte, hsi1] at hpost
      exact ⟨hpost, hf⟩

/-- Abstract helper for `tma_warp_safe_sq0` (parameterized by `st : Stmt` so elaboration never
unfolds the large parsed PTX AST `body`). -/
private theorem tma_warp_safe_sq0_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : MqaLogitsIn 𝕜 sz₀.Sq sz₀.H sz₀.D sz₀.Skv}
    {AR : Addr → Width → Prop}
    (st : Stmt)
    (hchk : checkTmaSq0 st = some { o5p5 := tidGt511, o87p33 := tCtaGeQBlocks, ok := true })
    (hb32 : ∀ p ∈ adList, p.1 = B32)
    (hadBody : ∀ p ∈ stmtAsyncDsts st, p ∈ adList)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀) (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSq0 : sz₀.Sq = 0)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
      0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) st (fun φ _ => 0 ≤ φ) := by
  let env : Var → Option ℤ := fun
    | .sreg .tidX   => some (tid.val : ℤ)
    | .sreg .ctaidX => some (c.val : ℤ)
    | .param 0 .w32 => some (sz₀.Sq : ℤ)
    | _ => none
  have henv_ok : FpEnvOk (L.cta c.val) tid.val env := tma_env_of_cta hSp F₀ c tid
  have hpredRegInv : ∀ (idx : Nat), RegInv adList (fun rf : RegFile 𝕜 => rf.get (⟨idx⟩ : Reg .pred) = true) := by
    intro idx rf rf' hag h
    have hnot : (Ty.pred, idx) ∉ adList := fun hm => by have := hb32 _ hm; cases this
    rw [hag .pred ⟨idx⟩ hnot]; exact h
  have htrueRegInv : ∀ φ, RegInv adList (fun _ : RegFile 𝕜 => φ = 0) := fun _ _ _ _ h => h
  unfold checkTmaSq0 at hchk
  revert hadBody
  split at hchk
  · rename_i s0 s1 s2 s3 s4 c5 s76 c31 s79 c34 s34E s102 c37 s37E sMath sRet
    intro hadBody
    dsimp only at hchk
    cases hsp79 : splitLast s79 with
    | none => rw [hsp79] at hchk; simp at hchk
    | some p79 =>
      rcases p79 with ⟨s79Pre, gi88⟩
      cases hsp102 : splitLast s102 with
      | none => rw [hsp79, hsp102] at hchk; simp at hchk
      | some p102 =>
        rcases p102 with ⟨s102Pre, gi107⟩
        rw [hsp79, hsp102] at hchk; dsimp only at hchk
        cases ho5 : fpExecStmtExt adList [] [] [] [] .empty [] 0 (Stmt.seq s0 (.seq s1 (.seq s2 (.seq s3 s4)))) with
        | none => rw [ho5] at hchk; simp at hchk
        | some o5 =>
          rw [ho5] at hchk; dsimp only at hchk
          cases ho87 : fpExecStmtExt adList [] [] [] [] o5.regs [] 0 (.seq s76 s79Pre) with
          | none => rw [ho87] at hchk; simp at hchk
          | some o87 =>
            rw [ho87] at hchk; dsimp only at hchk
            cases ho106 : fpExecStmtExt adList [] [] [] [] .empty [] 0 s102Pre with
            | none => rw [ho106] at hchk; simp [isCleanNoGlobal] at hchk
            | some o106 =>
              cases hoR : fpExecStmtExt adList [] [] [] [] .empty [] 0 sRet with
              | none => rw [ho106, hoR] at hchk; simp [isCleanNoGlobal] at hchk
              | some oR =>
                rw [ho106, hoR] at hchk
                injection hchk with hchk
                have ho5p5  : o5.regs.get .pred 5 = tidGt511 := congrArg TmaSq0Cert.o5p5 hchk
                have ho87p33 : o87.regs.get .pred 33 = tCtaGeQBlocks := congrArg TmaSq0Cert.o87p33 hchk
                have hok    := congrArg TmaSq0Cert.ok hchk
                simp only [isCleanNoGlobal, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                  List.isEmpty_iff, and_assoc] at hok
                obtain ⟨hc5idx, hc5neg, hc34idx, hc34neg, hc37idx, hc37neg,
                  hgi88, hgi107, ho5ex, ho5ops, ho5ros, ho5shs, ho5lps,
                  ho87ex, ho87ops, ho87ros, ho87shs, ho87lps,
                  ho106ex, ho106ops, ho106ros, ho106shs, ho106lps,
                  hoRex, hoRops, hoRros, hoRshs, hoRlps,
                  ho5pc, ho87pc, hp33_nmem⟩ := hok
                have hp33_nmem' : (Ty.pred, 33) ∉ stmtDsts s102Pre := fun hm => by
                  have h1 : (stmtDsts s102Pre).contains (Ty.pred, 33) = true := List.contains_iff_mem.mpr hm
                  rw [hp33_nmem] at h1; cases h1
                -- Async dsts propagation from `hadBody`
                have had0   : ∀ p ∈ stmtAsyncDsts s0,   p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had1   : ∀ p ∈ stmtAsyncDsts s1,   p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had2   : ∀ p ∈ stmtAsyncDsts s2,   p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had3   : ∀ p ∈ stmtAsyncDsts s3,   p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had4   : ∀ p ∈ stmtAsyncDsts s4,   p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had76  : ∀ p ∈ stmtAsyncDsts s76,  p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had79  : ∀ p ∈ stmtAsyncDsts s79,  p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have had102 : ∀ p ∈ stmtAsyncDsts s102, p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                have hadRet : ∀ p ∈ stmtAsyncDsts sRet, p ∈ adList := fun p hp => hadBody p (by simp [stmtAsyncDsts, hp])
                -- Split `ho5` across `s0, s1, s2, s3, s4`
                obtain ⟨o0, o14, hfp0, hfp14, h0ex, h0ops, h0ros, h0shs, h0lps, h14ex, h14ops, h14ros, h14shs, h14lps, h14r, h14p⟩ :=
                  fpExec_seq_split ho5 ho5ex ho5ops ho5ros ho5shs ho5lps
                obtain ⟨o1, o24, hfp1, hfp24, h1ex, h1ops, h1ros, h1shs, h1lps, h24ex, h24ops, h24ros, h24shs, h24lps, h24r, h24p⟩ :=
                  fpExec_seq_split hfp14 h14ex h14ops h14ros h14shs h14lps
                obtain ⟨o2, o34, hfp2, hfp34, h2ex, h2ops, h2ros, h2shs, h2lps, h34ex, h34ops, h34ros, h34shs, h34lps, h34r, h34p⟩ :=
                  fpExec_seq_split hfp24 h24ex h24ops h24ros h24shs h24lps
                obtain ⟨o3, o4, hfp3, hfp4, h3ex, h3ops, h3ros, h3shs, h3lps, h4ex, h4ops, h4ros, h4shs, h4lps, h4r, h4p⟩ :=
                  fpExec_seq_split hfp34 h34ex h34ops h34ros h34shs h34lps
                have ho4_regs : o4.regs = o5.regs := h4r.trans (h34r.trans (h24r.trans h14r))
                have ho4_pc   : o4.pc = [] := h4p.trans (h34p.trans (h24p.trans (h14p.trans ho5pc)))
                have hdisj0 : o0.regs.Disjoint adList := fpExecStmtExt_disjoint (FpTree.disjoint_empty adList) hfp0
                have hdisj1 : o1.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj0 hfp1
                have hdisj2 : o2.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj1 hfp2
                have hdisj3 : o3.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj2 hfp3
                have hdisj5 : o5.regs.Disjoint adList := fpExecStmtExt_disjoint (FpTree.disjoint_empty adList) ho5
                -- Split `ho87` across `s76` and `s79Pre`
                obtain ⟨o76, o79, hfp76, hfp79, h76ex, h76ops, h76ros, h76shs, h76lps,
                  h79ex, h79ops, h79ros, h79shs, h79lps, h79r, _⟩ :=
                  fpExec_seq_split ho87 ho87ex ho87ops ho87ros ho87shs ho87lps
                have hdisj76 : o76.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj5 hfp76
                -- Helper for `pbin .or d (.reg ⟨33⟩) b` preserving `%p33 = true` and establishing `d = true`
                have hstep_or33 : ∀ (gi : GInstr) (dstIdx : Nat),
                    isOrWithP33 dstIdx gi = true → dstIdx ≠ 33 →
                    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                      0 (fun _ => 0) (fun _ _ => False)
                      (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true)
                      (.instr gi)
                      (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨dstIdx⟩ : Reg .pred) = true) := by
                  intro gi dstIdx hor hne33
                  unfold isOrWithP33 at hor
                  cases hgd : gi.guard with
                  | some _ => rw [hgd] at hor; cases hor
                  | none =>
                    cases hi : gi.instr with
                    | pbin op d a b =>
                      cases op with
                      | and | xor => rw [hgd, hi] at hor; cases hor
                      | or =>
                        cases a with
                        | reg ra =>
                          rw [hgd, hi] at hor
                          simp only [Bool.and_eq_true, beq_iff_eq] at hor
                          obtain ⟨hd_idx, ha_idx⟩ := hor
                          have hd_eq : d = ⟨dstIdx⟩ := by cases d; simp at hd_idx; subst hd_idx; rfl
                          have ha_eq : ra = ⟨33⟩ := by cases ra; simp at ha_idx; subst ha_idx; rfl
                          subst hd_eq; subst ha_eq
                          refine .step
                            (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩)
                            (fun _ rf rf' hag ⟨h0, h33, hd⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33, hpredRegInv dstIdx rf rf' hag hd⟩)
                            (by simp [hi, Instr.collective?]) ?_
                          intro φ th th' sh sh' ⟨hφ, h33⟩ _ hmem hinf hex
                          rw [execG, hgd] at hex
                          dsimp only at hex
                          unfold execAccess at hex
                          split_ifs at hex
                          rw [hi] at hex
                          simp only [exec, Thread.next, Thread.set, Outcome.next.injEq] at hex
                          obtain ⟨rfl, rfl⟩ := hex
                          refine ⟨hmem, hinf, fun _ => Nat.zero_le _, fun _ => ?_⟩
                          refine ⟨hφ, ?_, ?_⟩
                          · rw [RegFile.get_set_ne]
                            · exact h33
                            · intro h; exact hne33 (congrArg Prod.snd h).symm
                          · simp only [RegFile.get_set_self, Thread.eval, h33, Bool.true_or]
                        | _ => rw [hgd, hi] at hor; cases hor
                    | _ => rw [hgd, hi] at hor; cases hor
                -- `%p33 = true` from `o79.regs.Describes env rf` because `Sq = 0`
                have hp33_of_desc : ∀ rf : RegFile 𝕜, o79.regs.Describes env rf → rf.get (⟨33⟩ : Reg .pred) = true := by
                  intro rf hdesc
                  have hrd := hdesc .pred 33
                  rw [h79r, ho87p33] at hrd
                  have hge1 : tCtaGeQBlocks.eval env = some 1 := by
                    have hadd : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 1)).eval env = some 1 := by
                      rw [eval_add32 (a := .var (.param 0 .w32)) (b := .const 1) (va := 0) (vb := 1)
                        (by simp [SymTerm.eval, env, hSq0]) rfl]; rfl
                    have hshr : tNumQBlocks.eval env = some 0 :=
                      eval_shr_u32 (kc := 1) (k := 1) rfl (by decide) (by decide) hadd
                    rw [tCtaGeQBlocks, eval_setp_u32 (c := .ge) (va := (c.val : ℤ)) (vb := 0) rfl hshr]
                    simp [Cmp.eval]
                  have h1 := hrd 1 hge1
                  cases hb : rf.get (⟨33⟩ : Reg .pred) <;> simp [hb] at h1; rfl
                -- 2. `s79` via `safeStmtExt_splitLast_fp` + `hstep_or33 gi88`
                have hsafe_79 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ pcHolds env o76.pc ∧ o76.regs.Describes env rf)
                    s79
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨34⟩ : Reg .pred) = true) := by
                  have hgi88_s := hstep_or33 gi88 34 hgi88 (by decide)
                  have hgi88' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                      0 (fun _ => 0) (fun _ _ => False)
                      (fun φ rf => φ = 0 ∧ pcHolds env o79.pc ∧ o79.regs.Describes env rf)
                      (.instr gi88)
                      (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨34⟩ : Reg .pred) = true) :=
                    .conseq
                      (fun _ rf rf' hag ⟨h0, hp, hr⟩ =>
                        ⟨h0, hp, FpTree.Describes.regInv (fpExecStmtExt_disjoint hdisj76 hfp79) rf rf' hag hr⟩)
                      hgi88_s.regInv_post
                      (fun _ rf ⟨h0, _, hr⟩ => ⟨h0, hp33_of_desc rf hr⟩) hgi88_s (fun _ _ h => h)
                  exact safeStmtExt_splitLast_fp hb32 henv_ok hsp79 hdisj76 had79 hfp79
                    h79ex h79ops h79ros h79shs h79lps hgi88'
                -- 3. `ite c34 .skip s34E` (ELSE dead because `%p34 = true`)
                have hsafe_34 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨34⟩ : Reg .pred) = true)
                    (.ite c34 .skip s34E)
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true) := by
                  have hc34_eq : c34 = ⟨⟨34⟩, false⟩ := by
                    cases c34 with | mk p neg => cases p; simp at hc34idx hc34neg; subst hc34idx; subst hc34neg; rfl
                  refine .ite
                    (fun _ rf rf' hag ⟨h0, h33, h34⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33, hpredRegInv 34 rf rf' hag h34⟩)
                    (.conseq
                      (fun _ rf rf' hag ⟨⟨h0, h33, h34⟩, hc⟩ =>
                        ⟨⟨h0, hpredRegInv 33 rf rf' hag h33, hpredRegInv 34 rf rf' hag h34⟩,
                         by rw [hc34_eq] at hc ⊢; simp [Guard.holds] at hc ⊢; exact hpredRegInv 34 rf rf' hag hc⟩)
                      (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩)
                      (fun _ _ ⟨⟨h0, h33, _⟩, _⟩ => ⟨h0, h33⟩)
                      (.skip (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩))
                      (fun _ _ h => h))
                    (.conseq
                      (fun _ rf rf' hag ⟨⟨h0, h33, h34⟩, hc⟩ => by
                        rw [hc34_eq] at hc; simp [Guard.holds, h34] at hc)
                      (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩)
                      (fun _ _ ⟨⟨_, _, h34⟩, hc⟩ => by rw [hc34_eq] at hc; simp [Guard.holds, h34] at hc)
                      (.of_false (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩) s34E)
                      (fun _ _ h => h))
                -- 4. `s102` preserving `%p33 = true` and setting `%p37 = true`
                have hsafe_102 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true)
                    s102
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨37⟩ : Reg .pred) = true) := by
                  have hgi107_s := hstep_or33 gi107 37 hgi107 (by decide)
                  have hdisj106 : o106.regs.Disjoint adList := fpExecStmtExt_disjoint (FpTree.disjoint_empty adList) ho106
                  have hgi107' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                      0 (fun _ => 0) (fun _ _ => False)
                      (fun φ rf => (φ = 0 ∧ pcHolds env o106.pc ∧ o106.regs.Describes env rf) ∧ rf.get (⟨33⟩ : Reg .pred) = true)
                      (.instr gi107)
                      (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨37⟩ : Reg .pred) = true) :=
                    .conseq
                      (fun _ rf rf' hag ⟨⟨h0, hp, hr⟩, h33⟩ =>
                        ⟨⟨h0, hp, FpTree.Describes.regInv hdisj106 rf rf' hag hr⟩, hpredRegInv 33 rf rf' hag h33⟩)
                      hgi107_s.regInv_post
                      (fun _ _ ⟨⟨h0, _, _⟩, h33⟩ => ⟨h0, h33⟩) hgi107_s (fun _ _ h => h)
                  have hs := safeStmtExt_splitLast_nonDst (pIdx := 33) hb32 henv_ok hsp102
                    (FpTree.disjoint_empty adList) had102 hp33_nmem' ho106
                    ho106ex ho106ops ho106ros ho106shs ho106lps hgi107'
                  exact .conseq
                    (fun _ rf rf' hag ⟨h0, h33⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33⟩)
                    hs.regInv_post
                    (fun _ rf ⟨h0, h33⟩ => ⟨⟨h0, pcHolds_nil env, FpTree.Describes.empty env rf⟩, h33⟩)
                    hs (fun _ _ h => h)
                -- 5. `ite c37 .skip s37E` (ELSE dead because `%p37 = true`)
                have hsafe_37 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ rf.get (⟨33⟩ : Reg .pred) = true ∧ rf.get (⟨37⟩ : Reg .pred) = true)
                    (.ite c37 .skip s37E)
                    (fun φ _ => φ = 0) := by
                  have hc37_eq : c37 = ⟨⟨37⟩, false⟩ := by
                    cases c37 with | mk p neg => cases p; simp at hc37idx hc37neg; subst hc37idx; subst hc37neg; rfl
                  refine .ite
                    (fun _ rf rf' hag ⟨h0, h33, h37⟩ => ⟨h0, hpredRegInv 33 rf rf' hag h33, hpredRegInv 37 rf rf' hag h37⟩)
                    (.conseq
                      (fun _ rf rf' hag ⟨⟨h0, h33, h37⟩, hc⟩ =>
                        ⟨⟨h0, hpredRegInv 33 rf rf' hag h33, hpredRegInv 37 rf rf' hag h37⟩,
                         by rw [hc37_eq] at hc ⊢; simp [Guard.holds] at hc ⊢; exact hpredRegInv 37 rf rf' hag hc⟩)
                      htrueRegInv (fun _ _ ⟨⟨h0, _, _⟩, _⟩ => h0) (.skip htrueRegInv) (fun _ _ h => h))
                    (.conseq
                      (fun _ rf rf' hag ⟨⟨h0, h33, h37⟩, hc⟩ => by
                        rw [hc37_eq] at hc; simp [Guard.holds, h37] at hc)
                      htrueRegInv (fun _ _ ⟨⟨_, _, h37⟩, hc⟩ => by rw [hc37_eq] at hc; simp [Guard.holds, h37] at hc)
                      (.of_false htrueRegInv s37E) (fun _ _ h => h))
                -- 6. Combine `s76`, `ite c31`, `ite c5`, `sRet`, and prefix `s0..s4`
                have hsafe_s31E := SafeStmtExt.seq hsafe_79 (SafeStmtExt.seq hsafe_34 (SafeStmtExt.seq hsafe_102 hsafe_37))
                have hsafe_ite31 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ pcHolds env o76.pc ∧ o76.regs.Describes env rf)
                    (.ite c31 .skip (.seq s79 (.seq (.ite c34 .skip s34E) (.seq s102 (.ite c37 .skip s37E)))))
                    (fun φ _ => φ = 0) :=
                  .ite hsafe_s31E.regInv_pre
                    (.conseq
                      (fun _ rf rf' hag ⟨hp, hc⟩ => ⟨hsafe_s31E.regInv_pre _ rf rf' hag hp, by
                        cases c31 with | mk p neg =>
                          have hnot : (Ty.pred, p.idx) ∉ adList := fun hm => by have := hb32 _ hm; cases this
                          simp only [Guard.holds] at hc ⊢; rw [hag .pred p hnot]; exact hc⟩)
                      htrueRegInv (fun _ _ ⟨⟨h0, _⟩, _⟩ => h0) (.skip htrueRegInv) (fun _ _ h => h))
                    (.conseq
                      (fun _ rf rf' hag ⟨hp, hc⟩ => ⟨hsafe_s31E.regInv_pre _ rf rf' hag hp, by
                        cases c31 with | mk p neg =>
                          have hnot : (Ty.pred, p.idx) ∉ adList := fun hm => by have := hb32 _ hm; cases this
                          simp only [Guard.holds] at hc ⊢; rw [hag .pred p hnot]; exact hc⟩)
                      htrueRegInv (fun _ _ ⟨hp, _⟩ => hp) hsafe_s31E (fun _ _ h => h))
                have hsafe_tmaBranch := safeStmtExt_seq_fp_cont hb32 henv_ok hdisj5 had76 hfp76
                  h76ex h76ops h76ros h76shs h76lps hsafe_ite31
                have hp5_true : ∀ rf : RegFile 𝕜, o5.regs.Describes env rf → c5.holds rf = true := by
                  intro rf hdesc
                  have hc5_eq : c5 = ⟨⟨5⟩, false⟩ := by
                    cases c5 with | mk p neg => cases p; simp at hc5idx hc5neg; subst hc5idx; subst hc5neg; rfl
                  have hrd := hdesc .pred 5
                  rw [ho5p5] at hrd
                  have hgt1 : tidGt511.eval env = some 1 := by
                    have := eval_setp_u32 (c := .gt) (env := env) (a := .var (.sreg .tidX)) (b := .const 511) rfl rfl
                    simpa [tidGt511, Cmp.eval, show (tid.val : ℤ) > 511 by omega] using this
                  have h1 := hrd 1 hgt1
                  rw [hc5_eq]; simp only [Guard.holds, Bool.false_eq_true, ↓reduceIte]
                  cases hb : rf.get (⟨5⟩ : Reg .pred) <;> simp [hb] at h1; rfl
                have hsafe_ite5 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False)
                    (fun φ rf => φ = 0 ∧ pcHolds env o4.pc ∧ o4.regs.Describes env rf)
                    (.ite c5 (.seq s76 (.ite c31 .skip (.seq s79 (.seq (.ite c34 .skip s34E) (.seq s102 (.ite c37 .skip s37E)))))) sMath)
                    (fun φ _ => φ = 0) := by
                  rw [ho4_regs, ho4_pc]
                  exact .ite hsafe_tmaBranch.regInv_pre
                    (.conseq
                      (fun _ rf rf' hag ⟨hp, hc⟩ => ⟨hsafe_tmaBranch.regInv_pre _ rf rf' hag hp,
                        hp5_true rf' (hsafe_tmaBranch.regInv_pre _ rf rf' hag hp).2.2⟩)
                      htrueRegInv (fun _ _ ⟨hp, _⟩ => hp) hsafe_tmaBranch (fun _ _ h => h))
                    (.conseq
                      (fun _ rf rf' hag ⟨⟨_, _, hr⟩, hc⟩ => by have := hp5_true rf hr; simp [this] at hc)
                      htrueRegInv
                      (fun _ rf ⟨⟨_, _, hr⟩, hc⟩ => by have := hp5_true rf hr; simp [this] at hc)
                      (.of_false htrueRegInv sMath) (fun _ _ h => h))
                have hsafe_ret := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputBufferCellOf L M₀) (AR := AR)
                  (sp := fun _ _ => False) hb32 sRet henv_ok (fun _ h => (List.not_mem_nil h).elim)
                  (FpTree.disjoint_empty adList) hadRet hoR
                  (by rw [hoRops]; intro _ h; cases h) (by rw [hoRros]; intro _ h; cases h)
                  (by rw [hoRshs]; intro _ h; cases h) (by rw [hoRlps]; intro _ h; cases h)
                have hsafe_ret' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
                    0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) sRet (fun φ _ => 0 ≤ φ) :=
                  .conseq htrueRegInv (fun _ _ _ _ h => h)
                    (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hsafe_ret
                    (fun _ _ hpost => by rw [hoRex] at hpost; cases hpost)
                have hsafe_tail := SafeStmtExt.seq hsafe_ite5 hsafe_ret'
                have hsafe_4 := safeStmtExt_seq_fp_cont hb32 henv_ok hdisj3 had4 hfp4 h4ex h4ops h4ros h4shs h4lps hsafe_tail
                have hsafe_3 := safeStmtExt_seq_fp_cont hb32 henv_ok hdisj2 had3 hfp3 h3ex h3ops h3ros h3shs h3lps hsafe_4
                have hsafe_2 := safeStmtExt_seq_fp_cont hb32 henv_ok hdisj1 had2 hfp2 h2ex h2ops h2ros h2shs h2lps hsafe_3
                have hsafe_1 := safeStmtExt_seq_fp_cont hb32 henv_ok hdisj0 had1 hfp1 h1ex h1ops h1ros h1shs h1lps hsafe_2
                have hsafe_0 := safeStmtExt_seq_fp_cont hb32 henv_ok (FpTree.disjoint_empty adList) had0 hfp0
                  h0ex h0ops h0ros h0shs h0lps hsafe_1
                exact .conseq htrueRegInv (fun _ _ _ _ h => h)
                  (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hsafe_0 (fun _ _ h => h)
  · intro _; cases hchk

/-- TMA-warp safety when `sz₀.Sq = 0` for **arbitrary** `AR`: proves both `ite (%p34)` and
`ite (%p37)` take their `.skip` branch because `%p33 = (ctaidX ≥ (0 + 1) >> 1) = true`, so zero
TMA loads ever execute. -/
private theorem tma_warp_safe_sq0
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : MqaLogitsIn 𝕜 sz₀.Sq sz₀.H sz₀.D sz₀.Skv}
    {AR : Addr → Width → Prop}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀) (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSq0 : sz₀.Sq = 0)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
      0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) body (fun φ _ => 0 ≤ φ) :=
  tma_warp_safe_sq0_aux body checkTmaSq0_eq
    (fun p hp => stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp))
    (fun p hp => List.mem_eraseDups.mpr hp) hSp F₀ hSq0 c tid htid512

/-- Safe TMA-warp safety with `AR := InputCellOf L M₀` under `SafeMqaLaunch` (discharges all 4
TMA descriptors `64, 192, 320, 448` into `InputCellOf` when `0 < sz₀.Sq`, and uses
`tma_warp_safe_sq0` when `sz₀.Sq = 0`). -/
private theorem tma_warp_safe_input
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafeMqaLaunch sz)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) (InputCellOf L M₀) adList
      0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) body (fun φ _ => 0 ≤ φ) := by
  by_cases hSq0 : sz₀.Sq = 0
  · exact tma_warp_safe_sq0 hSp F₀ hSq0 c tid htid512
  · have hSq_pos : 0 < sz₀.Sq := by omega
    have T₀ := extract_concrete_tma hT hSp hpre₀ F₀
    have hSafe₀ := hSafe sz₀ s₀ i₀ hpre₀
    have hcluster : L.cluster = ⟨1, 1, 1⟩ := hSp.2.1
    have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
    have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by simp [Launch.cta, hcsz]
    exact tma_warp_safe_of_op_valid hSp F₀ c tid htid512 fun _ op hop => by
      cases op with
      | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedTmaOp] at hop
      | load _ _ tm cs g4 =>
        cases tm <;> simp [isAllowedTmaOp] at hop
        rename_i pval
        cases cs with
        | nil => simp [isAllowedTmaOp] at hop
        | cons c0 cs1 => cases cs1 with
          | nil => simp [isAllowedTmaOp] at hop
          | cons c1 cs2 => cases cs2 with
            | cons _ _ => simp [isAllowedTmaOp] at hop
            | nil =>
              cases g4 with
              | true => simp [isAllowedTmaOp] at hop
              | false =>
                have hpval : pval = 64 ∨ pval = 192 ∨ pval = 320 ∨ pval = 448 := by
                  by_cases h64 : pval = 64
                  · exact Or.inl h64
                  · by_cases h192 : pval = 192
                    · exact Or.inr (Or.inl h192)
                    · by_cases h320 : pval = 320
                      · exact Or.inr (Or.inr (Or.inl h320))
                      · by_cases h448 : pval = 448
                        · exact Or.inr (Or.inr (Or.inr h448))
                        · simp [isAllowedTmaOp, h64, h192, h320, h448] at hop
                rcases hpval with rfl | rfl | rfl | rfl
                · -- `tm = 64` (`tensor_map_q`)
                  intro _
                  refine ⟨64, rfl, fun xs hlen _ m hm _ => ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hcta_tmaps] at hm
                  change L.tmaps 64 = some m at hm
                  obtain ⟨mq, hmq, helem, hdims, ⟨b0, b1, hbox⟩, _, sq, hsq, _⟩ := T₀.hmq hSq_pos
                  rw [hmq] at hm; injection hm with hmeq; subst hmeq
                  cases xs with
                  | nil => simp at hlen
                  | cons x0 xs1 => cases xs1 with
                    | nil => simp at hlen
                    | cons x1 xs2 => cases xs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        intro idx _ a hpl
                        obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hsq hbox hpl
                        rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hSp hpre'
                        have hSq_eq : sz'.Sq = sz₀.Sq := by
                          have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                          injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                        rw [ha]
                        exact inputCell_q F'.hH F'.hD hmq hsq (by omega) (by omega)
                · -- `tm = 192` (`tensor_map_kv`)
                  intro _
                  refine ⟨192, rfl, fun xs hlen _ m hm _ => ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hcta_tmaps] at hm
                  change L.tmaps 192 = some m at hm
                  obtain ⟨mkv, hmkv, helem, hdims, ⟨b0, b1, hbox⟩, _, skv, hskv, _⟩ := T₀.hmkv
                  rw [hmkv] at hm; injection hm with hmeq; subst hmeq
                  cases xs with
                  | nil => simp at hlen
                  | cons x0 xs1 => cases xs1 with
                    | nil => simp at hlen
                    | cons x1 xs2 => cases xs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        intro idx _ a hpl
                        obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hskv hbox hpl
                        rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hSp hpre'
                        have hSkv_eq : sz'.Skv = sz₀.Skv := by
                          have h1 := F'.hload_4; rw [F₀.hload_4] at h1
                          injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                        rw [ha]
                        exact inputCell_kv F'.hD hmkv hskv (by omega) (by omega)
                · -- `tm = 320` (`tensor_map_kv_scales`, exact under `SafeMqaLaunch`: `Skv % 4 = 0`)
                  intro _
                  refine ⟨320, rfl, fun xs hlen _ m hm _ => ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hcta_tmaps] at hm
                  change L.tmaps 320 = some m at hm
                  obtain ⟨mkvs, hmkvs, helem, hdims, ⟨b0, b1, hbox⟩, _, skvs, hskvs, _⟩ := T₀.hmkvs
                  rw [hmkvs] at hm; injection hm with hmeq; subst hmeq
                  have hdims_safe : mkvs.dims = [sz₀.Skv, 1] := by
                    rw [hdims, show (sz₀.Skv + 3) / 4 * 4 = sz₀.Skv by have := hSafe₀.1; omega]
                  cases xs with
                  | nil => simp at hlen
                  | cons x0 xs1 => cases xs1 with
                    | nil => simp at hlen
                    | cons x1 xs2 => cases xs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        intro idx _ a hpl
                        obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims_safe hskvs hbox hpl
                        rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                        have hy0 : (x1 + ((idx / b0 % b1 : ℕ) : ℤ)).toNat = 0 := by omega
                        rw [hy0, Nat.zero_mul, Nat.add_zero] at ha
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hSp hpre'
                        have hSkv_eq : sz'.Skv = sz₀.Skv := by
                          have h1 := F'.hload_4; rw [F₀.hload_4] at h1
                          injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                        rw [ha]
                        exact inputCell_kv_scales F'.hD hmkvs (by omega)
                · -- `tm = 448` (`tensor_map_weights`)
                  intro _
                  refine ⟨448, rfl, fun xs hlen _ m hm _ => ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hcta_tmaps] at hm
                  change L.tmaps 448 = some m at hm
                  obtain ⟨mw, hmw, helem, hdims, ⟨b0, b1, hbox⟩, _, sw, hsw, hsw16⟩ := T₀.hmw hSq_pos
                  rw [hmw] at hm; injection hm with hmeq; subst hmeq
                  cases xs with
                  | nil => simp at hlen
                  | cons x0 xs1 => cases xs1 with
                    | nil => simp at hlen
                    | cons x1 xs2 => cases xs2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        intro idx _ a hpl
                        obtain ⟨h0lo, h0hi, h1lo, h1hi, ha⟩ := TensorMap.place_fst_eq_2d hdims hsw hbox hpl
                        rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hSp hpre'
                        have hSq_eq : sz'.Sq = sz₀.Sq := by
                          have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                          injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                        rw [ha]
                        exact inputCell_weights F'.hH hmw hsw hsw16 (by omega) (by omega)

/-! ## 6. Unified Multi-CTA `SGridStep*` Core & Public Theorems -/

private theorem asyncOpAllowed_mono_ad_local {AW AR : Addr → Width → Prop} {ad₁ ad₂ : List (Ty × Nat)}
    (hsub : ∀ p ∈ ad₁, p ∈ ad₂) {op : AsyncOp}
    (h : AsyncOpAllowed AW AR ad₁ op) : AsyncOpAllowed AW AR ad₂ op := by
  cases op <;> simp only [AsyncOpAllowed] at h ⊢ <;> first | exact h | exact fun r hr => hsub _ (h r hr)

private theorem sgrid_core
    {L : Launch 𝕜} {regs : Fin L.nctaid.size → Fin 640 → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AR : Addr → Width → Prop}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hBounds : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      sz.Sq < 2 ^ 31 ∧ sz.Skv < 2 ^ 31)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hKsCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 16 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    (hKeCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 24 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    (hTmaSafe : ∀ (sz₀ : Sizes) s₀ i₀
      (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
      (F₀ : ConcretePreFacts L M₀ sz₀ i₀) (c : Fin L.nctaid.size) (tid : Fin 640), 512 ≤ tid.val →
      SafeStmtExt (L.cta c.val) M₀ tid.val (OutputBufferCellOf L M₀) AR adList
        0 (fun _ => 0) (fun _ _ => False) (fun φ _ => φ = 0) body (fun φ _ => 0 ≤ φ))
    {g : SGridConfig 𝕜 L.nctaid.size 640}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputBufferCellOf L M₀) AR (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, _, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, _⟩ := hSp'
  have F₀ := extract_concrete_pre hL hSp hpre₀
  have ⟨hSq31, hSkv31⟩ := hBounds sz₀ s₀ i₀ hpre₀
  have hb32 : ∀ p ∈ adList, p.1 = B32 := fun p hp =>
    stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp)
  let Kw : Fin L.nctaid.size → Nat → Nat := fun _ w => if w < 16 then 1 else 0
  let ss : Fin L.nctaid.size → Nat → Nat → Nat := fun _ w φ => if w < 16 then shflSitesMath[φ]?.getD 0 else 0
  let sp : Fin L.nctaid.size → Nat → Nat → Val 𝕜 → Prop := fun _ w _ v =>
    if w < 16 then v.bits? .w32 = some ((w % 16 : Nat) : ℤ) ∧ v.Fits .w32 else False
  have hsafe : ∀ (c : Fin L.nctaid.size) (i : Fin 640),
      SafeStmtExt (L.cta c.val) M₀ i.val (OutputBufferCellOf L M₀) AR adList
        (Kw c (i.val / 32)) (ss c (i.val / 32)) (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => Kw c (i.val / 32) ≤ φ) := by
    intro c tid
    by_cases hw : tid.val / 32 < 16
    · have hlt512 : tid.val < 512 := by omega
      simpa [Kw, ss, sp, hw] using math_warp_safe (AR := AR) hL hSp hpre₀ F₀ hSq31 hSkv31
        hNoStraddle (hKsCells sz₀ s₀ i₀ hpre₀) (hKeCells sz₀ s₀ i₀ hpre₀) c tid hlt512
    · have hge512 : 512 ≤ tid.val := by omega
      simpa [Kw, ss, sp, hw] using hTmaSafe sz₀ s₀ i₀ hpre₀ F₀ c tid hge512
  obtain ⟨_, hinv⟩ := sgrid_ext_sound (Kw := Kw) (ss := ss) (sp := sp) hb32 hm8 hsafe g hsteps
  refine ⟨fun a hfar_mem => ?_,
    fun c op hop => asyncOpAllowed_mono_ad_local (fun p hp => List.mem_eraseDups.mp hp) (hinv.inflight c op hop)⟩
  change g.global.rd a = M₀.rd a
  have hfar_aw : ∀ b w, OutputBufferCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inr (haw sz₀ s₀ i₀ hpre₀))
    dsimp only [Addr] at *
    rcases h with h | h
    · right; exact_mod_cast h
    · left; exact_mod_cast h
  exact hinv.mem.rd_eq_of_far8 hm8 hfar_aw (fun base d lo hi => hNoStraddle a base d lo hi)

/-- **Unconditional Concrete Multi-CTA `SGridStep*` Global Frame Theorem** for DeepGEMM
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`): holds for **all** `sz.Sq < 2 ^ 31 ∧ sz.Skv < 2 ^ 31`
(NO `Skv % 4 = 0` alignment needed — even when `tensor_map_kv_scales` overreads past `kv_sf`,
global memory outside `logits`'s `OutputBufferCell` is never modified). -/
theorem sgrid_frame
    {L : Launch 𝕜} {regs : Fin L.nctaid.size → Fin 640 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hBounds : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      sz.Sq < 2 ^ 31 ∧ sz.Skv < 2 ^ 31)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hKsCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 16 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    (hKeCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 24 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 640}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) :=
  (sgrid_core (AR := fun _ _ => True) hL hSp hBounds hm8 hNoStraddle hKsCells hKeCells
    (fun _ _ _ _ F₀ c tid hge => tma_warp_safe_trivial hSp F₀ c tid hge) hsteps).1

/-- **Safe-Domain Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem** for DeepGEMM
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`): under `SafeMqaLaunch` (`sz.Skv % 4 = 0 ∧ sz.Sq * 64 < 2 ^ 31 ∧ sz.Skv < 2 ^ 31`),
proves BOTH:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (OutputBufferCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op`
   (every in-flight TMA/async read stays strictly inside `InputCellOf`, covering `q`, `weights`,
   `tensor_map_kv`, and `tensor_map_kv_scales`). -/
theorem sgrid_frame_and_footprint_safe
    {L : Launch 𝕜} {regs : Fin L.nctaid.size → Fin 640 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafeMqaLaunch sz)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hKsCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 16 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    (hKeCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ r : Fin sz.Sq, ∃ v, M₀.rd ((paramInt L 24 .w64).toNat + r.val * 4) = some ⟨.w32, v⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 640}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputBufferCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op :=
  sgrid_core (AR := InputCellOf L M₀) hL hSp
    (fun sz s i hp => by obtain ⟨_, hSq64, hSkv⟩ := hSafe sz s i hp; exact ⟨by omega, hSkv⟩)
    hm8 hNoStraddle hKsCells hKeCells
    (fun _ _ _ hpre₀ F₀ c tid hge => tma_warp_safe_input hL hT hSp hpre₀ F₀ hSafe c tid hge)
    hsteps

end ConcreteProof

#print axioms sgrid_frame
#print axioms sgrid_frame_and_footprint_safe

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Concrete
