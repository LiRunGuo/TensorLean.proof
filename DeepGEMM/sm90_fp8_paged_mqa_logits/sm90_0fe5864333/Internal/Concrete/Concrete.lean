import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits.sm90.sm90_fp8_paged_mqa_logits
import Reconstruct.StmtElab
import Reconstruct.StructuralCert
import Reconstruct.FootprintCertExt
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `sm90_fp8_paged_mqa_logits` (`0fe5864333`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`) concrete operational proof connecting
the compiled PTX (`stmt_of% ptx` → `SGridStep*`) of
`deep_gemm::sm90_fp8_paged_mqa_logits<1, 64, 128, 64, false, false, 3, 3, 256, 128, 512, float>`
(`ntid = 640`, 16 math warps `tid < 512` + 4 TMA warps `tid ≥ 512`) directly to:

1. `sgrid_frame`: Concrete multi-CTA `SGridStep*` global memory frame
   `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` under `SafePagedMqaLaunch` (matching
   `0fe5864333/Structural/Structural.lean` and `0fe5864333/Disproof/Disproof.lean`, excluding the
   verified all-zero `context_lens` OOB read at `site 106`). Note that the redundant intra-warp
   write-write race at `st.global.f32` (`sites 625, 626`) writes strictly inside `OutputCellOf`
   and therefore does not violate global memory `frame`.
2. `sgrid_frame_and_footprint_safe`: Under `SafePagedMqaLaunch` (+ exact `.w32` `block_table`
   cell layout), proves **both** `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` **and**
   `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op`,
   covering all 4 TMA descriptors (`tensor_map_q`, `tensor_map_weights`, 3D `tensor_map_kv`, and
   2D `tensor_map_kv_scales`) by tracking the TMA warp scheduler loop (`site 183`), `block_table`
   loads (`site 255`), and warp-lockstep page-index broadcast `shfl.sync.idx` (`site 258`). -/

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
open _ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
  (sm90_fp8_paged_mqa_logits_spec Sm90PagedMqaLogitsIn PagedMqaLogitsIn)

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Concrete

private def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `sm90_fp8_paged_mqa_logits` (`0fe5864333`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_"

/-! ## 1. Pure AST Decomposition & Kernel-Checked `fpExecStmtExt` Certificates -/

private def adList : List (Ty × Nat) :=
  [620, 619, 618, 617, 616, 615, 614, 613, 612, 611, 610, 609, 608, 607, 606, 605,
   604, 603, 602, 601, 600, 599, 598, 597, 596, 595, 594, 593, 637, 638, 639, 640].map (B32, ·)

/-- Split a `.seq`-nested statement at a unique instruction site. -/
private def splitAtSite (target : Nat) : Stmt → Option (Stmt × GInstr × Stmt)
  | .instr gi => if gi.site == target then some (.skip, gi, .skip) else none
  | .seq s1 s2 =>
    match splitAtSite target s1 with
    | some (a, gi, b) => some (a, gi, match b with | .skip => s2 | _ => .seq b s2)
    | none =>
      match splitAtSite target s2 with
      | some (a, gi, b) => some (match a with | .skip => s1 | _ => .seq s1 a, gi, b)
      | none => none
  | _ => none

/-! ### 1a. Shared Symbolic Terms -/

private def tWarpId : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def tRoleId : SymTerm :=
  .app3 .selp
    (.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 511))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 4294966784))
      (.const 5))
    (.app2 (.shr ⟨.u, .w32⟩) tWarpId (.const 2))

private def tP13 : SymTerm :=
  .app2 (.setp .gt ⟨.u, .w32⟩) tWarpId (.const 15)

private def tSchedBase : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 48 .w64))
    (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 8))

private def tSchedNext : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) tSchedBase (.const 8)

private def tCtxAddr (qTerm : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 16 .w64))
    (.app2 (.mulWide ⟨.u, .w32⟩) qTerm (.const 4))

private def tShl2 (x : SymTerm) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) x (.const 2)

private def tCeilDiv64 (x : SymTerm) : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) x (.const 63)) (.const 6)

private def tAdd1 (x : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) x (.const 1)

private def tAdd4 (x : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) x (.const 4)

private def tEq32 (a b : SymTerm) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w32⟩) a b

private def tNe32 (a b : SymTerm) : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩) a b

private def tLtU32 (a b : SymTerm) : SymTerm :=
  .app2 (.setp .lt ⟨.u, .w32⟩) a b

private def tGeU32 (a b : SymTerm) : SymTerm :=
  .app2 (.setp .ge ⟨.u, .w32⟩) a b

private def tDoneAdv (nextQ endQ endKv : SymTerm) : SymTerm :=
  .app2 (.pbin .and)
    (tGeU32 nextQ endQ)
    (.app2 (.pbin .or) (tNe32 nextQ endQ) (tEq32 endKv (.const 0)))

private def tPairEq (q kv endQ endKv : SymTerm) : SymTerm :=
  .app2 (.pbin .and) (tEq32 q endQ) (tEq32 kv endKv)

private def tCvtU32U64 (x : SymTerm) : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64) x

private def tLaneDiv4 : SymTerm :=
  tCvtU32U64 (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .laneid)) (.const 2))

private def tMathStoreAddr0 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 24 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.iter 10)) (.var (.param 4 .w32)))
          (tCvtU32U64
            (.app2 (.ibin .or ⟨.b, .w32⟩)
              (.app2 (.shl ⟨.b, .w32⟩)
                (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 11)) (.var (.iter 14)))
                (.const 6))
              (.var (.iter 15)))))
        (.var (.iter 16)))
      (.const 2))

private def tMathStoreAddr32 : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) tMathStoreAddr0 (.const 32)

private def tBtAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 32 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
          (tCvtU32U64 (.var (.iter 10)))
          (tCvtU32U64 (.var (.param 8 .w32))))
        (tCvtU32U64 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11)))))
      (.const 2))

private def tCacheHit : SymTerm :=
  .app2 (.pbin .and)
    (tNe32 (.var (.iter 11)) (.const 0))
    (tNe32 (.var (.iter 16)) (.const 32))

private def tRefillPage : SymTerm :=
  .app3 .selp
    (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12)))
    (.const 0)
    (.var (.iter 20))

private def tShflSrc258 : SymTerm :=
  .app3 .selp tCacheHit (.var (.iter 17)) tRefillPage

/-! ### 1b. Small Live-In `FpTree` Seeds -/

private def rMathIn : FpTree :=
  FpTree.empty
    |>.set adList B32 659  (.var (.iter 30))
    |>.set adList B32 661  (.var (.iter 31))
    |>.set adList B32 734  (.var (.param 4 .w32))
    |>.set adList B32 736  (.var (.sreg .laneid))
    |>.set adList B32 1011 (.var (.iter 1))
    |>.set adList B32 1007 (.var (.iter 32))
    |>.set adList B32 1013 (.var (.iter 33))
    |>.set adList B32 789  (.var (.iter 3))
    |>.set adList B32 790  (.var (.iter 4))
    |>.set adList B32 669  (.var (.iter 34))
    |>.set adList B64 5    (.var (.param 16 .w64))
    |>.set adList B64 15   (.var (.param 24 .w64))

private def r343In : FpTree :=
  FpTree.empty
    |>.set adList B32 1011 (.var (.iter 10))
    |>.set adList B32 1007 (.var (.iter 11))
    |>.set adList B32 1013 (.var (.iter 12))
    |>.set adList B32 789  (.var (.iter 3))
    |>.set adList B32 790  (.var (.iter 4))
    |>.set adList B32 669  (.var (.iter 13))
    |>.set adList B32 661  (.var (.iter 14))
    |>.set adList B32 671  (.var (.iter 15))
    |>.set adList B32 734  (.var (.param 4 .w32))
    |>.set adList B64 5    (.var (.param 16 .w64))
    |>.set adList B64 7    (.var (.iter 16))
    |>.set adList B64 81   (.var (.param 24 .w64))

private def rTmaFrameIn : FpTree :=
  FpTree.empty
    |>.set adList B64 18 (.const 64)
    |>.set adList B64 19 (.const 192)
    |>.set adList B64 20 (.const 320)
    |>.set adList B64 21 (.const 448)

private def rTmaIn : FpTree :=
  FpTree.empty
    |>.set adList B32 661  (.var (.iter 30))
    |>.set adList B32 735  (.var (.param 8 .w32))
    |>.set adList B32 736  (.var (.sreg .laneid))
    |>.set adList B32 1011 (.var (.iter 1))
    |>.set adList B32 1007 (.var (.iter 31))
    |>.set adList B32 1013 (.var (.iter 32))
    |>.set adList B32 789  (.var (.iter 3))
    |>.set adList B32 790  (.var (.iter 4))
    |>.set adList B32 669  (.var (.iter 33))
    |>.set adList B64 5    (.var (.param 16 .w64))
    |>.set adList B64 16   (.var (.param 32 .w64))
    |>.set adList B64 18   (.const 64)
    |>.set adList B64 19   (.const 192)
    |>.set adList B64 20   (.const 320)
    |>.set adList B64 21   (.const 448)

private def r183In : FpTree :=
  FpTree.empty
    |>.set adList B32 1011 (.var (.iter 10))
    |>.set adList B32 1007 (.var (.iter 11))
    |>.set adList B32 1013 (.var (.iter 12))
    |>.set adList B32 1034 (.var (.iter 13))
    |>.set adList B32 1035 (.var (.iter 14))
    |>.set adList B32 1036 (.var (.iter 15))
    |>.set adList B32 1032 (.var (.iter 16))
    |>.set adList B32 1033 (.var (.iter 17))
    |>.set adList B32 701  (.var (.iter 18))
    |>.set adList B32 789  (.var (.iter 3))
    |>.set adList B32 790  (.var (.iter 4))
    |>.set adList B32 669  (.var (.iter 19))
    |>.set adList B64 5    (.var (.param 16 .w64))
    |>.set adList B64 8    (tCvtU32U64 (.var (.param 8 .w32)))
    |>.set adList B64 9    (.const 192)
    |>.set adList B64 10   (.const 320)
    |>.set adList B64 11   (.const 64)
    |>.set adList B64 12   (.const 448)
    |>.set adList B64 13   (.var (.param 32 .w64))

private def roPreHints : List FpRoLoadHint := [
  { site := 100, varIds := [1, 2] },
  { site := 101, varIds := [3, 4] },
  { site := 106, varIds := [5] }
]

/-! ### 1c. Pure Kernel-Checked Certificate Extractors (`:= rfl`) -/

private def isAllowedTmaOp : SymTmaOp → Bool
  | .load _ _ (.const 64)  [_, _]    false => true
  | .load _ _ (.const 192) [_, _, _] false => true
  | .load _ _ (.const 320) [_, _]    false => true
  | .load _ _ (.const 448) [_, _]    false => true
  | _ => false

private def isAllowedQWTmaOp : SymTmaOp → Bool
  | .load _ _ (.const 64)  [_, _] false => true
  | .load _ _ (.const 448) [_, _] false => true
  | _ => false

private def isAllowedKvTmaOp : SymTmaOp → Bool
  | .load _ _ (.const 192) [.const 0, .const 0, .var (.iter 21)] false => true
  | .load _ _ (.const 320) [.const 0, .var (.iter 21)]           false => true
  | _ => false

private def checkTmaLoopFrame : SymLoopVCExt → Bool
  | .mk _ _ [] _ _ [] _ _ _ ops [] [] => ops.all isAllowedTmaOp
  | _ => false

private abbrev RoProj := Nat × SymTerm × ITy × Width × List Nat × List SymTerm

private def projectRo (ro : SymRoLoad) : RoProj :=
  (ro.site, ro.addr, ro.loadTy, ro.dstWidth, ro.varIds, ro.pc)

private abbrev StoreProj := Nat × List SymTerm × SymTerm × Width × Nat

private def projectStore : SymTmaOp → Option StoreProj
  | .memStore site pc addr w cnt => some (site, pc, addr, w, cnt)
  | _ => none

private structure PreCert where
  ok        : Bool
  o0a737    : SymTerm
  o0a740    : SymTerm
  oMid750   : SymTerm
  oMid740   : SymTerm
  preRos    : List RoProj
  preP13    : SymTerm
  pre659    : SymTerm
  pre661    : SymTerm
  pre734    : SymTerm
  pre735    : SymTerm
  pre736    : SymTerm
  pre1011   : SymTerm
  pre1007   : SymTerm
  pre1013   : SymTerm
  pre789    : SymTerm
  pre790    : SymTerm
  pre669    : SymTerm
  preB64_5  : SymTerm
  preB64_15 : SymTerm
  preB64_16 : SymTerm
  preB64_18 : SymTerm
  preB64_19 : SymTerm
  preB64_20 : SymTerm
  preB64_21 : SymTerm

/-- Check 1: Top-level spine, shared preamble split cleanly at `shfl.idx` sites `17` and `42`,
and exit `sRet` (`site 635`). -/
private def extractPreCert (s : Stmt) : Option PreCert :=
  match s with
  | .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 _ _) sRet))))) =>
    match splitAtSite 17 s0, splitAtSite 42 s2 with
    | some (s0a, gi17, s0b), some (s2a, gi42, s2b) =>
      let sMid := Stmt.seq s0b (.seq s1 s2a)
      let sPost42 := Stmt.seq s2b (.seq s3 s4)
      match fpExecStmtExt adList [] [] [] [] .empty [] 0 s0a,
            fpExecStmtExt adList [] [] [] [] .empty [] 0 sRet with
      | some o0a, some oRet =>
        let rAfter17 := (o0a.regs.set adList B32 659 tWarpId).havoc [(.pred, 4)]
        match fpExecStmtExt adList [] [] [] [] rAfter17 [] 0 sMid with
        | some oMid42 =>
          let rAfter42 := (oMid42.regs.set adList B32 661 tRoleId).havoc [(.pred, 8)]
          match fpExecStmtExt adList [] [] roPreHints [] rAfter42 [] 0 sPost42 with
          | some oPre =>
            let gi17Ok := match gi17.guard, gi17.instr with
              | none, .shfl .idx d (some p) (.reg a) _ _ (.reg mk) =>
                gi17.site == 17 && d.idx == 659 && p.idx == 4 && a.idx == 737 && mk.idx == 740
              | _, _ => false
            let gi42Ok := match gi42.guard, gi42.instr with
              | none, .shfl .idx d (some p) (.reg a) _ _ (.reg mk) =>
                gi42.site == 42 && d.idx == 661 && p.idx == 8 && a.idx == 750 && mk.idx == 740
              | _, _ => false
            let ok :=
              (c13.pred.idx == 13) && !c13.neg &&
              gi17Ok && gi42Ok &&
              stmtNoPrefixHazard [17, 42, 258] s0a &&
              stmtNoPrefixHazard [17, 42, 258] sMid &&
              stmtNoPrefixHazard [17, 42, 258] sPost42 &&
              !o0a.exited && o0a.ops.isEmpty && o0a.roLoads.isEmpty && o0a.shfls.isEmpty && o0a.loops.isEmpty && o0a.pc.isEmpty &&
              !oMid42.exited && oMid42.ops.isEmpty && oMid42.roLoads.isEmpty && oMid42.shfls.isEmpty && oMid42.loops.isEmpty && oMid42.pc.isEmpty &&
              !oPre.exited && oPre.ops.isEmpty && oPre.shfls.isEmpty && oPre.loops.isEmpty && oPre.pc.isEmpty &&
              oRet.exited && oRet.ops.isEmpty && oRet.roLoads.isEmpty && oRet.shfls.isEmpty && oRet.loops.isEmpty
            some {
              ok        := ok
              o0a737    := o0a.regs.get B32 737
              o0a740    := o0a.regs.get B32 740
              oMid750   := oMid42.regs.get B32 750
              oMid740   := oMid42.regs.get B32 740
              preRos    := oPre.roLoads.map projectRo
              preP13    := oPre.regs.get .pred 13
              pre659    := oPre.regs.get B32 659
              pre661    := oPre.regs.get B32 661
              pre734    := oPre.regs.get B32 734
              pre735    := oPre.regs.get B32 735
              pre736    := oPre.regs.get B32 736
              pre1011   := oPre.regs.get B32 1011
              pre1007   := oPre.regs.get B32 1007
              pre1013   := oPre.regs.get B32 1013
              pre789    := oPre.regs.get B32 789
              pre790    := oPre.regs.get B32 790
              pre669    := oPre.regs.get B32 669
              preB64_5  := oPre.regs.get B64 5
              preB64_15 := oPre.regs.get B64 15
              preB64_16 := oPre.regs.get B64 16
              preB64_18 := oPre.regs.get B64 18
              preB64_19 := oPre.regs.get B64 19
              preB64_20 := oPre.regs.get B64 20
              preB64_21 := oPre.regs.get B64 21
            }
          | none => none
        | none => none
      | _, _ => none
    | _, _ => none
  | _ => none

private def expectedPreCert : PreCert := {
  ok        := true
  o0a737    := tWarpId
  o0a740    := .const 4294967295
  oMid750   := tRoleId
  oMid740   := .const 4294967295
  preRos    := [
    (100, tSchedBase, ⟨.u, .w32⟩, .w32, [1, 2], []),
    (101, tSchedNext, ⟨.u, .w32⟩, .w32, [3, 4], []),
    (106, tCtxAddr (.var (.iter 1)), ⟨.u, .w32⟩, .w32, [5], [])
  ]
  preP13    := tP13
  pre659    := tWarpId
  pre661    := tRoleId
  pre734    := .var (.param 4 .w32)
  pre735    := .var (.param 8 .w32)
  pre736    := .var (.sreg .laneid)
  pre1011   := .var (.iter 1)
  pre1007   := tShl2 (.var (.iter 2))
  pre1013   := tCeilDiv64 (.var (.iter 5))
  pre789    := .var (.iter 3)
  pre790    := .var (.iter 4)
  pre669    := tShl2 (.var (.iter 4))
  preB64_5  := .var (.param 16 .w64)
  preB64_15 := .var (.param 24 .w64)
  preB64_16 := .var (.param 32 .w64)
  preB64_18 := .const 64
  preB64_19 := .const 192
  preB64_20 := .const 320
  preB64_21 := .const 448
}

private def tWarpMask : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.iter 30)) (.const 4))
    (.const 48)

private structure MathCert where
  ok        : Bool
  p16       : SymTerm
  r332Regs  : List SymTerm
  bStores   : Option (List StoreProj)
  bRos      : List RoProj
  bPostRegs : List SymTerm

/-- Check 2: Math branch (`s325`, `s332`, and math loop body `b343`). -/
private def extractMathCert (s : Stmt) : Option MathCert :=
  match s with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq (.ite _ _ sMath) _))))) =>
    match sMath with
    | .seq s325 (.ite c16 .skip (.seq s332 (.doWhile b343 c343))) =>
      match fpExecStmtExt adList [] [] [] [] rMathIn [] 0 s325,
            fpExecStmtExt adList [] [] [{ site := 359, varIds := [20] }] [] r343In [] 0 b343 with
      | some o325, some ob =>
        match fpExecStmtExt adList [] [] [] [] o325.regs [] 0 s332 with
        | some o332 =>
          let ok :=
            (c16.pred.idx == 16) && !c16.neg &&
            (c343.pred.idx == 31) && c343.neg &&
            !o325.exited && o325.ops.isEmpty && o325.roLoads.isEmpty && o325.shfls.isEmpty && o325.loops.isEmpty &&
            !o332.exited && o332.ops.isEmpty && o332.roLoads.isEmpty && o332.shfls.isEmpty && o332.loops.isEmpty &&
            !ob.exited && ob.shfls.isEmpty && ob.loops.isEmpty
          some {
            ok := ok
            p16 := o325.regs.get .pred 16
            r332Regs := [
              o332.regs.get B32 1011, o332.regs.get B32 1007, o332.regs.get B32 1013,
              o332.regs.get B32 789,  o332.regs.get B32 790,  o332.regs.get B32 669,
              o332.regs.get B32 661,  o332.regs.get B32 671,  o332.regs.get B32 734,
              o332.regs.get B64 5,    o332.regs.get B64 7,    o332.regs.get B64 81
            ]
            bStores := ob.ops.mapM projectStore
            bRos := ob.roLoads.map projectRo
            bPostRegs := [
              ob.regs.get B32 1011, ob.regs.get B32 1007, ob.regs.get B32 1013,
              ob.regs.get .pred 31,
              ob.regs.get B32 789,  ob.regs.get B32 790,  ob.regs.get B32 669,
              ob.regs.get B32 661,  ob.regs.get B32 671,  ob.regs.get B32 734,
              ob.regs.get B64 5,    ob.regs.get B64 7,    ob.regs.get B64 81
            ]
          }
        | none => none
      | _, _ => none
    | _ => none
  | _ => none

private def expectedMathCert : MathCert :=
  let condStay := tLtU32 (tAdd4 (.var (.iter 11))) (.var (.iter 12))
  let nextQ := tAdd1 (.var (.iter 10))
  let endKvShl := tShl2 (.var (.iter 4))
  let condDoneAdv := tDoneAdv nextQ (.var (.iter 3)) endKvShl
  let postQ  := SymTerm.app3 .selp condStay (.var (.iter 10)) nextQ
  let postKv := SymTerm.app3 .selp condStay (tAdd4 (.var (.iter 11))) (.const 0)
  let postNb := SymTerm.app3 .selp condStay (.var (.iter 12))
    (.app3 .selp condDoneAdv (.var (.iter 12)) (tCeilDiv64 (.var (.iter 20))))
  {
    ok := true
    p16 := tPairEq (.var (.iter 1)) (.var (.iter 32)) (.var (.iter 3)) (.var (.iter 34))
    r332Regs := [
      .var (.iter 1), .var (.iter 32), .var (.iter 33),
      .var (.iter 3), .var (.iter 4),  .var (.iter 34),
      .var (.iter 31), tWarpMask, .var (.param 4 .w32),
      .var (.param 16 .w64), tLaneDiv4, .var (.param 24 .w64)
    ]
    bStores := some [
      (625, [], tMathStoreAddr0,  .w32, 1),
      (626, [], tMathStoreAddr32, .w32, 1)
    ]
    bRos := [
      (359, tCtxAddr nextQ, ⟨.u, .w32⟩, .w32, [20], [.app1 .pnot condDoneAdv, .app1 .pnot condStay])
    ]
    bPostRegs := [
      postQ, postKv, postNb,
      tPairEq postQ postKv (.var (.iter 3)) endKvShl,
      .var (.iter 3), .var (.iter 4), .var (.iter 13),
      .var (.iter 14), .var (.iter 15), .var (.param 4 .w32),
      .var (.param 16 .w64), .var (.iter 16), .var (.param 24 .w64)
    ]
  }

/-- Check 3: Lightweight TMA-branch frame certificate (zero global writes in TMA warps). -/
private def checkTmaFrameCert (s : Stmt) : Bool :=
  match s with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq (.ite _ sTma _) _))))) =>
    match fpExecStmtExt adList [{ site := 183, iterVar := 0, invModified := [] }] [] [] [] rTmaFrameIn [] 0 sTma with
    | some ot =>
      !ot.exited && ot.roLoads.isEmpty && ot.shfls.isEmpty &&
      ot.ops.all isAllowedTmaOp && ot.loops.all checkTmaLoopFrame
    | none => false
  | _ => false

private structure TmaFootprintCert where
  ok         : Bool
  p32        : SymTerm
  midRos     : List RoProj
  p74        : SymTerm
  o169Regs   : List SymTerm
  preRos     : List RoProj
  pre1033    : SymTerm
  pre974     : SymTerm
  postRos    : List RoProj
  postRegs   : List SymTerm

/-- Check 4: Full TMA-branch footprint certificate (all 4 TMA maps + `block_table` + `shfl.idx 258`). -/
private def extractTmaFootprintCert (s : Stmt) : Option TmaFootprintCert :=
  match s with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq (.ite _ sTma _) _))))) =>
    match sTma with
    | .seq s111 (.ite c32 .skip (.seq s114 (.seq sIte36 (.seq s143 (.seq sIte74a (.ite c74b .skip (.seq s169 (.doWhile b183 c183)))))))) =>
      let sTmaMid := Stmt.seq s114 (.seq sIte36 (.seq s143 sIte74a))
      match splitAtSite 258 b183,
            fpExecStmtExt adList [] [] [] [] rTmaIn [] 0 s111 with
      | some (bPre, gi258, bPost), some o111 =>
        match fpExecStmtExt adList [] [] [{ site := 139, varIds := [6] }] [] o111.regs [] 0 sTmaMid,
              fpExecStmtExt adList [] [] [{ site := 255, varIds := [20] }] [] r183In [] 0 bPre with
        | some oMid, some obPre =>
          let rPostIn := (obPre.regs.set adList B32 723 (.var (.iter 21))).havoc [(.pred, 2)]
          match fpExecStmtExt adList [] [] [] [] oMid.regs [] 0 s169,
                fpExecStmtExt adList [] [] [{ site := 317, varIds := [22] }] [] rPostIn [] 0 bPost with
          | some o169, some obPost =>
            let gi258Ok := match gi258.guard, gi258.instr with
              | none, .shfl .idx d (some p) (.reg a) (.reg b) _ (.reg mk) =>
                gi258.site == 258 && d.idx == 723 && p.idx == 2 && a.idx == 1033 && b.idx == 1032 && mk.idx == 974
              | _, _ => false
            let ok :=
              (c32.pred.idx == 32) && !c32.neg &&
              (c74b.pred.idx == 74) && !c74b.neg &&
              (c183.pred.idx == 73) && !c183.neg &&
              gi258Ok &&
              stmtNoPrefixHazard [17, 42, 258] s111 &&
              stmtNoPrefixHazard [17, 42, 258] sTmaMid &&
              stmtNoPrefixHazard [17, 42, 258] s169 &&
              stmtNoPrefixHazard [17, 42, 258] bPre &&
              stmtNoPrefixHazard [17, 42, 258] bPost &&
              !o111.exited && o111.ops.isEmpty && o111.roLoads.isEmpty && o111.shfls.isEmpty && o111.loops.isEmpty &&
              !oMid.exited && oMid.shfls.isEmpty && oMid.loops.isEmpty && oMid.ops.all isAllowedQWTmaOp &&
              !o169.exited && o169.ops.isEmpty && o169.roLoads.isEmpty && o169.shfls.isEmpty && o169.loops.isEmpty &&
              !obPre.exited && obPre.shfls.isEmpty && obPre.loops.isEmpty && obPre.ops.all isAllowedQWTmaOp &&
              obPre.regs.noVar (.iter 21) &&
              !obPost.exited && obPost.shfls.isEmpty && obPost.loops.isEmpty && obPost.ops.all isAllowedKvTmaOp
            some {
              ok := ok
              p32 := o111.regs.get .pred 32
              midRos := oMid.roLoads.map projectRo
              p74 := oMid.regs.get .pred 74
              o169Regs := [
                o169.regs.get B32 1011, o169.regs.get B32 1007, o169.regs.get B32 1013,
                o169.regs.get B32 1034, o169.regs.get B32 1035, o169.regs.get B32 1036,
                o169.regs.get B32 1032, o169.regs.get B32 701,
                o169.regs.get B32 789,  o169.regs.get B32 790,  o169.regs.get B32 669,
                o169.regs.get B64 5,    o169.regs.get B64 8,
                o169.regs.get B64 9,    o169.regs.get B64 10,
                o169.regs.get B64 11,   o169.regs.get B64 12,   o169.regs.get B64 13
              ]
              preRos := obPre.roLoads.map projectRo
              pre1033 := obPre.regs.get B32 1033
              pre974 := obPre.regs.get B32 974
              postRos := obPost.roLoads.map projectRo
              postRegs := [
                obPost.regs.get B32 1011, obPost.regs.get B32 1007, obPost.regs.get B32 1013,
                obPost.regs.get B32 1034, obPost.regs.get B32 1035, obPost.regs.get B32 1036,
                obPost.regs.get B32 1032, obPost.regs.get B32 1033, obPost.regs.get B32 701,
                obPost.regs.get B32 789,  obPost.regs.get B32 790,  obPost.regs.get B32 669,
                obPost.regs.get B64 5,    obPost.regs.get B64 8,
                obPost.regs.get B64 9,    obPost.regs.get B64 10,
                obPost.regs.get B64 11,   obPost.regs.get B64 12,   obPost.regs.get B64 13,
                obPost.regs.get .pred 73
              ]
            }
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _ => none
  | _ => none

private def tLaneOff : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 30)) (tShl2 (.var (.sreg .laneid)))

private def expectedTmaFootprintCert : TmaFootprintCert :=
  let pEmpty0 := tPairEq (.var (.iter 1)) (.var (.iter 31)) (.var (.iter 3)) (.var (.iter 33))
  let cStay0  := tLtU32 (tAdd4 (.var (.iter 31))) (.var (.iter 32))
  let nq0     := tAdd1 (.var (.iter 1))
  let cLt0    := tLtU32 nq0 (.var (.iter 3))
  let cDone0  := SymTerm.app2 (.pbin .or) (tNe32 nq0 (.var (.iter 3))) (tEq32 (.var (.iter 33)) (.const 0))
  let midNxtQ := SymTerm.app3 .selp pEmpty0 (.var (.iter 1))
    (.app3 .selp cStay0 (.var (.iter 1)) nq0)
  let midNxtKv := SymTerm.app3 .selp pEmpty0 (.var (.iter 31))
    (.app3 .selp cStay0 (tAdd4 (.var (.iter 31))) (.const 0))
  let midNxtNb := SymTerm.app3 .selp pEmpty0 (.var (.iter 32))
    (.app3 .selp cStay0 (.var (.iter 32))
      (.app3 .selp cLt0 (tCeilDiv64 (.var (.iter 6)))
        (.app3 .selp cDone0 (.var (.iter 32)) (tCeilDiv64 (.var (.iter 6))))))
  let pNxtEnd := tPairEq (.var (.iter 13)) (.var (.iter 14)) (.var (.iter 3)) (.var (.iter 19))
  let cStay1  := tLtU32 (tAdd4 (.var (.iter 14))) (.var (.iter 15))
  let nq1     := tAdd1 (.var (.iter 13))
  let cDone1  := tDoneAdv nq1 (.var (.iter 3)) (.var (.iter 19))
  let postNxtQ := SymTerm.app3 .selp pNxtEnd (.var (.iter 3))
    (.app3 .selp cStay1 (.var (.iter 13)) nq1)
  let postNxtKv := SymTerm.app3 .selp pNxtEnd (.var (.iter 19))
    (.app3 .selp cStay1 (tAdd4 (.var (.iter 14))) (.const 0))
  let postNxtNb := SymTerm.app3 .selp pNxtEnd (.var (.iter 15))
    (.app3 .selp cStay1 (.var (.iter 15))
      (.app3 .selp cDone1 (.var (.iter 15)) (tCeilDiv64 (.var (.iter 22)))))
  let postCi := tAdd1 (.app3 .selp tCacheHit (.var (.iter 16)) (.const 0))
  {
    ok := true
    p32 := .app2 (.setp .gt ⟨.u, .w32⟩) (.var (.iter 30)) (.const 3)
    midRos := [
      (139, tCtxAddr nq0, ⟨.u, .w32⟩, .w32, [6], [cLt0, .app1 .pnot cStay0, .app1 .pnot pEmpty0]),
      (139, tCtxAddr nq0, ⟨.u, .w32⟩, .w32, [6], [.app1 .pnot cDone0, .app1 .pnot cLt0, .app1 .pnot cStay0, .app1 .pnot pEmpty0])
    ]
    p74 := .app3 .selp pEmpty0 (.const 1) (.const 0)
    o169Regs := [
      .var (.iter 1), .var (.iter 31), .var (.iter 32),
      midNxtQ, midNxtKv, midNxtNb,
      .const 32, tLaneOff,
      .var (.iter 3), .var (.iter 4), .var (.iter 33),
      .var (.param 16 .w64), tCvtU32U64 (.var (.param 8 .w32)),
      .const 192, .const 320, .const 64, .const 448, .var (.param 32 .w64)
    ]
    preRos := [
      (255, tBtAddr, ⟨.u, .w32⟩, .w32, [20],
        [.app1 .pnot (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12))),
         .app1 .pnot tCacheHit])
    ]
    pre1033 := tShflSrc258
    pre974 := .const 4294967295
    postRos := [
      (317, tCtxAddr nq1, ⟨.u, .w32⟩, .w32, [22], [.app1 .pnot cDone1, .app1 .pnot cStay1, .app1 .pnot pNxtEnd])
    ]
    postRegs := [
      .var (.iter 13), .var (.iter 14), .var (.iter 15),
      postNxtQ, postNxtKv, postNxtNb,
      postCi, tShflSrc258, .var (.iter 18),
      .var (.iter 3), .var (.iter 4), .var (.iter 19),
      .var (.param 16 .w64), tCvtU32U64 (.var (.param 8 .w32)),
      .const 192, .const 320, .const 64, .const 448, .var (.param 32 .w64),
      .app1 .pnot (.app3 .selp pNxtEnd (.const 1) (.const 0))
    ]
  }

set_option maxHeartbeats 8000000 in
private theorem adList_eq : (stmtAsyncDsts body).eraseDups = adList := rfl

set_option maxHeartbeats 8000000 in
private theorem preCert_eq : extractPreCert body = some expectedPreCert := rfl

set_option maxHeartbeats 8000000 in
private theorem mathCert_eq : extractMathCert body = some expectedMathCert := rfl

set_option maxHeartbeats 8000000 in
private theorem tmaFrameCert_eq : checkTmaFrameCert body = true := rfl

set_option maxHeartbeats 8000000 in
private theorem tmaFootprintCert_eq : extractTmaFootprintCert body = some expectedTmaFootprintCert := rfl

/-! ## 2. Pure `SymTerm.eval` / Bitwise Helpers & `SafeStmtExt` Combinators -/

private theorem toSigned_w32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    toSigned .w32 (a : ℤ) = toSigned .w32 (b : ℤ) ↔ a = b := by
  simp only [toSigned, Width.bits]
  omega

private theorem eval_add32 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℕ}
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w32⟩) a b).eval env = some (((va + vb : ℕ) : ℤ) % 2 ^ 32) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  cases bas with
  | s => simp [toSigned, Width.bits]; omega
  | _ => simp [Width.bits]

private theorem eval_add32_lt {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℕ}
    (hlt : va + vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w32⟩) a b).eval env = some ((va + vb : ℕ) : ℤ) := by
  rw [eval_add32 ha hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]

private theorem eval_add32_sub512 {env : Var → Option ℤ} {a : SymTerm} {va : ℕ}
    (hlo : 512 ≤ va) (hhi : va < 640) (ha : a.eval env = some (va : ℤ)) :
    (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) a (.const 4294966784)).eval env = some ((va - 512 : ℕ) : ℤ) := by
  have h := eval_add32 (bas := .s) (b := .const 4294966784) (vb := 4294966784) ha rfl
  rw [h, Option.some.injEq]; omega

private theorem eval_add64 {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℕ}
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w64⟩) a b).eval env = some (((va + vb : ℕ) : ℤ) % 2 ^ 64) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  cases bas with
  | s => simp [toSigned, Width.bits]; omega
  | _ => simp [Width.bits]

private theorem eval_add64_lt {env : Var → Option ℤ} {bas : Basic} {a b : SymTerm} {va vb : ℕ}
    (hlt : va + vb < 2 ^ 64)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .add ⟨bas, .w64⟩) a b).eval env = some ((va + vb : ℕ) : ℤ) := by
  rw [eval_add64 ha hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]

private theorem eval_mulLo64_lt {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 63) (hvb : vb < 2 ^ 63) (hlt : va * vb < 2 ^ 64)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b).eval env = some ((va * vb : ℕ) : ℤ) := by
  have hsa : toSigned .w64 (va : ℤ) = (va : ℤ) :=
    toSigned_eq_self (w := .w64) (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
  have hsb : toSigned .w64 (vb : ℤ) = (vb : ℤ) :=
    toSigned_eq_self (w := .w64) (Int.natCast_nonneg _) (by simp [Width.bits]; omega)
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, ↓reduceIte, hsa, hsb, Option.map_some, Width.bits, Option.some.injEq]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_mulWide_u32_lt {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hlt : va * vb < 2 ^ 64)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.mulWide ⟨.u, .w32⟩) a b).eval env = some ((va * vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, ITy.read,
    Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem bitsOf_nat_eq {w : Width} {n : ℕ} (hn : n < 2 ^ w.bits) :
    bitsOf w (n : ℤ) = n := by
  simp only [bitsOf]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hn), Int.toNat_natCast]

private theorem eval_shl32_lt {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hvb : vb ≤ 32) (hlt : va * 2 ^ vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.shl ⟨.b, .w32⟩) a b).eval env = some ((va * 2 ^ vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hvb, Option.some.injEq]
  rw [show (va : ℤ) * (2 : ℤ) ^ vb = ((va * 2 ^ vb : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_shl64_lt {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hvb : vb ≤ 64) (hlt : va * 2 ^ vb < 2 ^ 64)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.shl ⟨.b, .w64⟩) a b).eval env = some ((va * 2 ^ vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hvb, Option.some.injEq]
  rw [show (va : ℤ) * (2 : ℤ) ^ vb = ((va * 2 ^ vb : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_shr_u32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb ≤ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.shr ⟨.u, .w32⟩) a b).eval env = some ((va / 2 ^ vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, ITy.read,
    reduceCtorEq, ↓reduceIte, Width.bits, Int.toNat_natCast, Nat.min_eq_left hvb, Option.some.injEq]
  have hdiv : va / 2 ^ vb < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hdiv

private theorem eval_and_b32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) a b).eval env = some ((va &&& vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [bitsOf_nat_eq (w := .w32) (by simpa [Width.bits] using hva),
      bitsOf_nat_eq (w := .w32) (by simpa [Width.bits] using hvb)]
  have hlt : va &&& vb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hva
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_or_b32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) (hlt : va ||| vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (SymTerm.app2 (.ibin .or ⟨.b, .w32⟩) a b).eval env = some ((va ||| vb : ℕ) : ℤ) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval, IBin.eval,
    ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [bitsOf_nat_eq (w := .w32) (by simpa [Width.bits] using hva),
      bitsOf_nat_eq (w := .w32) (by simpa [Width.bits] using hvb)]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem eval_cvt_u32_u64 {env : Var → Option ℤ} {a : SymTerm} {va : ℕ}
    (hva : va < 2 ^ 32) (ha : a.eval env = some (va : ℤ)) :
    (tCvtU32U64 a).eval env = some (va : ℤ) := by
  simp only [tCvtU32U64, SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalIn,
    Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
  omega

private theorem eval_setp_u32 {env : Var → Option ℤ} {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : a.eval env = some va) (hb : b.eval env = some vb) :
    (SymTerm.app2 (.setp c ⟨.u, .w32⟩) a b).eval env = some (if c.eval va vb then 1 else 0) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval,
    reduceCtorEq, ↓reduceIte]

private theorem eval_tEq32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (tEq32 a b).eval env = some (if va = vb then 1 else 0) := by
  simp only [tEq32, SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval,
    ↓reduceIte, Cmp.eval, Option.some.injEq]
  have := toSigned_w32_inj hva hvb
  by_cases h : va = vb <;> simp [this, h]

private theorem eval_tNe32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32)
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (tNe32 a b).eval env = some (if va ≠ vb then 1 else 0) := by
  simp only [tNe32, SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval,
    ↓reduceIte, Cmp.eval, Option.some.injEq]
  have := toSigned_w32_inj hva hvb
  by_cases h : va = vb <;> simp [this, h]

private theorem eval_tLtU32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (tLtU32 a b).eval env = some (if va < vb then 1 else 0) := by
  rw [tLtU32, eval_setp_u32 ha hb]; simp [Cmp.eval]

private theorem eval_tGeU32 {env : Var → Option ℤ} {a b : SymTerm} {va vb : ℕ}
    (ha : a.eval env = some (va : ℤ)) (hb : b.eval env = some (vb : ℤ)) :
    (tGeU32 a b).eval env = some (if vb ≤ va then 1 else 0) := by
  rw [tGeU32, eval_setp_u32 ha hb]; simp [Cmp.eval]

private theorem eval_pnot {env : Var → Option ℤ} {a : SymTerm} {p : Prop} [Decidable p]
    (ha : a.eval env = some (if p then 1 else 0)) :
    (SymTerm.app1 .pnot a).eval env = some (if ¬ p then 1 else 0) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, Option.bind_some, Fn1.evalIn, Fn1.eval]
  by_cases hp : p <;> simp [hp]

private theorem eval_pand {env : Var → Option ℤ} {a b : SymTerm} {p q : Prop}
    [Decidable p] [Decidable q]
    (ha : a.eval env = some (if p then 1 else 0))
    (hb : b.eval env = some (if q then 1 else 0)) :
    (SymTerm.app2 (.pbin .and) a b).eval env = some (if p ∧ q then 1 else 0) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem eval_por {env : Var → Option ℤ} {a b : SymTerm} {p q : Prop}
    [Decidable p] [Decidable q]
    (ha : a.eval env = some (if p then 1 else 0))
    (hb : b.eval env = some (if q then 1 else 0)) :
    (SymTerm.app2 (.pbin .or) a b).eval env = some (if p ∨ q then 1 else 0) := by
  simp only [SymTerm.eval, bind, Option.bind_eq_bind, ha, hb, Option.bind_some, Fn2.eval]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem eval_selp_true {env : Var → Option ℤ} {c a b : SymTerm}
    (hc : c.eval env = some 1) :
    (SymTerm.app3 .selp c a b).eval env = a.eval env := by
  simp [SymTerm.eval, hc]

private theorem eval_selp_false {env : Var → Option ℤ} {c a b : SymTerm}
    (hc : c.eval env = some 0) :
    (SymTerm.app3 .selp c a b).eval env = b.eval env := by
  simp [SymTerm.eval, hc]

private theorem eval_tPairEq {env : Var → Option ℤ} {q kv eq ekv : SymTerm}
    {vq vkv veq vekv : ℕ}
    (hq : vq < 2 ^ 32) (hkv : vkv < 2 ^ 32) (heq : veq < 2 ^ 32) (hekv : vekv < 2 ^ 32)
    (h1 : q.eval env = some (vq : ℤ)) (h2 : kv.eval env = some (vkv : ℤ))
    (h3 : eq.eval env = some (veq : ℤ)) (h4 : ekv.eval env = some (vekv : ℤ)) :
    (tPairEq q kv eq ekv).eval env = some (if vq = veq ∧ vkv = vekv then 1 else 0) :=
  eval_pand (eval_tEq32 hq heq h1 h3) (eval_tEq32 hkv hekv h2 h4)

private theorem eval_tDoneAdv {env : Var → Option ℤ} {nq eq ekv : SymTerm}
    {vnq veq vekv : ℕ}
    (hnq : vnq < 2 ^ 32) (heq : veq < 2 ^ 32) (hekv : vekv < 2 ^ 32)
    (h1 : nq.eval env = some (vnq : ℤ)) (h2 : eq.eval env = some (veq : ℤ))
    (h3 : ekv.eval env = some (vekv : ℤ)) :
    (tDoneAdv nq eq ekv).eval env = some (if veq ≤ vnq ∧ (vnq ≠ veq ∨ vekv = 0) then 1 else 0) :=
  eval_pand (eval_tGeU32 h1 h2) (eval_por (eval_tNe32 hnq heq h1 h2) (eval_tEq32 hekv (by decide) h3 rfl))

private theorem nat_shl4_and_48 {w : ℕ} (hw : w < 16) : (w * 16) &&& 48 = (w % 4) * 16 := by
  have : ∀ n : Fin 16, (n.val * 16) &&& 48 = (n.val % 4) * 16 := by decide
  exact this ⟨w, hw⟩

private theorem nat_or_mul64_add (a b : ℕ) (hb : b < 64) : (a * 64) ||| b = a * 64 + b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 6
  · have h64 : (64 : ℕ) = 2 ^ k * 2 ^ (6 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hev : 2 ∣ 2 ^ (6 - k) := by
      obtain ⟨m, hm⟩ : ∃ m, 6 - k = m + 1 := ⟨6 - k - 1, by omega⟩
      rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have h0 : (a * 2 ^ (6 - k)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hev a)
    have h6 : (a * 64).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : a * 64 / 2 ^ k = a * 2 ^ (6 - k) := by
        rw [h64, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ k), Nat.mul_assoc,
          Nat.mul_div_right _ (Nat.two_pow_pos k)]
      rw [hdiv, h0]; decide
    have hsum : (a * 64 + b).testBit k = b.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (a * 64 + b) / 2 ^ k = a * 2 ^ (6 - k) + b / 2 ^ k := by
        rw [h64, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ k), Nat.mul_assoc,
          Nat.mul_add_div (Nat.two_pow_pos k)]
      rw [hdiv, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
    rw [h6, Bool.false_or, hsum]
  · have hb0 : b.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : b < 2 ^ k := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ k))
      rw [Nat.div_eq_of_lt hlt]; decide
    have hsum : (a * 64 + b).testBit k = (a * 64).testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hk6 : 2 ^ k = 64 * 2 ^ (k - 6) := by
        have : k = 6 + (k - 6) := by omega
        conv_lhs => rw [this, Nat.pow_add]
      have h1 : (a * 64 + b) / 2 ^ k = a / 2 ^ (k - 6) := by
        rw [hk6, ← Nat.div_div_eq_div_mul, Nat.mul_comm a 64, Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt hb, Nat.add_zero]
      have h2 : (a * 64) / 2 ^ k = a / 2 ^ (k - 6) := by
        rw [hk6, ← Nat.div_div_eq_div_mul, Nat.mul_comm a 64, Nat.mul_div_right _ (by decide)]
      rw [h1, h2]
    rw [hb0, Bool.or_false, hsum]

/-! ### 2a. `SafeStmtExt` Structural & Phase-Lifting Combinators -/

section SafeComb
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem execG_status_ne_exited {L : Launch 𝕜} {tid : Nat} {g : GInstr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hne_ret : g.instr ≠ .ret) (hne_th : th.status ≠ .exited)
    (hex : execG L tid g th sh = .next th' sh') : th'.status ≠ .exited := by
  have hExec : ∀ {o : Outcome 𝕜}, (match o with
      | .next th1 sh1 => Outcome.next { th1 with wg := th1.wg.note g.instr } sh1
      | o => o) = .next th' sh' → o = exec L tid g.instr th sh → th'.status ≠ .exited := by
    intro o hm ho
    cases o with
    | wrong _ | block => cases hm
    | next th1 sh1 =>
      injection hm with h1 _
      have hst : th'.status = th1.status := by rw [← h1]
      rw [hst]
      exact fun heq => hne_th ((exec_status_eq_of_ne_ret_ext hne_ret ho.symm).symm.trans heq)
  unfold execG at hex
  cases hg : g.guard with
  | none =>
    rw [hg] at hex; dsimp only at hex; unfold execAccess at hex
    split at hex; · cases hex
    split at hex; · cases hex
    split at hex; · cases hex
    exact hExec hex rfl
  | some gd =>
    rw [hg] at hex; dsimp only at hex
    cases hgd : gd.holds th.regs with
    | false =>
      rw [hgd] at hex; simp only [Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
      rw [← hex.1]; exact hne_th
    | true =>
      rw [hgd] at hex; simp only [↓reduceIte] at hex; unfold execAccess at hex
      split at hex; · cases hex
      split at hex; · cases hex
      split at hex; · cases hex
      exact hExec hex rfl

private theorem safeStmtExt_inv_skip {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P .skip Q) :
    ∀ φ rf, P φ rf → Q φ rf := by
  generalize hs : Stmt.skip = s at h
  induction h with
  | skip _ => intro _ _ hp; exact hp
  | conseq _ _ hp _ hq ih => intro φ rf h1; exact hq φ rf (ih hs φ rf (hp φ rf h1))
  | existsPre _ ih => intro φ rf ⟨x, hx⟩; exact ⟨x, ih x hs φ rf hx⟩
  | seq _ _ _ _ | ite _ _ _ _ _ | doWhile _ _ _ _ _ _ _ _ _ | step _ _ _ _ | col _ _ _ _ _ _ _ | shfl _ _ _ _ _ _ _ =>
    cases hs

private theorem safeStmtExt_inv_seq {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s₁ s₂ : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P (.seq s₁ s₂) Q) :
    ∃ M, SafeStmtExt L M₀ tid AW AR ad K ss sp P s₁ M ∧
      SafeStmtExt L M₀ tid AW AR ad K ss sp M s₂ Q := by
  generalize hs : Stmt.seq s₁ s₂ = s at h
  induction h generalizing s₁ s₂ with
  | seq h1 h2 _ _ =>
    injection hs with e1 e2; subst e1; subst e2
    exact ⟨_, h1, h2⟩
  | conseq hP hQ hp _ hq ih =>
    obtain ⟨M, h1, h2⟩ := ih hs
    exact ⟨M, .conseq hP h1.regInv_post hp h1 (fun _ _ x => x),
      .conseq h2.regInv_pre hQ (fun _ _ x => x) h2 hq⟩
  | existsPre _ ih =>
    have hM := fun x => ih x hs
    choose M h1 h2 using hM
    exact ⟨fun φ rf => ∃ x, M x φ rf, .existsPre h1, .existsPre h2⟩
  | skip _ | ite _ _ _ _ _ | doWhile _ _ _ _ _ _ _ _ _ | step _ _ _ _ | col _ _ _ _ _ _ _ | shfl _ _ _ _ _ _ _ =>
    cases hs

private theorem safeStmtExt_splitAt {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {target : Nat} :
    ∀ {s sPre sPost : Stmt} {gi : GInstr} {P M1 M2 Q : Nat → RegFile 𝕜 → Prop},
      splitAtSite target s = some (sPre, gi, sPost) →
      SafeStmtExt L M₀ tid AW AR ad K ss sp P sPre M1 →
      SafeStmtExt L M₀ tid AW AR ad K ss sp M1 (.instr gi) M2 →
      SafeStmtExt L M₀ tid AW AR ad K ss sp M2 sPost Q →
      SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q
  | .instr g, sPre, sPost, gi, P, M1, M2, Q, hsp, hPre, hGi, hPost => by
    simp only [splitAtSite] at hsp
    split_ifs at hsp
    injection hsp with hsp
    rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
    rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
    exact .conseq hPre.regInv_pre hPost.regInv_post
      (safeStmtExt_inv_skip hPre) hGi (safeStmtExt_inv_skip hPost)
  | .seq s1 s2, sPre, sPost, gi, P, M1, M2, Q, hsp, hPre, hGi, hPost => by
    simp only [splitAtSite] at hsp
    cases h1 : splitAtSite target s1 with
    | some p =>
      rcases p with ⟨a, g1, b⟩
      rw [h1] at hsp; dsimp only at hsp
      injection hsp with hsp
      rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
      rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
      cases b with
      | skip =>
        dsimp only at hPost
        exact .seq (safeStmtExt_splitAt h1 hPre hGi (.skip hGi.regInv_post)) hPost
      | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ =>
        dsimp only at hPost
        obtain ⟨M3, hPostB, hPost2⟩ := safeStmtExt_inv_seq hPost
        exact .seq (safeStmtExt_splitAt h1 hPre hGi hPostB) hPost2
    | none =>
      rw [h1] at hsp; dsimp only at hsp
      cases h2 : splitAtSite target s2 with
      | none => rw [h2] at hsp; cases hsp
      | some p =>
        rcases p with ⟨a, g2, b⟩
        rw [h2] at hsp; dsimp only at hsp
        injection hsp with hsp
        rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
        rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
        cases a with
        | skip =>
          dsimp only at hPre
          exact .seq hPre (safeStmtExt_splitAt h2 (.skip hGi.regInv_pre) hGi hPost)
        | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ =>
          dsimp only at hPre
          obtain ⟨M0, hPre1, hPreA⟩ := safeStmtExt_inv_seq hPre
          exact .seq hPre1 (safeStmtExt_splitAt h2 hPreA hGi hPost)
  | .skip, _, _, _, _, _, _, _, hsp, _, _, _ => by cases hsp
  | .ite _ _ _, _, _, _, _, _, _, _, hsp, _, _, _ => by cases hsp
  | .doWhile _ _, _, _, _, _, _, _, _, hsp, _, _, _ => by cases hsp

/-- Lift a `K = 0` `SafeStmtExt` derivation to any `(K, ss, sp)` at phase `K ≤ φ`. -/
private theorem safeStmtExt_liftAtEnd {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False) P s Q) :
    SafeStmtExt L M₀ tid AW AR ad K ss sp
      (fun φ rf => K ≤ φ ∧ P 0 rf) s (fun φ rf => K ≤ φ ∧ Q 0 rf) := by
  induction h with
  | skip hP =>
    exact .skip fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | ite hP _ _ ih1 ih2 =>
    refine .ite (fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩) ?_ ?_
    · exact .conseq
        (fun _ _ _ hag ⟨⟨hK, hp⟩, hc⟩ => ⟨⟨hK, hP 0 _ _ hag hp⟩,
          (ih1.regInv_pre K _ _ hag ⟨le_refl _, hp, hc⟩).2.2⟩)
        ih1.regInv_post (fun _ _ ⟨⟨hK, hp⟩, hc⟩ => ⟨hK, hp, hc⟩) ih1 (fun _ _ x => x)
    · exact .conseq
        (fun _ _ _ hag ⟨⟨hK, hp⟩, hc⟩ => ⟨⟨hK, hP 0 _ _ hag hp⟩,
          (ih2.regInv_pre K _ _ hag ⟨le_refl _, hp, hc⟩).2.2⟩)
        ih2.regInv_post (fun _ _ ⟨⟨hK, hp⟩, hc⟩ => ⟨hK, hp, hc⟩) ih2 (fun _ _ x => x)
  | doWhile hP hI hI' hQ hPI _ hCont hExit ih =>
    exact .doWhile
      (fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hK, hi⟩ => ⟨hK, hI 0 _ _ hag hi⟩)
      (fun _ _ _ hag ⟨hK, hi⟩ => ⟨hK, hI' 0 _ _ hag hi⟩)
      (fun _ _ _ hag ⟨hK, hq⟩ => ⟨hK, hQ 0 _ _ hag hq⟩)
      (fun _ _ ⟨hK, hp⟩ => ⟨hK, hPI 0 _ hp⟩) ih
      (fun _ _ ⟨hK, hi⟩ hc => ⟨hK, hCont 0 _ hi hc⟩)
      (fun _ _ ⟨hK, hi⟩ hc => ⟨hK, hExit 0 _ hi hc⟩)
  | step hP hQ hnc hstep =>
    refine .step
      (fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hK, hq⟩ => ⟨hK, hQ 0 _ _ hag hq⟩)
      hnc ?_
    intro φ th th' sh sh' ⟨hK, hp⟩ hne hmem hinf hex
    obtain ⟨hmem', hinf', _, hq⟩ := hstep 0 th th' sh sh' hp hne hmem hinf hex
    exact ⟨hmem', hinf', fun _ => hK, fun hne' => ⟨hK, hq hne'⟩⟩
  | col hP hQ hcol _ hgd hstep hadm =>
    exact .col
      (fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hK, hq⟩ => ⟨hK, hQ 0 _ _ hag hq⟩)
      hcol (fun _ _ ⟨hK, _⟩ hlt => absurd hlt (Nat.not_lt.mpr hK))
      (fun _ _ ⟨hK, hp⟩ hgv => ⟨hK, hgd 0 _ hp hgv⟩)
      (fun _ _ _ ⟨hK, hp⟩ hag => ⟨hK, hstep 0 _ _ hp hag⟩)
      (fun _ _ ⟨_, hp⟩ => hadm 0 _ hp)
  | shfl hP hQ hgd hsh hlt _ _ =>
    exact .shfl
      (fun _ _ _ hag ⟨hK, hp⟩ => ⟨hK, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hK, hq⟩ => ⟨hK, hQ 0 _ _ hag hq⟩)
      hgd hsh
      (fun _ _ ⟨_, hp⟩ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
      (fun _ _ ⟨_, hp⟩ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
      (fun _ _ _ ⟨_, hp⟩ _ _ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
  | conseq hP hQ hp _ hq ih =>
    exact .conseq
      (fun _ _ _ hag ⟨hK, h1⟩ => ⟨hK, hP 0 _ _ hag h1⟩)
      (fun _ _ _ hag ⟨hK, h2⟩ => ⟨hK, hQ 0 _ _ hag h2⟩)
      (fun _ _ ⟨hK, h1⟩ => ⟨hK, hp 0 _ h1⟩) ih
      (fun _ _ ⟨hK, h2⟩ => ⟨hK, hq 0 _ h2⟩)
  | existsPre _ ih =>
    exact .conseq
      (fun _ _ _ hag ⟨hK, x, hx⟩ => ⟨hK, x, ((ih x).regInv_pre K _ _ hag ⟨le_refl _, hx⟩).2⟩)
      (fun _ _ _ hag ⟨hK, x, hx⟩ => ⟨hK, x, ((ih x).regInv_post K _ _ hag ⟨le_refl _, hx⟩).2⟩)
      (fun _ _ ⟨hK, x, hx⟩ => ⟨x, hK, hx⟩)
      (.existsPre ih)
      (fun _ _ ⟨x, hK, hx⟩ => ⟨hK, x, hx⟩)

/-- Lift a `K = 0` `SafeStmtExt` derivation of a `stmtNoPrefixHazard` statement to any `(K, ss, sp)`
at any fixed phase `φ₀` (whether `φ₀ < K` or `K ≤ φ₀`). -/
private theorem safeStmtExt_liftPhase {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K φ₀ : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop} {shflList : List Nat}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (hmem : φ₀ < K → ss φ₀ ∈ shflList)
    (hhaz : stmtNoPrefixHazard shflList s = true)
    (h : SafeStmtExt L M₀ tid AW AR ad 0 (fun _ => 0) (fun _ _ => False) P s Q) :
    SafeStmtExt L M₀ tid AW AR ad K ss sp
      (fun φ rf => φ = φ₀ ∧ P 0 rf) s (fun φ rf => φ = φ₀ ∧ Q 0 rf) := by
  induction h with
  | skip hP =>
    exact .skip fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩
  | seq _ _ ih1 ih2 =>
    simp only [stmtNoPrefixHazard, Bool.and_eq_true] at hhaz
    exact .seq (ih1 hhaz.1) (ih2 hhaz.2)
  | ite hP _ _ ih1 ih2 =>
    simp only [stmtNoPrefixHazard, Bool.and_eq_true] at hhaz
    have i1 := ih1 hhaz.1; have i2 := ih2 hhaz.2
    refine .ite (fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩) ?_ ?_
    · exact .conseq
        (fun _ _ _ hag ⟨⟨hφ, hp⟩, hc⟩ => ⟨⟨hφ, hP 0 _ _ hag hp⟩,
          (i1.regInv_pre φ₀ _ _ hag ⟨rfl, hp, hc⟩).2.2⟩)
        i1.regInv_post (fun _ _ ⟨⟨hφ, hp⟩, hc⟩ => ⟨hφ, hp, hc⟩) i1 (fun _ _ x => x)
    · exact .conseq
        (fun _ _ _ hag ⟨⟨hφ, hp⟩, hc⟩ => ⟨⟨hφ, hP 0 _ _ hag hp⟩,
          (i2.regInv_pre φ₀ _ _ hag ⟨rfl, hp, hc⟩).2.2⟩)
        i2.regInv_post (fun _ _ ⟨⟨hφ, hp⟩, hc⟩ => ⟨hφ, hp, hc⟩) i2 (fun _ _ x => x)
  | doWhile hP hI hI' hQ hPI _ hCont hExit ih =>
    simp only [stmtNoPrefixHazard] at hhaz
    exact .doWhile
      (fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hφ, hi⟩ => ⟨hφ, hI 0 _ _ hag hi⟩)
      (fun _ _ _ hag ⟨hφ, hi⟩ => ⟨hφ, hI' 0 _ _ hag hi⟩)
      (fun _ _ _ hag ⟨hφ, hq⟩ => ⟨hφ, hQ 0 _ _ hag hq⟩)
      (fun _ _ ⟨hφ, hp⟩ => ⟨hφ, hPI 0 _ hp⟩) (ih hhaz)
      (fun _ _ ⟨hφ, hi⟩ hc => ⟨hφ, hCont 0 _ hi hc⟩)
      (fun _ _ ⟨hφ, hi⟩ hc => ⟨hφ, hExit 0 _ hi hc⟩)
  | @step _ _ g hP hQ hnc hstep =>
    refine .step
      (fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hφ, hq⟩ => ⟨hφ, hQ 0 _ _ hag hq⟩)
      hnc ?_
    intro φ th th' sh sh' ⟨hφ, hp⟩ hne hmemA hinf hex
    obtain ⟨hmem', hinf', _, hq⟩ := hstep 0 th th' sh sh' hp hne hmemA hinf hex
    have hnr : g.instr ≠ Instr.ret := fun hr => by simp [stmtNoPrefixHazard, hr] at hhaz
    have hne' : th'.status ≠ .exited := execG_status_ne_exited hnr hne hex
    exact ⟨hmem', hinf', fun hexit => absurd hexit hne', fun _ => ⟨hφ, hq hne'⟩⟩
  | col hP hQ hcol _ hgd hstep hadm =>
    refine .col
      (fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hφ, hq⟩ => ⟨hφ, hQ 0 _ _ hag hq⟩)
      hcol ?_
      (fun _ _ ⟨hφ, hp⟩ hgv => ⟨hφ, hgd 0 _ hp hgv⟩)
      (fun _ _ _ ⟨hφ, hp⟩ hag => ⟨hφ, hstep 0 _ _ hp hag⟩)
      (fun _ _ ⟨_, hp⟩ => hadm 0 _ hp)
    intro φ _ ⟨hφ, _⟩ hlt
    subst hφ
    refine ⟨fun d pr a b c mk hsh => by simp [stmtNoPrefixHazard, hsh] at hhaz, fun hal hsite => ?_⟩
    have hc : shflList.contains _ = true := List.contains_iff_mem.mpr (hsite ▸ hmem hlt)
    simp only [stmtNoPrefixHazard] at hhaz
    split at hhaz
    · cases hhaz
    · cases hhaz
    · rw [hal, hc] at hhaz; simp at hhaz
  | shfl hP hQ hgd hsh hlt _ _ =>
    exact .shfl
      (fun _ _ _ hag ⟨hφ, hp⟩ => ⟨hφ, hP 0 _ _ hag hp⟩)
      (fun _ _ _ hag ⟨hφ, hq⟩ => ⟨hφ, hQ 0 _ _ hag hq⟩)
      hgd hsh
      (fun _ _ ⟨_, hp⟩ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
      (fun _ _ ⟨_, hp⟩ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
      (fun _ _ _ ⟨_, hp⟩ _ _ => absurd (hlt 0 _ hp).1 (Nat.not_lt_zero _))
  | conseq hP hQ hp _ hq ih =>
    exact .conseq
      (fun _ _ _ hag ⟨hφ, h1⟩ => ⟨hφ, hP 0 _ _ hag h1⟩)
      (fun _ _ _ hag ⟨hφ, h2⟩ => ⟨hφ, hQ 0 _ _ hag h2⟩)
      (fun _ _ ⟨hφ, h1⟩ => ⟨hφ, hp 0 _ h1⟩) (ih hhaz)
      (fun _ _ ⟨hφ, h2⟩ => ⟨hφ, hq 0 _ h2⟩)
  | existsPre _ ih =>
    have i1 := fun x => ih x hhaz
    exact .conseq
      (fun _ _ _ hag ⟨hφ, x, hx⟩ => ⟨hφ, x, ((i1 x).regInv_pre φ₀ _ _ hag ⟨rfl, hx⟩).2⟩)
      (fun _ _ _ hag ⟨hφ, x, hx⟩ => ⟨hφ, x, ((i1 x).regInv_post φ₀ _ _ hag ⟨rfl, hx⟩).2⟩)
      (fun _ _ ⟨hφ, x, hx⟩ => ⟨x, hφ, hx⟩)
      (.existsPre i1)
      (fun _ _ ⟨x, hφ, hx⟩ => ⟨hφ, x, hx⟩)

private theorem fpTree_describes_set_same {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    {t : FpTree} {rf : RegFile 𝕜} (ht : t.Describes env rf)
    {τ : Ty} {k : Nat} {x : SymTerm} (hx : Reads env τ x (rf.get (⟨k⟩ : Reg τ))) :
    (t.set ad τ k x).Describes env rf := by
  intro τ' j
  unfold FpTree.set FpTree.get
  by_cases hkey : keyCode τ' j = keyCode τ k
  · obtain ⟨rfl, hj⟩ := keyCode_inj hkey
    subst hj; rw [hkey]
    split_ifs
    · rw [FpTree.getAt_setAt_unknown]; exact Reads.unknown env τ' _
    · have hself := FpTree.getAt_setAt_self fpTreeFuel (keyCode τ' j) x t
      split_ifs at hself with hu
      · rw [hu]; exact Reads.unknown env τ' _
      · rw [hself]; exact hx
  · split_ifs
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)]; exact ht τ' j
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)]; exact ht τ' j

private theorem fpTree_describes_after_shfl {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    {t : FpTree} {rf rf' : RegFile 𝕜} (ht : t.Describes env rf)
    {d p : Nat} {x : SymTerm}
    (hag : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ [(B32, d), (.pred, p)] → rf'.get r = rf.get r)
    (hx : Reads env B32 x (rf'.get (⟨d⟩ : Reg B32))) :
    ((t.set ad B32 d x).havoc [(.pred, p)]).Describes env rf' := by
  intro τ j
  have hhav : ((t.set ad B32 d x).havoc [(.pred, p)]).get τ j =
      if (τ, j) = (.pred, p) then .unknown else (t.set ad B32 d x).get τ j := by
    unfold FpTree.havoc
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases heq : (τ, j) = (.pred, p)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [FpTree.get, FpTree.getAt_setAt_unknown]
    · have hne : keyCode .pred p ≠ keyCode τ j := fun h => by
        obtain ⟨h1, h2⟩ := keyCode_inj h; exact heq (Prod.ext h1.symm h2.symm)
      simp [heq, FpTree.get, FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown _ hne]
  rw [hhav]
  split_ifs with hp
  · exact Reads.unknown env τ _
  · by_cases hd : (τ, j) = (B32, d)
    · rcases Prod.mk.inj hd with ⟨rfl, rfl⟩
      unfold FpTree.set FpTree.get
      split_ifs
      · rw [FpTree.getAt_setAt_unknown]; exact Reads.unknown env B32 _
      · have hself := FpTree.getAt_setAt_self fpTreeFuel (keyCode B32 j) x t
        split_ifs at hself with hu
        · rw [hu]; exact Reads.unknown env B32 _
        · rw [hself]; exact hx
    · have hnot : (τ, j) ∉ [(B32, d), (.pred, p)] := by simp [hd, hp]
      have hne : keyCode B32 d ≠ keyCode τ j := fun h => by
        obtain ⟨h1, h2⟩ := keyCode_inj h; exact hd (Prod.ext h1.symm h2.symm)
      have hget : (t.set ad B32 d x).get τ j = t.get τ j := by
        unfold FpTree.set FpTree.get
        split_ifs <;> exact FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ hne
      rw [hget, hag τ ⟨j⟩ hnot]
      exact ht τ j

/-- Extract `Guard.holds` from `FpTree.Describes`. -/
private theorem guard_holds_of_describes {env : Var → Option ℤ} {t : FpTree} {rf : RegFile 𝕜}
    (ht : t.Describes env rf) {idx : Nat} {neg : Bool} {b : Bool}
    (hev : (t.get .pred idx).eval env = some (if b then 1 else 0)) :
    (Guard.mk ⟨idx⟩ neg).holds rf = (b != neg) := by
  have hr := ht .pred idx (if b then 1 else 0) hev
  have hget : rf.get (⟨idx⟩ : Reg .pred) = b := by
    cases h : rf.get (⟨idx⟩ : Reg .pred) <;> cases b <;> simp_all
  simp [Guard.holds, hget]

/-- Concrete register-value predicate `RegHas rf w k z`: register `k` of width `w` holds integer `z`
and satisfies `Val.Fits w`. -/
private def RegHas (rf : RegFile 𝕜) (w : Width) (k : Nat) (z : ℤ) : Prop :=
  (rf.get (⟨k⟩ : Reg (.bits w))).bits? w = some z ∧ (rf.get (⟨k⟩ : Reg (.bits w))).Fits w

private theorem regHas_of_describes {env : Var → Option ℤ} {t : FpTree} {rf : RegFile 𝕜}
    (ht : t.Describes env rf) {w : Width} {k : Nat} {z : ℤ}
    (hev : (t.get (.bits w) k).eval env = some z) : RegHas rf w k z :=
  ht (.bits w) k z hev

private theorem reads_var_of_regHas {env : Var → Option ℤ} {rf : RegFile 𝕜}
    {w : Width} {k : Nat} {v : Var} {z : ℤ}
    (hv : env v = some z) (hr : RegHas rf w k z) :
    Reads env (.bits w) (.var v) (rf.get (⟨k⟩ : Reg (.bits w))) := by
  intro z' hz'
  simp only [SymTerm.eval, hv, Option.some.injEq] at hz'
  subst hz'; exact hr

private theorem reads_const_of_regHas {env : Var → Option ℤ} {rf : RegFile 𝕜}
    {w : Width} {k : Nat} {z : ℤ} (hr : RegHas rf w k z) :
    Reads env (.bits w) (.const z) (rf.get (⟨k⟩ : Reg (.bits w))) := by
  intro z' hz'
  simp only [SymTerm.eval, Option.some.injEq] at hz'
  subst hz'; exact hr

private theorem reads_of_eval_eq {env : Var → Option ℤ} {rf : RegFile 𝕜}
    {w : Width} {k : Nat} {x : SymTerm} {z : ℤ}
    (hx : x.eval env = some z) (hr : RegHas rf w k z) :
    Reads env (.bits w) x (rf.get (⟨k⟩ : Reg (.bits w))) := by
  intro z' hz'
  rw [hx] at hz'; injection hz' with hz'; subst hz'; exact hr

private theorem regHas_regInv {ad : List (Ty × Nat)} {w : Width} {k : Nat} {z : ℤ}
    (hnot : (Ty.bits w, k) ∉ ad) : RegInv (𝕜 := 𝕜) ad (fun rf => RegHas rf w k z) := by
  intro rf rf' hag hr
  simp only [RegHas, hag (.bits w) ⟨k⟩ hnot]; exact hr

private theorem mask_all_ones_bits (th : Thread 𝕜) {a : Reg B32}
    (h : (th.regs.get a).bits? .w32 = some 4294967295) :
    ∀ mv, (th.int? (.reg a)).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true := by
  intro mv hmv l hl
  simp only [Thread.int?, Thread.eval] at hmv
  cases hv : th.regs.get a with
  | int z =>
    rw [hv] at h hmv
    simp only [Val.bits?, Option.some.injEq] at h; subst h
    simp only [Option.map_some, Option.some.injEq] at hmv; subst hmv
    have hall : ∀ i : Fin 32, (4294967295 : Nat).testBit i.val = true := by decide
    exact hall ⟨l, hl⟩
  | num _ _ | pair _ _ => rw [hv] at hmv; cases hmv

end SafeComb

/-! ## 3. Safe Launch Domain, Spec Footprint Predicates, Precondition Extraction & Scheduler Math -/

section SpecAndSched
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private def pBase (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w64).toNat
private def pU32  (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w32).toNat

/-- Safe launch domain for `sm90_fp8_paged_mqa_logits` (`0fe5864333`), matching
`0fe5864333/Structural/Structural.lean` and `0fe5864333/Disproof/Disproof.lean`:
1. At least one request has non-zero `context_lens` (excludes the verified all-zero `context_lens`
   OOB read at `site 106`, where `schedule_meta[s] = (B, 0)` reads `context_lens[B]`).
2. Non-wrapping launch extents (`B * 64 < 2^31`, `L < 2^31`, `MB < 2^30`, `S < 2^30`,
   `B * block_table_stride + MB < 2^62`). -/
def SafePagedMqaLaunch (L : Launch 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : Prop :=
  (∃ b : Fin sz.B, ∃ t : Fin sz.Nn, 0 < i.context_lens b t) ∧
  sz.B * 64 < 2 ^ 31 ∧ sz.L < 2 ^ 31 ∧ sz.MB < 2 ^ 30 ∧ sz.S < 2 ^ 30 ∧
  sz.B * pU32 L 8 + sz.MB < 2 ^ 62

/-- Every output element cell allowed by `memSpec` (across all valid sizes/states/inputs),
covering `logits[b, t, p]`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L M₀ (b : ℤ) w

/-- Every input cell of a spec layout: either an element cell (`f_layout = some _`, covering
`q`, `weights`, `context_lens`, `block_table`, `schedule_meta`, `logits`) or a cell in
`cellsRead` of an input view's expression (`view.expr`, covering `tensor_map_kv` and
`tensor_map_kv_scales` inside `input.kv_cache[p, j, d]`). -/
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

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : Prop where
  hValid    : PagedMqaLogitsIn.Valid sz.L i.toPagedMqaLogitsIn
  hSched    : PagedMqaLogitsIn.ScheduleValid sz.SPLIT sz.S i.toPagedMqaLogitsIn i.schedule_meta
  hB_pos    : 0 < sz.B
  hNn       : sz.Nn = 1
  hH        : sz.H = 64
  hD        : sz.D = 128
  hBS       : sz.BS = 64
  hL_pos    : 0 < sz.L
  hSPLIT    : sz.SPLIT = 256
  hL_div    : sz.L % 256 = 0
  hgx       : L.nctaid.x = sz.S
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hload_0   : L.param.load 0  .w32 = some (.int (sz.B : ℤ))
  hint_0    : MemRead.intAt? L.param 0  .w32 = some (sz.B : ℤ)
  hload_4   : L.param.load 4  .w32 = some (.int (sz.L : ℤ))
  hint_4    : MemRead.intAt? L.param 4  .w32 = some (sz.L : ℤ)
  hload_8   : L.param.load 8  .w32 = some (.int (pU32 L 8 : ℤ))
  hint_8    : MemRead.intAt? L.param 8  .w32 = some (pU32 L 8 : ℤ)
  hload_16  : L.param.load 16 .w64 = some (.int (pBase L 16 : ℤ))
  hint_16   : MemRead.intAt? L.param 16 .w64 = some (pBase L 16 : ℤ)
  hload_24  : L.param.load 24 .w64 = some (.int (pBase L 24 : ℤ))
  hint_24   : MemRead.intAt? L.param 24 .w64 = some (pBase L 24 : ℤ)
  hload_32  : L.param.load 32 .w64 = some (.int (pBase L 32 : ℤ))
  hint_32   : MemRead.intAt? L.param 32 .w64 = some (pBase L 32 : ℤ)
  hload_48  : L.param.load 48 .w64 = some (.int (pBase L 48 : ℤ))
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (pBase L 48 : ℤ)
  hB_lt     : sz.B < 2 ^ 32
  hL_lt     : sz.L < 2 ^ 32
  hbtStr_lt : pU32 L 8 < 2 ^ 32
  hb16_lt   : pBase L 16 < 2 ^ 64
  hb24_lt   : pBase L 24 < 2 ^ 64
  hb32_lt   : pBase L 32 < 2 ^ 64
  hb48_lt   : pBase L 48 < 2 ^ 64
  hSchedCell : ∀ (s : Fin (sz.S + 1)) (c : Fin 2),
    M₀.load (pBase L 48 + (s.val * 2 + c.val) * 4) .w32 = some (.int (i.schedule_meta s c : ℤ)) ∧
    pBase L 48 + (s.val * 2 + c.val) * 4 + 4 ≤ 2 ^ 64
  hCtxCell : ∀ (b : Fin sz.B) (ht : 0 < sz.Nn),
    M₀.load (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
    pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64
  hBtCell : ∀ (b : Fin sz.B) (k : Fin sz.MB),
    M₀.load (pBase L 32 + (b.val * pU32 L 8 + k.val) * 4) .w32 = some (.int (i.block_table b k)) ∧
    pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 + 4 ≤ 2 ^ 64
  hLogitsCell : ∀ (b : Fin sz.B) (p : Fin sz.L),
    pBase L 24 + (b.val * sz.L + p.val) * 4 + 4 ≤ 2 ^ 64

private structure ConcreteTmaFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hmq   : ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧
    mq.dims = [128, sz.B * 64] ∧ mq.box = [128, 64]
  hmw   : ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧
    mw.dims = [64, sz.B] ∧ mw.box = [64, 1]
  hmkv  : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧
    mkv.box = [128, 64, 1]
  hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧
    mkvs.box = [64, 1]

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

private theorem tma_wellFormed_2d {m : TensorMap}
    (hwf : m.wellFormed = true) (hbl : m.box.length = 2) :
    (∃ d0 d1 : Nat, m.dims = [d0, d1]) ∧ ∃ s : Nat, m.strides = [s] ∧ s % 16 = 0 := by
  dsimp only [TensorMap.wellFormed] at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  have hdl : m.dims.length = 2 := by have := hwf.1.1.1.1.1.1.2; omega
  have hsl : m.strides.length + 1 = 2 := by have := hwf.1.1.1.1.1.2; omega
  have hsf := hwf.1.2
  constructor
  · cases hd : m.dims with
    | nil => simp [hd] at hdl
    | cons d0 ds => cases ds with
      | nil => simp [hd] at hdl
      | cons d1 ds2 => cases ds2 with
        | nil => exact ⟨d0, d1, rfl⟩
        | cons _ _ => simp [hd] at hdl
  · cases hs : m.strides with
    | nil => simp [hs] at hsl
    | cons s ss => cases ss with
      | nil => exact ⟨s, rfl, (hsf s (by simp [hs])).1⟩
      | cons _ _ => simp [hs] at hsl

private theorem tma_wellFormed_3d {m : TensorMap}
    (hwf : m.wellFormed = true) (hbl : m.box.length = 3) :
    (∃ d0 d1 d2 : Nat, m.dims = [d0, d1, d2]) ∧
    ∃ s1 s2 : Nat, m.strides = [s1, s2] ∧ s1 % 16 = 0 ∧ s2 % 16 = 0 := by
  dsimp only [TensorMap.wellFormed] at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  have hdl : m.dims.length = 3 := by have := hwf.1.1.1.1.1.1.2; omega
  have hsl : m.strides.length + 1 = 3 := by have := hwf.1.1.1.1.1.2; omega
  have hsf := hwf.1.2
  constructor
  · cases hd : m.dims with
    | nil => simp [hd] at hdl
    | cons d0 ds => cases ds with
      | nil => simp [hd] at hdl
      | cons d1 ds2 => cases ds2 with
        | nil => simp [hd] at hdl
        | cons d2 ds3 => cases ds3 with
          | nil => exact ⟨d0, d1, d2, rfl⟩
          | cons _ _ => simp [hd] at hdl
  · cases hs : m.strides with
    | nil => simp [hs] at hsl
    | cons s1 ss => cases ss with
      | nil => simp [hs] at hsl
      | cons s2 ss2 => cases ss2 with
        | nil => exact ⟨s1, s2, rfl, (hsf s1 (by simp [hs])).1, (hsf s2 (by simp [hs])).1⟩
        | cons _ _ => simp [hs] at hsl

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz i := by
  have hp0 := cuda_param_facts hL "batch_size" (params[0]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp4 := cuda_param_facts hL "logits_stride" (params[1]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp8 := cuda_param_facts hL "block_table_stride" (params[2]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp16 := cuda_param_facts hL "context_lens" (params[3]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp24 := cuda_param_facts hL "logits" (params[4]'(by decide)) 0 (.pointer (.float .fp32)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp32 := cuda_param_facts hL "block_table" (params[5]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp48 := cuda_param_facts hL "schedule_meta" (params[7]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  rw [show (params[0]'(by decide)).offset + 0 = 0  from rfl] at hp0
  rw [show (params[1]'(by decide)).offset + 0 = 4  from rfl] at hp4
  rw [show (params[2]'(by decide)).offset + 0 = 8  from rfl] at hp8
  rw [show (params[3]'(by decide)).offset + 0 = 16 from rfl] at hp16
  rw [show (params[4]'(by decide)).offset + 0 = 24 from rfl] at hp24
  rw [show (params[5]'(by decide)).offset + 0 = 32 from rfl] at hp32
  rw [show (params[7]'(by decide)).offset + 0 = 48 from rfl] at hp48
  obtain ⟨hld0, hint0, hlo0, hhi0⟩ := hp0
  obtain ⟨hld4, hint4, hlo4, hhi4⟩ := hp4
  obtain ⟨hld8, hint8, hlo8, hhi8⟩ := hp8
  obtain ⟨hld16, hint16, hlo16, hhi16⟩ := hp16
  obtain ⟨hld24, hint24, hlo24, hhi24⟩ := hp24
  obtain ⟨hld32, hint32, hlo32, hhi32⟩ := hp32
  obtain ⟨hld48, hint48, hlo48, hhi48⟩ := hp48
  simp only [Width.bits] at hhi0 hhi4 hhi8 hhi16 hhi24 hhi32 hhi48
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_paged_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, hB_pos, _, _, _, _, hBS, hL_pos, hL_mod⟩, hSched, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hctx_in, hbt_in, hsch_in, _, hB_in, hL_in, hSPLIT_in, hNn_in, hH_in, hD_in, _, hGrid_in, _⟩
  have hSPLIT_u := hSPLIT_in PUnit.unit
  have hNn_u := hNn_in PUnit.unit
  have hH_u := hH_in PUnit.unit
  have hD_u := hD_in PUnit.unit
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hSPLIT_u hNn_u hH_u hD_u hGrid_in
  have hSPLIT_eq : SPLIT = 256 := by omega
  have hNn_eq : Nn = 1 := by omega
  have hH_eq : H = 64 := by omega
  have hD_eq : D = 128 := by omega
  have hL_div : L_s % 256 = 0 := hSPLIT_eq ▸ hL_mod
  have hgx : L.nctaid.x = S_s := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hB_eq : (B : ℤ) = paramInt L 0 .w32 := by
    have h := hB_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at h
    exact h.symm
  have hL_eq : (L_s : ℤ) = paramInt L 4 .w32 := by
    have h := hL_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint4] at h
    exact h.symm
  have h8_eq : (pU32 L 8 : ℤ) = paramInt L 8 .w32 := Int.toNat_of_nonneg hlo8
  have hb16_eq : (pBase L 16 : ℤ) = paramInt L 16 .w64 := Int.toNat_of_nonneg hlo16
  have hb24_eq : (pBase L 24 : ℤ) = paramInt L 24 .w64 := Int.toNat_of_nonneg hlo24
  have hb32_eq : (pBase L 32 : ℤ) = paramInt L 32 .w64 := Int.toNat_of_nonneg hlo32
  have hb48_eq : (pBase L 48 : ℤ) = paramInt L 48 .w64 := Int.toNat_of_nonneg hlo48
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨hmem, _, _, _, _, _, _⟩ := hall { B, Nn, H, D, NP, BS, MB, L := L_s, S := S_s, SPLIT } s i hpre_orig
  have hSchedCell : ∀ (s' : Fin (S_s + 1)) (c' : Fin 2),
      M₀.load (pBase L 48 + (s'.val * 2 + c'.val) * 4) .w32 = some (.int (i.schedule_meta s' c' : ℤ)) ∧
      pBase L 48 + (s'.val * 2 + c'.val) * 4 + 4 ≤ 2 ^ 64 := by
    intro s' c'
    have hv := hsch_in ⟨s', c', ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint48] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.2.1 _ rfl ⟨s', c', ⟨⟩⟩ (pBase L 48 + ((s'.val : ℤ) * 2 + (c'.val : ℤ)) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint48, ← hb48_eq]) rfl
    simp only [Width.bytes] at hmr
    have h_addr : (pBase L 48 + ((s'.val : ℤ) * 2 + (c'.val : ℤ)) * 4).toNat = pBase L 48 + (s'.val * 2 + c'.val) * 4 := by omega
    refine ⟨?_, by omega⟩
    cases hld : M₀.load (pBase L 48 + (s'.val * 2 + c'.val) * 4) .w32 with
    | none => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ _ | pair _ _ => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb48_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.schedule_meta s' c' : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hCtxCell : ∀ (b : Fin B) (ht : 0 < Nn),
      M₀.load (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
      pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 := by
    intro b ht
    have hv := hctx_in ⟨b, ⟨0, ht⟩, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, hNn_eq] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨b, ⟨0, ht⟩, ⟨⟩⟩ (pBase L 16 + (b.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, hNn_eq, ← hb16_eq]) rfl
    simp only [Width.bytes] at hmr
    have h_addr : (pBase L 16 + (b.val : ℤ) * 4).toNat = pBase L 16 + b.val * 4 := by omega
    refine ⟨?_, by omega⟩
    cases hld : M₀.load (pBase L 16 + b.val * 4) .w32 with
    | none => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ _ | pair _ _ => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb16_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.context_lens b ⟨0, ht⟩ : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hBtCell : ∀ (b : Fin B) (k : Fin MB),
      M₀.load (pBase L 32 + (b.val * pU32 L 8 + k.val) * 4) .w32 = some (.int (i.block_table b k)) ∧
      pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 + 4 ≤ 2 ^ 64 := by
    intro b k
    have hv := hbt_in ⟨b, k, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint32, hint8] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.1 _ rfl ⟨b, k, ⟨⟩⟩
      (pBase L 32 + ((b.val : ℤ) * (pU32 L 8 : ℤ) + (k.val : ℤ)) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint32, hint8, ← hb32_eq, ← h8_eq]) rfl
    simp only [Width.bytes] at hmr
    have h_addr : (pBase L 32 + ((b.val : ℤ) * (pU32 L 8 : ℤ) + (k.val : ℤ)) * 4).toNat =
        pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 := by
      have h1 : (0 : ℤ) ≤ (b.val : ℤ) * (pU32 L 8 : ℤ) := by positivity
      omega
    have h_bound : pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 + 4 ≤ 2 ^ 64 := by
      have h1 : (0 : ℤ) ≤ (b.val : ℤ) * (pU32 L 8 : ℤ) := by positivity
      omega
    refine ⟨?_, h_bound⟩
    cases hld : M₀.load (pBase L 32 + (b.val * pU32 L 8 + k.val) * 4) .w32 with
    | none => rw [← hb32_eq, ← h8_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ _ | pair _ _ => rw [← hb32_eq, ← h8_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb32_eq, ← h8_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = i.block_table b k := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hLogitsCell : ∀ (b : Fin B) (p : Fin L_s),
      pBase L 24 + (b.val * L_s + p.val) * 4 + 4 ≤ 2 ^ 64 := by
    intro b p
    have hm := (hmem _ rfl).2
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm _ rfl ⟨b, ⟨0, by dsimp; omega⟩, p, ⟨⟩⟩
      (pBase L 24 + ((b.val : ℤ) * (L_s : ℤ) + (p.val : ℤ)) * 4) (.float .fp32) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.TensorLayout.withTolerance, Spec.Shape.at, Option.isSome_some,
        hint24, hint4, hNn_eq, ← hb24_eq, ← hL_eq]) rfl
    simp only [Width.bytes] at hmr
    have h1 : (0 : ℤ) ≤ (b.val : ℤ) * (L_s : ℤ) := by positivity
    omega
  exact {
    hValid := hValid
    hSched := hSched
    hB_pos := hB_pos
    hNn := hNn_eq
    hH := hH_eq
    hD := hD_eq
    hBS := hBS
    hL_pos := hL_pos
    hSPLIT := hSPLIT_eq
    hL_div := hL_div
    hgx := hgx
    hgy := hgy
    hgz := hgz
    hload_0 := hB_eq ▸ hld0
    hint_0 := hB_eq ▸ hint0
    hload_4 := hL_eq ▸ hld4
    hint_4 := hL_eq ▸ hint4
    hload_8 := h8_eq ▸ hld8
    hint_8 := h8_eq ▸ hint8
    hload_16 := hb16_eq ▸ hld16
    hint_16 := hb16_eq ▸ hint16
    hload_24 := hb24_eq ▸ hld24
    hint_24 := hb24_eq ▸ hint24
    hload_32 := hb32_eq ▸ hld32
    hint_32 := hb32_eq ▸ hint32
    hload_48 := hb48_eq ▸ hld48
    hint_48 := hb48_eq ▸ hint48
    hB_lt := by dsimp; omega
    hL_lt := by dsimp; omega
    hbtStr_lt := by omega
    hb16_lt := by omega
    hb24_lt := by omega
    hb32_lt := by omega
    hb48_lt := by omega
    hSchedCell := hSchedCell
    hCtxCell := hCtxCell
    hBtCell := hBtCell
    hLogitsCell := hLogitsCell
  }

private theorem extract_concrete_tma {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) :
    ConcreteTmaFacts L sz := by
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, hdescs, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_fp8_paged_mqa_logits_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨hq_map, _, _, _, hw_map, _⟩
  have hmq : ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧
      mq.dims = [128, sz.B * 64] ∧ mq.box = [128, 64] := by
    have hv := hq_map.1 _ rfl ⟨⟨0, F.hB_pos⟩, ⟨0, by rw [F.hNn]; decide⟩, ⟨0, by rw [F.hH]; decide⟩, ⟨0, by rw [F.hD]; decide⟩, ⟨⟩⟩
      "tensor_map_q" rfl _ 0 (.float .e4m3fn) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mq, hmq_eq, helem, hbox, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mq.dims = [128, sz.B * 64] := by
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
    have hbox' : mq.box = [128, 64] := by
      have hd := hdescs ("tensor_map_q", { box := [128, 64], swizzle := 128, dims := [], strides := [] })
        List.mem_cons_self _ 0 (.float .e4m3fn) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨mq', hmq', _, hbox', _⟩ := hd
      rw [hmq_eq] at hmq'; injection hmq' with h; subst h; exact hbox'
    exact ⟨mq, hmq_eq, (Option.some.inj helem).symm, hdims, hbox'⟩
  have hmw : ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧
      mw.dims = [64, sz.B] ∧ mw.box = [64, 1] := by
    have hv := hw_map.1 _ rfl ⟨⟨0, F.hB_pos⟩, ⟨0, by rw [F.hNn]; decide⟩, ⟨0, by rw [F.hH]; decide⟩, ⟨⟩⟩
      "tensor_map_weights" rfl _ 0 (.float .fp32) rfl (params[11]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mw, hmw_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mw.dims = [64, sz.B] := by
      cases hd0 : mw.dims with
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
    have hbox' : mw.box = [64, 1] := by
      have hd := hdescs ("tensor_map_weights", { box := [64, 1], swizzle := 0, dims := [], strides := [] })
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        _ 0 (.float .fp32) rfl (params[11]'(by decide)) (List.getElem_mem _) rfl
      obtain ⟨mw', hmw', _, hbox', _⟩ := hd
      rw [hmw_eq] at hmw'; injection hmw' with h; subst h; exact hbox'
    exact ⟨mw, hmw_eq, (Option.some.inj helem).symm, hdims, hbox'⟩
  have hmkv : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧ mkv.box = [128, 64, 1] := by
    have hd := hdescs ("tensor_map_kv", { box := [128, 64, 1], swizzle := 128, dims := [], strides := [] })
      (List.mem_cons_of_mem _ List.mem_cons_self)
      _ 0 (.float .e4m3fn) rfl (params[9]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkv, hmkv_eq, helem, hbox, _⟩ := hd
    exact ⟨mkv, hmkv_eq, (Option.some.inj helem).symm, hbox⟩
  have hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧ mkvs.box = [64, 1] := by
    have hd := hdescs ("tensor_map_kv_scales", { box := [64, 1], swizzle := 0, dims := [], strides := [] })
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      _ 0 (.float .fp32) rfl (params[10]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkvs, hmkvs_eq, helem, hbox, _⟩ := hd
    exact ⟨mkvs, hmkvs_eq, (Option.some.inj helem).symm, hbox⟩
  exact ⟨hmq, hmw, hmkv, hmkvs⟩

/-! ### 3a. Spec Cell Membership & Disjointness Lemmas -/

private theorem outputCell_logits {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (F : ConcretePreFacts L M₀ sz i) {b p : ℕ} (hb : b < sz.B) (hp : p < sz.L) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (pBase L 24 + ((b * sz.L + p : ℕ) : ℤ) * 4) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_self, _, rfl,
    ⟨⟨b, hb⟩, ⟨0, by rw [F.hNn]; decide⟩, ⟨p, hp⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec, Spec.Layout.outputs]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at,
    Option.isSome_some, F.hint_24, F.hint_4, F.hNn]
  push_cast; ring

private theorem outputCellOf_disjoint_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) (q : Fin sz.B)
    {b : Addr} {wb : Width} (hob : OutputCellOf L M₀ b wb) :
    b + wb.bytes ≤ pBase L 16 + q.val * 4 ∨ pBase L 16 + q.val * 4 + 4 ≤ b := by
  obtain ⟨lay, hlay, view, hv, fl, hfl, e, target, hev, htw⟩ := hob sz s i hpre
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  injection hlay with hlay; subst hlay
  cases hv with
  | tail _ h => cases h
  | head =>
    dsimp only [memSpec, MemSpec.of] at hSp
    have hapart := (hSp.2.2.2.2.2 sz s i hpre).2.1 _ rfl
    have h1 := hapart 0 _ rfl e (b : ℤ) wb ⟨fl, hfl, target, hev, htw⟩
    have hdisj := h1.1 5 _ rfl (by simp [stateViews])
      ⟨q, ⟨0, by rw [F.hNn]; decide⟩, ⟨⟩⟩ (pBase L 16 + (q.val : ℤ) * 4) .w32 ⟨_, rfl, .int .w32 false, ?_, rfl⟩
    · rcases hdisj with h | h
      · left; exact_mod_cast h
      · right; rw [show Width.w32.bytes = 4 from rfl] at h; exact_mod_cast h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, F.hint_16, F.hNn]

private theorem outputCellOf_disjoint_bt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) (q : Fin sz.B) (k : Fin sz.MB)
    {b : Addr} {wb : Width} (hob : OutputCellOf L M₀ b wb) :
    b + wb.bytes ≤ pBase L 32 + (q.val * pU32 L 8 + k.val) * 4 ∨
    pBase L 32 + (q.val * pU32 L 8 + k.val) * 4 + 4 ≤ b := by
  obtain ⟨lay, hlay, view, hv, fl, hfl, e, target, hev, htw⟩ := hob sz s i hpre
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  injection hlay with hlay; subst hlay
  cases hv with
  | tail _ h => cases h
  | head =>
    dsimp only [memSpec, MemSpec.of] at hSp
    have hapart := (hSp.2.2.2.2.2 sz s i hpre).2.1 _ rfl
    have h1 := hapart 0 _ rfl e (b : ℤ) wb ⟨fl, hfl, target, hev, htw⟩
    have hdisj := h1.1 6 _ rfl (by simp [stateViews])
      ⟨q, k, ⟨⟩⟩ (pBase L 32 + ((q.val : ℤ) * (pU32 L 8 : ℤ) + (k.val : ℤ)) * 4) .w32 ⟨_, rfl, .int .w32 false, ?_, rfl⟩
    · rcases hdisj with h | h
      · left; exact_mod_cast h
      · right; rw [show Width.w32.bytes = 4 from rfl] at h; exact_mod_cast h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, F.hint_32, F.hint_8]

private theorem outputCellOf_disjoint_sched {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (F : ConcretePreFacts L M₀ sz i) (sm : Fin (sz.S + 1)) (c : Fin 2)
    {b : Addr} {wb : Width} (hob : OutputCellOf L M₀ b wb) :
    b + wb.bytes ≤ pBase L 48 + (sm.val * 2 + c.val) * 4 ∨
    pBase L 48 + (sm.val * 2 + c.val) * 4 + 4 ≤ b := by
  obtain ⟨lay, hlay, view, hv, fl, hfl, e, target, hev, htw⟩ := hob sz s i hpre
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  injection hlay with hlay; subst hlay
  cases hv with
  | tail _ h => cases h
  | head =>
    dsimp only [memSpec, MemSpec.of] at hSp
    have hapart := (hSp.2.2.2.2.2 sz s i hpre).2.1 _ rfl
    have h1 := hapart 0 _ rfl e (b : ℤ) wb ⟨fl, hfl, target, hev, htw⟩
    have hdisj := h1.1 7 _ rfl (by simp [stateViews])
      ⟨sm, c, ⟨⟩⟩ (pBase L 48 + ((sm.val : ℤ) * 2 + (c.val : ℤ)) * 4) .w32 ⟨_, rfl, .int .w32 false, ?_, rfl⟩
    · rcases hdisj with h | h
      · left; exact_mod_cast h
      · right; rw [show Width.w32.bytes = 4 from rfl] at h; exact_mod_cast h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, F.hint_48]

private theorem inputCell_q {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mq : TensorMap} {sq d y : Nat}
    (hNn : sz.Nn = 1) (hH : sz.H = 64) (hD : sz.D = 128)
    (hmq : L.tmaps 64 = some mq) (hsq : mq.strides = [sq])
    (hy : y < sz.B * 64) (hd : d < 128) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mq.base + (d : ℤ) * 1 + (y : ℤ) * (sq : ℤ)) .w8 := by
  refine ⟨_, rfl, _, List.mem_cons_self, Or.inl ⟨_, rfl,
    ⟨⟨y / 64, by omega⟩, ⟨0, by omega⟩, ⟨y % 64, by omega⟩, ⟨d, by omega⟩, ⟨⟩⟩,
    .float .e4m3fn, ?_, rfl⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8" 0 (.stride 0 1) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmq, hsq, hNn, hH]
  have hy_eq : ((y / 64 : ℕ) : ℤ) * 64 + ((y % 64 : ℕ) : ℤ) = (y : ℤ) := by omega
  rw [hy_eq]; simp only [Nat.div_one]; ring

private theorem inputCell_weights {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mw : TensorMap} {sw h q : Nat}
    (hNn : sz.Nn = 1) (hH : sz.H = 64)
    (hmw : L.tmaps 448 = some mw) (hsw : mw.strides = [sw]) (hsw16 : sw % 16 = 0)
    (hq : q < sz.B) (hh : h < 64) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mw.base + (h : ℤ) * 4 + (q : ℤ) * (sw : ℤ)) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))), Or.inl ⟨_, rfl,
    ⟨⟨q, hq⟩, ⟨0, by omega⟩, ⟨h, by omega⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec, Spec.Layout.inputs]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmw, hsw, hNn]
  have hsw_div : ((sw / 4 : ℕ) : ℤ) * 4 = (sw : ℤ) := by omega
  calc (mw.base : ℤ) + ((q : ℤ) * ((sw / 4 : ℕ) : ℤ) + (h : ℤ)) * 4
      = (mw.base : ℤ) + (h : ℤ) * 4 + (q : ℤ) * (((sw / 4 : ℕ) : ℤ) * 4) := by ring
    _ = (mw.base : ℤ) + (h : ℤ) * 4 + (q : ℤ) * (sw : ℤ) := by rw [hsw_div]

private theorem inputCell_kv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mkv : TensorMap} {s1 s2 p j d : Nat}
    (hBS : sz.BS = 64) (hD : sz.D = 128)
    (hmkv : L.tmaps 192 = some mkv) (hstr : mkv.strides = [s1, s2])
    (hp : p < sz.NP) (hj : j < 64) (hd : d < 128) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mkv.base + (d : ℤ) * 1 + ((j : ℤ) * (s1 : ℤ) + (p : ℤ) * (s2 : ℤ))) .w8 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self,
    Or.inr ⟨⟨⟨p, hp⟩, ⟨j, by omega⟩, ⟨d, by omega⟩, ⟨⟩⟩, ?_⟩⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec, Spec.Layout.inputs,
    Spec.TensorLayout.expr, Spec.TensorLayout.of, Spec.Shape.at]
  have hstr1 : binding ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9" 0 (.stride 0 1) (.int .w64 true)) := rfl
  have hstr2 : binding ((Layout.Expr.var "tensor_map_kv.stride").get (Layout.Expr.lit 2)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_9" 0 (.stride 1 1) (.int .w64 true)) := rfl
  change ((mkv.base : ℤ) + (d : ℤ) * 1 + ((j : ℤ) * (s1 : ℤ) + (p : ℤ) * (s2 : ℤ)), Width.w8) ∈
    cellsRead binding params L M₀
      ((Layout.Expr.var "tensor_map_kv").get
          ((p : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (2 : Layout.Expr) +
           (j : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (1 : Layout.Expr) +
           (d : Layout.Expr)) *
        (Layout.Expr.var "tensor_map_kv_scales").get
          ((p : Layout.Expr) * (Layout.Expr.var "tensor_map_kv_scales.stride").get (1 : Layout.Expr) +
           (j : Layout.Expr)))
  simp only [cellsRead, List.mem_append]
  left
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, hstr2, Option.isSome_some, hmkv, hstr]
  simp only [List.mem_append, Option.toList, List.mem_singleton, Prod.mk.injEq, and_true, Nat.div_one]
  right; ring

private theorem inputCell_kv_scales {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {mkvs : TensorMap} {s1 p j : Nat}
    (hBS : sz.BS = 64) (hD : sz.D = 128)
    (hmkvs : L.tmaps 320 = some mkvs) (hstr : mkvs.strides = [s1]) (hs1_16 : s1 % 16 = 0)
    (hp : p < sz.NP) (hj : j < 64) :
    InputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (mkvs.base + (j : ℤ) * 4 + (p : ℤ) * (s1 : ℤ)) .w32 := by
  refine ⟨_, rfl, _, List.mem_cons_of_mem _ List.mem_cons_self,
    Or.inr ⟨⟨⟨p, hp⟩, ⟨j, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩, ?_⟩⟩
  have hstr1 : binding ((Layout.Expr.var "tensor_map_kv_scales.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_10" 0 (.stride 0 4) (.int .w64 true)) := rfl
  change ((mkvs.base : ℤ) + (j : ℤ) * 4 + (p : ℤ) * (s1 : ℤ), Width.w32) ∈
    cellsRead binding params L M₀
      ((Layout.Expr.var "tensor_map_kv").get
          ((p : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (2 : Layout.Expr) +
           (j : Layout.Expr) * (Layout.Expr.var "tensor_map_kv.stride").get (1 : Layout.Expr) +
           (0 : Layout.Expr)) *
        (Layout.Expr.var "tensor_map_kv_scales").get
          ((p : Layout.Expr) * (Layout.Expr.var "tensor_map_kv_scales.stride").get (1 : Layout.Expr) +
           (j : Layout.Expr)))
  simp only [cellsRead, List.mem_append]
  right
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr1, Option.isSome_some, hmkvs, hstr]
  simp only [List.mem_append, Option.toList, List.mem_singleton, Prod.mk.injEq, and_true]
  right
  have hs1_div : ((s1 / 4 : ℕ) : ℤ) * 4 = (s1 : ℤ) := by omega
  calc (mkvs.base : ℤ) + (j : ℤ) * 4 + (p : ℤ) * (s1 : ℤ)
      = (mkvs.base : ℤ) + (j : ℤ) * 4 + (p : ℤ) * (((s1 / 4 : ℕ) : ℤ) * 4) := by rw [hs1_div]
    _ = (mkvs.base : ℤ) + ((p : ℤ) * ((s1 / 4 : ℕ) : ℤ) + (j : ℤ)) * 4 := by ring

/-! ### 3b. Scheduler Arithmetic & Exact TMA Trip Count -/

private theorem splits_eq_of_nn1 {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    (hNn : sz.Nn = 1) (q : Fin sz.B) :
    i.toPagedMqaLogitsIn.splits 256 q =
      max 1 ((i.context_lens q ⟨0, by omega⟩ + 255) / 256) := by
  simp only [PagedMqaLogitsIn.splits, Tensor.getOr, hNn]
  have hlt : (0 : ℕ) < 1 := by decide
  simp only [hlt, ↓reduceDIte]
  rfl

private theorem splits_step_iff (c sp : ℕ) :
    (sp + 1) * 4 < (c + 63) / 64 ↔ sp + 1 < max 1 ((c + 255) / 256) := by
  omega

private theorem splits_mul256_le {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (hValid : PagedMqaLogitsIn.Valid sz.L i.toPagedMqaLogitsIn)
    (hNn : sz.Nn = 1) (hL_pos : 0 < sz.L) (hL_div : sz.L % 256 = 0) (q : Fin sz.B) :
    i.toPagedMqaLogitsIn.splits 256 q * 256 ≤ sz.L := by
  rw [splits_eq_of_nn1 i hNn q]
  let cv : ℕ := i.context_lens q ⟨0, by omega⟩
  have hc : cv ≤ sz.L := by
    have h := (hValid.2 q ⟨0, by omega⟩).1
    simpa [Spec.trigger] using h
  change max 1 ((cv + 255) / 256) * 256 ≤ sz.L
  omega

private theorem np_pos_of_safe {L : Launch 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (hValid : PagedMqaLogitsIn.Valid sz.L i.toPagedMqaLogitsIn)
    (hBS : sz.BS = 64) (hSafe : SafePagedMqaLaunch L sz i) : 0 < sz.NP := by
  obtain ⟨⟨b, t, hc_pos⟩, _⟩ := hSafe
  have hle : i.context_lens b t ≤ sz.MB * sz.BS := (hValid.2 b t).2.1
  have hMB_pos : 0 < sz.MB := by
    by_contra h0
    have hMB0 : sz.MB = 0 := by omega
    have hle0 : i.context_lens b t ≤ 0 := Nat.le_trans hle (by rw [hMB0, Nat.zero_mul])
    exact Nat.not_lt.mpr hle0 hc_pos
  have hbt := (hValid.2 b t).2.2 ⟨0, hMB_pos⟩ (by simp [hc_pos])
  let z : ℤ := i.toPagedMqaLogitsIn.block_table[b, ⟨0, hMB_pos⟩]
  have h1 : 0 ≤ z := hbt.1
  have h2 : z < (sz.NP : ℤ) := hbt.2
  omega

private theorem sched_bounds {L : Launch 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (hNn : sz.Nn = 1) (hSPLIT : sz.SPLIT = 256)
    (hSched : PagedMqaLogitsIn.ScheduleValid sz.SPLIT sz.S i.toPagedMqaLogitsIn i.schedule_meta)
    (hSafe : SafePagedMqaLaunch L sz i) (sm : Fin sz.S) :
    (∃ hsq : (i.schedule_meta sm.castSucc 0 : ℕ) < sz.B,
      (i.schedule_meta sm.castSucc 1 : ℕ) < i.toPagedMqaLogitsIn.splits 256 ⟨i.schedule_meta sm.castSucc 0, hsq⟩) ∧
    ((i.schedule_meta sm.succ 0 : ℕ) ≤ sz.B ∧
      (∀ heq : (i.schedule_meta sm.succ 0 : ℕ) < sz.B,
        (i.schedule_meta sm.succ 1 : ℕ) < i.toPagedMqaLogitsIn.splits 256 ⟨i.schedule_meta sm.succ 0, heq⟩) ∧
      ((i.schedule_meta sm.succ 0 : ℕ) = sz.B → (i.schedule_meta sm.succ 1 : ℕ) = 0)) ∧
    ((i.schedule_meta sm.castSucc 0 : ℕ) < (i.schedule_meta sm.succ 0 : ℕ) ∨
      (i.schedule_meta sm.castSucc 0 : ℕ) = (i.schedule_meta sm.succ 0 : ℕ) ∧
      (i.schedule_meta sm.castSucc 1 : ℕ) ≤ (i.schedule_meta sm.succ 1 : ℕ)) := by
  have hNonZero : ¬ ∀ b : Fin sz.B, (Tensor.getOr (i.toPagedMqaLogitsIn.context_lens[b]) (sz.Nn - 1) 0 + sz.SPLIT - 1) / sz.SPLIT = 0 := by
    intro hall
    obtain ⟨b, t, ht⟩ := hSafe.1
    have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
    subst ht0
    have h0 := hall b
    simp only [Tensor.getOr, hNn, hSPLIT, Nat.sub_self] at h0
    have hlt : (0 : ℕ) < 1 := by decide
    simp only [hlt, ↓reduceDIte] at h0
    let cv : ℕ := i.context_lens b ⟨0, by omega⟩
    have hc0 : (cv + 256 - 1) / 256 = 0 := h0
    have hcpos : 0 < cv := ht
    omega
  have hStart : ∃ hsq : i.schedule_meta sm.castSucc 0 < sz.B,
      i.schedule_meta sm.castSucc 1 < i.toPagedMqaLogitsIn.splits 256 ⟨i.schedule_meta sm.castSucc 0, hsq⟩ := by
    rcases hSched.2.2.1 sm with ⟨hzero, _⟩ | ⟨b, hb, hsp⟩
    · exact absurd hzero hNonZero
    · dsimp only at hb hsp
      have hsq : i.schedule_meta sm.castSucc 0 < sz.B := by rw [← hb]; exact b.isLt
      refine ⟨hsq, ?_⟩
      have hbf : (⟨i.schedule_meta sm.castSucc 0, hsq⟩ : Fin sz.B) = b := Fin.ext hb.symm
      rw [hbf, ← hSPLIT]; exact hsp
  have hEnd : i.schedule_meta sm.succ 0 ≤ sz.B ∧
      (∀ heq : i.schedule_meta sm.succ 0 < sz.B,
        i.schedule_meta sm.succ 1 < i.toPagedMqaLogitsIn.splits 256 ⟨i.schedule_meta sm.succ 0, heq⟩) ∧
      (i.schedule_meta sm.succ 0 = sz.B → i.schedule_meta sm.succ 1 = 0) := by
    by_cases hlt : sm.val + 1 < sz.S
    · let sm' : Fin sz.S := ⟨sm.val + 1, hlt⟩
      have hcast : sm'.castSucc = sm.succ := Fin.ext rfl
      rcases hSched.2.2.1 sm' with ⟨hzero, _⟩ | ⟨b, hb, hsp⟩
      · exact absurd hzero hNonZero
      · dsimp only at hb hsp
        rw [hcast] at hb hsp
        have hblt : i.schedule_meta sm.succ 0 < sz.B := by rw [← hb]; exact b.isLt
        refine ⟨Nat.le_of_lt hblt, fun heq => ?_, fun hEqB => absurd hEqB (Nat.ne_of_lt hblt)⟩
        have hbf : (⟨i.schedule_meta sm.succ 0, heq⟩ : Fin sz.B) = b := Fin.ext hb.symm
        rw [hbf, ← hSPLIT]; exact hsp
    · have hlast : sm.succ = Fin.last sz.S := Fin.ext (by have := sm.isLt; simp [Fin.last]; omega)
      have hpair := hSched.2.1
      dsimp only at hpair
      rw [← hlast] at hpair
      have h0 : i.schedule_meta sm.succ 0 = sz.B := congrArg Prod.fst hpair
      have h1 : i.schedule_meta sm.succ 1 = 0 := congrArg Prod.snd hpair
      exact ⟨Nat.le_of_eq h0, fun heq => absurd h0 (Nat.ne_of_lt heq), fun _ => h1⟩
  exact ⟨hStart, hEnd, hSched.2.2.2 sm⟩

private def totalSplitsUpTo {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : ℕ → ℕ
  | 0 => 0
  | q + 1 => totalSplitsUpTo i q +
      if h : q < sz.B then i.toPagedMqaLogitsIn.splits 256 ⟨q, h⟩ else 0

private def linIdx {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) (q sp : ℕ) : ℕ :=
  totalSplitsUpTo i q + sp

private theorem totalSplitsUpTo_mono {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) :
    ∀ {a b : ℕ}, a ≤ b → totalSplitsUpTo i a ≤ totalSplitsUpTo i b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem linIdx_lt_of_lt_fst {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    {q₁ q₂ sp₁ sp₂ : ℕ} (hq₁ : q₁ < sz.B)
    (hsp₁ : sp₁ < i.toPagedMqaLogitsIn.splits 256 ⟨q₁, hq₁⟩) (hlt : q₁ < q₂) :
    linIdx i q₁ sp₁ < linIdx i q₂ sp₂ := by
  have h1 : linIdx i q₁ sp₁ < totalSplitsUpTo i (q₁ + 1) := by
    simp only [linIdx, totalSplitsUpTo, hq₁, ↓reduceDIte]; omega
  have h2 : totalSplitsUpTo i (q₁ + 1) ≤ totalSplitsUpTo i q₂ := totalSplitsUpTo_mono i hlt
  have h3 : totalSplitsUpTo i q₂ ≤ linIdx i q₂ sp₂ := Nat.le_add_right _ _
  omega

private theorem linIdx_le_of_lex {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    {q₁ q₂ sp₁ sp₂ : ℕ} (hq₁ : q₁ < sz.B)
    (hsp₁ : sp₁ < i.toPagedMqaLogitsIn.splits 256 ⟨q₁, hq₁⟩)
    (hlex : q₁ < q₂ ∨ q₁ = q₂ ∧ sp₁ ≤ sp₂) :
    linIdx i q₁ sp₁ ≤ linIdx i q₂ sp₂ := by
  rcases hlex with hlt | ⟨rfl, hle⟩
  · exact Nat.le_of_lt (linIdx_lt_of_lt_fst i hq₁ hsp₁ hlt)
  · simp only [linIdx]; omega

private theorem linIdx_lt_of_lex_ne {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    {q₁ q₂ sp₁ sp₂ : ℕ} (hq₁ : q₁ < sz.B)
    (hsp₁ : sp₁ < i.toPagedMqaLogitsIn.splits 256 ⟨q₁, hq₁⟩)
    (hlex : q₁ < q₂ ∨ q₁ = q₂ ∧ sp₁ ≤ sp₂) (hne : ¬ (q₁ = q₂ ∧ sp₁ = sp₂)) :
    linIdx i q₁ sp₁ < linIdx i q₂ sp₂ := by
  rcases hlex with hlt | ⟨rfl, hle⟩
  · exact linIdx_lt_of_lt_fst i hq₁ hsp₁ hlt
  · simp only [linIdx]; omega

private theorem linIdx_step_eq {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    {q sp : ℕ} (hq : q < sz.B)
    (hsp : sp < i.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩) :
    linIdx i (if sp + 1 < i.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then q else q + 1)
             (if sp + 1 < i.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then sp + 1 else 0) =
      linIdx i q sp + 1 := by
  split_ifs with hstay
  · simp only [linIdx]; omega
  · have hlast : sp + 1 = i.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ := by omega
    simp only [linIdx, totalSplitsUpTo, hq, ↓reduceDIte, Nat.add_zero]
    omega

private theorem linIdx_eq_iff_pair_eq {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    {q₁ q₂ sp₁ sp₂ : ℕ}
    (h1 : (∃ hq₁ : q₁ < sz.B, sp₁ < i.toPagedMqaLogitsIn.splits 256 ⟨q₁, hq₁⟩) ∨ (q₁ = sz.B ∧ sp₁ = 0))
    (h2 : (∃ hq₂ : q₂ < sz.B, sp₂ < i.toPagedMqaLogitsIn.splits 256 ⟨q₂, hq₂⟩) ∨ (q₂ = sz.B ∧ sp₂ = 0)) :
    linIdx i q₁ sp₁ = linIdx i q₂ sp₂ ↔ q₁ = q₂ ∧ sp₁ = sp₂ := by
  constructor
  · intro heq
    by_cases hq : q₁ = q₂
    · subst hq; simp only [linIdx] at heq; exact ⟨rfl, by omega⟩
    · exfalso
      rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
      · rcases h1 with ⟨hq₁, hsp₁⟩ | ⟨rfl, _⟩
        · exact Nat.ne_of_lt (linIdx_lt_of_lt_fst i hq₁ hsp₁ hlt) heq
        · rcases h2 with ⟨hq₂, _⟩ | ⟨rfl, _⟩ <;> omega
      · rcases h2 with ⟨hq₂, hsp₂⟩ | ⟨rfl, _⟩
        · exact Nat.ne_of_lt (linIdx_lt_of_lt_fst i hq₂ hsp₂ hgt) heq.symm
        · rcases h1 with ⟨hq₁, _⟩ | ⟨rfl, _⟩ <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

private def roleIdOfWarp (w : ℕ) : ℕ := if w < 16 then w / 4 else w - 16

private theorem eval_tWarpId {env : Var → Option ℤ} {tid : ℕ}
    (htid : tid < 640) (ht : env (.sreg .tidX) = some (tid : ℤ)) :
    tWarpId.eval env = some ((tid / 32 : ℕ) : ℤ) := by
  have ht' : (SymTerm.var (.sreg .tidX)).eval env = some (tid : ℤ) := ht
  simpa [tWarpId] using eval_shr_u32 (va := tid) (vb := 5) (by omega) (by decide) ht' rfl

private theorem eval_tRoleId {env : Var → Option ℤ} {tid : ℕ}
    (htid : tid < 640) (ht : env (.sreg .tidX) = some (tid : ℤ)) :
    tRoleId.eval env = some ((roleIdOfWarp (tid / 32) : ℕ) : ℤ) := by
  unfold tRoleId roleIdOfWarp
  have ht' : (SymTerm.var (.sreg .tidX)).eval env = some (tid : ℤ) := ht
  have hgt := eval_setp_u32 (c := .gt) ht' (b := .const 511) rfl
  by_cases h512 : tid < 512
  · have hgt0 : (SymTerm.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 511)).eval env = some 0 := by
      rw [hgt]; simp [Cmp.eval]; omega
    rw [eval_selp_false hgt0]
    have hw := eval_tWarpId htid ht
    have hshr := eval_shr_u32 (va := tid / 32) (vb := 2) (by omega) (by decide) hw (b := .const 2) rfl
    rw [hshr]; simp only [show tid / 32 < 16 by omega, ↓reduceIte]
    rfl
  · have hgt1 : (SymTerm.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 511)).eval env = some 1 := by
      rw [hgt]; simp [Cmp.eval]; omega
    rw [eval_selp_true hgt1]
    have hsub := eval_add32_sub512 (by omega) htid ht'
    have hshr := eval_shr_u32 (va := tid - 512) (vb := 5) (by omega) (by decide) hsub (b := .const 5) rfl
    rw [hshr]; simp only [show ¬(tid / 32 < 16) by omega, ↓reduceIte]
    congr 2; omega

end SpecAndSched

/-! ## 4. Concrete `SafeStmtExt` Proofs (Shared Preamble, Math Warps, TMA Warps) -/

section BodyProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem adList_all_b32 : ∀ p ∈ adList, p.1 = B32 := by
  intro p hp
  simp only [adList, List.mem_map] at hp
  rcases hp with ⟨_, _, rfl⟩
  rfl

private theorem body_asyncDsts_sub : ∀ p ∈ stmtAsyncDsts body, p ∈ adList := by
  intro p hp
  rw [← adList_eq]
  exact List.mem_eraseDups.mpr hp

private theorem stmtAsyncDsts_splitAt {target : Nat} :
    ∀ {s sPre sPost : Stmt} {gi : GInstr},
      splitAtSite target s = some (sPre, gi, sPost) →
      (∀ p ∈ stmtAsyncDsts sPre, p ∈ stmtAsyncDsts s) ∧
      (∀ p ∈ stmtAsyncDsts sPost, p ∈ stmtAsyncDsts s)
  | .instr g, _, _, _, hsp => by
    simp only [splitAtSite] at hsp
    split_ifs at hsp
    injection hsp with hsp
    rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
    rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
    exact ⟨fun _ h => by simp [stmtAsyncDsts] at h, fun _ h => by simp [stmtAsyncDsts] at h⟩
  | .seq s1 s2, sPre, sPost, gi, hsp => by
    simp only [splitAtSite] at hsp
    cases h1 : splitAtSite target s1 with
    | some p =>
      rcases p with ⟨a, g1, b⟩
      rw [h1] at hsp; dsimp only at hsp
      injection hsp with hsp
      rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
      rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
      obtain ⟨ha, hb⟩ := stmtAsyncDsts_splitAt h1
      refine ⟨fun x hx => List.mem_append_left _ (ha x hx), ?_⟩
      cases b with
      | skip => exact fun x hx => List.mem_append_right _ hx
      | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ =>
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ (hb x h)
        · exact List.mem_append_right _ h
    | none =>
      rw [h1] at hsp; dsimp only at hsp
      cases h2 : splitAtSite target s2 with
      | none => rw [h2] at hsp; cases hsp
      | some p =>
        rcases p with ⟨a, g2, b⟩
        rw [h2] at hsp; dsimp only at hsp
        injection hsp with hsp
        rcases Prod.mk.inj hsp with ⟨rfl, hsp2⟩
        rcases Prod.mk.inj hsp2 with ⟨rfl, rfl⟩
        obtain ⟨ha, hb⟩ := stmtAsyncDsts_splitAt h2
        refine ⟨?_, fun x hx => List.mem_append_right _ (hb x hx)⟩
        cases a with
        | skip => exact fun x hx => List.mem_append_left _ hx
        | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ =>
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (ha x h)
  | .skip, _, _, _, hsp | .ite _ _ _, _, _, _, hsp | .doWhile _ _, _, _, _, hsp => by cases hsp

private def baseEnv (L : Launch 𝕜) (sz : Sizes) (c tid : Nat) (it : Nat → Option ℤ) : Var → Option ℤ
  | .sreg .tidX    => some (tid : ℤ)
  | .sreg .ctaidX  => some (c : ℤ)
  | .sreg .laneid  => some ((tid % 32 : ℕ) : ℤ)
  | .param 0  .w32 => some (sz.B : ℤ)
  | .param 4  .w32 => some (sz.L : ℤ)
  | .param 8  .w32 => some (pU32 L 8 : ℤ)
  | .param 16 .w64 => some (pBase L 16 : ℤ)
  | .param 24 .w64 => some (pBase L 24 : ℤ)
  | .param 32 .w64 => some (pBase L 32 : ℤ)
  | .param 48 .w64 => some (pBase L 48 : ℤ)
  | .iter k        => it k
  | _              => none

private theorem baseEnv_ok {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (F : ConcretePreFacts L M₀ sz i)
    (hS_lt : sz.S < 2 ^ 30)
    (c : Fin L.nctaid.size) (tid : Fin 640) (it : Nat → Option ℤ) :
    FpEnvOk (L.cta c.val) tid.val (baseEnv L sz c.val tid.val it) := by
  have hntid : L.ntid = some ⟨640, 1, 1⟩ := hSp.1
  have hcluster : L.cluster = ⟨1, 1, 1⟩ := hSp.2.1
  have hcsz : L.cluster.size ≤ 1 := by simp [hcluster, Dim3.size]
  have hcx_lt : c.val < sz.S := by
    have hlt := c.isLt
    simp only [Dim3.size, F.hgx, F.hgy, F.hgz, Nat.mul_one] at hlt
    exact hlt
  have hcta_param : (L.cta c.val).param = L.param := by simp [Launch.cta, hcsz]
  have hcta_tidX : (L.cta c.val).sreg tid.val .tidX = some tid.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster,
      Dim3.size, hntid, Nat.mod_eq_of_lt tid.isLt]
  have hcta_ctaidX : (L.cta c.val).sreg tid.val .ctaidX = some c.val := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.rankOf, Launch.clustered, hcluster,
      Dim3.size, Dim3.pos, hntid, F.hgx, F.hgy, F.hgz, Nat.mod_eq_of_lt hcx_lt]
  have hcta_laneid : (L.cta c.val).sreg tid.val .laneid = some (tid.val % 32) := by
    simp [Launch.cta, hcsz, Launch.sreg, Launch.localTid, Launch.clustered, hcluster,
      Dim3.size, hntid]
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro sr _ v hsreg z hzeq
    cases sr <;> simp [baseEnv] at hzeq
    · subst hzeq; rw [hcta_tidX] at hsreg; injection hsreg with hv; subst hv; exact ⟨rfl, by omega⟩
    · subst hzeq; rw [hcta_ctaidX] at hsreg; injection hsreg with hv; subst hv; exact ⟨rfl, by omega⟩
    · subst hzeq; rw [hcta_laneid] at hsreg; injection hsreg with hv; subst hv; exact ⟨rfl, by omega⟩
  · intro sr hsr _ _ _ hzeq
    cases sr <;> simp [baseEnv] at hzeq <;> simp [SReg.width] at hsr
  · intro off w v hld z hzeq
    rw [hcta_param] at hld
    have hcases :
        (off = 0  ∧ w = .w32 ∧ z = (sz.B : ℤ)) ∨
        (off = 4  ∧ w = .w32 ∧ z = (sz.L : ℤ)) ∨
        (off = 8  ∧ w = .w32 ∧ z = (pU32 L 8 : ℤ)) ∨
        (off = 16 ∧ w = .w64 ∧ z = (pBase L 16 : ℤ)) ∨
        (off = 24 ∧ w = .w64 ∧ z = (pBase L 24 : ℤ)) ∨
        (off = 32 ∧ w = .w64 ∧ z = (pBase L 32 : ℤ)) ∨
        (off = 48 ∧ w = .w64 ∧ z = (pBase L 48 : ℤ)) := by
      unfold baseEnv at hzeq
      split at hzeq <;> simp_all
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [F.hload_0] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hB_lt⟩
    · rw [F.hload_4] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hL_lt⟩
    · rw [F.hload_8] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hbtStr_lt⟩
    · rw [F.hload_16] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hb16_lt⟩
    · rw [F.hload_24] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hb24_lt⟩
    · rw [F.hload_32] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hb32_lt⟩
    · rw [F.hload_48] at hld; injection hld with hv; subst hv
      exact ⟨rfl, Int.natCast_nonneg _, by simp [Width.bits]; exact_mod_cast F.hb48_lt⟩

private theorem val_eq_int_of_rd_load {M₀ : Mem 𝕜} {a : Addr} {v : Val 𝕜} {z : ℤ}
    (hrd : M₀.rd a = some ⟨.w32, v⟩) (hld : M₀.load a .w32 = some (.int z)) :
    v = .int z := by
  have hcell : MemRead.cellAt? M₀ a .w32 = some v := by
    simp [MemRead.cellAt?, hrd]
  have hld' : M₀.load a .w32 = some v := by
    change MemRead.load M₀ a .w32 = some v
    simp [MemRead.load, hcell]
  rw [hld'] at hld
  exact Option.some.inj hld

private theorem ro_lane_u32_valid {M₀ : Mem 𝕜} {env : Var → Option ℤ}
    {a : Addr} {vid : Nat} {z : ℤ}
    (hrd : ∃ v, M₀.rd a = some ⟨.w32, v⟩)
    (hld : M₀.load a .w32 = some (.int z))
    (hz0 : 0 ≤ z) (hzlt : z < 2 ^ 32)
    (henv : env (.iter vid) = some z) :
    ∃ (v v' : Val 𝕜),
      M₀.rd a = some ⟨.w32, v⟩ ∧
      ITy.widen ⟨.u, .w32⟩ .w32 v = some v' ∧
      Reads env (.bits .w32) (.var (.iter vid)) v' := by
  obtain ⟨v, hv⟩ := hrd
  have hveq : v = .int z := val_eq_int_of_rd_load hv hld
  subst hveq
  refine ⟨.int z, .int z, hv, rfl, ?_⟩
  intro z' hz'
  simp only [SymTerm.eval, henv, Option.some.injEq] at hz'
  subst hz'
  exact ⟨rfl, hz0, by simpa [Width.bits] using hzlt⟩

private theorem ro_valid_ctx_of_lt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {env : Var → Option ℤ} {ro : SymRoLoad} {qT : SymTerm} {q vid : Nat}
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSafe₀ : SafePagedMqaLaunch L sz₀ i₀)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hCtxCells : ∀ b : Fin sz₀.B, ∃ v, M₀.rd (pBase L 16 + b.val * 4) = some ⟨.w32, v⟩)
    (hproj : projectRo ro = (ro.site, tCtxAddr qT, ⟨.u, .w32⟩, .w32, [vid], ro.pc))
    (hp16 : env (.param 16 .w64) = some (pBase L 16 : ℤ))
    (hq : q < sz₀.B) (hqT : qT.eval env = some (q : ℤ))
    (hvid : env (.iter vid) = some (i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩ : ℤ)) :
    ro.Valid env M₀ (OutputCellOf L M₀) := by
  rcases ro with ⟨site, addr, loadTy, dstW, vids, pc⟩
  simp only [projectRo, Prod.mk.injEq] at hproj
  rcases hproj with ⟨_, rfl, rfl, rfl, rfl, _⟩
  intro _
  obtain ⟨hld, hbd⟩ := F₀.hCtxCell ⟨q, hq⟩ (by rw [F₀.hNn]; decide)
  dsimp only at hld hbd
  have hmul : q * 4 < 2 ^ 64 := by have := hSafe₀.2.1; omega
  have haddr : (tCtxAddr qT).eval env = some ((pBase L 16 + q * 4 : ℕ) : ℤ) := by
    unfold tCtxAddr
    have h1 := eval_mulWide_u32_lt hmul hqT (b := .const 4) (vb := 4) rfl
    exact eval_add64_lt (by omega) hp16 h1
  refine ⟨pBase L 16 + q * 4, haddr, fun idx v hv => ?_⟩
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
    simp only [Nat.zero_mul, Nat.add_zero]
    have hcle : i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩ ≤ sz₀.L := by
      have h := (F₀.hValid.2 ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
      simpa [Spec.trigger] using h
    have hclt32 : i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩ < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hcle (Nat.lt_trans hSafe₀.2.2.1 (by decide))
    exact ⟨fun b wb hob => outputCellOf_disjoint_ctx hSp hpre₀ F₀ ⟨q, hq⟩ hob,
      fun base d lo hi => hNoStraddle _ base d lo hi,
      ro_lane_u32_valid (hCtxCells ⟨q, hq⟩) hld (Int.natCast_nonneg _) (by exact_mod_cast hclt32) hvid⟩
  | succ k => simp at hv

private theorem ro_valid_of_pc_false {M₀ : Mem 𝕜} {env : Var → Option ℤ}
    {AW : Addr → Width → Prop} {ro : SymRoLoad}
    (hfalse : ¬ pcHolds env ro.pc) : ro.Valid env M₀ AW :=
  fun hpc => absurd hpc hfalse

private theorem pcHolds_not_of_mem_zero {env : Var → Option ℤ} {pc : List SymTerm} {t : SymTerm}
    (hmem : t ∈ pc) (hz : t.eval env = some 0) : ¬ pcHolds env pc := by
  intro hpc
  exact hpc t hmem hz

/-- Valid page index transmitted through `block_table[q, k]` / zero-padding and `shfl.sync.idx`
at `site 258`: fits in 32 bits and is strictly below `sz'.NP` for every valid spec instantiation. -/
private def ValidPage (L : Launch 𝕜) (M₀ : Mem 𝕜) (v : Val 𝕜) : Prop :=
  ∃ pg : ℕ, pg < 2 ^ 32 ∧ v.bits? .w32 = some (pg : ℤ) ∧ v.Fits .w32 ∧
    ∀ (sz' : Sizes) (s' : (memSpec (𝕜 := 𝕜)).State sz') (i' : (memSpec (𝕜 := 𝕜)).In sz'),
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ →
      pg < sz'.NP

private theorem validPage_zero {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafePagedMqaLaunch L sz i)
    {v : Val 𝕜} (hbits : v.bits? .w32 = some 0) (hfits : v.Fits .w32) :
    ValidPage L M₀ v := by
  refine ⟨0, by decide, hbits, hfits, fun sz' s' i' hpre' => ?_⟩
  have F' := extract_concrete_pre hL hSp hpre'
  exact np_pos_of_safe F'.hValid F'.hBS (hSafe sz' s' i' hpre')

private theorem tma_qw_op_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (T₀ : ConcreteTmaFacts L sz₀)
    (c : Fin L.nctaid.size) (env : Var → Option ℤ)
    {op : SymTmaOp} (hop : isAllowedQWTmaOp op = true) :
    op.Valid env (L.cta c.val) (OutputCellOf L M₀) (InputCellOf L M₀) := by
  have hcsz : L.cluster.size ≤ 1 := by simp [hSp.2.1, Dim3.size]
  have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by simp [Launch.cta, hcsz]
  cases op with
  | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedQWTmaOp] at hop
  | load _ _ tm cs g4 =>
    cases tm <;> simp [isAllowedQWTmaOp] at hop
    rename_i pval
    cases cs with
    | nil => simp [isAllowedQWTmaOp] at hop
    | cons c0 cs1 => cases cs1 with
      | nil => simp [isAllowedQWTmaOp] at hop
      | cons c1 cs2 => cases cs2 with
        | cons _ _ => simp [isAllowedQWTmaOp] at hop
        | nil =>
          cases g4 with
          | true => simp [isAllowedQWTmaOp] at hop
          | false =>
            have hpval : pval = 64 ∨ pval = 448 := by
              by_cases h64 : pval = 64
              · exact Or.inl h64
              · by_cases h448 : pval = 448
                · exact Or.inr h448
                · simp [isAllowedQWTmaOp, h64, h448] at hop
            rcases hpval with rfl | rfl
            · intro _
              refine ⟨64, rfl, fun xs hlen _ m hm hwf => ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte] at hwf ⊢
              rw [hcta_tmaps] at hm
              change L.tmaps 64 = some m at hm
              obtain ⟨mq, hmq, helem, hdims, hbox⟩ := T₀.hmq
              rw [hmq] at hm; injection hm with hm; subst hm
              obtain ⟨_, sq, hsq, _⟩ := tma_wellFormed_2d hwf.1 (by simp [hbox])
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
                    have hB_eq : sz'.B = sz₀.B := by
                      have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                      injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                    rw [ha]
                    change InputCell ((memSpec (𝕜 := 𝕜)).spec sz') params binding L M₀ _ _
                    simpa [Nat.cast_add, Nat.cast_mul] using
                      inputCell_q (d := (x0 + (idx % 128 : ℕ)).toNat) (y := (x1 + (idx / 128 % 64 : ℕ)).toNat)
                        F'.hNn F'.hH F'.hD hmq hsq (by omega) (by omega)
            · intro _
              refine ⟨448, rfl, fun xs hlen _ m hm hwf => ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte] at hwf ⊢
              rw [hcta_tmaps] at hm
              change L.tmaps 448 = some m at hm
              obtain ⟨mw, hmw, helem, hdims, hbox⟩ := T₀.hmw
              rw [hmw] at hm; injection hm with hm; subst hm
              obtain ⟨_, sw, hsw, hsw16⟩ := tma_wellFormed_2d hwf.1 (by simp [hbox])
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
                    have hB_eq : sz'.B = sz₀.B := by
                      have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                      injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                    rw [ha]
                    change InputCell ((memSpec (𝕜 := 𝕜)).spec sz') params binding L M₀ _ _
                    simpa [Nat.cast_add, Nat.cast_mul] using
                      inputCell_weights (h := (x0 + (idx % 64 : ℕ)).toNat) (q := (x1 + (idx / 64 % 1 : ℕ)).toNat)
                        F'.hNn F'.hH hmw hsw hsw16 (by omega) (by omega)

private theorem tma_kv_op_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (T₀ : ConcreteTmaFacts L sz₀)
    (c : Fin L.nctaid.size) (env : Var → Option ℤ)
    {pg : ℕ} (hpg32 : pg < 2 ^ 32) (hpgEnv : env (.iter 21) = some (pg : ℤ))
    (hpgNP : ∀ (sz' : Sizes) (s' : (memSpec (𝕜 := 𝕜)).State sz') (i' : (memSpec (𝕜 := 𝕜)).In sz'),
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ →
      pg < sz'.NP)
    {op : SymTmaOp} (hop : isAllowedKvTmaOp op = true) :
    op.Valid env (L.cta c.val) (OutputCellOf L M₀) (InputCellOf L M₀) := by
  have hcsz : L.cluster.size ≤ 1 := by simp [hSp.2.1, Dim3.size]
  have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by simp [Launch.cta, hcsz]
  have htoSigned_ge0 : ∀ x : ℤ, x = toSigned .w32 (pg : ℤ) → 0 ≤ x → x = (pg : ℤ) := by
    intro x hx hx0
    simp only [toSigned, Width.bits] at hx
    omega
  cases op with
  | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedKvTmaOp] at hop
  | load _ _ tm cs g4 =>
    cases tm <;> simp [isAllowedKvTmaOp] at hop
    rename_i pval
    cases g4 with
    | true => simp [isAllowedKvTmaOp] at hop
    | false =>
      by_cases h192 : pval = 192
      · subst h192
        cases cs with
        | nil => simp [isAllowedKvTmaOp] at hop
        | cons c0 cs1 => cases cs1 with
          | nil => simp [isAllowedKvTmaOp] at hop
          | cons c1 cs2 => cases cs2 with
            | nil => simp [isAllowedKvTmaOp] at hop
            | cons c2 cs3 => cases cs3 with
              | cons _ _ => simp [isAllowedKvTmaOp] at hop
              | nil =>
                cases c0 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i z0
                cases c1 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i z1
                cases c2 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i v2
                cases v2 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i vid
                have hz0 : z0 = 0 := by by_contra h; simp [isAllowedKvTmaOp, h] at hop
                have hz1 : z1 = 0 := by by_contra h; simp [isAllowedKvTmaOp, hz0, h] at hop
                have hvid : vid = 21 := by by_contra h; simp [isAllowedKvTmaOp, hz0, hz1, h] at hop
                subst hz0; subst hz1; subst hvid
                intro _
                refine ⟨192, rfl, fun xs hlen hzip m hm hwf => ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hwf ⊢
                rw [hcta_tmaps] at hm
                change L.tmaps 192 = some m at hm
                obtain ⟨mkv, hmkv, helem, hbox⟩ := T₀.hmkv
                rw [hmkv] at hm; injection hm with hm; subst hm
                obtain ⟨⟨d0, d1, d2, hdims⟩, s1, s2, hstr, _, _⟩ := tma_wellFormed_3d hwf.1 (by simp [hbox])
                cases xs with
                | nil => simp at hlen
                | cons x0 xs1 => cases xs1 with
                  | nil => simp at hlen
                  | cons x1 xs2 => cases xs2 with
                    | nil => simp at hlen
                    | cons x2 xs3 => cases xs3 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hx0 : x0 = 0 := by
                          have h := hzip (.const 0, x0) (by simp) 0 rfl
                          simpa [toSigned, Width.bits] using h
                        have hx1 : x1 = 0 := by
                          have h := hzip (.const 0, x1) (by simp) 0 rfl
                          simpa [toSigned, Width.bits] using h
                        have hx2 : x2 = toSigned .w32 (pg : ℤ) :=
                          hzip (.var (.iter 21), x2) (by simp) (pg : ℤ) hpgEnv
                        intro idx _ a hpl
                        obtain ⟨_, _, _, _, h2lo, _, ha⟩ := TensorMap.place_fst_eq_3d hdims hstr hbox hpl
                        rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                        have hmod1 : idx / 128 / 64 % 1 = 0 := Nat.mod_one _
                        rw [hmod1] at h2lo
                        rw [hx0, hx1, hmod1] at ha
                        have hx2_eq : x2 = (pg : ℤ) := htoSigned_ge0 x2 hx2 (by omega)
                        rw [hx2_eq] at ha
                        have hd_lt : idx % 128 < 128 := Nat.mod_lt _ (by decide)
                        have hj_lt : idx / 128 % 64 < 64 := Nat.mod_lt _ (by decide)
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hSp hpre'
                        rw [ha]
                        simp only [zero_add, add_zero, Int.toNat_natCast]
                        change InputCell ((memSpec (𝕜 := 𝕜)).spec sz') params binding L M₀ _ _
                        simpa [Nat.cast_add, Nat.cast_mul] using
                          inputCell_kv F'.hBS F'.hD hmkv hstr (hpgNP sz' s' i' hpre') hj_lt hd_lt
      · by_cases h320 : pval = 320
        · subst h320
          cases cs with
          | nil => simp [isAllowedKvTmaOp] at hop
          | cons c0 cs1 => cases cs1 with
            | nil => simp [isAllowedKvTmaOp] at hop
            | cons c1 cs2 => cases cs2 with
              | cons _ _ => simp [isAllowedKvTmaOp] at hop
              | nil =>
                cases c0 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i z0
                cases c1 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i v1
                cases v1 <;> try (simp [isAllowedKvTmaOp] at hop)
                rename_i vid
                have hz0 : z0 = 0 := by by_contra h; simp [isAllowedKvTmaOp, h] at hop
                have hvid : vid = 21 := by by_contra h; simp [isAllowedKvTmaOp, hz0, h] at hop
                subst hz0; subst hvid
                intro _
                refine ⟨320, rfl, fun xs hlen hzip m hm hwf => ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte] at hwf ⊢
                rw [hcta_tmaps] at hm
                change L.tmaps 320 = some m at hm
                obtain ⟨mkvs, hmkvs, helem, hbox⟩ := T₀.hmkvs
                rw [hmkvs] at hm; injection hm with hm; subst hm
                obtain ⟨⟨d0, d1, hdims⟩, s1, hstr, hs16⟩ := tma_wellFormed_2d hwf.1 (by simp [hbox])
                cases xs with
                | nil => simp at hlen
                | cons x0 xs1 => cases xs1 with
                  | nil => simp at hlen
                  | cons x1 xs2 => cases xs2 with
                    | cons _ _ => simp at hlen
                    | nil =>
                      have hx0 : x0 = 0 := by
                        have h := hzip (.const 0, x0) (by simp) 0 rfl
                        simpa [toSigned, Width.bits] using h
                      have hx1 : x1 = toSigned .w32 (pg : ℤ) :=
                        hzip (.var (.iter 21), x1) (by simp) (pg : ℤ) hpgEnv
                      intro idx _ a hpl
                      obtain ⟨_, _, h1lo, _, ha⟩ := TensorMap.place_fst_eq_2d hdims hstr hbox hpl
                      rw [helem] at ha ⊢; simp only [Width.bytes] at ha
                      have hmod1 : idx / 64 % 1 = 0 := Nat.mod_one _
                      rw [hmod1] at h1lo
                      rw [hx0, hmod1] at ha
                      have hx1_eq : x1 = (pg : ℤ) := htoSigned_ge0 x1 hx1 (by omega)
                      rw [hx1_eq] at ha
                      have hj_lt : idx % 64 < 64 := Nat.mod_lt _ (by decide)
                      intro sz' s' i' hpre'
                      have F' := extract_concrete_pre hL hSp hpre'
                      rw [ha]
                      simp only [zero_add, add_zero, Int.toNat_natCast]
                      change InputCell ((memSpec (𝕜 := 𝕜)).spec sz') params binding L M₀ _ _
                      simpa [Nat.cast_add, Nat.cast_mul] using
                        inputCell_kv_scales F'.hBS F'.hD hmkvs hstr hs16 (hpgNP sz' s' i' hpre') hj_lt
        · simp [isAllowedKvTmaOp, h192, h320] at hop

/-- Post-preamble register state shared by Math warps (`tid < 512`) and TMA warps (`tid ≥ 512`). -/
private def PreamblePost (L : Launch 𝕜) (sz₀ : Sizes)
    (i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S)
    (hNn : sz₀.Nn = 1) (sm : Fin sz₀.S) (hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B)
    (tid : Fin 640) (rf : RegFile 𝕜) : Prop :=
  let start_q  := i₀.schedule_meta sm.castSucc 0
  let start_sp := i₀.schedule_meta sm.castSucc 1
  let end_q    := i₀.schedule_meta sm.succ 0
  let end_sp   := i₀.schedule_meta sm.succ 1
  let start_nb := (i₀.context_lens ⟨start_q, hsq⟩ ⟨0, by omega⟩ + 63) / 64
  RegHas rf .w32 659  (tid.val / 32 : ℕ) ∧
  RegHas rf .w32 661  (roleIdOfWarp (tid.val / 32) : ℕ) ∧
  RegHas rf .w32 734  sz₀.L ∧
  RegHas rf .w32 735  (pU32 L 8) ∧
  RegHas rf .w32 736  (tid.val % 32 : ℕ) ∧
  RegHas rf .w32 1011 start_q ∧
  RegHas rf .w32 1007 (start_sp * 4 : ℕ) ∧
  RegHas rf .w32 1013 start_nb ∧
  RegHas rf .w32 789  end_q ∧
  RegHas rf .w32 790  end_sp ∧
  RegHas rf .w32 669  (end_sp * 4 : ℕ) ∧
  RegHas rf .w64 5    (pBase L 16) ∧
  RegHas rf .w64 15   (pBase L 24) ∧
  RegHas rf .w64 16   (pBase L 32) ∧
  RegHas rf .w64 18   64 ∧
  RegHas rf .w64 19   192 ∧
  RegHas rf .w64 20   320 ∧
  RegHas rf .w64 21   448 ∧
  rf.get (⟨13⟩ : Reg .pred) = decide (512 ≤ tid.val)

private theorem preamblePost_regInv {L : Launch 𝕜} {sz₀ : Sizes}
    {i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S}
    {hNn : sz₀.Nn = 1} {sm : Fin sz₀.S} {hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B}
    {tid : Fin 640} :
    RegInv (𝕜 := 𝕜) adList (PreamblePost L sz₀ i₀ hNn sm hsq tid) := by
  intro rf rf' hag h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  exact ⟨regHas_regInv (by decide) rf rf' hag h1,
    regHas_regInv (by decide) rf rf' hag h2,
    regHas_regInv (by decide) rf rf' hag h3,
    regHas_regInv (by decide) rf rf' hag h4,
    regHas_regInv (by decide) rf rf' hag h5,
    regHas_regInv (by decide) rf rf' hag h6,
    regHas_regInv (by decide) rf rf' hag h7,
    regHas_regInv (by decide) rf rf' hag h8,
    regHas_regInv (by decide) rf rf' hag h9,
    regHas_regInv (by decide) rf rf' hag h10,
    regHas_regInv (by decide) rf rf' hag h11,
    regHas_regInv (by decide) rf rf' hag h12,
    regHas_regInv (by decide) rf rf' hag h13,
    regHas_regInv (by decide) rf rf' hag h14,
    regHas_regInv (by decide) rf rf' hag h15,
    regHas_regInv (by decide) rf rf' hag h16,
    regHas_regInv (by decide) rf rf' hag h17,
    regHas_regInv (by decide) rf rf' hag h18,
    by rw [hag .pred ⟨13⟩ (by decide)]; exact h19⟩

/-! ### 4a. Math Branch (`tid < 512`, Arbitrary `AR`, `K = 2`) -/

private def MathLoopInv (L : Launch 𝕜) (sz₀ : Sizes)
    (i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S)
    (hNn : sz₀.Nn = 1) (sm : Fin sz₀.S) (tid : Fin 640) (rf : RegFile 𝕜) : Prop :=
  let end_q  := i₀.schedule_meta sm.succ 0
  let end_sp := i₀.schedule_meta sm.succ 1
  ∃ (q sp : ℕ) (hq : q < sz₀.B),
    sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
    (q < end_q ∨ q = end_q ∧ sp < end_sp) ∧
    RegHas rf .w32 1011 q ∧
    RegHas rf .w32 1007 (sp * 4 : ℕ) ∧
    RegHas rf .w32 1013 ((i₀.context_lens ⟨q, hq⟩ ⟨0, by omega⟩ + 63) / 64 : ℕ) ∧
    RegHas rf .w32 789  end_q ∧
    RegHas rf .w32 790  end_sp ∧
    RegHas rf .w32 669  (end_sp * 4 : ℕ) ∧
    RegHas rf .w32 661  (tid.val / 128 : ℕ) ∧
    RegHas rf .w32 671  (((tid.val / 32) % 4) * 16 : ℕ) ∧
    RegHas rf .w32 734  sz₀.L ∧
    RegHas rf .w64 5    (pBase L 16) ∧
    RegHas rf .w64 7    ((tid.val % 32) / 4 : ℕ) ∧
    RegHas rf .w64 81   (pBase L 24)

private theorem mathLoopInv_regInv {L : Launch 𝕜} {sz₀ : Sizes}
    {i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S}
    {hNn : sz₀.Nn = 1} {sm : Fin sz₀.S} {tid : Fin 640} :
    RegInv (𝕜 := 𝕜) adList (MathLoopInv L sz₀ i₀ hNn sm tid) := by
  intro rf rf' hag ⟨q, sp, hq, hsp, hlex, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨q, sp, hq, hsp, hlex,
    regHas_regInv (by decide) rf rf' hag h1,
    regHas_regInv (by decide) rf rf' hag h2,
    regHas_regInv (by decide) rf rf' hag h3,
    regHas_regInv (by decide) rf rf' hag h4,
    regHas_regInv (by decide) rf rf' hag h5,
    regHas_regInv (by decide) rf rf' hag h6,
    regHas_regInv (by decide) rf rf' hag h7,
    regHas_regInv (by decide) rf rf' hag h8,
    regHas_regInv (by decide) rf rf' hag h9,
    regHas_regInv (by decide) rf rf' hag h10,
    regHas_regInv (by decide) rf rf' hag h11,
    regHas_regInv (by decide) rf rf' hag h12⟩

private theorem mapM_projectStore_two {ops : List SymTmaOp} {p0 p1 : StoreProj}
    (h : ops.mapM projectStore = some [p0, p1]) :
    ∃ op0 op1, ops = [op0, op1] ∧ projectStore op0 = some p0 ∧ projectStore op1 = some p1 := by
  cases ops with
  | nil => simp at h
  | cons op0 ops1 =>
    cases h0 : projectStore op0 with
    | none => simp [List.mapM_cons, h0] at h
    | some x0 =>
      cases ops1 with
      | nil => simp [List.mapM_cons, h0] at h
      | cons op1 ops2 =>
        cases h1 : projectStore op1 with
        | none => simp [List.mapM_cons, h0, h1] at h
        | some x1 =>
          cases ops2 with
          | nil =>
            simp only [List.mapM_cons, List.mapM_nil, h0, h1, bind, Option.bind_some, pure, Option.pure_def,
              Option.some.injEq, List.cons.injEq, and_true] at h
            exact ⟨op0, op1, rfl, h.1 ▸ h0, h.2 ▸ h1⟩
          | cons op2 ops3 =>
            cases h2 : projectStore op2 with
            | none => simp [List.mapM_cons, h0, h1, h2] at h
            | some x2 =>
              cases h3 : ops3.mapM projectStore with
              | none => simp [List.mapM_cons, h0, h1, h2, h3] at h
              | some xs3 => simp [List.mapM_cons, h0, h1, h2, h3] at h

private theorem math_branch_safe_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {AR : Addr → Width → Prop}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    (sMath : Stmt)
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSafe₀ : SafePagedMqaLaunch L sz₀ i₀)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hCtxCells : ∀ b : Fin sz₀.B, ∃ v, M₀.rd (pBase L 16 + b.val * 4) = some ⟨.w32, v⟩)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : tid.val < 512)
    (sm : Fin sz₀.S) (hsm : sm.val = c.val)
    (hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B)
    (hadMath : ∀ p ∈ stmtAsyncDsts sMath, p ∈ adList)
    (hcert : ∀ s0 s1 s2 s3 s4 c13 sTma sRet,
      extractMathCert (.seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet)))))) =
        some expectedMathCert) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
      (fun φ rf => K ≤ φ ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) sMath (fun φ _ => K ≤ φ) := by
  have hcert' := hcert .skip .skip .skip .skip .skip ⟨⟨0⟩, false⟩ .skip .skip
  unfold extractMathCert at hcert'
  cases sMath with
  | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
  | seq s325 sRest =>
    cases sRest with
    | skip | instr _ | seq _ _ | doWhile _ _ => simp at hcert'
    | ite c16 sSkip sElse =>
      cases sSkip with
      | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => simp at hcert'
      | skip =>
        cases sElse with
        | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
        | seq s332 sLoop =>
          cases sLoop with
          | skip | instr _ | seq _ _ | ite _ _ _ => simp at hcert'
          | doWhile b343 c343 =>
            dsimp only at hcert'
            cases h325 : fpExecStmtExt adList [] [] [] [] rMathIn [] 0 s325 with
            | none => rw [h325] at hcert'; simp at hcert'
            | some o325 =>
              cases hb : fpExecStmtExt adList [] [] [{ site := 359, varIds := [20] }] [] r343In [] 0 b343 with
              | none => rw [h325, hb] at hcert'; simp at hcert'
              | some ob =>
                rw [h325, hb] at hcert'; dsimp only at hcert'
                cases h332 : fpExecStmtExt adList [] [] [] [] o325.regs [] 0 s332 with
                | none => rw [h332] at hcert'; simp at hcert'
                | some o332 =>
                  rw [h332] at hcert'
                  dsimp only at hcert'
                  injection hcert' with hmc
                  have hok : ((c16.pred.idx == 16) && !c16.neg && (c343.pred.idx == 31) && c343.neg &&
                    !o325.exited && o325.ops.isEmpty && o325.roLoads.isEmpty && o325.shfls.isEmpty && o325.loops.isEmpty &&
                    !o332.exited && o332.ops.isEmpty && o332.roLoads.isEmpty && o332.shfls.isEmpty && o332.loops.isEmpty &&
                    !ob.exited && ob.shfls.isEmpty && ob.loops.isEmpty) = true := congrArg MathCert.ok hmc
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at hok
                  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc16_i, hc16_n⟩, hc343_i⟩, hc343_n⟩,
                    ho325_ex⟩, ho325_ops⟩, ho325_ros⟩, ho325_shs⟩, ho325_lps⟩,
                    ho332_ex⟩, ho332_ops⟩, ho332_ros⟩, ho332_shs⟩, ho332_lps⟩,
                    hob_ex⟩, hob_shs⟩, hob_lps⟩
                  have hp16_eq : o325.regs.get .pred 16 = expectedMathCert.p16 := congrArg MathCert.p16 hmc
                  have hr332_eq := congrArg MathCert.r332Regs hmc
                  have hbStores_eq := congrArg MathCert.bStores hmc
                  have hbRos_eq := congrArg MathCert.bRos hmc
                  have hbPost_eq := congrArg MathCert.bPostRegs hmc
                  dsimp only [expectedMathCert] at hbStores_eq hbRos_eq
                  simp only [expectedMathCert, List.cons.injEq, and_true] at hr332_eq hbPost_eq
                  rcases hr332_eq with ⟨h332_1011, h332_1007, h332_1013, h332_789, h332_790,
                    h332_669, h332_661, h332_671, h332_734, h332_5, h332_7, h332_81⟩
                  rcases hbPost_eq with ⟨hb_1011, hb_1007, hb_1013, hb_p31, hb_789, hb_790,
                    hb_669, hb_661, hb_671, hb_734, hb_5, hb_7, hb_81⟩
                  have hc16_eq : c16 = ⟨⟨16⟩, false⟩ := by cases c16 with | mk p n => cases p; simp_all
                  have hc343_eq : c343 = ⟨⟨31⟩, true⟩ := by cases c343 with | mk p n => cases p; simp_all
                  have had325 : ∀ p ∈ stmtAsyncDsts s325, p ∈ adList := fun p hp =>
                    hadMath p (by simp [stmtAsyncDsts, hp])
                  have had332 : ∀ p ∈ stmtAsyncDsts s332, p ∈ adList := fun p hp =>
                    hadMath p (by simp [stmtAsyncDsts, hp])
                  have hadB343 : ∀ p ∈ stmtAsyncDsts b343, p ∈ adList := fun p hp =>
                    hadMath p (by simp [stmtAsyncDsts, hp])
                  obtain ⟨⟨hsq', hstart_sp⟩, ⟨hend_q_le, hend_sp_lt, hend_q_B⟩, hlex0⟩ :=
                    sched_bounds F₀.hNn F₀.hSPLIT F₀.hSched hSafe₀ sm
                  let start_q  : ℕ := i₀.schedule_meta sm.castSucc 0
                  let start_sp : ℕ := i₀.schedule_meta sm.castSucc 1
                  let end_q    : ℕ := i₀.schedule_meta sm.succ 0
                  let end_sp   : ℕ := i₀.schedule_meta sm.succ 1
                  have hsq_nat : start_q < sz₀.B := hsq
                  have hstart_sp' : start_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q, hsq⟩ := hstart_sp
                  have hend_q_le' : end_q ≤ sz₀.B := hend_q_le
                  have hend_sp_lt' : ∀ heq : end_q < sz₀.B, end_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨end_q, heq⟩ := hend_sp_lt
                  have hend_q_B' : end_q = sz₀.B → end_sp = 0 := hend_q_B
                  have hNn1 := F₀.hNn
                  let start_nb : ℕ := (i₀.context_lens ⟨start_q, hsq⟩ ⟨0, by omega⟩ + 63) / 64
                  have hstart_sp_ltL : start_sp * 4 < sz₀.L / 64 := by
                    have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨start_q, hsq⟩
                    omega
                  have hend_sp_ltL : end_sp * 4 ≤ sz₀.L / 64 := by
                    by_cases hlt : end_q < sz₀.B
                    · have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨end_q, hlt⟩
                      have h2 := hend_sp_lt' hlt
                      omega
                    · have h0 : end_sp = 0 := hend_q_B' (by omega); omega
                  -- Environment for s325 and s332
                  let env0 := baseEnv L sz₀ c.val tid.val fun
                    | 30 => some ((tid.val / 32 : ℕ) : ℤ)
                    | 31 => some ((tid.val / 128 : ℕ) : ℤ)
                    | 1  => some (start_q : ℤ)
                    | 32 => some ((start_sp * 4 : ℕ) : ℤ)
                    | 33 => some (start_nb : ℤ)
                    | 3  => some (end_q : ℤ)
                    | 4  => some (end_sp : ℤ)
                    | 34 => some ((end_sp * 4 : ℕ) : ℤ)
                    | _  => none
                  have henv0_ok : FpEnvOk (L.cta c.val) tid.val env0 := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid _
                  have hdisjMathIn : rMathIn.Disjoint adList := by
                    unfold rMathIn
                    repeat apply FpTree.disjoint_set
                    exact FpTree.disjoint_empty adList
                  have hdisjO325 : o325.regs.Disjoint adList := fpExecStmtExt_disjoint hdisjMathIn h325
                  have hsafe325_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                    (sp := fun _ _ => False) adList_all_b32 s325 henv0_ok
                    (fun _ h => (List.not_mem_nil h).elim) hdisjMathIn had325 h325
                    (by rw [ho325_ops]; intro _ h; cases h) (by rw [ho325_ros]; intro _ h; cases h)
                    (by rw [ho325_shs]; intro _ h; cases h) (by rw [ho325_lps]; intro _ h; cases h)
                  have hsafe325 := safeStmtExt_liftAtEnd (K := K) (ss := ss) (sp := sp) hsafe325_0
                  have hsafe332_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                    (sp := fun _ _ => False) adList_all_b32 s332 henv0_ok
                    (fun _ h => (List.not_mem_nil h).elim) hdisjO325 had332 h332
                    (by rw [ho332_ops]; intro _ h; cases h) (by rw [ho332_ros]; intro _ h; cases h)
                    (by rw [ho332_shs]; intro _ h; cases h) (by rw [ho332_lps]; intro _ h; cases h)
                  have hsafe332 := safeStmtExt_liftAtEnd (K := K) (ss := ss) (sp := sp) hsafe332_0
                  have hrMathIn_of_pre : ∀ rf, PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf →
                      rMathIn.Describes env0 rf := by
                    intro rf ⟨h659, h661, h734, _, h736, h1011, h1007, h1013, h789, h790, h669, h5, h15, _⟩
                    have hrole : roleIdOfWarp (tid.val / 32) = tid.val / 128 := by
                      unfold roleIdOfWarp; rw [if_pos (by omega)]; omega
                    rw [hrole] at h661
                    unfold rMathIn
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h15)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h5)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h669)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h790)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h789)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1013)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1007)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1011)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h736)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h734)
                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h661)
                    apply fpTree_describes_set_same (FpTree.Describes.empty _ _) (reads_var_of_regHas rfl h659)
                  -- Loop body b343 safety via existsPre over (q, sp)
                  have hdisj343In : r343In.Disjoint adList := by
                    unfold r343In
                    repeat apply FpTree.disjoint_set
                    exact FpTree.disjoint_empty adList
                  have hsafeB343_step : ∀ (qs : ℕ × ℕ),
                      SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                        (fun φ rf => K ≤ φ ∧ ∃ (hq : qs.1 < sz₀.B),
                          qs.2 < i₀.toPagedMqaLogitsIn.splits 256 ⟨qs.1, hq⟩ ∧
                          (qs.1 < end_q ∨ qs.1 = end_q ∧ qs.2 < end_sp) ∧
                          RegHas rf .w32 1011 qs.1 ∧
                          RegHas rf .w32 1007 (qs.2 * 4 : ℕ) ∧
                          RegHas rf .w32 1013 ((i₀.context_lens ⟨qs.1, hq⟩ ⟨0, by omega⟩ + 63) / 64 : ℕ) ∧
                          RegHas rf .w32 789  end_q ∧
                          RegHas rf .w32 790  end_sp ∧
                          RegHas rf .w32 669  (end_sp * 4 : ℕ) ∧
                          RegHas rf .w32 661  (tid.val / 128 : ℕ) ∧
                          RegHas rf .w32 671  (((tid.val / 32) % 4) * 16 : ℕ) ∧
                          RegHas rf .w32 734  sz₀.L ∧
                          RegHas rf .w64 5    (pBase L 16) ∧
                          RegHas rf .w64 7    ((tid.val % 32) / 4 : ℕ) ∧
                          RegHas rf .w64 81   (pBase L 24))
                        b343
                        (fun φ rf => K ≤ φ ∧
                          (c343.holds rf = true → MathLoopInv L sz₀ i₀ F₀.hNn sm tid rf)) := by
                    intro ⟨q, sp_q⟩
                    by_cases hvalid_qs : ∃ (hq : q < sz₀.B),
                        sp_q < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
                        (q < end_q ∨ q = end_q ∧ sp_q < end_sp)
                    · obtain ⟨hq, hsp_q, hlex_q⟩ := hvalid_qs
                      let cq : ℕ := i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                      let nb : ℕ := (cq + 63) / 64
                      let stay : Prop := sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩
                      let doneAdv : Prop := end_q ≤ q + 1 ∧ (q + 1 ≠ end_q ∨ end_sp * 4 = 0)
                      have hcq_le : cq ≤ sz₀.L := by
                        have h := (F₀.hValid.2 ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                        simpa [Spec.trigger, cq] using h
                      have hsp_256_le : (sp_q + 1) * 256 ≤ sz₀.L := by
                        have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨q, hq⟩
                        omega
                      have hsp_ltL : sp_q * 4 < sz₀.L / 64 := by omega
                      have hnb_lt : nb < 2 ^ 32 := by have := hSafe₀.2.2.1; omega
                      have hnext_ltB : ¬ stay → ¬ doneAdv → q + 1 < sz₀.B := by
                        intro _ hnd
                        by_cases h1 : q + 1 < end_q
                        · omega
                        · have heq : q + 1 = end_q := by
                            rcases hlex_q with hlt | ⟨rfl, hlt⟩
                            · omega
                            · exfalso; exact ‹¬ stay› (Nat.lt_of_le_of_lt hlt (hend_sp_lt hq))
                          have hne0 : end_sp * 4 ≠ 0 := by
                            intro hz; exact hnd ⟨by omega, Or.inr hz⟩
                          have heq_ltB : end_q < sz₀.B := by
                            by_contra hge
                            have h0 := hend_q_B' (by omega); omega
                          omega
                      let envB := baseEnv L sz₀ c.val tid.val fun
                        | 10 => some (q : ℤ)
                        | 11 => some ((sp_q * 4 : ℕ) : ℤ)
                        | 12 => some (nb : ℤ)
                        | 3  => some (end_q : ℤ)
                        | 4  => some (end_sp : ℤ)
                        | 13 => some ((end_sp * 4 : ℕ) : ℤ)
                        | 14 => some ((tid.val / 128 : ℕ) : ℤ)
                        | 15 => some ((((tid.val / 32) % 4) * 16 : ℕ) : ℤ)
                        | 16 => some (((tid.val % 32) / 4 : ℕ) : ℤ)
                        | 20 => if h : ¬ stay ∧ ¬ doneAdv then
                                  some (i₀.context_lens ⟨q + 1, hnext_ltB h.1 h.2⟩ ⟨0, by rw [F₀.hNn]; decide⟩ : ℤ)
                                else none
                        | _  => none
                      have henvB_ok : FpEnvOk (L.cta c.val) tid.val envB := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid _
                      -- Evaluate key symbolic terms under envB
                      have hcondStay_ev : (tLtU32 (tAdd4 (.var (.iter 11))) (.var (.iter 12))).eval envB =
                          some (if stay then 1 else 0) := by
                        have h4 := eval_add32_lt (env := envB) (bas := .s) (a := .var (.iter 11)) (b := .const 4)
                          (va := sp_q * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                        unfold tAdd4
                        rw [eval_tLtU32 h4 (b := .var (.iter 12)) rfl]
                        have hiff : sp_q * 4 + 4 < nb ↔ stay := by
                          simpa [stay, nb, cq, splits_eq_of_nn1 i₀ F₀.hNn ⟨q, hq⟩, Nat.add_mul] using splits_step_iff cq sp_q
                        by_cases hs : stay <;> simp [hiff, hs]
                      have hnextQ_ev : (tAdd1 (.var (.iter 10))).eval envB = some ((q + 1 : ℕ) : ℤ) :=
                        eval_add32_lt (bas := .s) (va := q) (vb := 1) (by have := hSafe₀.2.1; omega) rfl (b := .const 1) rfl
                      have hendKv_ev : (tShl2 (.var (.iter 4))).eval envB = some ((end_sp * 4 : ℕ) : ℤ) :=
                        eval_shl32_lt (va := end_sp) (vb := 2) (by decide) (by have := hSafe₀.2.2.1; omega) rfl (b := .const 2) rfl
                      have hdoneAdv_ev : (tDoneAdv (tAdd1 (.var (.iter 10))) (.var (.iter 3)) (tShl2 (.var (.iter 4)))).eval envB =
                          some (if doneAdv then 1 else 0) :=
                        eval_tDoneAdv (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.1; omega)
                          (by have := hSafe₀.2.2.1; omega) hnextQ_ev rfl hendKv_ev
                      -- Discharge ob.ops (2 global f32 stores at sites 625, 626)
                      have hopsB : ∀ op ∈ ob.ops, op.Valid envB (L.cta c.val) (OutputCellOf L M₀) AR := by
                        obtain ⟨op0, op1, hops_eq, hop0, hop1⟩ := mapM_projectStore_two hbStores_eq
                        rw [hops_eq]
                        cases op0 with
                        | memStore s0 p0 a0 w0 n0 =>
                          cases op1 with
                          | memStore s1 p1 a1 w1 n1 =>
                            simp only [projectStore, Option.some.injEq, Prod.mk.injEq] at hop0 hop1
                            rcases hop0 with ⟨_, rfl, rfl, rfl, rfl⟩
                            rcases hop1 with ⟨_, rfl, rfl, rfl, rfl⟩
                            -- Compute store addresses col0 and col8
                            let kv_blk := sp_q * 4 + tid.val / 128
                            let wmask := ((tid.val / 32) % 4) * 16
                            let ldiv4 := (tid.val % 32) / 4
                            let col0 := kv_blk * 64 + wmask + ldiv4
                            have hcol0_lt : col0 < sz₀.L := by omega
                            have hcol8_lt : col0 + 8 < sz₀.L := by omega
                            have hbd0 := F₀.hLogitsCell ⟨q, hq⟩ ⟨col0, hcol0_lt⟩
                            have hbd8 := F₀.hLogitsCell ⟨q, hq⟩ ⟨col0 + 8, hcol8_lt⟩
                            dsimp only at hbd0 hbd8
                            have hqL_lt : q * sz₀.L + col0 < 2 ^ 62 := by
                              have h1 : q * sz₀.L ≤ sz₀.B * sz₀.L := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
                              have h2 : sz₀.B * sz₀.L < 2 ^ 25 * 2 ^ 31 :=
                                Nat.mul_lt_mul_of_lt_of_lt (by have := hSafe₀.2.1; omega) hSafe₀.2.2.1
                              have := hSafe₀.2.2.1; omega
                            have haddr0 : tMathStoreAddr0.eval envB = some ((pBase L 24 + (q * sz₀.L + col0) * 4 : ℕ) : ℤ) := by
                              unfold tMathStoreAddr0
                              have h1 := eval_mulWide_u32_lt (env := envB) (a := .var (.iter 10)) (b := .var (.param 4 .w32))
                                (va := q) (vb := sz₀.L) (by omega) rfl rfl
                              have h2 := eval_add32_lt (env := envB) (bas := .s) (a := .var (.iter 11)) (b := .var (.iter 14))
                                (va := sp_q * 4) (vb := tid.val / 128) (by have := hSafe₀.2.2.1; omega) rfl rfl
                              have h3 := eval_shl32_lt (va := kv_blk) (vb := 6) (by decide) (by have := hSafe₀.2.2.1; omega) h2 (b := .const 6) rfl
                              have hor_eq : kv_blk * 64 ||| wmask = kv_blk * 64 + wmask := nat_or_mul64_add kv_blk wmask (by omega)
                              have h4 := eval_or_b32 (b := .var (.iter 15)) (va := kv_blk * 64) (vb := wmask) (by have := hSafe₀.2.2.1; omega) (by omega)
                                (by rw [hor_eq]; have := hSafe₀.2.2.1; omega) h3 rfl
                              rw [hor_eq] at h4
                              have h5 := eval_cvt_u32_u64 (by have := hSafe₀.2.2.1; omega) h4
                              have h6 := eval_add64_lt (bas := .s) (va := q * sz₀.L) (vb := kv_blk * 64 + wmask) (by omega) h1 h5
                              have h7 := eval_add64_lt (bas := .s) (b := .var (.iter 16)) (va := q * sz₀.L + (kv_blk * 64 + wmask)) (vb := ldiv4) (by omega) h6 rfl
                              have h8 := eval_shl64_lt (va := q * sz₀.L + (kv_blk * 64 + wmask) + ldiv4) (vb := 2) (by decide) (by omega) h7 (b := .const 2) rfl
                              have h9 := eval_add64_lt (bas := .s) (a := .var (.param 24 .w64)) (va := pBase L 24)
                                (vb := (q * sz₀.L + (kv_blk * 64 + wmask) + ldiv4) * 4)
                                (by dsimp [col0] at hbd0; omega) rfl h8
                              simpa [col0, Nat.add_assoc] using h9
                            have haddr32 : tMathStoreAddr32.eval envB = some ((pBase L 24 + (q * sz₀.L + (col0 + 8)) * 4 : ℕ) : ℤ) := by
                              unfold tMathStoreAddr32
                              have h1 := eval_add64_lt (bas := .b) (va := pBase L 24 + (q * sz₀.L + col0) * 4) (vb := 32)
                                (by omega) haddr0 (b := .const 32) rfl
                              rw [h1]; congr 2; omega
                            intro op hop
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                            rcases hop with rfl | rfl
                            · intro _
                              refine ⟨by decide, _, haddr0, fun idx hidx => ?_⟩
                              have hi0 : idx = 0 := by omega
                              subst hi0; simp only [Nat.zero_mul, Nat.add_zero, Int.toNat_natCast]
                              intro sz' s' i' hpre'
                              have F' := extract_concrete_pre hL hSp hpre'
                              have hB_eq : sz'.B = sz₀.B := by
                                have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                                injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                              have hL_eq : sz'.L = sz₀.L := by
                                have h1 := F'.hload_4; rw [F₀.hload_4] at h1
                                injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                              rw [show ((pBase L 24 + (q * sz₀.L + col0) * 4 : ℕ) : ℤ) =
                                (pBase L 24 : ℤ) + ((q * sz'.L + col0 : ℕ) : ℤ) * 4 by rw [hL_eq]; push_cast; rfl]
                              exact outputCell_logits F' (by omega) (by omega)
                            · intro _
                              refine ⟨by decide, _, haddr32, fun idx hidx => ?_⟩
                              have hi0 : idx = 0 := by omega
                              subst hi0; simp only [Nat.zero_mul, Nat.add_zero, Int.toNat_natCast]
                              intro sz' s' i' hpre'
                              have F' := extract_concrete_pre hL hSp hpre'
                              have hB_eq : sz'.B = sz₀.B := by
                                have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                                injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                              have hL_eq : sz'.L = sz₀.L := by
                                have h1 := F'.hload_4; rw [F₀.hload_4] at h1
                                injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                              rw [show ((pBase L 24 + (q * sz₀.L + (col0 + 8)) * 4 : ℕ) : ℤ) =
                                (pBase L 24 : ℤ) + ((q * sz'.L + (col0 + 8) : ℕ) : ℤ) * 4 by rw [hL_eq]; push_cast; rfl]
                              exact outputCell_logits F' (by omega) (by omega)
                          | _ => simp [projectStore] at hop1
                        | _ => simp [projectStore] at hop0
                      -- Discharge ob.roLoads (site 359: context_lens[q + 1])
                      have hrosB : ∀ ro ∈ ob.roLoads, ro.Valid envB M₀ (OutputCellOf L M₀) := by
                        cases hro_eq : ob.roLoads with
                        | nil => rw [hro_eq] at hbRos_eq; simp at hbRos_eq
                        | cons r0 rs => cases rs with
                          | cons _ _ => rw [hro_eq] at hbRos_eq; simp at hbRos_eq
                          | nil =>
                            rw [hro_eq] at hbRos_eq
                            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbRos_eq
                            intro ro hro; simp only [List.mem_singleton] at hro; subst hro
                            have hpc_eq : ro.pc = [.app1 .pnot (tDoneAdv (tAdd1 (.var (.iter 10))) (.var (.iter 3)) (tShl2 (.var (.iter 4)))),
                              .app1 .pnot (tLtU32 (tAdd4 (.var (.iter 11))) (.var (.iter 12)))] := by
                              have h := congrArg (fun p : RoProj => p.2.2.2.2.2) hbRos_eq
                              dsimp only [projectRo] at h; exact h
                            by_cases hrun : ¬ stay ∧ ¬ doneAdv
                            · have hsite_eq : ro.site = 359 := congrArg Prod.fst hbRos_eq
                              exact ro_valid_ctx_of_lt hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells
                                (by rw [hbRos_eq, hsite_eq, hpc_eq]) rfl (hnext_ltB hrun.1 hrun.2) hnextQ_ev
                                (by simp [envB, baseEnv, hrun])
                            · apply ro_valid_of_pc_false
                              by_cases hs : stay
                              · refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
                                rw [eval_pnot hcondStay_ev]; simp [hs]
                              · have hda : doneAdv := by by_contra h; exact hrun ⟨hs, h⟩
                                refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_self) ?_
                                rw [eval_pnot hdoneAdv_ev]; simp [hda]
                      have hsafeB_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                        (sp := fun _ _ => False) adList_all_b32 b343 henvB_ok
                        (fun _ h => (List.not_mem_nil h).elim) hdisj343In hadB343 hb hopsB hrosB
                        (by rw [hob_shs]; intro _ h; cases h) (by rw [hob_lps]; intro _ h; cases h)
                      have hsafeB := safeStmtExt_liftAtEnd (K := K) (ss := ss) (sp := sp) hsafeB_0
                      refine .conseq ?_ ?_ ?_ hsafeB ?_
                      · intro _ rf rf' hag ⟨hK, hq', hsp', hlex', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                        exact ⟨hK, hq', hsp', hlex',
                          regHas_regInv (by decide) rf rf' hag h1,
                          regHas_regInv (by decide) rf rf' hag h2,
                          regHas_regInv (by decide) rf rf' hag h3,
                          regHas_regInv (by decide) rf rf' hag h4,
                          regHas_regInv (by decide) rf rf' hag h5,
                          regHas_regInv (by decide) rf rf' hag h6,
                          regHas_regInv (by decide) rf rf' hag h7,
                          regHas_regInv (by decide) rf rf' hag h8,
                          regHas_regInv (by decide) rf rf' hag h9,
                          regHas_regInv (by decide) rf rf' hag h10,
                          regHas_regInv (by decide) rf rf' hag h11,
                          regHas_regInv (by decide) rf rf' hag h12⟩
                      · intro _ rf rf' hag ⟨hK, hcont⟩
                        refine ⟨hK, fun hc => mathLoopInv_regInv rf rf' hag (hcont ?_)⟩
                        rw [hc343_eq] at hc ⊢
                        simpa [Guard.holds, hag .pred ⟨31⟩ (by decide)] using hc
                      · intro φ rf ⟨hK, _, _, _, h1011, h1007, h1013, h789, h790, h669, h661, h671, h734, h5, h7, h81⟩
                        refine ⟨hK, rfl, pcHolds_nil envB, ?_⟩
                        unfold r343In
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h81)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h7)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h5)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h734)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h671)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h661)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h669)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h790)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h789)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1013)
                        apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1007)
                        apply fpTree_describes_set_same (FpTree.Describes.empty _ _) (reads_var_of_regHas rfl h1011)
                      · intro φ rf ⟨hK, hpost⟩
                        simp only [hob_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                        obtain ⟨_, _, hdesc⟩ := hpost
                        refine ⟨hK, fun hcont => ?_⟩
                        -- Evaluate post-iteration scheduler state
                        by_cases hs : stay
                        · have hcs1 : (tLtU32 (tAdd4 (.var (.iter 11))) (.var (.iter 12))).eval envB = some 1 := by
                            rw [hcondStay_ev, if_pos hs]
                          have hq_ev : (ob.regs.get B32 1011).eval envB = some (q : ℤ) := by
                            rw [hb_1011, eval_selp_true hcs1]; rfl
                          have hkv_ev : (ob.regs.get B32 1007).eval envB = some (((sp_q + 1) * 4 : ℕ) : ℤ) := by
                            rw [hb_1007, eval_selp_true hcs1]
                            have h1 := eval_add32_lt (env := envB) (bas := .s) (a := .var (.iter 11)) (b := .const 4)
                              (va := sp_q * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                            unfold tAdd4; rw [h1]; congr 2; omega
                          have hnb_ev : (ob.regs.get B32 1013).eval envB = some (nb : ℤ) := by
                            rw [hb_1013, eval_selp_true hcs1]; rfl
                          have hp31_ev : (ob.regs.get .pred 31).eval envB =
                              some (if q = end_q ∧ (sp_q + 1) * 4 = end_sp * 4 then 1 else 0) := by
                            rw [hb_p31]
                            exact eval_tPairEq (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega)
                              (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega)
                              (by rw [← hb_1011]; exact hq_ev) (by rw [← hb_1007]; exact hkv_ev) rfl hendKv_ev
                          have hguard := guard_holds_of_describes (idx := 31) (neg := true)
                            (b := decide (q = end_q ∧ (sp_q + 1) * 4 = end_sp * 4)) hdesc
                            (by rw [hp31_ev]; split_ifs <;> simp_all)
                          rw [hc343_eq, hguard] at hcont
                          have hne_end : ¬ (q = end_q ∧ sp_q + 1 = end_sp) := by
                            intro ⟨h1, h2⟩; simp [h1, h2] at hcont
                          refine ⟨q, sp_q + 1, hq, hs, ?_,
                            regHas_of_describes hdesc hq_ev, regHas_of_describes hdesc hkv_ev,
                            regHas_of_describes hdesc hnb_ev,
                            regHas_of_describes hdesc (by rw [hb_789]; rfl),
                            regHas_of_describes hdesc (by rw [hb_790]; rfl),
                            regHas_of_describes hdesc (by rw [hb_669]; rfl),
                            regHas_of_describes hdesc (by rw [hb_661]; rfl),
                            regHas_of_describes hdesc (by rw [hb_671]; rfl),
                            regHas_of_describes hdesc (by rw [hb_734]; rfl),
                            regHas_of_describes hdesc (by rw [hb_5]; rfl),
                            regHas_of_describes hdesc (by rw [hb_7]; rfl),
                            regHas_of_describes hdesc (by rw [hb_81]; rfl)⟩
                          rcases hlex_q with hlt | ⟨rfl, hlt⟩
                          · exact Or.inl hlt
                          · exact Or.inr ⟨rfl, by omega⟩
                        · have hcs0 : (tLtU32 (tAdd4 (.var (.iter 11))) (.var (.iter 12))).eval envB = some 0 := by
                            rw [hcondStay_ev, if_neg hs]
                          have hq_ev : (ob.regs.get B32 1011).eval envB = some ((q + 1 : ℕ) : ℤ) := by
                            rw [hb_1011, eval_selp_false hcs0]; exact hnextQ_ev
                          have hkv_ev : (ob.regs.get B32 1007).eval envB = some ((0 : ℕ) : ℤ) := by
                            rw [hb_1007, eval_selp_false hcs0]; rfl
                          have hp31_ev : (ob.regs.get .pred 31).eval envB =
                              some (if q + 1 = end_q ∧ (0 : ℕ) = end_sp * 4 then 1 else 0) := by
                            rw [hb_p31]
                            exact eval_tPairEq (by have := hSafe₀.2.1; omega) (by decide)
                              (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega)
                              (by rw [← hb_1011]; exact hq_ev) (by rw [← hb_1007]; exact hkv_ev) rfl hendKv_ev
                          have hguard := guard_holds_of_describes (idx := 31) (neg := true)
                            (b := decide (q + 1 = end_q ∧ (0 : ℕ) = end_sp * 4)) hdesc
                            (by rw [hp31_ev]; split_ifs <;> simp_all)
                          rw [hc343_eq, hguard] at hcont
                          have hne_end : ¬ (q + 1 = end_q ∧ end_sp = 0) := by
                            intro ⟨h1, h2⟩; simp [h1, h2] at hcont
                          have hq_lt_end : q < end_q := by
                            rcases hlex_q with hlt | ⟨rfl, hlt⟩
                            · exact hlt
                            · exact absurd (Nat.lt_of_le_of_lt hlt (hend_sp_lt hq)) hs
                          have hnd : ¬ doneAdv := by
                            intro ⟨hge, hdisj⟩
                            rcases hdisj with hne | hz
                            · omega
                            · exact hne_end ⟨by omega, by omega⟩
                          have hq1_ltB : q + 1 < sz₀.B := hnext_ltB hs hnd
                          have hda0 : (tDoneAdv (tAdd1 (.var (.iter 10))) (.var (.iter 3)) (tShl2 (.var (.iter 4)))).eval envB = some 0 := by
                            rw [hdoneAdv_ev, if_neg hnd]
                          have hnb_ev : (ob.regs.get B32 1013).eval envB =
                              some (((i₀.context_lens ⟨q + 1, hq1_ltB⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64 : ℕ) : ℤ) := by
                            rw [hb_1013, eval_selp_false hcs0, eval_selp_false hda0]
                            unfold tCeilDiv64
                            let c1 : ℕ := i₀.context_lens ⟨q + 1, hq1_ltB⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                            have hc1_le : c1 ≤ sz₀.L := by
                              have h := (F₀.hValid.2 ⟨q + 1, hq1_ltB⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                              simpa [Spec.trigger] using h
                            have hiter20 : (SymTerm.var (.iter 20)).eval envB = some (c1 : ℤ) := by
                              simp [SymTerm.eval, envB, baseEnv, hs, hnd, c1]
                            have hadd := eval_add32_lt (bas := .s) (va := c1) (vb := 63) (by have := hSafe₀.2.2.1; omega) hiter20 (b := .const 63) rfl
                            exact eval_shr_u32 (va := c1 + 63) (vb := 6) (by have := hSafe₀.2.2.1; omega) (by decide) hadd (b := .const 6) rfl
                          have hsp0_lt : 0 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q + 1, hq1_ltB⟩ := by
                            rw [splits_eq_of_nn1 i₀ F₀.hNn ⟨q + 1, hq1_ltB⟩]
                            exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
                          refine ⟨q + 1, 0, hq1_ltB, hsp0_lt, ?_,
                            regHas_of_describes hdesc hq_ev, regHas_of_describes hdesc hkv_ev,
                            regHas_of_describes hdesc hnb_ev,
                            regHas_of_describes hdesc (by rw [hb_789]; rfl),
                            regHas_of_describes hdesc (by rw [hb_790]; rfl),
                            regHas_of_describes hdesc (by rw [hb_669]; rfl),
                            regHas_of_describes hdesc (by rw [hb_661]; rfl),
                            regHas_of_describes hdesc (by rw [hb_671]; rfl),
                            regHas_of_describes hdesc (by rw [hb_734]; rfl),
                            regHas_of_describes hdesc (by rw [hb_5]; rfl),
                            regHas_of_describes hdesc (by rw [hb_7]; rfl),
                            regHas_of_describes hdesc (by rw [hb_81]; rfl)⟩
                          by_cases hlt1 : q + 1 < end_q
                          · exact Or.inl hlt1
                          · exact Or.inr ⟨by omega, by omega⟩
                    · -- Impossible `(q, sp_q)` branch: vacuously safe
                      have hfalse_pre : ∀ (φ : ℕ) (rf : RegFile 𝕜), ¬ (K ≤ φ ∧ ∃ (hq : q < sz₀.B),
                          sp_q < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
                          (q < end_q ∨ q = end_q ∧ sp_q < end_sp) ∧
                          RegHas rf .w32 1011 q ∧ RegHas rf .w32 1007 (sp_q * 4 : ℕ) ∧
                          RegHas rf .w32 1013 ((i₀.context_lens ⟨q, hq⟩ ⟨0, by omega⟩ + 63) / 64 : ℕ) ∧
                          RegHas rf .w32 789 end_q ∧ RegHas rf .w32 790 end_sp ∧
                          RegHas rf .w32 669 (end_sp * 4 : ℕ) ∧ RegHas rf .w32 661 (tid.val / 128 : ℕ) ∧
                          RegHas rf .w32 671 (((tid.val / 32) % 4) * 16 : ℕ) ∧ RegHas rf .w32 734 sz₀.L ∧
                          RegHas rf .w64 5 (pBase L 16) ∧ RegHas rf .w64 7 ((tid.val % 32) / 4 : ℕ) ∧
                          RegHas rf .w64 81 (pBase L 24)) := fun _ _ ⟨_, hq, hsp, hlex, _⟩ => hvalid_qs ⟨hq, hsp, hlex⟩
                      exact .conseq (fun _ _ _ _ h => (hfalse_pre _ _ h).elim)
                        (fun _ rf rf' hag ⟨hK, hcont⟩ => ⟨hK, fun hc => mathLoopInv_regInv rf rf' hag (hcont (by
                          rw [hc343_eq] at hc ⊢; simpa [Guard.holds, hag .pred ⟨31⟩ (by decide)] using hc))⟩)
                        (fun _ _ h => (hfalse_pre _ _ h).elim)
                        (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) b343) (fun _ _ h => h.elim)
                  -- Assemble `doWhile b343 c343`
                  have hsafeLoop : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                      (fun φ rf => K ≤ φ ∧ MathLoopInv L sz₀ i₀ F₀.hNn sm tid rf)
                      (.doWhile b343 c343) (fun φ _ => K ≤ φ) := by
                    refine .doWhile
                      (I' := fun φ rf => K ≤ φ ∧ (c343.holds rf = true → MathLoopInv L sz₀ i₀ F₀.hNn sm tid rf))
                      (fun _ rf rf' hag ⟨hK, hi⟩ => ⟨hK, mathLoopInv_regInv rf rf' hag hi⟩)
                      (fun _ rf rf' hag ⟨hK, hi⟩ => ⟨hK, mathLoopInv_regInv rf rf' hag hi⟩)
                      (fun _ rf rf' hag ⟨hK, hc⟩ => ⟨hK, fun h => mathLoopInv_regInv rf rf' hag (hc (by
                        rw [hc343_eq] at h ⊢; simpa [Guard.holds, hag .pred ⟨31⟩ (by decide)] using h))⟩)
                      (fun _ _ _ _ h => h) (fun _ _ h => h) ?_ (fun _ _ ⟨hK, hc⟩ h => ⟨hK, hc h⟩)
                      (fun _ _ ⟨hK, _⟩ _ => hK)
                    exact .conseq
                      (fun _ rf rf' hag ⟨hK, hi⟩ => ⟨hK, mathLoopInv_regInv rf rf' hag hi⟩)
                      (fun _ rf rf' hag ⟨hK, hc⟩ => ⟨hK, fun h => mathLoopInv_regInv rf rf' hag (hc (by
                        rw [hc343_eq] at h ⊢; simpa [Guard.holds, hag .pred ⟨31⟩ (by decide)] using h))⟩)
                      (fun _ _ ⟨hK, q, sp_q, hq, hrest⟩ => ⟨(q, sp_q), hK, hq, hrest⟩)
                      (.existsPre hsafeB343_step) (fun _ _ ⟨_, h⟩ => h)
                  -- Assemble `ite c16 .skip (.seq s332 (.doWhile b343 c343))`
                  have hp16_ev : (o325.regs.get .pred 16).eval env0 =
                      some (if start_q = end_q ∧ start_sp * 4 = end_sp * 4 then 1 else 0) := by
                    rw [hp16_eq]
                    exact eval_tPairEq (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega)
                      (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega) rfl rfl rfl rfl
                  have hc16_val : ∀ (rf : RegFile 𝕜), o325.regs.Describes env0 rf →
                      c16.holds rf = decide (start_q = end_q ∧ start_sp = end_sp) := by
                    intro rf hd
                    have hg := guard_holds_of_describes (idx := 16) (neg := false)
                      (b := decide (start_q = end_q ∧ start_sp * 4 = end_sp * 4)) hd
                      (by rw [hp16_ev]; split_ifs <;> simp_all)
                    rw [hc16_eq, hg]
                    by_cases h : start_q = end_q ∧ start_sp = end_sp <;> simp [h]
                  have hO325RegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList (fun rf => K ≤ φ ∧ o325.regs.Describes env0 rf) :=
                    fun _ rf rf' hag ⟨hK, hd⟩ => ⟨hK, FpTree.Describes.regInv hdisjO325 rf rf' hag hd⟩
                  have hsafeIte16 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                      (fun φ rf => K ≤ φ ∧ o325.regs.Describes env0 rf)
                      (.ite c16 .skip (.seq s332 (.doWhile b343 c343))) (fun φ _ => K ≤ φ) := by
                    refine .ite hO325RegInv ?_ ?_
                    · exact .conseq
                        (fun φ rf rf' hag ⟨hp, hc⟩ => ⟨hO325RegInv φ rf rf' hag hp, by
                          rw [hc16_val rf' (hO325RegInv φ rf rf' hag hp).2]; rw [hc16_val rf hp.2] at hc; exact hc⟩)
                        (fun _ _ _ _ h => h) (fun _ _ ⟨⟨hK, _⟩, _⟩ => hK) (.skip fun _ _ _ _ h => h) (fun _ _ h => h)
                    · by_cases hempty : start_q = end_q ∧ start_sp = end_sp
                      · exact .conseq
                          (fun φ rf rf' hag ⟨hp, hc⟩ => by rw [hc16_val rf hp.2, decide_eq_true hempty] at hc; cases hc)
                          (fun _ _ _ _ h => h)
                          (fun _ rf ⟨hp, hc⟩ => by rw [hc16_val rf hp.2, decide_eq_true hempty] at hc; cases hc)
                          (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) _) (fun _ _ h => h.elim)
                      · have hlex_strict : start_q < end_q ∨ start_q = end_q ∧ start_sp < end_sp := by
                          rcases hlex0 with hlt | ⟨h1, h2⟩
                          · exact Or.inl hlt
                          · have h1' : start_q = end_q := h1
                            have h2' : start_sp ≤ end_sp := h2
                            have hne : start_sp ≠ end_sp := fun h => hempty ⟨h1', h⟩
                            exact Or.inr ⟨h1', Nat.lt_of_le_of_ne h2' hne⟩
                        have hpreElseRegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList
                            (fun rf => (K ≤ φ ∧ o325.regs.Describes env0 rf) ∧ c16.holds rf = false) := by
                          intro φ rf rf' hag ⟨hp, hc⟩
                          refine ⟨hO325RegInv φ rf rf' hag hp, ?_⟩
                          rw [hc16_val rf' (hO325RegInv φ rf rf' hag hp).2]; rw [hc16_val rf hp.2] at hc; exact hc
                        refine .seq (.conseq hpreElseRegInv
                          (fun _ rf rf' hag ⟨hK, hi⟩ => ⟨hK, mathLoopInv_regInv rf rf' hag hi⟩)
                          (fun _ _ ⟨⟨hK, hd⟩, _⟩ => ⟨hK, rfl, pcHolds_nil env0, hd⟩) hsafe332 ?_) hsafeLoop
                        intro φ rf ⟨hK, hpost⟩
                        simp only [ho332_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                        obtain ⟨_, _, hdesc⟩ := hpost
                        have hwmask_ev : (o332.regs.get B32 671).eval env0 =
                            some ((((tid.val / 32) % 4) * 16 : ℕ) : ℤ) := by
                          rw [h332_671]; unfold tWarpMask
                          have hsh := eval_shl32_lt (env := env0) (a := .var (.iter 30)) (b := .const 4)
                            (va := tid.val / 32) (vb := 4) (by decide) (by omega) rfl rfl
                          have hand := eval_and_b32 (va := (tid.val / 32) * 16) (vb := 48) (by omega) (by decide) hsh (b := .const 48) rfl
                          rw [nat_shl4_and_48 (by omega)] at hand; exact hand
                        have hldiv4_ev : (o332.regs.get B64 7).eval env0 = some (((tid.val % 32) / 4 : ℕ) : ℤ) := by
                          rw [h332_7]; unfold tLaneDiv4
                          have hshr := eval_shr_u32 (env := env0) (a := .var (.sreg .laneid)) (b := .const 2)
                            (va := tid.val % 32) (vb := 2) (by omega) (by decide) rfl rfl
                          exact eval_cvt_u32_u64 (by omega) hshr
                        exact ⟨hK, start_q, start_sp, hsq, hstart_sp, hlex_strict,
                          regHas_of_describes hdesc (by rw [h332_1011]; rfl),
                          regHas_of_describes hdesc (by rw [h332_1007]; rfl),
                          regHas_of_describes hdesc (by rw [h332_1013]; rfl),
                          regHas_of_describes hdesc (by rw [h332_789]; rfl),
                          regHas_of_describes hdesc (by rw [h332_790]; rfl),
                          regHas_of_describes hdesc (by rw [h332_669]; rfl),
                          regHas_of_describes hdesc (by rw [h332_661]; rfl),
                          regHas_of_describes hdesc hwmask_ev,
                          regHas_of_describes hdesc (by rw [h332_734]; rfl),
                          regHas_of_describes hdesc (by rw [h332_5]; rfl),
                          regHas_of_describes hdesc hldiv4_ev,
                          regHas_of_describes hdesc (by rw [h332_81]; rfl)⟩
                  -- Combine `s325` and `ite c16`
                  refine .seq (.conseq
                    (fun _ rf rf' hag ⟨hK, hp⟩ => ⟨hK, preamblePost_regInv rf rf' hag hp⟩)
                    hO325RegInv
                    (fun _ rf ⟨hK, hp⟩ => ⟨hK, rfl, pcHolds_nil env0, hrMathIn_of_pre rf hp⟩)
                    hsafe325 ?_) hsafeIte16
                  intro φ rf ⟨hK, hpost⟩
                  simp only [ho325_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                  exact ⟨hK, hpost.2.2⟩

/-! ### 4b. TMA Branch — Frame-Only (`AR := fun _ _ => True`, `K = 2`) -/

private theorem tma_branch_safe_frame_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    (sTma : Stmt)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSafe₀ : SafePagedMqaLaunch L sz₀ i₀)
    (c : Fin L.nctaid.size) (tid : Fin 640)
    (sm : Fin sz₀.S) (hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B)
    (hadTma : ∀ p ∈ stmtAsyncDsts sTma, p ∈ adList)
    (hcert : ∀ s0 s1 s2 s3 s4 c13 sMath sRet,
      checkTmaFrameCert (.seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet)))))) = true) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (fun _ _ => True) adList K ss sp
      (fun φ rf => K ≤ φ ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) sTma (fun φ _ => K ≤ φ) := by
  have hcert' := hcert .skip .skip .skip .skip .skip ⟨⟨0⟩, false⟩ .skip .skip
  unfold checkTmaFrameCert at hcert'
  dsimp only at hcert'
  cases ht : fpExecStmtExt adList [{ site := 183, iterVar := 0, invModified := [] }] [] [] [] rTmaFrameIn [] 0 sTma with
  | none => rw [ht] at hcert'; simp at hcert'
  | some ot =>
    rw [ht] at hcert'
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true] at hcert'
    rcases hcert' with ⟨⟨⟨⟨hot_ex, hot_ros⟩, hot_shs⟩, hot_ops⟩, hot_lps⟩
    let envT := baseEnv L sz₀ c.val tid.val (fun _ => none)
    have henvT_ok := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid (fun _ => none)
    have hdisjIn : rTmaFrameIn.Disjoint adList := by
      unfold rTmaFrameIn
      repeat apply FpTree.disjoint_set
      exact FpTree.disjoint_empty adList
    have hOpValid : ∀ (env : Var → Option ℤ) (op : SymTmaOp), isAllowedTmaOp op = true →
        op.Valid env (L.cta c.val) (OutputCellOf L M₀) (fun _ _ => True) := by
      intro env op hop
      cases op with
      | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [isAllowedTmaOp] at hop
      | load _ _ tm cs g4 =>
        cases tm <;> simp [isAllowedTmaOp] at hop
        rename_i pval
        cases g4 with
        | true =>
          cases cs with
          | nil => simp [isAllowedTmaOp] at hop
          | cons _ cs1 => cases cs1 with
            | nil => simp [isAllowedTmaOp] at hop
            | cons _ cs2 => cases cs2 with
              | nil => simp [isAllowedTmaOp] at hop
              | cons _ cs3 => cases cs3 <;> simp [isAllowedTmaOp] at hop
        | false =>
          intro _
          refine ⟨pval, rfl, fun _ _ _ _ _ _ => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact fun _ _ _ _ => trivial
    have hLoopsValid : ∀ vc ∈ ot.loops, vc.Valid envT (L.cta c.val) M₀ (OutputCellOf L M₀) (fun _ _ => True) := by
      intro vc hvc
      have hchk := hot_lps vc hvc
      cases vc with
      | mkPost _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [checkTmaLoopFrame] at hchk
      | mk site iv ev epc er inv br cond bex ops ros subs =>
        cases ev with
        | cons _ _ => simp [checkTmaLoopFrame] at hchk
        | nil =>
          cases inv with
          | cons _ _ => simp [checkTmaLoopFrame] at hchk
          | nil =>
            cases ros with
            | cons _ _ => simp [checkTmaLoopFrame] at hchk
            | nil =>
              cases subs with
              | cons _ _ => simp [checkTmaLoopFrame] at hchk
              | nil =>
                simp only [checkTmaLoopFrame, List.all_eq_true] at hchk
                unfold SymLoopVCExt.Valid
                intro _
                refine ⟨fun _ => True, trivial, fun _ _ _ h => by simp at h, fun k _ => ?_⟩
                refine ⟨updEnv envT (.iter iv) (some (k : ℤ)),
                  fun v hv => by simp [updEnv, hv iv (by simp)],
                  by simp [updEnv],
                  fun op hop => hOpValid _ op (hchk op hop),
                  fun _ h => (List.not_mem_nil h).elim,
                  fun _ h => (List.not_mem_nil h).elim,
                  fun _ _ => ⟨trivial, fun _ _ _ h => by simp at h⟩⟩
    have hsafe0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := fun _ _ => True)
      (sp := fun _ _ => False) adList_all_b32 sTma henvT_ok
      (fun _ h => (List.not_mem_nil h).elim) hdisjIn hadTma ht
      (fun op hop => hOpValid envT op (hot_ops op hop))
      (by rw [hot_ros]; intro _ h; cases h)
      (by rw [hot_shs]; intro _ h; cases h)
      hLoopsValid
    have hsafe := safeStmtExt_liftAtEnd (K := K) (ss := ss) (sp := sp) hsafe0
    refine .conseq
      (fun _ rf rf' hag ⟨hK, hp⟩ => ⟨hK, preamblePost_regInv rf rf' hag hp⟩)
      (fun _ _ _ _ h => h) ?_ hsafe (fun _ _ ⟨hK, _⟩ => hK)
    intro φ rf ⟨hK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, h19, h20, h21, _⟩
    refine ⟨hK, rfl, pcHolds_nil envT, ?_⟩
    unfold rTmaFrameIn
    apply fpTree_describes_set_same _ (reads_const_of_regHas h21)
    apply fpTree_describes_set_same _ (reads_const_of_regHas h20)
    apply fpTree_describes_set_same _ (reads_const_of_regHas h19)
    apply fpTree_describes_set_same (FpTree.Describes.empty _ _) (reads_const_of_regHas h18)

/-! ### 4c. TMA Branch — Full Footprint (`AR := InputCellOf L M₀`, `K = 2 + T(c)`) -/

private def TmaLoopInv (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz₀ : Sizes)
    (i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S)
    (hNn : sz₀.Nn = 1) (sm : Fin sz₀.S) (tid : Fin 640) (φ : ℕ) (rf : RegFile 𝕜) : Prop :=
  let start_q  := i₀.schedule_meta sm.castSucc 0
  let start_sp := i₀.schedule_meta sm.castSucc 1
  let end_q    := i₀.schedule_meta sm.succ 0
  let end_sp   := i₀.schedule_meta sm.succ 1
  ∃ (q sp q' sp' nb' ci : ℕ) (hq : q < sz₀.B),
    sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
    linIdx i₀ start_q start_sp ≤ linIdx i₀ q sp ∧
    linIdx i₀ q sp < linIdx i₀ end_q end_sp ∧
    φ = 2 + (linIdx i₀ q sp - linIdx i₀ start_q start_sp) ∧
    q' = (if sp + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then q else q + 1) ∧
    sp' = (if sp + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then sp + 1 else 0) ∧
    nb' < 2 ^ 32 ∧
    (¬ (q' = end_q ∧ sp' = end_sp) →
      ∃ hq' : q' < sz₀.B, sp' < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ ∧
        nb' = (i₀.context_lens ⟨q', hq'⟩ ⟨0, by omega⟩ + 63) / 64) ∧
    ci ≤ 32 ∧
    (ci < 32 → ValidPage L M₀ (rf.get (⟨1033⟩ : Reg B32))) ∧
    RegHas rf .w32 1011 q ∧
    RegHas rf .w32 1007 (sp * 4 : ℕ) ∧
    RegHas rf .w32 1013 ((i₀.context_lens ⟨q, hq⟩ ⟨0, by omega⟩ + 63) / 64 : ℕ) ∧
    RegHas rf .w32 1034 q' ∧
    RegHas rf .w32 1035 (sp' * 4 : ℕ) ∧
    RegHas rf .w32 1036 nb' ∧
    RegHas rf .w32 1032 ci ∧
    RegHas rf .w32 701  (roleIdOfWarp (tid.val / 32) + (tid.val % 32) * 4 : ℕ) ∧
    RegHas rf .w32 789  end_q ∧
    RegHas rf .w32 790  end_sp ∧
    RegHas rf .w32 669  (end_sp * 4 : ℕ) ∧
    RegHas rf .w64 5    (pBase L 16) ∧
    RegHas rf .w64 8    (pU32 L 8) ∧
    RegHas rf .w64 9    192 ∧
    RegHas rf .w64 10   320 ∧
    RegHas rf .w64 11   64 ∧
    RegHas rf .w64 12   448 ∧
    RegHas rf .w64 13   (pBase L 32)

private theorem tmaLoopInv_regInv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {i₀ : Sm90PagedMqaLogitsIn 𝕜 sz₀.B sz₀.Nn sz₀.H sz₀.D sz₀.NP sz₀.BS sz₀.MB sz₀.S}
    {hNn : sz₀.Nn = 1} {sm : Fin sz₀.S} {tid : Fin 640} (φ : ℕ) :
    RegInv (𝕜 := 𝕜) adList (TmaLoopInv L M₀ sz₀ i₀ hNn sm tid φ) := by
  intro rf rf' hag
    ⟨q, sp, q', sp', nb', ci, hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt, hci, hvp,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  refine ⟨q, sp, q', sp', nb', ci, hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt, hci, ?_,
    regHas_regInv (by decide) rf rf' hag h1,
    regHas_regInv (by decide) rf rf' hag h2,
    regHas_regInv (by decide) rf rf' hag h3,
    regHas_regInv (by decide) rf rf' hag h4,
    regHas_regInv (by decide) rf rf' hag h5,
    regHas_regInv (by decide) rf rf' hag h6,
    regHas_regInv (by decide) rf rf' hag h7,
    regHas_regInv (by decide) rf rf' hag h8,
    regHas_regInv (by decide) rf rf' hag h9,
    regHas_regInv (by decide) rf rf' hag h10,
    regHas_regInv (by decide) rf rf' hag h11,
    regHas_regInv (by decide) rf rf' hag h12,
    regHas_regInv (by decide) rf rf' hag h13,
    regHas_regInv (by decide) rf rf' hag h14,
    regHas_regInv (by decide) rf rf' hag h15,
    regHas_regInv (by decide) rf rf' hag h16,
    regHas_regInv (by decide) rf rf' hag h17,
    regHas_regInv (by decide) rf rf' hag h18⟩
  intro hlt32
  rw [hag B32 ⟨1033⟩ (by decide)]
  exact hvp hlt32

private theorem symTerm_eval_upd_of_noVar {env : Var → Option ℤ} {k : Nat} {val : Option ℤ} :
    ∀ {t : SymTerm}, symTermHasVar (.iter k) t = false → t.eval (updEnv env (.iter k) val) = t.eval env
  | .const _, _ | .unknown, _ => rfl
  | .var u, h => by
    simp only [symTermHasVar, beq_eq_false_iff_ne] at h
    simp [SymTerm.eval, updEnv, h]
  | .app1 f a, h => by
    simp only [symTermHasVar] at h
    simp only [SymTerm.eval, symTerm_eval_upd_of_noVar h]
    cases a.eval env with
    | none => rfl
    | some z =>
      cases f <;> simp [Fn1.evalIn, updEnv]
  | .app2 f a b, h => by
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    simp only [SymTerm.eval, symTerm_eval_upd_of_noVar h.1, symTerm_eval_upd_of_noVar h.2]
  | .app3 f a b c, h => by
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.eval, symTerm_eval_upd_of_noVar h.1.1, symTerm_eval_upd_of_noVar h.1.2,
      symTerm_eval_upd_of_noVar h.2]

private theorem fpTree_describes_upd_of_noVar {env : Var → Option ℤ} {t : FpTree} {rf : RegFile 𝕜}
    {k : Nat} {val : Option ℤ}
    (ht : t.Describes env rf) (hnv : t.noVar (.iter k) = true) :
    t.Describes (updEnv env (.iter k) val) rf := by
  intro τ j
  have h1 := FpTree.noVar_getAt fpTreeFuel (keyCode τ j) (.iter k) t hnv
  have hev : (t.get τ j).eval (updEnv env (.iter k) val) = (t.get τ j).eval env :=
    symTerm_eval_upd_of_noVar h1
  cases τ with
  | pred => intro z hz; rw [hev] at hz; exact ht .pred j z hz
  | bits w => intro z hz; rw [hev] at hz; exact ht (.bits w) j z hz

private theorem tma_branch_safe_footprint_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    (sTma : Stmt)
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (T₀ : ConcreteTmaFacts L sz₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafePagedMqaLaunch L sz i)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hCtxCells : ∀ b : Fin sz₀.B, ∃ v, M₀.rd (pBase L 16 + b.val * 4) = some ⟨.w32, v⟩)
    (hBtCells : ∀ (b : Fin sz₀.B) (k : Fin sz₀.MB),
      ∃ v, M₀.rd (pBase L 32 + (b.val * pU32 L 8 + k.val) * 4) = some ⟨.w32, v⟩ ∧ v.Fits .w32)
    (c : Fin L.nctaid.size) (tid : Fin 640) (htid512 : 512 ≤ tid.val)
    (sm : Fin sz₀.S) (hsm : sm.val = c.val)
    (hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B)
    (hss : ∀ k, ss (2 + k) = 258)
    (hsp258 : ∀ k v, sp (2 + k) v ↔ ValidPage L M₀ v)
    (hadTma : ∀ p ∈ stmtAsyncDsts sTma, p ∈ adList)
    (hcert : ∀ s0 s1 s2 s3 s4 c13 sMath sRet,
      extractTmaFootprintCert (.seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet)))))) =
        some expectedTmaFootprintCert) :
    let K := 2 + (linIdx i₀ (i₀.schedule_meta sm.succ 0) (i₀.schedule_meta sm.succ 1) -
                  linIdx i₀ (i₀.schedule_meta sm.castSucc 0) (i₀.schedule_meta sm.castSucc 1))
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
      (fun φ rf => φ = 2 ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) sTma (fun φ _ => K ≤ φ) := by
  intro K
  have hSafe₀ := hSafe sz₀ s₀ i₀ hpre₀
  have hcert' := hcert .skip .skip .skip .skip .skip ⟨⟨0⟩, false⟩ .skip .skip
  unfold extractTmaFootprintCert at hcert'
  cases sTma with
  | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
  | seq s111 sR1 =>
    cases sR1 with
    | skip | instr _ | seq _ _ | doWhile _ _ => simp at hcert'
    | ite c32 sSkip1 sR2 =>
      cases sSkip1 with
      | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => simp at hcert'
      | skip =>
        cases sR2 with
        | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
        | seq s114 sR3 =>
          cases sR3 with
          | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
          | seq sIte36 sR4 =>
            cases sR4 with
            | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
            | seq s143 sR5 =>
              cases sR5 with
              | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
              | seq sIte74a sR6 =>
                cases sR6 with
                | skip | instr _ | seq _ _ | doWhile _ _ => simp at hcert'
                | ite c74b sSkip2 sR7 =>
                  cases sSkip2 with
                  | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => simp at hcert'
                  | skip =>
                    cases sR7 with
                    | skip | instr _ | ite _ _ _ | doWhile _ _ => simp at hcert'
                    | seq s169 sLoop =>
                      cases sLoop with
                      | skip | instr _ | seq _ _ | ite _ _ _ => simp at hcert'
                      | doWhile b183 c183 =>
                        dsimp only at hcert'
                        let sTmaMid := Stmt.seq s114 (.seq sIte36 (.seq s143 sIte74a))
                        cases hsp258_eq : splitAtSite 258 b183 with
                        | none => rw [hsp258_eq] at hcert'; simp at hcert'
                        | some sp258 =>
                          rcases sp258 with ⟨bPre, gi258, bPost⟩
                          cases h111 : fpExecStmtExt adList [] [] [] [] rTmaIn [] 0 s111 with
                          | none => rw [hsp258_eq, h111] at hcert'; simp at hcert'
                          | some o111 =>
                            rw [hsp258_eq, h111] at hcert'; dsimp only at hcert'
                            cases hMid : fpExecStmtExt adList [] [] [{ site := 139, varIds := [6] }] [] o111.regs [] 0 sTmaMid with
                            | none => rw [hMid] at hcert'; simp at hcert'
                            | some oMid =>
                              cases hbPre : fpExecStmtExt adList [] [] [{ site := 255, varIds := [20] }] [] r183In [] 0 bPre with
                              | none => rw [hMid, hbPre] at hcert'; simp at hcert'
                              | some obPre =>
                                rw [hMid, hbPre] at hcert'; dsimp only at hcert'
                                let rPostIn := (obPre.regs.set adList B32 723 (.var (.iter 21))).havoc [(.pred, 2)]
                                cases h169 : fpExecStmtExt adList [] [] [] [] oMid.regs [] 0 s169 with
                                | none => rw [h169] at hcert'; simp at hcert'
                                | some o169 =>
                                  cases hbPost : fpExecStmtExt adList [] [] [{ site := 317, varIds := [22] }] [] rPostIn [] 0 bPost with
                                  | none => rw [h169, hbPost] at hcert'; simp at hcert'
                                  | some obPost =>
                                    rw [h169, hbPost] at hcert'
                                    dsimp only at hcert'
                                    injection hcert' with htc
                                    have hok := congrArg TmaFootprintCert.ok htc
                                    dsimp only [expectedTmaFootprintCert] at hok
                                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true] at hok
                                    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
                                      hc32_i, hc32_n⟩, hc74_i⟩, hc74_n⟩, hc183_i⟩, hc183_n⟩, hgi258⟩,
                                      hhaz111⟩, hhazMid⟩, hhaz169⟩, hhazPre⟩, hhazPost⟩,
                                      ho111_ex⟩, ho111_ops⟩, ho111_ros⟩, ho111_shs⟩, ho111_lps⟩,
                                      hoMid_ex⟩, hoMid_shs⟩, hoMid_lps⟩, hoMid_ops⟩,
                                      ho169_ex⟩, ho169_ops⟩, ho169_ros⟩, ho169_shs⟩, ho169_lps⟩,
                                      hobPre_ex⟩, hobPre_shs⟩, hobPre_lps⟩, hobPre_ops⟩, hnoVar21⟩,
                                      hobPost_ex⟩, hobPost_shs⟩, hobPost_lps⟩, hobPost_ops⟩
                                    have hp32_eq := congrArg TmaFootprintCert.p32 htc
                                    have hmidRos_eq := congrArg TmaFootprintCert.midRos htc
                                    have hp74_eq := congrArg TmaFootprintCert.p74 htc
                                    have ho169_eq := congrArg TmaFootprintCert.o169Regs htc
                                    have hpreRos_eq := congrArg TmaFootprintCert.preRos htc
                                    have hpre1033_eq := congrArg TmaFootprintCert.pre1033 htc
                                    have hpre974_eq := congrArg TmaFootprintCert.pre974 htc
                                    have hpostRos_eq := congrArg TmaFootprintCert.postRos htc
                                    have hpostRegs_eq := congrArg TmaFootprintCert.postRegs htc
                                    dsimp only [expectedTmaFootprintCert] at hp32_eq hmidRos_eq hp74_eq ho169_eq hpreRos_eq hpre1033_eq hpre974_eq hpostRos_eq hpostRegs_eq
                                    simp only [List.cons.injEq, and_true] at ho169_eq hpostRegs_eq
                                    rcases ho169_eq with ⟨h169_1011, h169_1007, h169_1013, h169_1034, h169_1035, h169_1036,
                                      h169_1032, h169_701, h169_789, h169_790, h169_669, h169_5, h169_8,
                                      h169_9, h169_10, h169_11, h169_12, h169_13⟩
                                    rcases hpostRegs_eq with ⟨hp_1011, hp_1007, hp_1013, hp_1034, hp_1035, hp_1036,
                                      hp_1032, hp_1033, hp_701, hp_789, hp_790, hp_669, hp_5, hp_8,
                                      hp_9, hp_10, hp_11, hp_12, hp_13, hp_p73⟩
                                    have hc32_eq : c32 = ⟨⟨32⟩, false⟩ := by cases c32 with | mk p n => cases p; simp_all
                                    have hc74_eq : c74b = ⟨⟨74⟩, false⟩ := by cases c74b with | mk p n => cases p; simp_all
                                    have hc183_eq : c183 = ⟨⟨73⟩, false⟩ := by cases c183 with | mk p n => cases p; simp_all
                                    -- Unpack gi258
                                    have hgi258_spec : gi258.guard = none ∧ gi258.site = 258 ∧
                                        ∃ (c_sh : Operand B32),
                                          gi258.instr = .shfl .idx ⟨723⟩ (some ⟨2⟩) (.reg ⟨1033⟩) (.reg ⟨1032⟩) c_sh (.reg ⟨974⟩) := by
                                      cases hgd : gi258.guard with
                                      | some _ => rw [hgd] at hgi258; simp at hgi258
                                      | none =>
                                        rw [hgd] at hgi258
                                        cases hi : gi258.instr with
                                        | shfl mode d pr a b c_sh mk =>
                                          rw [hi] at hgi258
                                          cases mode with
                                          | idx =>
                                            cases pr with
                                            | none => simp at hgi258
                                            | some p =>
                                              cases a with
                                              | reg ra =>
                                                cases b with
                                                | reg rb =>
                                                  cases mk with
                                                  | reg rmk =>
                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hgi258
                                                    rcases hgi258 with ⟨⟨⟨⟨⟨hsi, hdi⟩, hpi⟩, hai⟩, hbi⟩, hmki⟩
                                                    cases d; cases p; cases ra; cases rb; cases rmk
                                                    dsimp only at hdi hpi hai hbi hmki; subst hdi hpi hai hbi hmki
                                                    exact ⟨rfl, hsi, c_sh, rfl⟩
                                                  | _ => simp at hgi258
                                                | _ => simp at hgi258
                                              | _ => simp at hgi258
                                          | _ => simp at hgi258
                                        | _ => rw [hi] at hgi258; simp at hgi258
                                    obtain ⟨hgi258_gd, hgi258_site, c_sh258, hgi258_instr⟩ := hgi258_spec
                                    -- Async destination subsets
                                    have had111 : ∀ p ∈ stmtAsyncDsts s111, p ∈ adList := fun p hp =>
                                      hadTma p (by simp [stmtAsyncDsts, hp])
                                    have hadMid : ∀ p ∈ stmtAsyncDsts sTmaMid, p ∈ adList := fun p hp =>
                                      hadTma p (by simp [sTmaMid, stmtAsyncDsts] at hp ⊢; tauto)
                                    have had169 : ∀ p ∈ stmtAsyncDsts s169, p ∈ adList := fun p hp =>
                                      hadTma p (by simp [stmtAsyncDsts, hp])
                                    have hadB183 : ∀ p ∈ stmtAsyncDsts b183, p ∈ adList := fun p hp =>
                                      hadTma p (by simp [stmtAsyncDsts, hp])
                                    obtain ⟨hadPre0, hadPost0⟩ := stmtAsyncDsts_splitAt hsp258_eq
                                    have hadPre : ∀ p ∈ stmtAsyncDsts bPre, p ∈ adList := fun p hp => hadB183 p (hadPre0 p hp)
                                    have hadPost : ∀ p ∈ stmtAsyncDsts bPost, p ∈ adList := fun p hp => hadB183 p (hadPost0 p hp)
                                    have hss_mem : ∀ φ, φ < K → 2 ≤ φ → ss φ ∈ [17, 42, 258] := fun φ _ hge => by
                                      have : φ = 2 + (φ - 2) := by omega
                                      rw [this, hss]; decide
                                    obtain ⟨⟨_, hstart_sp⟩, ⟨hend_q_le, hend_sp_lt, hend_q_B⟩, hlex0⟩ :=
                                      sched_bounds F₀.hNn F₀.hSPLIT F₀.hSched hSafe₀ sm
                                    let start_q  : ℕ := i₀.schedule_meta sm.castSucc 0
                                    let start_sp : ℕ := i₀.schedule_meta sm.castSucc 1
                                    let end_q    : ℕ := i₀.schedule_meta sm.succ 0
                                    let end_sp   : ℕ := i₀.schedule_meta sm.succ 1
                                    have hsq_nat : start_q < sz₀.B := hsq
                                    have hstart_sp' : start_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q, hsq⟩ := hstart_sp
                                    have hend_q_le' : end_q ≤ sz₀.B := hend_q_le
                                    have hend_sp_lt' : ∀ heq : end_q < sz₀.B, end_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨end_q, heq⟩ := hend_sp_lt
                                    have hend_q_B' : end_q = sz₀.B → end_sp = 0 := hend_q_B
                                    let start_c  : ℕ := i₀.context_lens ⟨start_q, hsq⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                                    let start_nb : ℕ := (start_c + 63) / 64
                                    have hstart_sp_ltL : start_sp * 4 < sz₀.L / 64 := by
                                      have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨start_q, hsq⟩
                                      omega
                                    have hend_sp_ltL : end_sp * 4 ≤ sz₀.L / 64 := by
                                      by_cases hlt : end_q < sz₀.B
                                      · have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨end_q, hlt⟩
                                        have h2 := hend_sp_lt' hlt; omega
                                      · have h0 := hend_q_B' (by omega); omega
                                    have hrole_lt4 : roleIdOfWarp (tid.val / 32) < 4 := by
                                      unfold roleIdOfWarp; split_ifs <;> omega
                                    -- Step 1: Environment for s111, sTmaMid, s169
                                    let empty0 : Prop := start_q = end_q ∧ start_sp = end_sp
                                    let stay0 : Prop := start_sp + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q, hsq⟩
                                    let needNext0 : Prop := ¬ empty0 ∧ ¬ stay0 ∧ (start_q + 1 < end_q ∨ start_q + 1 = end_q ∧ end_sp ≠ 0)
                                    have hnxt0_ltB : needNext0 → start_q + 1 < sz₀.B := by
                                      rintro ⟨_, _, hlt | ⟨heq, hne0⟩⟩
                                      · omega
                                      · by_contra hge
                                        have h0 := hend_q_B' (by omega); omega
                                    let envT0 := baseEnv L sz₀ c.val tid.val fun
                                      | 30 => some ((roleIdOfWarp (tid.val / 32) : ℕ) : ℤ)
                                      | 1  => some (start_q : ℤ)
                                      | 31 => some ((start_sp * 4 : ℕ) : ℤ)
                                      | 32 => some (start_nb : ℤ)
                                      | 3  => some (end_q : ℤ)
                                      | 4  => some (end_sp : ℤ)
                                      | 33 => some ((end_sp * 4 : ℕ) : ℤ)
                                      | 6  => if h : needNext0 then
                                                some (i₀.context_lens ⟨start_q + 1, hnxt0_ltB h⟩ ⟨0, by rw [F₀.hNn]; decide⟩ : ℤ)
                                              else none
                                      | _  => none
                                    have henvT0_ok : FpEnvOk (L.cta c.val) tid.val envT0 := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid _
                                    have hdisjTmaIn : rTmaIn.Disjoint adList := by
                                      unfold rTmaIn
                                      repeat apply FpTree.disjoint_set
                                      exact FpTree.disjoint_empty adList
                                    have hdisj111 : o111.regs.Disjoint adList := fpExecStmtExt_disjoint hdisjTmaIn h111
                                    have hdisjMid : oMid.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj111 hMid
                                    -- Step 2: Loop body b183 safety via existsPre over (q, sp, q', sp', nb', ci, optPg)
                                    have hdisj183In : r183In.Disjoint adList := by
                                      unfold r183In
                                      repeat apply FpTree.disjoint_set
                                      exact FpTree.disjoint_empty adList
                                    have hdisjPre : obPre.regs.Disjoint adList := fpExecStmtExt_disjoint hdisj183In hbPre
                                    have hdisjPostIn : rPostIn.Disjoint adList :=
                                      FpTree.disjoint_havoc (FpTree.disjoint_set hdisjPre _ _ _) _
                                    let SIdx := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Option ℕ
                                    have hB183_step : ∀ (st : SIdx),
                                        SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                          (fun φ rf =>
                                            let (q, sp_q, q', sp', nb', ci, optPg) := st
                                            ∃ (hq : q < sz₀.B),
                                              sp_q < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
                                              linIdx i₀ start_q start_sp ≤ linIdx i₀ q sp_q ∧
                                              linIdx i₀ q sp_q < linIdx i₀ end_q end_sp ∧
                                              φ = 2 + (linIdx i₀ q sp_q - linIdx i₀ start_q start_sp) ∧
                                              q' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then q else q + 1) ∧
                                              sp' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then sp_q + 1 else 0) ∧
                                              nb' < 2 ^ 32 ∧
                                              (¬ (q' = end_q ∧ sp' = end_sp) →
                                                ∃ hq' : q' < sz₀.B, sp' < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ ∧
                                                  nb' = (i₀.context_lens ⟨q', hq'⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64) ∧
                                              ci ≤ 32 ∧
                                              (ci < 32 → ∃ pg, optPg = some pg ∧ pg < 2 ^ 32 ∧
                                                RegHas rf .w32 1033 pg ∧
                                                ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                              (ci = 32 → optPg = none) ∧
                                              RegHas rf .w32 1011 q ∧
                                              RegHas rf .w32 1007 (sp_q * 4 : ℕ) ∧
                                              RegHas rf .w32 1013 ((i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64 : ℕ) ∧
                                              RegHas rf .w32 1034 q' ∧
                                              RegHas rf .w32 1035 (sp' * 4 : ℕ) ∧
                                              RegHas rf .w32 1036 nb' ∧
                                              RegHas rf .w32 1032 ci ∧
                                              RegHas rf .w32 701  (roleIdOfWarp (tid.val / 32) + (tid.val % 32) * 4 : ℕ) ∧
                                              RegHas rf .w32 789  end_q ∧
                                              RegHas rf .w32 790  end_sp ∧
                                              RegHas rf .w32 669  (end_sp * 4 : ℕ) ∧
                                              RegHas rf .w64 5    (pBase L 16) ∧
                                              RegHas rf .w64 8    (pU32 L 8) ∧
                                              RegHas rf .w64 9    192 ∧
                                              RegHas rf .w64 10   320 ∧
                                              RegHas rf .w64 11   64 ∧
                                              RegHas rf .w64 12   448 ∧
                                              RegHas rf .w64 13   (pBase L 32))
                                          b183
                                          (fun φ rf =>
                                            (c183.holds rf = true → TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid φ rf) ∧
                                            (c183.holds rf = false → K ≤ φ)) := by
                                      intro ⟨q, sp_q, q', sp', nb', ci, optPg⟩
                                      let PreSt : ℕ → RegFile 𝕜 → Prop := fun φ rf =>
                                        ∃ (hq : q < sz₀.B),
                                          sp_q < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
                                          linIdx i₀ start_q start_sp ≤ linIdx i₀ q sp_q ∧
                                          linIdx i₀ q sp_q < linIdx i₀ end_q end_sp ∧
                                          φ = 2 + (linIdx i₀ q sp_q - linIdx i₀ start_q start_sp) ∧
                                          q' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then q else q + 1) ∧
                                          sp' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then sp_q + 1 else 0) ∧
                                          nb' < 2 ^ 32 ∧
                                          (¬ (q' = end_q ∧ sp' = end_sp) →
                                            ∃ hq' : q' < sz₀.B, sp' < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ ∧
                                              nb' = (i₀.context_lens ⟨q', hq'⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64) ∧
                                          ci ≤ 32 ∧
                                          (ci < 32 → ∃ pg, optPg = some pg ∧ pg < 2 ^ 32 ∧
                                            RegHas rf .w32 1033 pg ∧
                                            ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                          (ci = 32 → optPg = none) ∧
                                          RegHas rf .w32 1011 q ∧ RegHas rf .w32 1007 (sp_q * 4 : ℕ) ∧
                                          RegHas rf .w32 1013 ((i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64 : ℕ) ∧
                                          RegHas rf .w32 1034 q' ∧ RegHas rf .w32 1035 (sp' * 4 : ℕ) ∧
                                          RegHas rf .w32 1036 nb' ∧ RegHas rf .w32 1032 ci ∧
                                          RegHas rf .w32 701 (roleIdOfWarp (tid.val / 32) + (tid.val % 32) * 4 : ℕ) ∧
                                          RegHas rf .w32 789 end_q ∧ RegHas rf .w32 790 end_sp ∧
                                          RegHas rf .w32 669 (end_sp * 4 : ℕ) ∧ RegHas rf .w64 5 (pBase L 16) ∧
                                          RegHas rf .w64 8 (pU32 L 8) ∧ RegHas rf .w64 9 192 ∧
                                          RegHas rf .w64 10 320 ∧ RegHas rf .w64 11 64 ∧
                                          RegHas rf .w64 12 448 ∧ RegHas rf .w64 13 (pBase L 32)
                                      have hPostRegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList
                                          (fun rf => (c183.holds rf = true → TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid φ rf) ∧
                                            (c183.holds rf = false → K ≤ φ)) := by
                                        intro φ rf rf' hag ⟨ht, hf⟩
                                        have hge : c183.holds rf' = c183.holds rf := by
                                          rw [hc183_eq]; simp [Guard.holds, hag .pred ⟨73⟩ (by decide)]
                                        rw [hge]
                                        exact ⟨fun h => tmaLoopInv_regInv φ rf rf' hag (ht h), hf⟩
                                      have hPreStRegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList (PreSt φ) := by
                                        intro φ rf rf' hag
                                          ⟨hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt, hci, hvp, hci32,
                                           h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
                                        exact ⟨hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt, hci,
                                          fun hc => by
                                            obtain ⟨pg, hop, hpg32, hrg, hnp⟩ := hvp hc
                                            exact ⟨pg, hop, hpg32, regHas_regInv (by decide) rf rf' hag hrg, hnp⟩,
                                          hci32,
                                          regHas_regInv (by decide) rf rf' hag h1,
                                          regHas_regInv (by decide) rf rf' hag h2,
                                          regHas_regInv (by decide) rf rf' hag h3,
                                          regHas_regInv (by decide) rf rf' hag h4,
                                          regHas_regInv (by decide) rf rf' hag h5,
                                          regHas_regInv (by decide) rf rf' hag h6,
                                          regHas_regInv (by decide) rf rf' hag h7,
                                          regHas_regInv (by decide) rf rf' hag h8,
                                          regHas_regInv (by decide) rf rf' hag h9,
                                          regHas_regInv (by decide) rf rf' hag h10,
                                          regHas_regInv (by decide) rf rf' hag h11,
                                          regHas_regInv (by decide) rf rf' hag h12,
                                          regHas_regInv (by decide) rf rf' hag h13,
                                          regHas_regInv (by decide) rf rf' hag h14,
                                          regHas_regInv (by decide) rf rf' hag h15,
                                          regHas_regInv (by decide) rf rf' hag h16,
                                          regHas_regInv (by decide) rf rf' hag h17,
                                          regHas_regInv (by decide) rf rf' hag h18⟩
                                      by_cases hfeas : ∃ (hq : q < sz₀.B),
                                          sp_q < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ ∧
                                          linIdx i₀ start_q start_sp ≤ linIdx i₀ q sp_q ∧
                                          linIdx i₀ q sp_q < linIdx i₀ end_q end_sp ∧
                                          q' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then q else q + 1) ∧
                                          sp' = (if sp_q + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q, hq⟩ then sp_q + 1 else 0) ∧
                                          nb' < 2 ^ 32 ∧
                                          (¬ (q' = end_q ∧ sp' = end_sp) →
                                            ∃ hq' : q' < sz₀.B, sp' < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ ∧
                                              nb' = (i₀.context_lens ⟨q', hq'⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64) ∧
                                          ci ≤ 32 ∧
                                          (ci < 32 → ∃ pg, optPg = some pg ∧ pg < 2 ^ 32 ∧
                                            ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                          (ci = 32 → optPg = none)
                                      · obtain ⟨hq, hsp_q, hlin_le, hlin_lt, hq'_eq, hsp'_eq, hnb'_lt, hnxt_ok, hci_le, hopt_lt, hopt_32⟩ := hfeas
                                        let φ₀ := 2 + (linIdx i₀ q sp_q - linIdx i₀ start_q start_sp)
                                        have hφ₀_ltK : φ₀ < K := by
                                          change 2 + (linIdx i₀ q sp_q - linIdx i₀ start_q start_sp) <
                                            2 + (linIdx i₀ end_q end_sp - linIdx i₀ start_q start_sp)
                                          omega
                                        have hlin_nxt : linIdx i₀ q' sp' = linIdx i₀ q sp_q + 1 := by
                                          rw [hq'_eq, hsp'_eq]; exact linIdx_step_eq i₀ hq hsp_q
                                        have hlin_nxt_le : linIdx i₀ q' sp' ≤ linIdx i₀ end_q end_sp := by omega
                                        let cq : ℕ := i₀.context_lens ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                                        let nb : ℕ := (cq + 63) / 64
                                        let laneOff := roleIdOfWarp (tid.val / 32) + (tid.val % 32) * 4
                                        let cacheHit : Prop := sp_q * 4 ≠ 0 ∧ ci ≠ 32
                                        let btInBnd : Prop := laneOff + sp_q * 4 < nb
                                        have hsp_ltL : sp_q * 4 < sz₀.L / 64 := by
                                          have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨q, hq⟩; omega
                                        have hcq_le : cq ≤ sz₀.L := by
                                          have h := (F₀.hValid.2 ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                                          simpa [Spec.trigger, cq] using h
                                        have hnb_lt : nb < 2 ^ 32 := by have := hSafe₀.2.2.1; omega
                                        have hsp'_ltL : sp' * 4 ≤ sz₀.L / 64 := by
                                          by_cases hend' : q' = end_q ∧ sp' = end_sp
                                          · rw [hend'.2]; exact hend_sp_ltL
                                          · obtain ⟨hq', hsp', _⟩ := hnxt_ok hend'
                                            have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨q', hq'⟩; omega
                                        have hbt_ltMB : btInBnd → laneOff + sp_q * 4 < sz₀.MB := by
                                          intro hlt
                                          have hle : cq ≤ sz₀.MB * sz₀.BS := (F₀.hValid.2 ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).2.1
                                          have hle64 : cq ≤ sz₀.MB * 64 := by rw [← F₀.hBS]; exact hle
                                          dsimp only [btInBnd, nb] at hlt; omega
                                        have hbt_val_ok : ∀ hbt : btInBnd,
                                            (0 : ℤ) ≤ (i₀.block_table ⟨q, hq⟩ ⟨laneOff + sp_q * 4, hbt_ltMB hbt⟩ : ℤ) ∧
                                            (i₀.block_table ⟨q, hq⟩ ⟨laneOff + sp_q * 4, hbt_ltMB hbt⟩ : ℤ) < 2 ^ 32 ∧
                                            ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ →
                                              (i₀.block_table ⟨q, hq⟩ ⟨laneOff + sp_q * 4, hbt_ltMB hbt⟩ : ℤ).toNat < sz'.NP := by
                                          intro hbt
                                          let k := laneOff + sp_q * 4
                                          have hk : k < sz₀.MB := hbt_ltMB hbt
                                          have hmul64 : k * sz₀.BS < cq := by rw [F₀.hBS]; dsimp only [k, btInBnd, nb] at hbt ⊢; omega
                                          have hv0 := (F₀.hValid.2 ⟨q, hq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).2.2 ⟨k, hk⟩ hmul64
                                          obtain ⟨hld0, _⟩ := F₀.hBtCell ⟨q, hq⟩ ⟨k, hk⟩
                                          obtain ⟨v, hrd, hfits⟩ := hBtCells ⟨q, hq⟩ ⟨k, hk⟩
                                          have hveq : v = .int (i₀.block_table ⟨q, hq⟩ ⟨k, hk⟩) := val_eq_int_of_rd_load hrd hld0
                                          rw [hveq] at hfits
                                          refine ⟨hv0.1, by simpa [Val.Fits, Width.bits] using hfits.2, fun sz' s' i' hpre' => ?_⟩
                                          have F' := extract_concrete_pre hL hSp hpre'
                                          have hB_eq : sz'.B = sz₀.B := by
                                            have h1 := F'.hload_0; rw [F₀.hload_0] at h1
                                            injection h1 with h1; injection h1 with h1; exact Int.ofNat.inj h1.symm
                                          have hq' : q < sz'.B := by omega
                                          let ci' : ℕ := i'.context_lens ⟨q, hq'⟩ ⟨0, by rw [F'.hNn]; decide⟩
                                          have hctx_eq : ci' = cq := by
                                            have h1 := (F'.hCtxCell ⟨q, hq'⟩ (by rw [F'.hNn]; decide)).1
                                            have h2 := (F₀.hCtxCell ⟨q, hq⟩ (by rw [F₀.hNn]; decide)).1
                                            rw [h2] at h1; injection h1 with h1; injection h1 with h1
                                            exact (Int.ofNat.inj h1).symm
                                          have hk' : k < sz'.MB := by
                                            have hle : ci' ≤ sz'.MB * sz'.BS := (F'.hValid.2 ⟨q, hq'⟩ ⟨0, by rw [F'.hNn]; decide⟩).2.1
                                            have hle64 : ci' ≤ sz'.MB * 64 := by rw [← F'.hBS]; exact hle
                                            rw [hctx_eq] at hle64; dsimp only [k, btInBnd, nb] at hbt ⊢; omega
                                          have hbt_eq : (i'.block_table ⟨q, hq'⟩ ⟨k, hk'⟩ : ℤ) = (i₀.block_table ⟨q, hq⟩ ⟨k, hk⟩ : ℤ) := by
                                            have h1 := (F'.hBtCell ⟨q, hq'⟩ ⟨k, hk'⟩).1
                                            rw [hld0] at h1; injection h1 with h1; injection h1 with h1; exact h1.symm
                                          have hmul' : k * sz'.BS < ci' := calc
                                            k * sz'.BS = k * 64 := by rw [F'.hBS]
                                            _ < ci' := by rw [hctx_eq]; dsimp only [k, btInBnd, nb] at hbt ⊢; omega
                                          have hv' := (F'.hValid.2 ⟨q, hq'⟩ ⟨0, by rw [F'.hNn]; decide⟩).2.2 ⟨k, hk'⟩ hmul'
                                          let z' : ℤ := i'.toPagedMqaLogitsIn.block_table[⟨q, hq'⟩, ⟨k, hk'⟩]
                                          have hz'_eq : z' = (i₀.block_table ⟨q, hq⟩ ⟨k, hk⟩ : ℤ) := hbt_eq
                                          have hge0' : 0 ≤ z' := hv'.1
                                          have hlt' : z' < sz'.NP := hv'.2
                                          change ((i₀.block_table ⟨q, hq⟩ ⟨k, hk⟩ : ℤ)).toNat < sz'.NP
                                          rw [← hz'_eq]; omega
                                        -- Prepare next-next request context_lens for site 317 in bPost
                                        let nxtEnd : Prop := q' = end_q ∧ sp' = end_sp
                                        let stay1 : Prop := sp' * 4 + 4 < nb'
                                        let done1 : Prop := end_q ≤ q' + 1 ∧ (q' + 1 ≠ end_q ∨ end_sp * 4 = 0)
                                        have hq'1_ltB : ¬ nxtEnd → ¬ stay1 → ¬ done1 → q' + 1 < sz₀.B := by
                                          intro hne _ hnd
                                          obtain ⟨hq', hsp', hnb'eq⟩ := hnxt_ok hne
                                          by_cases hlt : q' + 1 < end_q
                                          · omega
                                          · have hlin' : linIdx i₀ q' sp' < linIdx i₀ end_q end_sp := by
                                              have h1 := linIdx_eq_iff_pair_eq i₀ (Or.inl ⟨hq', hsp'⟩)
                                                (by by_cases he : end_q < sz₀.B
                                                    · exact Or.inl ⟨he, hend_sp_lt' he⟩
                                                    · exact Or.inr ⟨by omega, hend_q_B' (by omega)⟩)
                                              have hne_lin : linIdx i₀ q' sp' ≠ linIdx i₀ end_q end_sp := fun heq => hne (h1.mp heq)
                                              omega
                                            have hq'_lt_end : q' < end_q := by
                                              by_contra hge
                                              have hq'_le : q' ≤ end_q := by
                                                by_contra hgt
                                                by_cases he : end_q < sz₀.B
                                                · have := linIdx_lt_of_lt_fst (sp₂ := sp') i₀ he (hend_sp_lt' he) (by omega : end_q < q')
                                                  omega
                                                · have := hend_q_B' (by omega); omega
                                              have heq : q' = end_q := by omega
                                              have hsp'_lt : sp' < end_sp := by simp only [linIdx, heq] at hlin'; omega
                                              have hstay_sp : sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ := by
                                                have h1 : end_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨end_q, by omega⟩ := hend_sp_lt' (by omega)
                                                have h2 : (⟨end_q, by omega⟩ : Fin sz₀.B) = ⟨q', hq'⟩ := Fin.ext heq.symm
                                                rw [h2] at h1; omega
                                              have hiff := splits_step_iff (i₀.context_lens ⟨q', hq'⟩ ⟨0, by rw [F₀.hNn]; decide⟩) sp'
                                              rw [← splits_eq_of_nn1 i₀ F₀.hNn ⟨q', hq'⟩] at hiff
                                              have : (sp' + 1) * 4 < nb' := by rw [hnb'eq]; exact hiff.mpr hstay_sp
                                              exact ‹¬ stay1› (by dsimp only [stay1]; omega)
                                            have heq1 : q' + 1 = end_q := by omega
                                            have hne0 : end_sp * 4 ≠ 0 := fun hz => hnd ⟨by omega, Or.inr hz⟩
                                            have hend_ltB : end_q < sz₀.B := by
                                              by_contra hge; have := hend_q_B' (by omega); omega
                                            omega
                                        -- Environment for bPre (also binds .iter 22 for site 317 in bPost)
                                        let envPre := baseEnv L sz₀ c.val tid.val fun
                                          | 10 => some (q : ℤ)
                                          | 11 => some ((sp_q * 4 : ℕ) : ℤ)
                                          | 12 => some (nb : ℤ)
                                          | 13 => some (q' : ℤ)
                                          | 14 => some ((sp' * 4 : ℕ) : ℤ)
                                          | 15 => some (nb' : ℤ)
                                          | 16 => some (ci : ℤ)
                                          | 17 => optPg.map Int.ofNat
                                          | 18 => some (laneOff : ℤ)
                                          | 3  => some (end_q : ℤ)
                                          | 4  => some (end_sp : ℤ)
                                          | 19 => some ((end_sp * 4 : ℕ) : ℤ)
                                          | 20 => if h : ¬ cacheHit ∧ btInBnd then
                                                    some (i₀.block_table ⟨q, hq⟩ ⟨laneOff + sp_q * 4, hbt_ltMB h.2⟩)
                                                  else none
                                          | 22 => if h : ¬ nxtEnd ∧ ¬ stay1 ∧ ¬ done1 then
                                                    some (i₀.context_lens ⟨q' + 1, hq'1_ltB h.1 h.2.1 h.2.2⟩ ⟨0, by rw [F₀.hNn]; decide⟩ : ℤ)
                                                  else none
                                          | _  => none
                                        have henvPre_ok : FpEnvOk (L.cta c.val) tid.val envPre := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid _
                                        have hcacheHit_ev : tCacheHit.eval envPre = some (if cacheHit then 1 else 0) :=
                                          eval_pand (eval_tNe32 (by have := hSafe₀.2.2.1; omega) (by decide) rfl (b := .const 0) rfl)
                                            (eval_tNe32 (by omega) (by decide) rfl (b := .const 32) rfl)
                                        have hgeNb_ev : (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12))).eval envPre =
                                            some (if nb ≤ laneOff + sp_q * 4 then 1 else 0) := by
                                          have hadd := eval_add32_lt (env := envPre) (bas := .s) (a := .var (.iter 18)) (b := .var (.iter 11))
                                            (va := laneOff) (vb := sp_q * 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                          exact eval_tGeU32 hadd rfl
                                        -- Discharge obPre.roLoads (site 255: block_table[q, laneOff + sp_q * 4])
                                        have hrosPre : ∀ ro ∈ obPre.roLoads, ro.Valid envPre M₀ (OutputCellOf L M₀) := by
                                          cases hro_eq : obPre.roLoads with
                                          | nil => rw [hro_eq] at hpreRos_eq; simp at hpreRos_eq
                                          | cons r0 rs => cases rs with
                                            | cons _ _ => rw [hro_eq] at hpreRos_eq; simp at hpreRos_eq
                                            | nil =>
                                              rw [hro_eq] at hpreRos_eq
                                              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpreRos_eq
                                              intro ro hro; simp only [List.mem_singleton] at hro; subst hro
                                              have hpc_eq : ro.pc =
                                                  [.app1 .pnot (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12))),
                                                   .app1 .pnot tCacheHit] := by
                                                have h := congrArg (fun p : RoProj => p.2.2.2.2.2) hpreRos_eq
                                                dsimp only [projectRo] at h; exact h
                                              by_cases hrun : ¬ cacheHit ∧ btInBnd
                                              · rcases ro with ⟨site, addr, loadTy, dstW, vids, pc⟩
                                                simp only [projectRo, Prod.mk.injEq] at hpreRos_eq
                                                rcases hpreRos_eq with ⟨_, rfl, rfl, rfl, rfl, _⟩
                                                intro _
                                                let k := laneOff + sp_q * 4
                                                have hk : k < sz₀.MB := hbt_ltMB hrun.2
                                                obtain ⟨hld, hbd⟩ := F₀.hBtCell ⟨q, hq⟩ ⟨k, hk⟩
                                                dsimp only at hbd
                                                obtain ⟨hv0, hv32, _⟩ := hbt_val_ok hrun.2
                                                have hqStr : q * pU32 L 8 + k < 2 ^ 62 := by
                                                  have h1 : q * pU32 L 8 ≤ sz₀.B * pU32 L 8 := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
                                                  have := hSafe₀.2.2.2.2.2; omega
                                                have haddr : tBtAddr.eval envPre = some ((pBase L 32 + (q * pU32 L 8 + k) * 4 : ℕ) : ℤ) := by
                                                  unfold tBtAddr
                                                  have hq64 := eval_cvt_u32_u64 (env := envPre) (a := .var (.iter 10)) (va := q) (by have := hSafe₀.2.1; omega) rfl
                                                  have hs64 := eval_cvt_u32_u64 (env := envPre) (a := .var (.param 8 .w32)) (va := pU32 L 8) F₀.hbtStr_lt rfl
                                                  have hmul := eval_mulLo64_lt (va := q) (vb := pU32 L 8)
                                                    (by have := hSafe₀.2.1; omega) (by have := F₀.hbtStr_lt; omega) (by omega) hq64 hs64
                                                  have hk32 := eval_add32_lt (env := envPre) (bas := .s) (a := .var (.iter 18)) (b := .var (.iter 11))
                                                    (va := laneOff) (vb := sp_q * 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                                  have hk64 := eval_cvt_u32_u64 (va := k) (by have := hSafe₀.2.2.1; omega) hk32
                                                  have hidx := eval_add64_lt (bas := .s) (va := q * pU32 L 8) (vb := k)
                                                    (by omega) hmul hk64
                                                  have hsh := eval_shl64_lt (va := q * pU32 L 8 + k) (vb := 2) (by decide)
                                                    (by omega) hidx (b := .const 2) rfl
                                                  exact eval_add64_lt (bas := .s) (va := pBase L 32) (vb := (q * pU32 L 8 + k) * 4)
                                                    (by omega) rfl hsh
                                                refine ⟨pBase L 32 + (q * pU32 L 8 + k) * 4, haddr, fun idx vid hvid => ?_⟩
                                                cases idx with
                                                | zero =>
                                                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                                                  simp only [Nat.zero_mul, Nat.add_zero]
                                                  obtain ⟨v, hrd, _⟩ := hBtCells ⟨q, hq⟩ ⟨k, hk⟩
                                                  exact ⟨fun b wb hob => outputCellOf_disjoint_bt hSp hpre₀ F₀ ⟨q, hq⟩ ⟨k, hk⟩ hob,
                                                    fun base d lo hi => hNoStraddle _ base d lo hi,
                                                    ro_lane_u32_valid ⟨v, hrd⟩ hld hv0 hv32 (by simp [envPre, baseEnv, hrun, k])⟩
                                                | succ _ => simp at hvid
                                              · apply ro_valid_of_pc_false
                                                by_cases hch : cacheHit
                                                · refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
                                                  rw [eval_pnot hcacheHit_ev]; simp [hch]
                                                · have hge : nb ≤ laneOff + sp_q * 4 := by
                                                    dsimp only [btInBnd] at hrun; omega
                                                  refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_self) ?_
                                                  rw [eval_pnot hgeNb_ev]; simp [hge]
                                        -- Compute exact page sent into shfl 258
                                        have hshflSrc_ok : ∃ pgSrc : ℕ, pgSrc < 2 ^ 32 ∧
                                            tShflSrc258.eval envPre = some (pgSrc : ℤ) ∧
                                            ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ →
                                              pgSrc < sz'.NP := by
                                          by_cases hch : cacheHit
                                          · have hci_lt : ci < 32 := by omega
                                            obtain ⟨pg, hop, hpg32, hnp⟩ := hopt_lt hci_lt
                                            refine ⟨pg, hpg32, ?_, hnp⟩
                                            unfold tShflSrc258
                                            rw [eval_selp_true (by rw [hcacheHit_ev, if_pos hch])]
                                            simp [SymTerm.eval, envPre, baseEnv, hop]
                                          · have hch0 : tCacheHit.eval envPre = some 0 := by rw [hcacheHit_ev, if_neg hch]
                                            by_cases hbt : btInBnd
                                            · obtain ⟨hv0, hv32, hnp⟩ := hbt_val_ok hbt
                                              let z : ℤ := i₀.block_table ⟨q, hq⟩ ⟨laneOff + sp_q * 4, hbt_ltMB hbt⟩
                                              have hv0' : 0 ≤ z := hv0
                                              have hv32' : z < 2 ^ 32 := hv32
                                              refine ⟨z.toNat, by omega, ?_, hnp⟩
                                              unfold tShflSrc258 tRefillPage
                                              rw [eval_selp_false hch0]
                                              have hge0 : (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12))).eval envPre = some 0 := by
                                                rw [hgeNb_ev, if_neg (by dsimp only [btInBnd] at hbt; omega)]
                                              rw [eval_selp_false hge0]
                                              simp only [SymTerm.eval, envPre, baseEnv, hch, hbt, not_false_eq_true, and_self, ↓reduceDIte]
                                              exact congrArg some (Int.toNat_of_nonneg hv0).symm
                                            · refine ⟨0, by decide, ?_, fun sz' s' i' hpre' => ?_⟩
                                              · unfold tShflSrc258 tRefillPage
                                                rw [eval_selp_false hch0]
                                                have hge1 : (tGeU32 (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 18)) (.var (.iter 11))) (.var (.iter 12))).eval envPre = some 1 := by
                                                  rw [hgeNb_ev, if_pos (by dsimp only [btInBnd] at hbt; omega)]
                                                rw [eval_selp_true hge1]; rfl
                                              · have F' := extract_concrete_pre hL hSp hpre'
                                                exact np_pos_of_safe F'.hValid F'.hBS (hSafe sz' s' i' hpre')
                                        obtain ⟨pgSrc, hpgSrc32, hpgSrc_ev, hpgSrc_NP⟩ := hshflSrc_ok
                                        -- Safe bPre at phase φ₀
                                        have hsafePre0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
                                          (sp := fun _ _ => False) adList_all_b32 bPre henvPre_ok
                                          (fun _ h => (List.not_mem_nil h).elim) hdisj183In hadPre hbPre
                                          (fun op hop => tma_qw_op_valid hL hSp hpre₀ F₀ T₀ c envPre (hobPre_ops op hop))
                                          hrosPre
                                          (by rw [hobPre_shs]; intro _ h; cases h)
                                          (by rw [hobPre_lps]; intro _ h; cases h)
                                        have hsafePre := safeStmtExt_liftPhase (K := K) (φ₀ := φ₀) (ss := ss) (sp := sp)
                                          (shflList := [17, 42, 258]) (fun hlt => hss_mem φ₀ hlt (by omega)) hhazPre hsafePre0
                                        -- Safe gi258 (shfl.idx at site 258, φ₀ → φ₀ + 1)
                                        have hsafe258 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                            (fun φ rf => φ = φ₀ ∧ obPre.regs.Describes envPre rf)
                                            (.instr gi258)
                                            (fun φ rf => φ = φ₀ + 1 ∧ ∃ pg : ℕ, pg < 2 ^ 32 ∧
                                              (∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                              rPostIn.Describes (updEnv envPre (.iter 21) (some (pg : ℤ))) rf) := by
                                          refine .shfl
                                            (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjPre rf rf' hag hd⟩)
                                            (fun _ rf rf' hag ⟨hφ, pg, hpg32, hnp, hd⟩ =>
                                              ⟨hφ, pg, hpg32, hnp, FpTree.Describes.regInv hdisjPostIn rf rf' hag hd⟩)
                                            hgi258_gd hgi258_instr ?_ ?_ ?_
                                          · intro φ _ ⟨hφ, _⟩
                                            subst hφ
                                            refine ⟨hφ₀_ltK, ?_⟩
                                            have h2 : φ₀ = 2 + (φ₀ - 2) := by omega
                                            rw [h2, hss, hgi258_site]
                                          · intro φ th ⟨hφ, hd⟩
                                            subst hφ
                                            have hmask : (th.regs.get (⟨974⟩ : Reg B32)).bits? .w32 = some 4294967295 :=
                                              (hd B32 974 4294967295 (by rw [hpre974_eq]; rfl)).1
                                            have hsrc := hd B32 1033 (pgSrc : ℤ) (by rw [hpre1033_eq]; exact hpgSrc_ev)
                                            refine ⟨mask_all_ones_bits th hmask, ?_⟩
                                            have h2 : φ₀ = 2 + (φ₀ - 2) := by omega
                                            rw [h2, hsp258]
                                            exact ⟨pgSrc, hpgSrc32, hsrc.1, hsrc.2, hpgSrc_NP⟩
                                          · intro φ rf rf' ⟨hφ, hd⟩ hag hpred
                                            subst hφ
                                            have h2 : φ₀ = 2 + (φ₀ - 2) := by omega
                                            rw [h2, hsp258] at hpred
                                            obtain ⟨pg, hpg32, hbits, hfits, hnp⟩ := hpred
                                            refine ⟨rfl, pg, hpg32, hnp, ?_⟩
                                            -- Transfer `obPre.regs.Describes` across `.iter 21` and apply `fpTree_describes_after_shfl`
                                            have hd_upd : obPre.regs.Describes (updEnv envPre (.iter 21) (some (pg : ℤ))) rf :=
                                              fpTree_describes_upd_of_noVar hd hnoVar21
                                            have hag' : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ [(B32, 723), (.pred, 2)] → rf'.get r = rf.get r := by
                                              intro τ r hnot
                                              apply hag τ r
                                              rw [hgi258_instr]
                                              simpa [Instr.dsts] using hnot
                                            have hreads21 : Reads (updEnv envPre (.iter 21) (some (pg : ℤ))) B32 (.var (.iter 21)) (rf'.get (⟨723⟩ : Reg B32)) :=
                                              reads_var_of_regHas (by simp [updEnv]) ⟨hbits, hfits⟩
                                            exact fpTree_describes_after_shfl hd_upd hag' hreads21
                                        -- Safe bPost at phase φ₀ + 1 via existsPre over pg
                                        have hsafePost_step : ∀ (pg : ℕ),
                                            SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                              (fun φ rf => φ = φ₀ + 1 ∧ pg < 2 ^ 32 ∧
                                                (∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                                rPostIn.Describes (updEnv envPre (.iter 21) (some (pg : ℤ))) rf)
                                              bPost
                                              (fun φ rf =>
                                                (c183.holds rf = true → TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid φ rf) ∧
                                                (c183.holds rf = false → K ≤ φ)) := by
                                          intro pg
                                          by_cases hpg_ok : pg < 2 ^ 32 ∧
                                              ∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP
                                          · obtain ⟨hpg32, hpgNP⟩ := hpg_ok
                                            let envPost := updEnv envPre (.iter 21) (some (pg : ℤ))
                                            have henvPost_ok : FpEnvOk (L.cta c.val) tid.val envPost := henvPre_ok.updIter 21 (some (pg : ℤ))
                                            have hq'_lt32 : q' < 2 ^ 32 := by rw [hq'_eq]; split_ifs <;> (have := hSafe₀.2.1; omega)
                                            have hq'1_lt32 : q' + 1 < 2 ^ 32 := by rw [hq'_eq]; split_ifs <;> (have := hSafe₀.2.1; omega)
                                            have hend_q_lt32 : end_q < 2 ^ 32 := by have := hSafe₀.2.1; omega
                                            have hsp'4_lt32 : sp' * 4 < 2 ^ 32 := by have := hSafe₀.2.2.1; omega
                                            have hend_sp4_lt32 : end_sp * 4 < 2 ^ 32 := by have := hSafe₀.2.2.1; omega
                                            have hpNxtEnd_ev : (tPairEq (.var (.iter 13)) (.var (.iter 14)) (.var (.iter 3)) (.var (.iter 19))).eval envPost =
                                                some (if q' = end_q ∧ sp' * 4 = end_sp * 4 then 1 else 0) :=
                                              eval_tPairEq hq'_lt32 hsp'4_lt32 hend_q_lt32 hend_sp4_lt32 rfl rfl rfl rfl
                                            have hpNxtEnd_ev' : (tPairEq (.var (.iter 13)) (.var (.iter 14)) (.var (.iter 3)) (.var (.iter 19))).eval envPost =
                                                some (if nxtEnd then 1 else 0) := by
                                              rw [hpNxtEnd_ev]; by_cases h : nxtEnd <;> simp [nxtEnd, h] <;> omega
                                            have hcStay1_ev : (tLtU32 (tAdd4 (.var (.iter 14))) (.var (.iter 15))).eval envPost =
                                                some (if stay1 then 1 else 0) := by
                                              have h4 := eval_add32_lt (env := envPost) (bas := .s) (a := .var (.iter 14)) (b := .const 4)
                                                (va := sp' * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                              unfold tAdd4
                                              exact eval_tLtU32 h4 (b := .var (.iter 15)) rfl
                                            have hnq1_ev : (tAdd1 (.var (.iter 13))).eval envPost = some ((q' + 1 : ℕ) : ℤ) :=
                                              eval_add32_lt (bas := .s) (va := q') (vb := 1) hq'1_lt32 rfl (b := .const 1) rfl
                                            have hcDone1_ev : (tDoneAdv (tAdd1 (.var (.iter 13))) (.var (.iter 3)) (.var (.iter 19))).eval envPost =
                                                some (if done1 then 1 else 0) :=
                                              eval_tDoneAdv hq'1_lt32 hend_q_lt32 hend_sp4_lt32 hnq1_ev rfl rfl
                                            -- Discharge obPost.roLoads (site 317: context_lens[q' + 1])
                                            have hrosPost : ∀ ro ∈ obPost.roLoads, ro.Valid envPost M₀ (OutputCellOf L M₀) := by
                                              cases hro_eq : obPost.roLoads with
                                              | nil => rw [hro_eq] at hpostRos_eq; simp at hpostRos_eq
                                              | cons r0 rs => cases rs with
                                                | cons _ _ => rw [hro_eq] at hpostRos_eq; simp at hpostRos_eq
                                                | nil =>
                                                  rw [hro_eq] at hpostRos_eq
                                                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpostRos_eq
                                                  intro ro hro; simp only [List.mem_singleton] at hro; subst hro
                                                  have hpc_eq := congrArg (fun p : RoProj => p.2.2.2.2.2) hpostRos_eq
                                                  dsimp only [projectRo] at hpc_eq
                                                  by_cases hrun : ¬ nxtEnd ∧ ¬ stay1 ∧ ¬ done1
                                                  · have hsite_eq : ro.site = 317 := congrArg Prod.fst hpostRos_eq
                                                    exact ro_valid_ctx_of_lt hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells
                                                      (by rw [hpostRos_eq, hsite_eq, hpc_eq]) rfl (hq'1_ltB hrun.1 hrun.2.1 hrun.2.2) hnq1_ev
                                                      (by simp [envPost, updEnv, envPre, baseEnv, hrun])
                                                  · apply ro_valid_of_pc_false
                                                    by_cases hne : nxtEnd
                                                    · refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
                                                      rw [eval_pnot hpNxtEnd_ev']; simp [hne]
                                                    · by_cases hs1 : stay1
                                                      · refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
                                                        rw [eval_pnot hcStay1_ev]; simp [hs1]
                                                      · have hd1 : done1 := by by_contra h; exact hrun ⟨hne, hs1, h⟩
                                                        refine pcHolds_not_of_mem_zero (by rw [hpc_eq]; exact List.mem_cons_self) ?_
                                                        rw [eval_pnot hcDone1_ev]; simp [hd1]
                                            have hsafePost0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
                                              (sp := fun _ _ => False) adList_all_b32 bPost henvPost_ok
                                              (fun _ h => (List.not_mem_nil h).elim) hdisjPostIn hadPost hbPost
                                              (fun op hop => tma_kv_op_valid hL hSp T₀ c envPost hpg32 (by simp [envPost, updEnv]) hpgNP (hobPost_ops op hop))
                                              hrosPost
                                              (by rw [hobPost_shs]; intro _ h; cases h)
                                              (by rw [hobPost_lps]; intro _ h; cases h)
                                            have hsafePost := safeStmtExt_liftPhase (K := K) (φ₀ := φ₀ + 1) (ss := ss) (sp := sp)
                                              (shflList := [17, 42, 258]) (fun hlt => hss_mem (φ₀ + 1) hlt (by omega)) hhazPost hsafePost0
                                            refine .conseq
                                              (fun _ rf rf' hag ⟨hφ, h1, h2, hd⟩ => ⟨hφ, h1, h2, FpTree.Describes.regInv hdisjPostIn rf rf' hag hd⟩)
                                              hPostRegInv (fun _ _ ⟨hφ, _, _, hd⟩ => ⟨hφ, rfl, pcHolds_nil envPost, hd⟩) hsafePost ?_
                                            intro φ rf ⟨hφ, hpost⟩
                                            subst hφ
                                            simp only [hobPost_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                                            obtain ⟨_, _, hdesc⟩ := hpost
                                            have hp73_ev : (obPost.regs.get .pred 73).eval envPost =
                                                some (if ¬ nxtEnd then 1 else 0) := by
                                              rw [hp_p73]
                                              have hsel : (SymTerm.app3 .selp
                                                  (tPairEq (.var (.iter 13)) (.var (.iter 14)) (.var (.iter 3)) (.var (.iter 19)))
                                                  (.const 1) (.const 0)).eval envPost = some (if nxtEnd then 1 else 0) := by
                                                by_cases h : nxtEnd
                                                · rw [eval_selp_true (by rw [hpNxtEnd_ev', if_pos h])]; simp [SymTerm.eval, h]
                                                · rw [eval_selp_false (by rw [hpNxtEnd_ev', if_neg h])]; simp [SymTerm.eval, h]
                                              exact eval_pnot hsel
                                            have hc183_val : c183.holds rf = decide (¬ nxtEnd) := by
                                              have hg := guard_holds_of_describes (idx := 73) (neg := false)
                                                (b := decide (¬ nxtEnd)) hdesc
                                                (by rw [hp73_ev]; split_ifs <;> simp_all)
                                              rw [hc183_eq, hg]; simp
                                            constructor
                                            · intro htrue
                                              rw [hc183_val] at htrue
                                              have hne : ¬ nxtEnd := of_decide_eq_true htrue
                                              obtain ⟨hq', hsp', hnb'_eq⟩ := hnxt_ok hne
                                              have hlin_lt' : linIdx i₀ q' sp' < linIdx i₀ end_q end_sp := by
                                                have h1 := linIdx_eq_iff_pair_eq i₀ (Or.inl ⟨hq', hsp'⟩)
                                                  (by by_cases he : end_q < sz₀.B
                                                      · exact Or.inl ⟨he, hend_sp_lt' he⟩
                                                      · exact Or.inr ⟨by omega, hend_q_B' (by omega)⟩)
                                                have : linIdx i₀ q' sp' ≠ linIdx i₀ end_q end_sp := fun heq => hne (h1.mp heq)
                                                omega
                                              have hstay1_iff : stay1 ↔ sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ := by
                                                have hiff := splits_step_iff (i₀.context_lens ⟨q', hq'⟩ ⟨0, by rw [F₀.hNn]; decide⟩) sp'
                                                rw [← splits_eq_of_nn1 i₀ F₀.hNn ⟨q', hq'⟩] at hiff
                                                dsimp only [stay1]; rw [hnb'_eq]; simpa [Nat.add_mul] using hiff
                                              let q'' := if sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ then q' else q' + 1
                                              let sp'' := if sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩ then sp' + 1 else 0
                                              have hlin_q'' : linIdx i₀ q'' sp'' = linIdx i₀ q' sp' + 1 := linIdx_step_eq i₀ hq' hsp'
                                              have hpNxtEnd0 : (tPairEq (.var (.iter 13)) (.var (.iter 14)) (.var (.iter 3)) (.var (.iter 19))).eval envPost = some 0 := by
                                                rw [hpNxtEnd_ev', if_neg hne]
                                              have hq''_ev : (obPost.regs.get B32 1034).eval envPost = some (q'' : ℤ) := by
                                                rw [hp_1034, eval_selp_false hpNxtEnd0]
                                                by_cases hs1 : stay1
                                                · rw [eval_selp_true (by rw [hcStay1_ev, if_pos hs1])]
                                                  simp [SymTerm.eval, q'', hstay1_iff.mp hs1, envPost, updEnv, envPre, baseEnv]
                                                · rw [eval_selp_false (by rw [hcStay1_ev, if_neg hs1]), hnq1_ev]
                                                  simp [q'', show ¬ (sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩) from fun h => hs1 (hstay1_iff.mpr h)]
                                              have hsp''_ev : (obPost.regs.get B32 1035).eval envPost = some ((sp'' * 4 : ℕ) : ℤ) := by
                                                rw [hp_1035, eval_selp_false hpNxtEnd0]
                                                by_cases hs1 : stay1
                                                · rw [eval_selp_true (by rw [hcStay1_ev, if_pos hs1])]
                                                  have h4 := eval_add32_lt (env := envPost) (bas := .s) (a := .var (.iter 14)) (b := .const 4)
                                                    (va := sp' * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                                  unfold tAdd4; rw [h4]; simp only [sp'', hstay1_iff.mp hs1, ↓reduceIte]; congr 2; omega
                                                · rw [eval_selp_false (by rw [hcStay1_ev, if_neg hs1])]
                                                  simp [SymTerm.eval, sp'', show ¬ (sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩) from fun h => hs1 (hstay1_iff.mpr h)]
                                              -- Compute postNb (nb'') and its invariant
                                              have hnb''_ex : ∃ nb'' : ℕ, nb'' < 2 ^ 32 ∧
                                                  (obPost.regs.get B32 1036).eval envPost = some (nb'' : ℤ) ∧
                                                  (¬ (q'' = end_q ∧ sp'' = end_sp) →
                                                    ∃ hq'' : q'' < sz₀.B, sp'' < i₀.toPagedMqaLogitsIn.splits 256 ⟨q'', hq''⟩ ∧
                                                      nb'' = (i₀.context_lens ⟨q'', hq''⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64) := by
                                                by_cases hs1 : stay1
                                                · have hs1' := hstay1_iff.mp hs1
                                                  refine ⟨nb', hnb'_lt, ?_, fun _ => ⟨by simpa [q'', hs1'] using hq', by simp only [q'', sp'', hs1', ↓reduceIte], by simp [q'', hs1', hnb'_eq]⟩⟩
                                                  rw [hp_1036, eval_selp_false hpNxtEnd0, eval_selp_true (by rw [hcStay1_ev, if_pos hs1])]; rfl
                                                · have hs1n : ¬ (sp' + 1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q', hq'⟩) := fun h => hs1 (hstay1_iff.mpr h)
                                                  by_cases hd1 : done1
                                                  · refine ⟨nb', hnb'_lt, ?_, fun hne'' => ?_⟩
                                                    · rw [hp_1036, eval_selp_false hpNxtEnd0, eval_selp_false (by rw [hcStay1_ev, if_neg hs1]),
                                                        eval_selp_true (by rw [hcDone1_ev, if_pos hd1])]; rfl
                                                    · exfalso
                                                      have hq''_eq : q'' = q' + 1 := by simp [q'', hs1n]
                                                      have hsp''_eq : sp'' = 0 := by simp [sp'', hs1n]
                                                      have hlin_le'' : linIdx i₀ (q' + 1) 0 ≤ linIdx i₀ end_q end_sp := by
                                                        rw [← hq''_eq, ← hsp''_eq, hlin_q'']; omega
                                                      have hq1_le_end : q' + 1 ≤ end_q := by
                                                        by_contra hgt
                                                        by_cases he : end_q < sz₀.B
                                                        · have := linIdx_lt_of_lt_fst (sp₂ := 0) i₀ he (hend_sp_lt' he) (by omega : end_q < q' + 1); omega
                                                        · have := hend_q_B' (by omega); omega
                                                      rcases hd1 with ⟨hge1, hne1 | hz1⟩
                                                      · exact hne1 (by omega)
                                                      · exact hne'' ⟨by omega, by omega⟩
                                                  · have hq'1 : q' + 1 < sz₀.B := hq'1_ltB hne hs1 hd1
                                                    let c1 : ℕ := i₀.context_lens ⟨q' + 1, hq'1⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                                                    let nb1 : ℕ := (c1 + 63) / 64
                                                    have hc1_le : c1 ≤ sz₀.L := by
                                                      have h := (F₀.hValid.2 ⟨q' + 1, hq'1⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                                                      simpa [Spec.trigger] using h
                                                    refine ⟨nb1, by have := hSafe₀.2.2.1; omega, ?_, fun _ => ?_⟩
                                                    · rw [hp_1036, eval_selp_false hpNxtEnd0, eval_selp_false (by rw [hcStay1_ev, if_neg hs1]),
                                                        eval_selp_false (by rw [hcDone1_ev, if_neg hd1])]
                                                      unfold tCeilDiv64
                                                      have hi22 : (SymTerm.var (.iter 22)).eval envPost = some (c1 : ℤ) := by
                                                        simp [SymTerm.eval, envPost, updEnv, envPre, baseEnv, hne, hs1, hd1, c1]
                                                      have hadd := eval_add32_lt (bas := .s) (va := c1) (vb := 63) (by have := hSafe₀.2.2.1; omega) hi22 (b := .const 63) rfl
                                                      exact eval_shr_u32 (va := c1 + 63) (vb := 6) (by have := hSafe₀.2.2.1; omega) (by decide) hadd (b := .const 6) rfl
                                                    · have hsp0_lt : 0 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q' + 1, hq'1⟩ := by
                                                        rw [splits_eq_of_nn1 i₀ F₀.hNn ⟨q' + 1, hq'1⟩]
                                                        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
                                                      exact ⟨by simpa [q'', hs1n] using hq'1, by simpa [q'', sp'', hs1n] using hsp0_lt,
                                                        by simp only [q'', hs1n, ↓reduceIte]; rfl⟩
                                              obtain ⟨nb'', hnb''_lt, hnb''_ev, hnb''_ok⟩ := hnb''_ex
                                              -- Compute postCi (ci' ≤ 32) and cached page r1033 (ValidPage)
                                              have hcacheHit_post : tCacheHit.eval envPost = some (if cacheHit then 1 else 0) := by
                                                have h1 := symTerm_eval_upd_of_noVar (env := envPre) (k := 21) (val := some (pg : ℤ)) (t := tCacheHit) rfl
                                                rw [h1]; exact hcacheHit_ev
                                              let ci' : ℕ := (if cacheHit then ci else 0) + 1
                                              have hci'_le : ci' ≤ 32 := by
                                                dsimp only [ci']; split_ifs with hch
                                                · have : ci ≠ 32 := hch.2; omega
                                                · decide
                                              have hci'_ev : (obPost.regs.get B32 1032).eval envPost = some (ci' : ℤ) := by
                                                rw [hp_1032]; unfold tAdd1
                                                have hsel : (SymTerm.app3 .selp tCacheHit (.var (.iter 16)) (.const 0)).eval envPost =
                                                    some ((if cacheHit then ci else 0 : ℕ) : ℤ) := by
                                                  by_cases hch : cacheHit
                                                  · rw [eval_selp_true (by rw [hcacheHit_post, if_pos hch])]; simp [SymTerm.eval, hch, envPost, updEnv, envPre, baseEnv]
                                                  · rw [eval_selp_false (by rw [hcacheHit_post, if_neg hch])]; simp [SymTerm.eval, hch]
                                                exact eval_add32_lt (bas := .s) (vb := 1) (by omega) hsel (b := .const 1) rfl
                                              have hr1033_ev : (obPost.regs.get B32 1033).eval envPost = some (pgSrc : ℤ) := by
                                                rw [hp_1033]
                                                have h1 := symTerm_eval_upd_of_noVar (env := envPre) (k := 21) (val := some (pg : ℤ)) (t := tShflSrc258) rfl
                                                rw [h1]; exact hpgSrc_ev
                                              have hr1033_vp : ValidPage L M₀ (rf.get (⟨1033⟩ : Reg B32)) := by
                                                have hr := regHas_of_describes hdesc hr1033_ev
                                                exact ⟨pgSrc, hpgSrc32, hr.1, hr.2, hpgSrc_NP⟩
                                              exact ⟨q', sp', q'', sp'', nb'', ci', hq', hsp',
                                                by change linIdx i₀ start_q start_sp ≤ linIdx i₀ q' sp'; omega, hlin_lt',
                                                by change 2 + (linIdx i₀ q sp_q - linIdx i₀ start_q start_sp) + 1 =
                                                     2 + (linIdx i₀ q' sp' - linIdx i₀ start_q start_sp)
                                                   rw [hlin_nxt, Nat.succ_sub hlin_le, Nat.add_assoc],
                                                rfl, rfl, hnb''_lt, hnb''_ok, hci'_le,
                                                fun _ => hr1033_vp,
                                                regHas_of_describes hdesc (by rw [hp_1011]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_1007]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_1013]; change envPost (.iter 15) = _; simp [envPost, updEnv, envPre, baseEnv, hnb'_eq]),
                                                regHas_of_describes hdesc hq''_ev,
                                                regHas_of_describes hdesc hsp''_ev,
                                                regHas_of_describes hdesc hnb''_ev,
                                                regHas_of_describes hdesc hci'_ev,
                                                regHas_of_describes hdesc (by rw [hp_701]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_789]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_790]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_669]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_5]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_8]; exact eval_cvt_u32_u64 F₀.hbtStr_lt rfl),
                                                regHas_of_describes hdesc (by rw [hp_9]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_10]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_11]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_12]; rfl),
                                                regHas_of_describes hdesc (by rw [hp_13]; rfl)⟩
                                            · intro hfalse
                                              rw [hc183_val] at hfalse
                                              have hend : nxtEnd := by
                                                by_contra hne; simp [hne] at hfalse
                                              have hlin_eq : linIdx i₀ q' sp' = linIdx i₀ end_q end_sp := by
                                                rw [hend.1, hend.2]
                                              change 2 + (linIdx i₀ end_q end_sp - linIdx i₀ start_q start_sp) ≤ φ₀ + 1
                                              dsimp only [φ₀]; omega
                                          · exact .conseq
                                              (fun _ _ _ _ ⟨_, h1, h2, _⟩ => (hpg_ok ⟨h1, h2⟩).elim)
                                              hPostRegInv (fun _ _ ⟨_, h1, h2, _⟩ => (hpg_ok ⟨h1, h2⟩).elim)
                                              (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) bPost) (fun _ _ h => h.elim)
                                        have hsafePostAll : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                            (fun φ rf => φ = φ₀ + 1 ∧ ∃ pg : ℕ, pg < 2 ^ 32 ∧
                                              (∀ sz' s' i', (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') params binding L).pre s' i' M₀ → pg < sz'.NP) ∧
                                              rPostIn.Describes (updEnv envPre (.iter 21) (some (pg : ℤ))) rf)
                                            bPost
                                            (fun φ rf =>
                                              (c183.holds rf = true → TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid φ rf) ∧
                                              (c183.holds rf = false → K ≤ φ)) :=
                                          .conseq
                                            (fun _ rf rf' hag ⟨hφ, pg, h1, h2, hd⟩ => ⟨hφ, pg, h1, h2, FpTree.Describes.regInv hdisjPostIn rf rf' hag hd⟩)
                                            hPostRegInv (fun _ _ ⟨hφ, pg, h1, h2, hd⟩ => ⟨pg, hφ, h1, h2, hd⟩)
                                            (.existsPre hsafePost_step) (fun _ _ ⟨_, h⟩ => h)
                                        -- Glue bPre, gi258, bPost into b183 via safeStmtExt_splitAt
                                        have hPreConseq : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                            PreSt bPre (fun φ rf => φ = φ₀ ∧ obPre.regs.Describes envPre rf) := by
                                          refine .conseq hPreStRegInv
                                            (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjPre rf rf' hag hd⟩)
                                            ?_ hsafePre (fun φ rf ⟨hφ, hpost⟩ => by
                                              simp only [hobPre_ex, Bool.false_eq_true, ↓reduceIte] at hpost; exact ⟨hφ, hpost.2.2⟩)
                                          intro φ rf ⟨_, _, _, _, hφ, _, _, _, _, _, hvp, hci32,
                                            h1011, h1007, h1013, h1034, h1035, h1036, h1032, h701,
                                            h789, h790, h669, h5, h8, h9, h10, h11, h12, h13⟩
                                          refine ⟨hφ, rfl, pcHolds_nil envPre, ?_⟩
                                          have hr1033 : Reads envPre B32 (.var (.iter 17)) (rf.get (⟨1033⟩ : Reg B32)) := by
                                            by_cases hci_lt : ci < 32
                                            · obtain ⟨pg, hop, _, hrg, _⟩ := hvp hci_lt
                                              exact reads_var_of_regHas (by simp [envPre, baseEnv, hop]) hrg
                                            · have heq32 : ci = 32 := by omega
                                              have hnone := hci32 heq32
                                              intro z hz
                                              simp [SymTerm.eval, envPre, baseEnv, hnone] at hz
                                          unfold r183In
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h13)
                                          apply fpTree_describes_set_same _ (reads_const_of_regHas h12)
                                          apply fpTree_describes_set_same _ (reads_const_of_regHas h11)
                                          apply fpTree_describes_set_same _ (reads_const_of_regHas h10)
                                          apply fpTree_describes_set_same _ (reads_const_of_regHas h9)
                                          apply fpTree_describes_set_same _ (reads_of_eval_eq (eval_cvt_u32_u64 F₀.hbtStr_lt rfl) h8)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h5)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h669)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h790)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h789)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h701)
                                          apply fpTree_describes_set_same _ hr1033
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1032)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1036)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1035)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1034)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1013)
                                          apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1007)
                                          apply fpTree_describes_set_same (FpTree.Describes.empty _ _) (reads_var_of_regHas rfl h1011)
                                        exact safeStmtExt_splitAt hsp258_eq hPreConseq hsafe258 hsafePostAll
                                      · exact .conseq hPreStRegInv hPostRegInv
                                          (fun _ _ ⟨hq, hsp, hle, hlt, _, hq', hsp', hnb', hnxt, hci, hvp, hci32, _⟩ =>
                                            (hfeas ⟨hq, hsp, hle, hlt, hq', hsp', hnb', hnxt, hci,
                                              fun hc => by obtain ⟨pg, hop, hpg32, _, hnp⟩ := hvp hc; exact ⟨pg, hop, hpg32, hnp⟩,
                                              hci32⟩).elim)
                                          (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) b183) (fun _ _ h => h.elim)
                                    -- Assemble `doWhile b183 c183`
                                    have hsafeLoop183 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                        (TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid) (.doWhile b183 c183) (fun φ _ => K ≤ φ) := by
                                      refine .doWhile
                                        (I' := fun φ rf => (c183.holds rf = true → TmaLoopInv L M₀ sz₀ i₀ F₀.hNn sm tid φ rf) ∧
                                          (c183.holds rf = false → K ≤ φ))
                                        tmaLoopInv_regInv tmaLoopInv_regInv
                                        (fun φ rf rf' hag ⟨ht, hf⟩ => by
                                          have hge : c183.holds rf' = c183.holds rf := by
                                            rw [hc183_eq]; simp [Guard.holds, hag .pred ⟨73⟩ (by decide)]
                                          dsimp only; rw [hge]; exact ⟨fun h => tmaLoopInv_regInv φ rf rf' hag (ht h), hf⟩)
                                        (fun _ _ _ _ h => h) (fun _ _ h => h) ?_ (fun _ _ h ht => h.1 ht) (fun _ _ h hf => h.2 hf)
                                      refine .conseq tmaLoopInv_regInv
                                        (fun φ rf rf' hag ⟨ht, hf⟩ => by
                                          have hge : c183.holds rf' = c183.holds rf := by
                                            rw [hc183_eq]; simp [Guard.holds, hag .pred ⟨73⟩ (by decide)]
                                          rw [hge]; exact ⟨fun h => tmaLoopInv_regInv φ rf rf' hag (ht h), hf⟩)
                                        ?_ (.existsPre hB183_step) (fun _ _ ⟨_, h⟩ => h)
                                      intro φ rf ⟨q, sp_q, q', sp', nb', ci, hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt, hci, hvp,
                                        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
                                      by_cases hlt32 : ci < 32
                                      · obtain ⟨pg, hpg32, hbits, hfits, hnp⟩ := hvp hlt32
                                        exact ⟨(q, sp_q, q', sp', nb', ci, some pg), hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt,
                                          hci, fun _ => ⟨pg, rfl, hpg32, ⟨hbits, hfits⟩, hnp⟩, fun h32 => by omega,
                                          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
                                      · exact ⟨(q, sp_q, q', sp', nb', ci, none), hq, hsp, hle, hlt, hφ, hq', hsp', hnb', hnxt,
                                          hci, fun hc => absurd hc hlt32, fun _ => rfl,
                                          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
                                    -- Step 3: Safe s111, sTmaMid, ite c74b, s169 at phase 2
                                    have hsafe111_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
                                      (sp := fun _ _ => False) adList_all_b32 s111 henvT0_ok
                                      (fun _ h => (List.not_mem_nil h).elim) hdisjTmaIn had111 h111
                                      (by rw [ho111_ops]; intro _ h; cases h) (by rw [ho111_ros]; intro _ h; cases h)
                                      (by rw [ho111_shs]; intro _ h; cases h) (by rw [ho111_lps]; intro _ h; cases h)
                                    have hsafe111 := safeStmtExt_liftPhase (K := K) (φ₀ := 2) (ss := ss) (sp := sp)
                                      (shflList := [17, 42, 258]) (fun hlt => hss_mem 2 hlt (le_refl _)) hhaz111 hsafe111_0
                                    -- Evaluate sTmaMid terms under envT0
                                    have hpEmpty0_ev : (tPairEq (.var (.iter 1)) (.var (.iter 31)) (.var (.iter 3)) (.var (.iter 33))).eval envT0 =
                                        some (if empty0 then 1 else 0) := by
                                      have h : (tPairEq (.var (.iter 1)) (.var (.iter 31)) (.var (.iter 3)) (.var (.iter 33))).eval envT0 =
                                          some (if start_q = end_q ∧ start_sp * 4 = end_sp * 4 then 1 else 0) :=
                                        eval_tPairEq (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega)
                                          (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.2.1; omega) rfl rfl rfl rfl
                                      rw [h]; by_cases he : empty0 <;> simp [empty0, he] <;> omega
                                    have hcStay0_ev : (tLtU32 (tAdd4 (.var (.iter 31))) (.var (.iter 32))).eval envT0 =
                                        some (if stay0 then 1 else 0) := by
                                      have h4 := eval_add32_lt (env := envT0) (bas := .s) (a := .var (.iter 31)) (b := .const 4)
                                        (va := start_sp * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                      unfold tAdd4
                                      rw [eval_tLtU32 h4 (b := .var (.iter 32)) rfl]
                                      have hiff : start_sp * 4 + 4 < start_nb ↔ stay0 := by
                                        simpa [stay0, start_nb, start_c, splits_eq_of_nn1 i₀ F₀.hNn ⟨start_q, hsq⟩, Nat.add_mul] using
                                          splits_step_iff start_c start_sp
                                      by_cases hs : stay0 <;> simp [hiff, hs]
                                    have hnq0_ev : (tAdd1 (.var (.iter 1))).eval envT0 = some ((start_q + 1 : ℕ) : ℤ) :=
                                      eval_add32_lt (bas := .s) (va := start_q) (vb := 1) (by have := hSafe₀.2.1; omega) rfl (b := .const 1) rfl
                                    have hcLt0_ev : (tLtU32 (tAdd1 (.var (.iter 1))) (.var (.iter 3))).eval envT0 =
                                        some (if start_q + 1 < end_q then 1 else 0) :=
                                      eval_tLtU32 hnq0_ev rfl
                                    have hcDone0_ev : (SymTerm.app2 (.pbin .or) (tNe32 (tAdd1 (.var (.iter 1))) (.var (.iter 3)))
                                        (tEq32 (.var (.iter 33)) (.const 0))).eval envT0 =
                                        some (if start_q + 1 ≠ end_q ∨ end_sp * 4 = 0 then 1 else 0) :=
                                      eval_por (eval_tNe32 (by have := hSafe₀.2.1; omega) (by have := hSafe₀.2.1; omega) hnq0_ev rfl)
                                        (eval_tEq32 (by have := hSafe₀.2.2.1; omega) (by decide) rfl (b := .const 0) rfl)
                                    -- Discharge oMid.roLoads (2 entries at site 139)
                                    have hrosMid : ∀ ro ∈ oMid.roLoads, ro.Valid envT0 M₀ (OutputCellOf L M₀) := by
                                      cases hro_eq : oMid.roLoads with
                                      | nil => rw [hro_eq] at hmidRos_eq; simp at hmidRos_eq
                                      | cons r0 rs1 => cases rs1 with
                                        | nil => rw [hro_eq] at hmidRos_eq; simp at hmidRos_eq
                                        | cons r1 rs2 => cases rs2 with
                                          | cons _ _ => rw [hro_eq] at hmidRos_eq; simp at hmidRos_eq
                                          | nil =>
                                            rw [hro_eq] at hmidRos_eq
                                            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmidRos_eq
                                            rcases hmidRos_eq with ⟨hr0_eq, hr1_eq⟩
                                            intro ro hro
                                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
                                            rcases hro with rfl | rfl
                                            · have hpc0 := congrArg (fun p : RoProj => p.2.2.2.2.2) hr0_eq
                                              dsimp only [projectRo] at hpc0
                                              by_cases hrun : ¬ empty0 ∧ ¬ stay0 ∧ start_q + 1 < end_q
                                              · have hneed : needNext0 := ⟨hrun.1, hrun.2.1, Or.inl hrun.2.2⟩
                                                have hs0 : ro.site = 139 := congrArg Prod.fst hr0_eq
                                                exact ro_valid_ctx_of_lt hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells
                                                  (by rw [hr0_eq, hs0, hpc0]) rfl (hnxt0_ltB hneed) hnq0_ev
                                                  (by simp [envT0, baseEnv, hneed])
                                              · apply ro_valid_of_pc_false
                                                by_cases he : empty0
                                                · refine pcHolds_not_of_mem_zero (by rw [hpc0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
                                                  rw [eval_pnot hpEmpty0_ev]; simp [he]
                                                · by_cases hs : stay0
                                                  · refine pcHolds_not_of_mem_zero (by rw [hpc0]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
                                                    rw [eval_pnot hcStay0_ev]; simp [hs]
                                                  · have hnl : ¬ (start_q + 1 < end_q) := fun h => hrun ⟨he, hs, h⟩
                                                    refine pcHolds_not_of_mem_zero (by rw [hpc0]; exact List.mem_cons_self) ?_
                                                    rw [hcLt0_ev]; simp [hnl]
                                            · have hpc1 := congrArg (fun p : RoProj => p.2.2.2.2.2) hr1_eq
                                              dsimp only [projectRo] at hpc1
                                              by_cases hrun : ¬ empty0 ∧ ¬ stay0 ∧ ¬ (start_q + 1 < end_q) ∧ start_q + 1 = end_q ∧ end_sp ≠ 0
                                              · have hneed : needNext0 := ⟨hrun.1, hrun.2.1, Or.inr ⟨hrun.2.2.2.1, hrun.2.2.2.2⟩⟩
                                                have hs1 : ro.site = 139 := congrArg Prod.fst hr1_eq
                                                exact ro_valid_ctx_of_lt hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells
                                                  (by rw [hr1_eq, hs1, hpc1]) rfl (hnxt0_ltB hneed) hnq0_ev
                                                  (by simp [envT0, baseEnv, hneed])
                                              · apply ro_valid_of_pc_false
                                                by_cases he : empty0
                                                · refine pcHolds_not_of_mem_zero (by rw [hpc1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
                                                  rw [eval_pnot hpEmpty0_ev]; simp [he]
                                                · by_cases hs : stay0
                                                  · refine pcHolds_not_of_mem_zero (by rw [hpc1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
                                                    rw [eval_pnot hcStay0_ev]; simp [hs]
                                                  · by_cases hlt : start_q + 1 < end_q
                                                    · refine pcHolds_not_of_mem_zero (by rw [hpc1]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
                                                      rw [eval_pnot hcLt0_ev]; simp [hlt]
                                                    · have hd0 : start_q + 1 ≠ end_q ∨ end_sp * 4 = 0 := by
                                                        by_cases h1 : start_q + 1 = end_q
                                                        · right; have : end_sp = 0 := by by_contra hne0; exact hrun ⟨he, hs, hlt, h1, hne0⟩
                                                          omega
                                                        · exact Or.inl h1
                                                      refine pcHolds_not_of_mem_zero (by rw [hpc1]; exact List.mem_cons_self) ?_
                                                      rw [eval_pnot hcDone0_ev]; simp; omega
                                    have hsafeMid_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
                                      (sp := fun _ _ => False) adList_all_b32 sTmaMid henvT0_ok
                                      (fun _ h => (List.not_mem_nil h).elim) hdisj111 hadMid hMid
                                      (fun op hop => tma_qw_op_valid hL hSp hpre₀ F₀ T₀ c envT0 (hoMid_ops op hop))
                                      hrosMid
                                      (by rw [hoMid_shs]; intro _ h; cases h)
                                      (by rw [hoMid_lps]; intro _ h; cases h)
                                    have hsafeMid := safeStmtExt_liftPhase (K := K) (φ₀ := 2) (ss := ss) (sp := sp)
                                      (shflList := [17, 42, 258]) (fun hlt => hss_mem 2 hlt (le_refl _)) hhazMid hsafeMid_0
                                    have hsafe169_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := InputCellOf L M₀)
                                      (sp := fun _ _ => False) adList_all_b32 s169 henvT0_ok
                                      (fun _ h => (List.not_mem_nil h).elim) hdisjMid had169 h169
                                      (by rw [ho169_ops]; intro _ h; cases h) (by rw [ho169_ros]; intro _ h; cases h)
                                      (by rw [ho169_shs]; intro _ h; cases h) (by rw [ho169_lps]; intro _ h; cases h)
                                    have hsafe169 := safeStmtExt_liftPhase (K := K) (φ₀ := 2) (ss := ss) (sp := sp)
                                      (shflList := [17, 42, 258]) (fun hlt => hss_mem 2 hlt (le_refl _)) hhaz169 hsafe169_0
                                    -- Glue `ite c74b .skip (s169 ; doWhile b183 c183)`
                                    have hp74_ev : (oMid.regs.get .pred 74).eval envT0 = some (if empty0 then 1 else 0) := by
                                      rw [hp74_eq]
                                      by_cases he : empty0
                                      · rw [eval_selp_true (by rw [hpEmpty0_ev, if_pos he])]; simp [SymTerm.eval, he]
                                      · rw [eval_selp_false (by rw [hpEmpty0_ev, if_neg he])]; simp [SymTerm.eval, he]
                                    have hc74_val : ∀ (rf : RegFile 𝕜), oMid.regs.Describes envT0 rf → c74b.holds rf = decide empty0 := by
                                      intro rf hd
                                      have hg := guard_holds_of_describes (idx := 74) (neg := false)
                                        (b := decide empty0) hd (by rw [hp74_ev]; split_ifs <;> simp_all)
                                      rw [hc74_eq, hg]; simp
                                    have hMidRegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList (fun rf => φ = 2 ∧ oMid.regs.Describes envT0 rf) :=
                                      fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjMid rf rf' hag hd⟩
                                    have hsafeIte74 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                        (fun φ rf => φ = 2 ∧ oMid.regs.Describes envT0 rf)
                                        (.ite c74b .skip (.seq s169 (.doWhile b183 c183))) (fun φ _ => K ≤ φ) := by
                                      refine .ite hMidRegInv ?_ ?_
                                      · by_cases he : empty0
                                        · have hK2 : K = 2 := by
                                            change 2 + (linIdx i₀ end_q end_sp - linIdx i₀ start_q start_sp) = 2
                                            rw [he.1, he.2, Nat.sub_self]
                                          exact .conseq
                                            (fun φ rf rf' hag ⟨hp, hc⟩ => ⟨hMidRegInv φ rf rf' hag hp, by
                                              rw [hc74_val rf' (hMidRegInv φ rf rf' hag hp).2]; rw [hc74_val rf hp.2] at hc; exact hc⟩)
                                            (fun _ _ _ _ h => h) (fun φ _ ⟨⟨hφ, _⟩, _⟩ => by omega) (.skip fun _ _ _ _ h => h) (fun _ _ h => h)
                                        · exact .conseq
                                            (fun _ rf _ _ ⟨hp, hc⟩ => by rw [hc74_val rf hp.2, decide_eq_false he] at hc; cases hc)
                                            (fun _ _ _ _ h => h)
                                            (fun _ rf ⟨hp, hc⟩ => by rw [hc74_val rf hp.2, decide_eq_false he] at hc; cases hc)
                                            (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) .skip) (fun _ _ h => h.elim)
                                      · by_cases he : empty0
                                        · exact .conseq
                                            (fun _ rf _ _ ⟨hp, hc⟩ => by rw [hc74_val rf hp.2, decide_eq_true he] at hc; cases hc)
                                            (fun _ _ _ _ h => h)
                                            (fun _ rf ⟨hp, hc⟩ => by rw [hc74_val rf hp.2, decide_eq_true he] at hc; cases hc)
                                            (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) _) (fun _ _ h => h.elim)
                                        · have hlin_lt0 : linIdx i₀ start_q start_sp < linIdx i₀ end_q end_sp :=
                                            linIdx_lt_of_lex_ne i₀ hsq hstart_sp hlex0 he
                                          have hpre169RegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList
                                              (fun rf => (φ = 2 ∧ oMid.regs.Describes envT0 rf) ∧ c74b.holds rf = false) := by
                                            intro φ rf rf' hag ⟨hp, hc⟩
                                            refine ⟨hMidRegInv φ rf rf' hag hp, ?_⟩
                                            rw [hc74_val rf' (hMidRegInv φ rf rf' hag hp).2]; rw [hc74_val rf hp.2] at hc; exact hc
                                          refine .seq (.conseq hpre169RegInv tmaLoopInv_regInv
                                            (fun _ _ ⟨⟨hφ, hd⟩, _⟩ => ⟨hφ, rfl, pcHolds_nil envT0, hd⟩) hsafe169 ?_) hsafeLoop183
                                          intro φ rf ⟨hφ, hpost⟩
                                          subst hφ
                                          simp only [ho169_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                                          obtain ⟨_, _, hdesc⟩ := hpost
                                          have hpEmpty0_0 : (tPairEq (.var (.iter 1)) (.var (.iter 31)) (.var (.iter 3)) (.var (.iter 33))).eval envT0 = some 0 := by
                                            rw [hpEmpty0_ev, if_neg he]
                                          let q1 := if stay0 then start_q else start_q + 1
                                          let sp1 := if stay0 then start_sp + 1 else 0
                                          have hq1_ev : (o169.regs.get B32 1034).eval envT0 = some (q1 : ℤ) := by
                                            rw [h169_1034, eval_selp_false hpEmpty0_0]
                                            by_cases hs : stay0
                                            · rw [eval_selp_true (by rw [hcStay0_ev, if_pos hs])]; simp [SymTerm.eval, q1, hs, envT0, baseEnv]
                                            · rw [eval_selp_false (by rw [hcStay0_ev, if_neg hs]), hnq0_ev]; simp [q1, hs]
                                          have hsp1_ev : (o169.regs.get B32 1035).eval envT0 = some ((sp1 * 4 : ℕ) : ℤ) := by
                                            rw [h169_1035, eval_selp_false hpEmpty0_0]
                                            by_cases hs : stay0
                                            · rw [eval_selp_true (by rw [hcStay0_ev, if_pos hs])]
                                              have h4 := eval_add32_lt (env := envT0) (bas := .s) (a := .var (.iter 31)) (b := .const 4)
                                                (va := start_sp * 4) (vb := 4) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                              unfold tAdd4; rw [h4]; simp only [sp1, hs, ↓reduceIte]; congr 2; omega
                                            · rw [eval_selp_false (by rw [hcStay0_ev, if_neg hs])]; simp [SymTerm.eval, sp1, hs]
                                          have hnb1_ex : ∃ nb1 : ℕ, nb1 < 2 ^ 32 ∧
                                              (o169.regs.get B32 1036).eval envT0 = some (nb1 : ℤ) ∧
                                              (¬ (q1 = end_q ∧ sp1 = end_sp) →
                                                ∃ hq1 : q1 < sz₀.B, sp1 < i₀.toPagedMqaLogitsIn.splits 256 ⟨q1, hq1⟩ ∧
                                                  nb1 = (i₀.context_lens ⟨q1, hq1⟩ ⟨0, by rw [F₀.hNn]; decide⟩ + 63) / 64) := by
                                            have hstart_nb_lt : start_nb < 2 ^ 32 := by
                                              have hc_le : start_c ≤ sz₀.L := by
                                                have h := (F₀.hValid.2 ⟨start_q, hsq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                                                simpa [Spec.trigger, start_c] using h
                                              have := hSafe₀.2.2.1; omega
                                            by_cases hs : stay0
                                            · refine ⟨start_nb, hstart_nb_lt, ?_, fun _ => ⟨by simpa [q1, hs] using hsq, by simp only [q1, sp1, hs, ↓reduceIte]; exact hs, by simp only [q1, hs, ↓reduceIte]; rfl⟩⟩
                                              rw [h169_1036, eval_selp_false hpEmpty0_0, eval_selp_true (by rw [hcStay0_ev, if_pos hs])]; rfl
                                            · by_cases hlt : start_q + 1 < end_q
                                              · have hneed : needNext0 := ⟨he, hs, Or.inl hlt⟩
                                                have hq1_lt : start_q + 1 < sz₀.B := hnxt0_ltB hneed
                                                let c1 : ℕ := i₀.context_lens ⟨start_q + 1, hq1_lt⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                                                let nb1 : ℕ := (c1 + 63) / 64
                                                have hc1_le : c1 ≤ sz₀.L := by
                                                  have h := (F₀.hValid.2 ⟨start_q + 1, hq1_lt⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                                                  simpa [Spec.trigger] using h
                                                refine ⟨nb1, by have := hSafe₀.2.2.1; omega, ?_, fun _ => ?_⟩
                                                · rw [h169_1036, eval_selp_false hpEmpty0_0, eval_selp_false (by rw [hcStay0_ev, if_neg hs]),
                                                    eval_selp_true (by rw [hcLt0_ev, if_pos hlt])]
                                                  unfold tCeilDiv64
                                                  have hi6 : (SymTerm.var (.iter 6)).eval envT0 = some (c1 : ℤ) := by
                                                    simp [SymTerm.eval, envT0, baseEnv, hneed, c1]
                                                  have hadd := eval_add32_lt (bas := .s) (va := c1) (vb := 63) (by have := hSafe₀.2.2.1; omega) hi6 (b := .const 63) rfl
                                                  exact eval_shr_u32 (va := c1 + 63) (vb := 6) (by have := hSafe₀.2.2.1; omega) (by decide) hadd (b := .const 6) rfl
                                                · have hsp0_lt : 0 < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q + 1, hq1_lt⟩ := by
                                                    rw [splits_eq_of_nn1 i₀ F₀.hNn ⟨start_q + 1, hq1_lt⟩]
                                                    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
                                                  exact ⟨by simpa [q1, hs] using hq1_lt, by simpa [q1, sp1, hs] using hsp0_lt,
                                                    by simp only [q1, hs, ↓reduceIte]; rfl⟩
                                              · by_cases hd0 : start_q + 1 ≠ end_q ∨ end_sp * 4 = 0
                                                · refine ⟨start_nb, hstart_nb_lt, ?_, fun hne1 => ?_⟩
                                                  · rw [h169_1036, eval_selp_false hpEmpty0_0, eval_selp_false (by rw [hcStay0_ev, if_neg hs]),
                                                      eval_selp_false (by rw [hcLt0_ev, if_neg hlt]),
                                                      eval_selp_true (by rw [hcDone0_ev, if_pos hd0])]; rfl
                                                  · exfalso
                                                    have hq_lt_end : start_q < end_q := by
                                                      rcases hlex0 with h | ⟨h1, h2⟩
                                                      · exact h
                                                      · have h1' : start_q = end_q := h1
                                                        have h2' : start_sp ≤ end_sp := h2
                                                        have hsp_lt : start_sp < end_sp := Nat.lt_of_le_of_ne h2' (fun heq => he ⟨h1', heq⟩)
                                                        have hlt_sp : end_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨end_q, h1' ▸ hsq⟩ := hend_sp_lt' (h1' ▸ hsq)
                                                        have hfin : (⟨end_q, h1' ▸ hsq⟩ : Fin sz₀.B) = ⟨start_q, hsq⟩ := Fin.ext h1'.symm
                                                        rw [hfin] at hlt_sp
                                                        exact absurd (Nat.lt_of_le_of_lt hsp_lt hlt_sp) hs
                                                    rcases hd0 with hne' | hz
                                                    · omega
                                                    · exact hne1 ⟨by simp [q1, hs]; omega, by simp [sp1, hs]; omega⟩
                                                · have hneed : needNext0 := ⟨he, hs, Or.inr ⟨by by_contra h; exact hd0 (Or.inl h), by intro hz; exact hd0 (Or.inr (by omega))⟩⟩
                                                  have hq1_lt : start_q + 1 < sz₀.B := hnxt0_ltB hneed
                                                  let c1 : ℕ := i₀.context_lens ⟨start_q + 1, hq1_lt⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                                                  let nb1 : ℕ := (c1 + 63) / 64
                                                  have hc1_le : c1 ≤ sz₀.L := by
                                                    have h := (F₀.hValid.2 ⟨start_q + 1, hq1_lt⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                                                    simpa [Spec.trigger] using h
                                                  refine ⟨nb1, by have := hSafe₀.2.2.1; omega, ?_, fun _ => ?_⟩
                                                  · rw [h169_1036, eval_selp_false hpEmpty0_0, eval_selp_false (by rw [hcStay0_ev, if_neg hs]),
                                                      eval_selp_false (by rw [hcLt0_ev, if_neg hlt]),
                                                      eval_selp_false (by rw [hcDone0_ev, if_neg hd0])]
                                                    unfold tCeilDiv64
                                                    have hi6 : (SymTerm.var (.iter 6)).eval envT0 = some (c1 : ℤ) := by
                                                      simp [SymTerm.eval, envT0, baseEnv, hneed, c1]
                                                    have hadd := eval_add32_lt (bas := .s) (va := c1) (vb := 63) (by have := hSafe₀.2.2.1; omega) hi6 (b := .const 63) rfl
                                                    exact eval_shr_u32 (va := c1 + 63) (vb := 6) (by have := hSafe₀.2.2.1; omega) (by decide) hadd (b := .const 6) rfl
                                                  · have hsp0_lt : 0 < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q + 1, hq1_lt⟩ := by
                                                      rw [splits_eq_of_nn1 i₀ F₀.hNn ⟨start_q + 1, hq1_lt⟩]
                                                      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
                                                    exact ⟨by simpa [q1, hs] using hq1_lt, by simpa [q1, sp1, hs] using hsp0_lt,
                                                      by simp only [q1, hs, ↓reduceIte]; rfl⟩
                                          obtain ⟨nb1, hnb1_lt, hnb1_ev, hnb1_ok⟩ := hnb1_ex
                                          have hlane_ev : (o169.regs.get B32 701).eval envT0 =
                                              some ((roleIdOfWarp (tid.val / 32) + (tid.val % 32) * 4 : ℕ) : ℤ) := by
                                            rw [h169_701]; unfold tLaneOff tShl2
                                            have hsh := eval_shl32_lt (env := envT0) (a := .var (.sreg .laneid)) (b := .const 2)
                                              (va := tid.val % 32) (vb := 2) (by decide) (by omega) rfl rfl
                                            exact eval_add32_lt (bas := .s) (va := roleIdOfWarp (tid.val / 32)) (vb := (tid.val % 32) * 4)
                                              (by omega) rfl hsh
                                          exact ⟨start_q, start_sp, q1, sp1, nb1, 32, hsq, hstart_sp, le_refl _, hlin_lt0,
                                            by change 2 = 2 + (linIdx i₀ start_q start_sp - linIdx i₀ start_q start_sp); rw [Nat.sub_self],
                                            rfl, rfl, hnb1_lt, hnb1_ok, le_refl _, fun hlt => by omega,
                                            regHas_of_describes hdesc (by rw [h169_1011]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_1007]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_1013]; rfl),
                                            regHas_of_describes hdesc hq1_ev,
                                            regHas_of_describes hdesc hsp1_ev,
                                            regHas_of_describes hdesc hnb1_ev,
                                            regHas_of_describes hdesc (by rw [h169_1032]; rfl),
                                            regHas_of_describes hdesc hlane_ev,
                                            regHas_of_describes hdesc (by rw [h169_789]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_790]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_669]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_5]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_8]; exact eval_cvt_u32_u64 F₀.hbtStr_lt rfl),
                                            regHas_of_describes hdesc (by rw [h169_9]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_10]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_11]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_12]; rfl),
                                            regHas_of_describes hdesc (by rw [h169_13]; rfl)⟩
                                    -- Glue `sTmaMid` and `ite c74b` into `s114 ; (sIte36 ; (s143 ; (sIte74a ; ite c74b ...)))`
                                    have hsafeMid' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                        (fun φ rf => φ = 2 ∧ o111.regs.Describes envT0 rf)
                                        sTmaMid (fun φ rf => φ = 2 ∧ oMid.regs.Describes envT0 rf) :=
                                      .conseq
                                        (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisj111 rf rf' hag hd⟩)
                                        hMidRegInv (fun _ _ ⟨hφ, hd⟩ => ⟨hφ, rfl, pcHolds_nil envT0, hd⟩) hsafeMid
                                        (fun _ _ ⟨hφ, hpost⟩ => by simp only [hoMid_ex, Bool.false_eq_true, ↓reduceIte] at hpost; exact ⟨hφ, hpost.2.2⟩)
                                    obtain ⟨M1, hs114, hRest1⟩ := safeStmtExt_inv_seq hsafeMid'
                                    obtain ⟨M2, hsIte36, hRest2⟩ := safeStmtExt_inv_seq hRest1
                                    obtain ⟨M3, hs143, hsIte74a⟩ := safeStmtExt_inv_seq hRest2
                                    have hsafeAfter32 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                        (fun φ rf => φ = 2 ∧ o111.regs.Describes envT0 rf)
                                        (.seq s114 (.seq sIte36 (.seq s143 (.seq sIte74a (.ite c74b .skip (.seq s169 (.doWhile b183 c183)))))))
                                        (fun φ _ => K ≤ φ) :=
                                      .seq hs114 (.seq hsIte36 (.seq hs143 (.seq hsIte74a hsafeIte74)))
                                    -- Glue `ite c32 .skip (...)` (c32 is always false since roleId < 4)
                                    have hp32_ev : (o111.regs.get .pred 32).eval envT0 = some 0 := by
                                      rw [hp32_eq]
                                      have h := eval_setp_u32 (c := .gt) (env := envT0) (a := .var (.iter 30)) (b := .const 3) rfl rfl
                                      rw [h]; simp [Cmp.eval]; omega
                                    have hc32_false : ∀ (rf : RegFile 𝕜), o111.regs.Describes envT0 rf → c32.holds rf = false := by
                                      intro rf hd
                                      have hg := guard_holds_of_describes (idx := 32) (neg := false) (b := false) hd (by simpa using hp32_ev)
                                      rw [hc32_eq, hg]; rfl
                                    have h111RegInv : ∀ φ, RegInv (𝕜 := 𝕜) adList (fun rf => φ = 2 ∧ o111.regs.Describes envT0 rf) :=
                                      fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisj111 rf rf' hag hd⟩
                                    have hsafeIte32 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList K ss sp
                                        (fun φ rf => φ = 2 ∧ o111.regs.Describes envT0 rf)
                                        (.ite c32 .skip (.seq s114 (.seq sIte36 (.seq s143 (.seq sIte74a (.ite c74b .skip (.seq s169 (.doWhile b183 c183))))))))
                                        (fun φ _ => K ≤ φ) := by
                                      refine .ite h111RegInv ?_ ?_
                                      · exact .conseq
                                          (fun _ rf _ _ ⟨hp, hc⟩ => by rw [hc32_false rf hp.2] at hc; cases hc)
                                          (fun _ _ _ _ h => h)
                                          (fun _ rf ⟨hp, hc⟩ => by rw [hc32_false rf hp.2] at hc; cases hc)
                                          (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) .skip) (fun _ _ h => h.elim)
                                      · exact .conseq
                                          (fun φ rf rf' hag ⟨hp, hc⟩ => ⟨h111RegInv φ rf rf' hag hp, hc32_false rf' (h111RegInv φ rf rf' hag hp).2⟩)
                                          (fun _ _ _ _ h => h) (fun _ _ ⟨hp, _⟩ => hp) hsafeAfter32 (fun _ _ h => h)
                                    -- Glue `s111` at the front
                                    refine .seq (.conseq
                                      (fun _ rf rf' hag ⟨hφ, hp⟩ => ⟨hφ, preamblePost_regInv rf rf' hag hp⟩)
                                      h111RegInv ?_ hsafe111
                                      (fun _ _ ⟨hφ, hpost⟩ => by simp only [ho111_ex, Bool.false_eq_true, ↓reduceIte] at hpost; exact ⟨hφ, hpost.2.2⟩))
                                      hsafeIte32
                                    intro φ rf ⟨hφ, _, h661, _, h735, h736, h1011, h1007, h1013, h789, h790, h669, h5, _, h16, h18, h19, h20, h21, _⟩
                                    refine ⟨hφ, rfl, pcHolds_nil envT0, ?_⟩
                                    unfold rTmaIn
                                    apply fpTree_describes_set_same _ (reads_const_of_regHas h21)
                                    apply fpTree_describes_set_same _ (reads_const_of_regHas h20)
                                    apply fpTree_describes_set_same _ (reads_const_of_regHas h19)
                                    apply fpTree_describes_set_same _ (reads_const_of_regHas h18)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h16)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h5)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h669)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h790)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h789)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1013)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1007)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h1011)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h736)
                                    apply fpTree_describes_set_same _ (reads_var_of_regHas rfl h735)
                                    apply fpTree_describes_set_same (FpTree.Describes.empty _ _) (reads_var_of_regHas rfl h661)

/-! ### 4d. Full Body Composition (Shared Preamble `s0..s4`, `shfl 17, 42`, Branch Dispatch, `sRet`) -/

private theorem full_body_safe_aux
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : (memSpec (𝕜 := 𝕜)).State sz₀} {i₀ : (memSpec (𝕜 := 𝕜)).In sz₀}
    {AR : Addr → Width → Prop}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    (st : Stmt)
    (hpreCert : extractPreCert st = some expectedPreCert)
    (hmathCert : extractMathCert st = some expectedMathCert)
    (had : ∀ p ∈ stmtAsyncDsts st, p ∈ adList)
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L M₀ sz₀ i₀)
    (hSafe₀ : SafePagedMqaLaunch L sz₀ i₀)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hSchedCells : ∀ (sm : Fin (sz₀.S + 1)) (col : Fin 2),
      ∃ v, M₀.rd (pBase L 48 + (sm.val * 2 + col.val) * 4) = some ⟨.w32, v⟩)
    (hCtxCells : ∀ b : Fin sz₀.B, ∃ v, M₀.rd (pBase L 16 + b.val * 4) = some ⟨.w32, v⟩)
    (c : Fin L.nctaid.size) (tid : Fin 640)
    (sm : Fin sz₀.S) (hsm : sm.val = c.val)
    (hsq : i₀.schedule_meta sm.castSucc 0 < sz₀.B)
    (hK2 : 2 ≤ K) (hKmath : tid.val < 512 → K = 2)
    (hss0 : ss 0 = 17) (hss1 : ss 1 = 42) (hss2 : 2 < K → ss 2 = 258)
    (hsp0 : ∀ v, sp 0 v ↔ v.bits? .w32 = some ((tid.val / 32 : ℕ) : ℤ) ∧ v.Fits .w32)
    (hsp1 : ∀ v, sp 1 v ↔ v.bits? .w32 = some ((roleIdOfWarp (tid.val / 32) : ℕ) : ℤ) ∧ v.Fits .w32)
    (hTmaBranch : ∀ s0 s1 s2 s3 s4 c13 sTma sMath sRet,
      st = .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet))))) →
      512 ≤ tid.val →
      (∀ p ∈ stmtAsyncDsts sTma, p ∈ adList) →
      SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
        (fun φ rf => φ = 2 ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) sTma (fun φ _ => K ≤ φ)) :
    SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
      (fun φ _ => φ = 0) st (fun φ _ => K ≤ φ) := by
  have hpreCert' := hpreCert
  unfold extractPreCert at hpreCert'
  cases hst : st with
  | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
  | seq s0 sR1 =>
    cases sR1 with
    | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
    | seq s1 sR2 =>
      cases sR2 with
      | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
      | seq s2 sR3 =>
        cases sR3 with
        | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
        | seq s3 sR4 =>
          cases sR4 with
          | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
          | seq s4 sR5 =>
            cases sR5 with
            | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
            | seq sIte sRet =>
              cases sIte with
              | skip | instr _ | seq _ _ | doWhile _ _ => rw [hst] at hpreCert'; simp at hpreCert'
              | ite c13 sTma sMath =>
                rw [hst] at hpreCert' hmathCert had
                dsimp only at hpreCert'
                cases hsp17 : splitAtSite 17 s0 with
                | none => rw [hsp17] at hpreCert'; simp at hpreCert'
                | some p17 =>
                  rcases p17 with ⟨s0a, gi17, s0b⟩
                  cases hsp42 : splitAtSite 42 s2 with
                  | none => rw [hsp17, hsp42] at hpreCert'; simp at hpreCert'
                  | some p42 =>
                    rcases p42 with ⟨s2a, gi42, s2b⟩
                    rw [hsp17, hsp42] at hpreCert'; dsimp only at hpreCert'
                    let sMid := Stmt.seq s0b (.seq s1 s2a)
                    let sPost42 := Stmt.seq s2b (.seq s3 s4)
                    cases h0a : fpExecStmtExt adList [] [] [] [] .empty [] 0 s0a with
                    | none => rw [h0a] at hpreCert'; simp at hpreCert'
                    | some o0a =>
                      cases hRet : fpExecStmtExt adList [] [] [] [] .empty [] 0 sRet with
                      | none => rw [h0a, hRet] at hpreCert'; simp at hpreCert'
                      | some oRet =>
                        rw [h0a, hRet] at hpreCert'; dsimp only at hpreCert'
                        let rAfter17 := (o0a.regs.set adList B32 659 tWarpId).havoc [(.pred, 4)]
                        cases hMid42 : fpExecStmtExt adList [] [] [] [] rAfter17 [] 0 sMid with
                        | none => rw [hMid42] at hpreCert'; simp at hpreCert'
                        | some oMid42 =>
                          rw [hMid42] at hpreCert'; dsimp only at hpreCert'
                          let rAfter42 := (oMid42.regs.set adList B32 661 tRoleId).havoc [(.pred, 8)]
                          cases hPre : fpExecStmtExt adList [] [] roPreHints [] rAfter42 [] 0 sPost42 with
                          | none => rw [hPre] at hpreCert'; simp at hpreCert'
                          | some oPre =>
                            rw [hPre] at hpreCert'
                            dsimp only at hpreCert'
                            injection hpreCert' with hpc
                            have hok := congrArg PreCert.ok hpc
                            dsimp only [expectedPreCert] at hok
                            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at hok
                            rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
                              hc13_i, hc13_n⟩, hgi17⟩, hgi42⟩, hhaz0a⟩, hhazMid⟩, hhazPost⟩,
                              ho0a_ex⟩, ho0a_ops⟩, ho0a_ros⟩, ho0a_shs⟩, ho0a_lps⟩, ho0a_pc⟩,
                              hoMid_ex⟩, hoMid_ops⟩, hoMid_ros⟩, hoMid_shs⟩, hoMid_lps⟩, hoMid_pc⟩,
                              hoPre_ex⟩, hoPre_ops⟩, hoPre_shs⟩, hoPre_lps⟩, hoPre_pc⟩,
                              hoRet_ex⟩, hoRet_ops⟩, hoRet_ros⟩, hoRet_shs⟩, hoRet_lps⟩
                            have hc13_eq : c13 = ⟨⟨13⟩, false⟩ := by cases c13 with | mk p n => cases p; simp_all
                            have ho0a737 := congrArg PreCert.o0a737 hpc
                            have ho0a740 := congrArg PreCert.o0a740 hpc
                            have hoMid750 := congrArg PreCert.oMid750 hpc
                            have hoMid740 := congrArg PreCert.oMid740 hpc
                            have hpreRos := congrArg PreCert.preRos hpc
                            have hpreP13 := congrArg PreCert.preP13 hpc
                            have hpre659 := congrArg PreCert.pre659 hpc
                            have hpre661 := congrArg PreCert.pre661 hpc
                            have hpre734 := congrArg PreCert.pre734 hpc
                            have hpre735 := congrArg PreCert.pre735 hpc
                            have hpre736 := congrArg PreCert.pre736 hpc
                            have hpre1011 := congrArg PreCert.pre1011 hpc
                            have hpre1007 := congrArg PreCert.pre1007 hpc
                            have hpre1013 := congrArg PreCert.pre1013 hpc
                            have hpre789 := congrArg PreCert.pre789 hpc
                            have hpre790 := congrArg PreCert.pre790 hpc
                            have hpre669 := congrArg PreCert.pre669 hpc
                            have hpreB64_5 := congrArg PreCert.preB64_5 hpc
                            have hpreB64_15 := congrArg PreCert.preB64_15 hpc
                            have hpreB64_16 := congrArg PreCert.preB64_16 hpc
                            have hpreB64_18 := congrArg PreCert.preB64_18 hpc
                            have hpreB64_19 := congrArg PreCert.preB64_19 hpc
                            have hpreB64_20 := congrArg PreCert.preB64_20 hpc
                            have hpreB64_21 := congrArg PreCert.preB64_21 hpc
                            dsimp only [expectedPreCert] at ho0a737 ho0a740 hoMid750 hoMid740 hpreRos hpreP13 hpre659 hpre661 hpre734 hpre735 hpre736 hpre1011 hpre1007 hpre1013 hpre789 hpre790 hpre669 hpreB64_5 hpreB64_15 hpreB64_16 hpreB64_18 hpreB64_19 hpreB64_20 hpreB64_21
                            -- Unpack gi17 and gi42
                            have hgi17_spec : gi17.guard = none ∧ gi17.site = 17 ∧
                                ∃ (b17 c17 : Operand B32),
                                  gi17.instr = .shfl .idx ⟨659⟩ (some ⟨4⟩) (.reg ⟨737⟩) b17 c17 (.reg ⟨740⟩) := by
                              cases hgd : gi17.guard with
                              | some _ => rw [hgd] at hgi17; simp at hgi17
                              | none =>
                                rw [hgd] at hgi17
                                cases hi : gi17.instr with
                                | shfl mode d pr a b17 c17 mk =>
                                  rw [hi] at hgi17
                                  cases mode with
                                  | idx =>
                                    cases pr with
                                    | none => simp at hgi17
                                    | some p =>
                                      cases a with
                                      | reg ra =>
                                        cases mk with
                                        | reg rmk =>
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hgi17
                                          rcases hgi17 with ⟨⟨⟨⟨hsi, hdi⟩, hpi⟩, hai⟩, hmki⟩
                                          cases d; cases p; cases ra; cases rmk
                                          dsimp only at hdi hpi hai hmki; subst hdi hpi hai hmki
                                          exact ⟨rfl, hsi, b17, c17, rfl⟩
                                        | _ => simp at hgi17
                                      | _ => simp at hgi17
                                  | _ => simp at hgi17
                                | _ => rw [hi] at hgi17; simp at hgi17
                            have hgi42_spec : gi42.guard = none ∧ gi42.site = 42 ∧
                                ∃ (b42 c42 : Operand B32),
                                  gi42.instr = .shfl .idx ⟨661⟩ (some ⟨8⟩) (.reg ⟨750⟩) b42 c42 (.reg ⟨740⟩) := by
                              cases hgd : gi42.guard with
                              | some _ => rw [hgd] at hgi42; simp at hgi42
                              | none =>
                                rw [hgd] at hgi42
                                cases hi : gi42.instr with
                                | shfl mode d pr a b42 c42 mk =>
                                  rw [hi] at hgi42
                                  cases mode with
                                  | idx =>
                                    cases pr with
                                    | none => simp at hgi42
                                    | some p =>
                                      cases a with
                                      | reg ra =>
                                        cases mk with
                                        | reg rmk =>
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hgi42
                                          rcases hgi42 with ⟨⟨⟨⟨hsi, hdi⟩, hpi⟩, hai⟩, hmki⟩
                                          cases d; cases p; cases ra; cases rmk
                                          dsimp only at hdi hpi hai hmki; subst hdi hpi hai hmki
                                          exact ⟨rfl, hsi, b42, c42, rfl⟩
                                        | _ => simp at hgi42
                                      | _ => simp at hgi42
                                  | _ => simp at hgi42
                                | _ => rw [hi] at hgi42; simp at hgi42
                            obtain ⟨hgi17_gd, hgi17_site, b17, c17, hgi17_instr⟩ := hgi17_spec
                            obtain ⟨hgi42_gd, hgi42_site, b42, c42, hgi42_instr⟩ := hgi42_spec
                            -- Async dst subsets
                            obtain ⟨had0a0, had0b0⟩ := stmtAsyncDsts_splitAt hsp17
                            obtain ⟨had2a0, had2b0⟩ := stmtAsyncDsts_splitAt hsp42
                            have had0a : ∀ p ∈ stmtAsyncDsts s0a, p ∈ adList := fun p hp =>
                              had p (by simp [stmtAsyncDsts, had0a0 p hp])
                            have hadMid : ∀ p ∈ stmtAsyncDsts sMid, p ∈ adList := fun p hp => by
                              simp only [sMid, stmtAsyncDsts, List.mem_append] at hp
                              apply had p; simp only [stmtAsyncDsts, List.mem_append]
                              rcases hp with h | h | h
                              · exact Or.inl (had0b0 p h)
                              · exact Or.inr (Or.inl h)
                              · exact Or.inr (Or.inr (Or.inl (had2a0 p h)))
                            have hadPost : ∀ p ∈ stmtAsyncDsts sPost42, p ∈ adList := fun p hp => by
                              simp only [sPost42, stmtAsyncDsts, List.mem_append] at hp
                              apply had p; simp only [stmtAsyncDsts, List.mem_append]
                              rcases hp with h | h | h
                              · exact Or.inr (Or.inr (Or.inl (had2b0 p h)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                            have hadTma : ∀ p ∈ stmtAsyncDsts sTma, p ∈ adList := fun p hp =>
                              had p (by simp [stmtAsyncDsts, hp])
                            have hadMath : ∀ p ∈ stmtAsyncDsts sMath, p ∈ adList := fun p hp =>
                              had p (by simp [stmtAsyncDsts, hp])
                            have hadRet : ∀ p ∈ stmtAsyncDsts sRet, p ∈ adList := fun p hp =>
                              had p (by simp [stmtAsyncDsts, hp])
                            -- Schedule & preamble environment
                            obtain ⟨⟨_, hstart_sp⟩, ⟨hend_q_le, hend_sp_lt, hend_q_B⟩, _⟩ :=
                              sched_bounds F₀.hNn F₀.hSPLIT F₀.hSched hSafe₀ sm
                            let start_q  : ℕ := i₀.schedule_meta sm.castSucc 0
                            let start_sp : ℕ := i₀.schedule_meta sm.castSucc 1
                            let end_q    : ℕ := i₀.schedule_meta sm.succ 0
                            let end_sp   : ℕ := i₀.schedule_meta sm.succ 1
                            have hsq_nat : start_q < sz₀.B := hsq
                            have hstart_sp' : start_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨start_q, hsq⟩ := hstart_sp
                            have hend_q_le' : end_q ≤ sz₀.B := hend_q_le
                            have hend_sp_lt' : ∀ heq : end_q < sz₀.B, end_sp < i₀.toPagedMqaLogitsIn.splits 256 ⟨end_q, heq⟩ := hend_sp_lt
                            have hend_q_B' : end_q = sz₀.B → end_sp = 0 := hend_q_B
                            let start_c  : ℕ := i₀.context_lens ⟨start_q, hsq⟩ ⟨0, by rw [F₀.hNn]; decide⟩
                            have hstart_sp_ltL : start_sp * 4 < sz₀.L / 64 := by
                              have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨start_q, hsq⟩; omega
                            have hend_sp_ltL : end_sp * 4 ≤ sz₀.L / 64 := by
                              by_cases hlt : end_q < sz₀.B
                              · have h1 := splits_mul256_le F₀.hValid F₀.hNn F₀.hL_pos F₀.hL_div ⟨end_q, hlt⟩
                                have h2 := hend_sp_lt' hlt; omega
                              · have h0 := hend_q_B' (by omega); omega
                            have hstart_c_le : start_c ≤ sz₀.L := by
                              have h := (F₀.hValid.2 ⟨start_q, hsq⟩ ⟨0, by rw [F₀.hNn]; decide⟩).1
                              simpa [Spec.trigger, start_c] using h
                            let envPre := baseEnv L sz₀ c.val tid.val fun
                              | 1 => some (start_q : ℤ)
                              | 2 => some (start_sp : ℤ)
                              | 3 => some (end_q : ℤ)
                              | 4 => some (end_sp : ℤ)
                              | 5 => some (start_c : ℤ)
                              | _ => none
                            have henvPre_ok : FpEnvOk (L.cta c.val) tid.val envPre := baseEnv_ok hSp F₀ hSafe₀.2.2.2.2.1 c tid _
                            have hdisj0a : o0a.regs.Disjoint adList := fpExecStmtExt_disjoint (FpTree.disjoint_empty adList) h0a
                            have hdisjA17 : rAfter17.Disjoint adList :=
                              FpTree.disjoint_havoc (FpTree.disjoint_set hdisj0a _ _ _) _
                            have hdisjMid42 : oMid42.regs.Disjoint adList := fpExecStmtExt_disjoint hdisjA17 hMid42
                            have hdisjA42 : rAfter42.Disjoint adList :=
                              FpTree.disjoint_havoc (FpTree.disjoint_set hdisjMid42 _ _ _) _
                            have hdisjPre : oPre.regs.Disjoint adList := fpExecStmtExt_disjoint hdisjA42 hPre
                            -- 1. s0a at phase 0
                            have hsafe0a_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                              (sp := fun _ _ => False) adList_all_b32 s0a henvPre_ok
                              (fun _ h => (List.not_mem_nil h).elim) (FpTree.disjoint_empty adList) had0a h0a
                              (by rw [ho0a_ops]; intro _ h; cases h) (by rw [ho0a_ros]; intro _ h; cases h)
                              (by rw [ho0a_shs]; intro _ h; cases h) (by rw [ho0a_lps]; intro _ h; cases h)
                            have hsafe0a := safeStmtExt_liftPhase (K := K) (φ₀ := 0) (ss := ss) (sp := sp)
                              (shflList := [17, 42, 258]) (fun _ => by rw [hss0]; decide) hhaz0a hsafe0a_0
                            -- 2. gi17 (shfl 17: phase 0 → 1)
                            have hsafe17 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ rf => φ = 0 ∧ o0a.regs.Describes envPre rf)
                                (.instr gi17)
                                (fun φ rf => φ = 1 ∧ rAfter17.Describes envPre rf) := by
                              refine .shfl
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisj0a rf rf' hag hd⟩)
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjA17 rf rf' hag hd⟩)
                                hgi17_gd hgi17_instr (fun _ _ ⟨hφ, _⟩ => by subst hφ; exact ⟨by omega, by rw [hss0, hgi17_site]⟩) ?_ ?_
                              · intro φ th ⟨hφ, hd⟩; subst hφ
                                have hmask : (th.regs.get (⟨740⟩ : Reg B32)).bits? .w32 = some 4294967295 :=
                                  (hd B32 740 4294967295 (by rw [ho0a740]; rfl)).1
                                have hsrc := hd B32 737 ((tid.val / 32 : ℕ) : ℤ) (by rw [ho0a737]; exact eval_tWarpId tid.isLt rfl)
                                exact ⟨mask_all_ones_bits th hmask, (hsp0 _).mpr hsrc⟩
                              · intro φ rf rf' ⟨hφ, hd⟩ hag hpred; subst hφ
                                have hval := (hsp0 _).mp hpred
                                refine ⟨rfl, fpTree_describes_after_shfl hd ?_ (reads_of_eval_eq (eval_tWarpId tid.isLt rfl) hval)⟩
                                intro τ r hnot; apply hag τ r; rw [hgi17_instr]; simpa [Instr.dsts] using hnot
                            -- 3. sMid at phase 1
                            have hsafeMid42_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                              (sp := fun _ _ => False) adList_all_b32 sMid henvPre_ok
                              (fun _ h => (List.not_mem_nil h).elim) hdisjA17 hadMid hMid42
                              (by rw [hoMid_ops]; intro _ h; cases h) (by rw [hoMid_ros]; intro _ h; cases h)
                              (by rw [hoMid_shs]; intro _ h; cases h) (by rw [hoMid_lps]; intro _ h; cases h)
                            have hsafeMid42 := safeStmtExt_liftPhase (K := K) (φ₀ := 1) (ss := ss) (sp := sp)
                              (shflList := [17, 42, 258]) (fun _ => by rw [hss1]; decide) hhazMid hsafeMid42_0
                            -- 4. gi42 (shfl 42: phase 1 → 2)
                            have hsafe42 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ rf => φ = 1 ∧ oMid42.regs.Describes envPre rf)
                                (.instr gi42)
                                (fun φ rf => φ = 2 ∧ rAfter42.Describes envPre rf) := by
                              refine .shfl
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjMid42 rf rf' hag hd⟩)
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjA42 rf rf' hag hd⟩)
                                hgi42_gd hgi42_instr (fun _ _ ⟨hφ, _⟩ => by subst hφ; exact ⟨by omega, by rw [hss1, hgi42_site]⟩) ?_ ?_
                              · intro φ th ⟨hφ, hd⟩; subst hφ
                                have hmask : (th.regs.get (⟨740⟩ : Reg B32)).bits? .w32 = some 4294967295 :=
                                  (hd B32 740 4294967295 (by rw [hoMid740]; rfl)).1
                                have hsrc := hd B32 750 ((roleIdOfWarp (tid.val / 32) : ℕ) : ℤ) (by rw [hoMid750]; exact eval_tRoleId tid.isLt rfl)
                                exact ⟨mask_all_ones_bits th hmask, (hsp1 _).mpr hsrc⟩
                              · intro φ rf rf' ⟨hφ, hd⟩ hag hpred; subst hφ
                                have hval := (hsp1 _).mp hpred
                                refine ⟨rfl, fpTree_describes_after_shfl hd ?_ (reads_of_eval_eq (eval_tRoleId tid.isLt rfl) hval)⟩
                                intro τ r hnot; apply hag τ r; rw [hgi42_instr]; simpa [Instr.dsts] using hnot
                            -- 5. sPost42 at phase 2 (with 3 RO loads: sites 100, 101, 106)
                            have hrosPre : ∀ ro ∈ oPre.roLoads, ro.Valid envPre M₀ (OutputCellOf L M₀) := by
                              cases hro_eq : oPre.roLoads with
                              | nil => rw [hro_eq] at hpreRos; simp at hpreRos
                              | cons r0 rs1 => cases rs1 with
                                | nil => rw [hro_eq] at hpreRos; simp at hpreRos
                                | cons r1 rs2 => cases rs2 with
                                  | nil => rw [hro_eq] at hpreRos; simp at hpreRos
                                  | cons r2 rs3 => cases rs3 with
                                    | cons _ _ => rw [hro_eq] at hpreRos; simp at hpreRos
                                    | nil =>
                                      rw [hro_eq] at hpreRos
                                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpreRos
                                      rcases hpreRos with ⟨hr0, hr1, hr2⟩
                                      obtain ⟨hld_s0, hbd_s0⟩ := F₀.hSchedCell sm.castSucc 0
                                      obtain ⟨hld_s1, hbd_s1⟩ := F₀.hSchedCell sm.castSucc 1
                                      obtain ⟨hld_e0, hbd_e0⟩ := F₀.hSchedCell sm.succ 0
                                      obtain ⟨hld_e1, hbd_e1⟩ := F₀.hSchedCell sm.succ 1
                                      have hsc_lt : c.val * 8 < 2 ^ 64 := by have := hSafe₀.2.2.2.2.1; have := sm.isLt; omega
                                      have hbase_ev : tSchedBase.eval envPre = some ((pBase L 48 + c.val * 8 : ℕ) : ℤ) := by
                                        unfold tSchedBase
                                        have h1 := eval_mulWide_u32_lt hsc_lt (env := envPre) (a := .var (.sreg .ctaidX)) (b := .const 8)
                                          (va := c.val) (vb := 8) rfl rfl
                                        exact eval_add64_lt (by have : sm.castSucc.val = c.val := hsm; omega) rfl h1
                                      intro ro hro
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
                                      rcases hro with rfl | rfl | rfl
                                      · rcases ro with ⟨site, addr, loadTy, dstW, vids, pc⟩
                                        simp only [projectRo, Prod.mk.injEq] at hr0
                                        rcases hr0 with ⟨_, rfl, rfl, rfl, rfl, _⟩
                                        intro _
                                        refine ⟨pBase L 48 + c.val * 8, hbase_ev, fun idx vid hvid => ?_⟩
                                        cases idx with
                                        | zero =>
                                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                                          have ha_eq : pBase L 48 + c.val * 8 + 0 * Width.w32.bytes = pBase L 48 + (sm.castSucc.val * 2 + (0 : Fin 2).val) * 4 := by
                                            simp [hsm]; omega
                                          rw [ha_eq]
                                          exact ⟨fun b wb hob => outputCellOf_disjoint_sched hSp hpre₀ F₀ sm.castSucc 0 hob,
                                            fun base d lo hi => hNoStraddle _ base d lo hi,
                                            ro_lane_u32_valid (hSchedCells sm.castSucc 0) hld_s0 (Int.natCast_nonneg _)
                                              (by have := hSafe₀.2.1; exact_mod_cast (by omega : start_q < 2 ^ 32)) rfl⟩
                                        | succ idx1 => cases idx1 with
                                          | zero =>
                                            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                                            have ha_eq : pBase L 48 + c.val * 8 + 1 * Width.w32.bytes = pBase L 48 + (sm.castSucc.val * 2 + (1 : Fin 2).val) * 4 := by
                                              simp [Width.bytes, hsm]; omega
                                            rw [ha_eq]
                                            exact ⟨fun b wb hob => outputCellOf_disjoint_sched hSp hpre₀ F₀ sm.castSucc 1 hob,
                                              fun base d lo hi => hNoStraddle _ base d lo hi,
                                              ro_lane_u32_valid (hSchedCells sm.castSucc 1) hld_s1 (Int.natCast_nonneg _)
                                                (by have := hSafe₀.2.2.1; exact_mod_cast (by omega : start_sp < 2 ^ 32)) rfl⟩
                                          | succ _ => simp at hvid
                                      · rcases ro with ⟨site, addr, loadTy, dstW, vids, pc⟩
                                        simp only [projectRo, Prod.mk.injEq] at hr1
                                        rcases hr1 with ⟨_, rfl, rfl, rfl, rfl, _⟩
                                        intro _
                                        have hnext_ev : tSchedNext.eval envPre = some ((pBase L 48 + (c.val + 1) * 8 : ℕ) : ℤ) := by
                                          unfold tSchedNext
                                          have h1 := eval_add64_lt (bas := .b) (va := pBase L 48 + c.val * 8) (vb := 8)
                                            (by have hsm1 : sm.succ.val = c.val + 1 := by simp [hsm]
                                                have hb := hbd_e0; rw [hsm1] at hb; omega)
                                            hbase_ev (b := .const 8) rfl
                                          rw [h1]; congr 2; omega
                                        refine ⟨pBase L 48 + (c.val + 1) * 8, hnext_ev, fun idx vid hvid => ?_⟩
                                        cases idx with
                                        | zero =>
                                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                                          have ha_eq : pBase L 48 + (c.val + 1) * 8 + 0 * Width.w32.bytes = pBase L 48 + (sm.succ.val * 2 + (0 : Fin 2).val) * 4 := by
                                            simp [hsm]; omega
                                          rw [ha_eq]
                                          exact ⟨fun b wb hob => outputCellOf_disjoint_sched hSp hpre₀ F₀ sm.succ 0 hob,
                                            fun base d lo hi => hNoStraddle _ base d lo hi,
                                            ro_lane_u32_valid (hSchedCells sm.succ 0) hld_e0 (Int.natCast_nonneg _)
                                              (by have := hSafe₀.2.1; exact_mod_cast (by omega : end_q < 2 ^ 32)) rfl⟩
                                        | succ idx1 => cases idx1 with
                                          | zero =>
                                            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                                            have ha_eq : pBase L 48 + (c.val + 1) * 8 + 1 * Width.w32.bytes = pBase L 48 + (sm.succ.val * 2 + (1 : Fin 2).val) * 4 := by
                                              simp [Width.bytes, hsm]; omega
                                            rw [ha_eq]
                                            exact ⟨fun b wb hob => outputCellOf_disjoint_sched hSp hpre₀ F₀ sm.succ 1 hob,
                                              fun base d lo hi => hNoStraddle _ base d lo hi,
                                              ro_lane_u32_valid (hSchedCells sm.succ 1) hld_e1 (Int.natCast_nonneg _)
                                                (by have := hSafe₀.2.2.1; exact_mod_cast (by omega : end_sp < 2 ^ 32)) rfl⟩
                                          | succ _ => simp at hvid
                                      · have hsite2 : ro.site = 106 := congrArg Prod.fst hr2
                                        have hpc2 : ro.pc = [] := by
                                          have h := congrArg (fun p : RoProj => p.2.2.2.2.2) hr2
                                          dsimp only [projectRo] at h; exact h
                                        exact ro_valid_ctx_of_lt hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells
                                          (by rw [hr2, hsite2, hpc2]) rfl hsq rfl rfl
                            have hsafePost42_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                              (sp := fun _ _ => False) adList_all_b32 sPost42 henvPre_ok
                              (fun _ h => (List.not_mem_nil h).elim) hdisjA42 hadPost hPre
                              (by rw [hoPre_ops]; intro _ h; cases h) hrosPre
                              (by rw [hoPre_shs]; intro _ h; cases h) (by rw [hoPre_lps]; intro _ h; cases h)
                            have hsafePost42 := safeStmtExt_liftPhase (K := K) (φ₀ := 2) (ss := ss) (sp := sp)
                              (shflList := [17, 42, 258]) (fun hlt => by rw [hss2 hlt]; decide) hhazPost hsafePost42_0
                            -- 6. Convert oPre.regs.Describes → PreamblePost
                            have hprePost_of_oPre : ∀ rf, oPre.regs.Describes envPre rf →
                                PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf := by
                              intro rf hd
                              have hp13_ev : (oPre.regs.get .pred 13).eval envPre =
                                  some (if 512 ≤ tid.val then 1 else 0) := by
                                rw [hpreP13]; unfold tP13
                                have h := eval_setp_u32 (c := .gt) (eval_tWarpId (env := envPre) tid.isLt rfl) (b := .const 15) rfl
                                rw [h]; by_cases h512 : 512 ≤ tid.val <;> simp [Cmp.eval, h512] <;> omega
                              have hp13_val : rf.get (⟨13⟩ : Reg .pred) = decide (512 ≤ tid.val) := by
                                have hg := guard_holds_of_describes (idx := 13) (neg := false)
                                  (b := decide (512 ≤ tid.val)) hd (by rw [hp13_ev]; by_cases h512 : 512 ≤ tid.val <;> simp [h512])
                                simpa [Guard.holds] using hg
                              have h1007_ev : (oPre.regs.get B32 1007).eval envPre = some ((start_sp * 4 : ℕ) : ℤ) := by
                                rw [hpre1007]; unfold tShl2
                                exact eval_shl32_lt (va := start_sp) (vb := 2) (by decide) (by have := hSafe₀.2.2.1; omega) rfl (b := .const 2) rfl
                              have h669_ev : (oPre.regs.get B32 669).eval envPre = some ((end_sp * 4 : ℕ) : ℤ) := by
                                rw [hpre669]; unfold tShl2
                                exact eval_shl32_lt (va := end_sp) (vb := 2) (by decide) (by have := hSafe₀.2.2.1; omega) rfl (b := .const 2) rfl
                              have h1013_ev : (oPre.regs.get B32 1013).eval envPre = some (((start_c + 63) / 64 : ℕ) : ℤ) := by
                                rw [hpre1013]; unfold tCeilDiv64
                                have hadd := eval_add32_lt (env := envPre) (bas := .s) (a := .var (.iter 5)) (b := .const 63)
                                  (va := start_c) (vb := 63) (by have := hSafe₀.2.2.1; omega) rfl rfl
                                exact eval_shr_u32 (vb := 6) (by have := hSafe₀.2.2.1; omega) (by decide) hadd (b := .const 6) rfl
                              exact ⟨regHas_of_describes hd (by rw [hpre659]; exact eval_tWarpId tid.isLt rfl),
                                regHas_of_describes hd (by rw [hpre661]; exact eval_tRoleId tid.isLt rfl),
                                regHas_of_describes hd (by rw [hpre734]; rfl),
                                regHas_of_describes hd (by rw [hpre735]; rfl),
                                regHas_of_describes hd (by rw [hpre736]; rfl),
                                regHas_of_describes hd (by rw [hpre1011]; rfl),
                                regHas_of_describes hd h1007_ev,
                                regHas_of_describes hd h1013_ev,
                                regHas_of_describes hd (by rw [hpre789]; rfl),
                                regHas_of_describes hd (by rw [hpre790]; rfl),
                                regHas_of_describes hd h669_ev,
                                regHas_of_describes hd (by rw [hpreB64_5]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_15]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_16]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_18]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_19]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_20]; rfl),
                                regHas_of_describes hd (by rw [hpreB64_21]; rfl),
                                hp13_val⟩
                            -- 7. Dispatch `ite c13 sTma sMath`
                            have hsafeIte13 : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ rf => φ = 2 ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf)
                                (.ite c13 sTma sMath) (fun φ _ => K ≤ φ) := by
                              have hPrePostRI : ∀ φ, RegInv (𝕜 := 𝕜) adList (fun rf => φ = 2 ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) :=
                                fun _ rf rf' hag ⟨hφ, hp⟩ => ⟨hφ, preamblePost_regInv rf rf' hag hp⟩
                              have hc13_val : ∀ rf, PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf → c13.holds rf = decide (512 ≤ tid.val) := by
                                intro rf hp; rw [hc13_eq]; simp [Guard.holds, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                              refine .ite hPrePostRI ?_ ?_
                              · by_cases h512 : 512 ≤ tid.val
                                · exact .conseq
                                    (fun φ rf rf' hag ⟨hp, hc⟩ => ⟨hPrePostRI φ rf rf' hag hp, by rw [hc13_val rf' (hPrePostRI φ rf rf' hag hp).2, decide_eq_true h512]⟩)
                                    (fun _ _ _ _ h => h) (fun _ _ ⟨hp, _⟩ => hp)
                                    (hTmaBranch s0 s1 s2 s3 s4 c13 sTma sMath sRet hst h512 hadTma) (fun _ _ h => h)
                                · exact .conseq
                                    (fun _ rf _ _ ⟨hp, hc⟩ => by rw [hc13_val rf hp.2, decide_eq_false h512] at hc; cases hc)
                                    (fun _ _ _ _ h => h)
                                    (fun _ rf ⟨hp, hc⟩ => by rw [hc13_val rf hp.2, decide_eq_false h512] at hc; cases hc)
                                    (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) sTma) (fun _ _ h => h.elim)
                              · by_cases h512 : 512 ≤ tid.val
                                · exact .conseq
                                    (fun _ rf _ _ ⟨hp, hc⟩ => by rw [hc13_val rf hp.2, decide_eq_true h512] at hc; cases hc)
                                    (fun _ _ _ _ h => h)
                                    (fun _ rf ⟨hp, hc⟩ => by rw [hc13_val rf hp.2, decide_eq_true h512] at hc; cases hc)
                                    (SafeStmtExt.of_false (Q := fun _ _ => False) (fun _ _ _ _ h => h) sMath) (fun _ _ h => h.elim)
                                · have hlt512 : tid.val < 512 := by omega
                                  have hKe2 : K = 2 := hKmath hlt512
                                  have hmath := math_branch_safe_aux (AR := AR) (K := K) (ss := ss) (sp := sp) sMath
                                    hL hSp hpre₀ F₀ hSafe₀ hNoStraddle hCtxCells c tid hlt512 sm hsm hsq hadMath
                                    (fun _ _ _ _ _ _ _ _ => hmathCert)
                                  exact .conseq
                                    (fun φ rf rf' hag ⟨hp, hc⟩ => ⟨hPrePostRI φ rf rf' hag hp, by rw [hc13_val rf' (hPrePostRI φ rf rf' hag hp).2, decide_eq_false h512]⟩)
                                    (fun _ _ _ _ h => h) (fun φ _ ⟨⟨hφ, hp⟩, _⟩ => ⟨by omega, hp⟩) hmath (fun _ _ h => h)
                            -- 8. Exit `sRet` at K ≤ φ
                            have hsafeRet_0 := fpExecStmtExt_sound (M₀ := M₀) (AW := OutputCellOf L M₀) (AR := AR)
                              (sp := fun _ _ => False) adList_all_b32 sRet henvPre_ok
                              (fun _ h => (List.not_mem_nil h).elim) (FpTree.disjoint_empty adList) hadRet hRet
                              (by rw [hoRet_ops]; intro _ h; cases h) (by rw [hoRet_ros]; intro _ h; cases h)
                              (by rw [hoRet_shs]; intro _ h; cases h) (by rw [hoRet_lps]; intro _ h; cases h)
                            have hsafeRet : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ _ => K ≤ φ) sRet (fun φ _ => K ≤ φ) :=
                              .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
                                (fun φ rf hK => ⟨hK, rfl, pcHolds_nil envPre, FpTree.Describes.empty envPre rf⟩)
                                (safeStmtExt_liftAtEnd hsafeRet_0)
                                (fun _ _ ⟨_, hpost⟩ => by rw [hoRet_ex] at hpost; simp at hpost)
                            -- 9. Reassemble `s0 ; s1 ; s2 ; s3 ; s4 ; ite ; sRet`
                            have hsafe0a' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ _ => φ = 0) s0a (fun φ rf => φ = 0 ∧ o0a.regs.Describes envPre rf) :=
                              .conseq (fun _ _ _ _ h => h)
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisj0a rf rf' hag hd⟩)
                                (fun φ rf hφ => ⟨hφ, rfl, pcHolds_nil envPre, FpTree.Describes.empty envPre rf⟩)
                                hsafe0a (fun _ _ ⟨hφ, hpost⟩ => by simp only [ho0a_ex, Bool.false_eq_true, ↓reduceIte] at hpost; exact ⟨hφ, hpost.2.2⟩)
                            have hsafeMid42' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ rf => φ = 1 ∧ rAfter17.Describes envPre rf) sMid
                                (fun φ rf => φ = 1 ∧ oMid42.regs.Describes envPre rf) :=
                              .conseq
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjA17 rf rf' hag hd⟩)
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjMid42 rf rf' hag hd⟩)
                                (fun _ _ ⟨hφ, hd⟩ => ⟨hφ, rfl, pcHolds_nil envPre, hd⟩) hsafeMid42
                                (fun _ _ ⟨hφ, hpost⟩ => by simp only [hoMid_ex, Bool.false_eq_true, ↓reduceIte] at hpost; exact ⟨hφ, hpost.2.2⟩)
                            have hsafePost42' : SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) AR adList K ss sp
                                (fun φ rf => φ = 2 ∧ rAfter42.Describes envPre rf) sPost42
                                (fun φ rf => φ = 2 ∧ PreamblePost L sz₀ i₀ F₀.hNn sm hsq tid rf) :=
                              .conseq
                                (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, FpTree.Describes.regInv hdisjA42 rf rf' hag hd⟩)
                                (fun _ rf rf' hag ⟨hφ, hp⟩ => ⟨hφ, preamblePost_regInv rf rf' hag hp⟩)
                                (fun _ _ ⟨hφ, hd⟩ => ⟨hφ, rfl, pcHolds_nil envPre, hd⟩) hsafePost42
                                (fun _ rf ⟨hφ, hpost⟩ => by
                                  simp only [hoPre_ex, Bool.false_eq_true, ↓reduceIte] at hpost
                                  exact ⟨hφ, hprePost_of_oPre rf hpost.2.2⟩)
                            obtain ⟨M0b, hs0b, hRestMid⟩ := safeStmtExt_inv_seq hsafeMid42'
                            obtain ⟨M1, hs1, hs2a⟩ := safeStmtExt_inv_seq hRestMid
                            obtain ⟨M2b, hs2b, hRestPost⟩ := safeStmtExt_inv_seq hsafePost42'
                            obtain ⟨M3, hs3, hs4⟩ := safeStmtExt_inv_seq hRestPost
                            have hs0 := safeStmtExt_splitAt hsp17 hsafe0a' hsafe17 hs0b
                            have hs2 := safeStmtExt_splitAt hsp42 hs2a hsafe42 hs2b
                            exact .seq hs0 (.seq hs1 (.seq hs2 (.seq hs3 (.seq hs4 (.seq hsafeIte13 hsafeRet)))))

end BodyProofs

/-! ## 5. Unified Multi-CTA `SGridStep*` Core & Public Theorems -/

section PublicTheorems
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem asyncOpAllowed_mono_ad_local {AW AR : Addr → Width → Prop} {ad₁ ad₂ : List (Ty × Nat)}
    (hsub : ∀ p ∈ ad₁, p ∈ ad₂) {op : AsyncOp}
    (h : AsyncOpAllowed AW AR ad₁ op) : AsyncOpAllowed AW AR ad₂ op := by
  cases op <;> simp only [AsyncOpAllowed] at h ⊢ <;> first | exact h | exact fun r hr => hsub _ (h r hr)

/-- **Concrete Multi-CTA `SGridStep*` Global Frame Theorem** for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`):
Under `SafePagedMqaLaunch` (matching `0fe5864333/Structural/Structural.lean` and
`0fe5864333/Disproof/Disproof.lean`, excluding the verified all-zero `context_lens` OOB bug at
`site 106`), global memory outside `logits`'s `OutputCell` is never modified across any multi-CTA
`SGridStep*` execution. (The redundant intra-warp write-write race at `st.global.f32` sites `625, 626`
writes strictly inside `OutputCellOf` and does not violate global memory `frame`.) -/
theorem sgrid_frame
    {L : Launch 𝕜} {regs : Fin L.nctaid.size → Fin 640 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafePagedMqaLaunch L sz i)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hSchedCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ (sm : Fin (sz.S + 1)) (col : Fin 2),
        ∃ v, M₀.rd ((paramInt L 48 .w64).toNat + (sm.val * 2 + col.val) * 4) = some ⟨.w32, v⟩)
    (hCtxCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ b : Fin sz.B, ∃ v, M₀.rd ((paramInt L 16 .w64).toNat + b.val * 4) = some ⟨.w32, v⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 640}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, _, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, _⟩ := hSp'
  have F₀ := extract_concrete_pre hL hSp hpre₀
  have hSafe₀ := hSafe sz₀ s₀ i₀ hpre₀
  let Kw : Fin L.nctaid.size → Nat → Nat := fun _ _ => 2
  let ss : Fin L.nctaid.size → Nat → Nat → Nat := fun _ _ φ => if φ = 0 then 17 else 42
  let sp : Fin L.nctaid.size → Nat → Nat → Val 𝕜 → Prop := fun _ w φ v =>
    if φ = 0 then v.bits? .w32 = some (w : ℤ) ∧ v.Fits .w32
    else v.bits? .w32 = some ((roleIdOfWarp w : ℕ) : ℤ) ∧ v.Fits .w32
  have hsafe : ∀ (c : Fin L.nctaid.size) (tid : Fin 640),
      SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (fun _ _ => True) adList
        (Kw c (tid.val / 32)) (ss c (tid.val / 32)) (sp c (tid.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => Kw c (tid.val / 32) ≤ φ) := by
    intro c tid
    have hcx_lt : c.val < sz₀.S := by
      have hlt := c.isLt
      simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mul_one] at hlt; exact hlt
    let sm : Fin sz₀.S := ⟨c.val, hcx_lt⟩
    obtain ⟨⟨hsq, _⟩, _, _⟩ := sched_bounds F₀.hNn F₀.hSPLIT F₀.hSched hSafe₀ sm
    refine full_body_safe_aux body preCert_eq mathCert_eq body_asyncDsts_sub
      hL hSp hpre₀ F₀ hSafe₀ hNoStraddle (hSchedCells sz₀ s₀ i₀ hpre₀) (hCtxCells sz₀ s₀ i₀ hpre₀)
      c tid sm rfl hsq (le_refl 2) (fun _ => rfl) rfl rfl (fun h => absurd h (Nat.lt_irrefl 2)) (fun _ => by simp [sp]) (fun _ => by simp [sp]) ?_
    intro s0 s1 s2 s3 s4 c13 sTma sMath sRet hst _ hadTma
    have htf : checkTmaFrameCert (.seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet)))))) = true := by
      rw [← hst]; exact tmaFrameCert_eq
    have ht := tma_branch_safe_frame_aux (K := 2) (ss := ss c (tid.val / 32)) (sp := sp c (tid.val / 32))
      sTma hSp F₀ hSafe₀ c tid sm hsq hadTma (fun _ _ _ _ _ _ _ _ => htf)
    exact .conseq
      (fun _ rf rf' hag ⟨hφ, hp⟩ => ⟨hφ, preamblePost_regInv rf rf' hag hp⟩)
      (fun _ _ _ _ h => h) (fun φ _ ⟨hφ, hp⟩ => ⟨by omega, hp⟩) ht (fun _ _ h => h)
  obtain ⟨_, hinv⟩ := sgrid_ext_sound (Kw := Kw) (ss := ss) (sp := sp) adList_all_b32 hm8 hsafe g hsteps
  intro a hfar_mem
  change g.global.rd a = M₀.rd a
  have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
    dsimp only [Addr] at *
    rcases h with h | h
    · right; exact_mod_cast h
    · left; exact_mod_cast h
  exact hinv.mem.rd_eq_of_far8 hm8 hfar_aw (fun base d lo hi => hNoStraddle a base d lo hi)

/-- **Safe-Domain Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem** for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`):
Under `SafePagedMqaLaunch` (+ exact `.w32` cell layout for `schedule_meta`, `context_lens`, and
`block_table`), proves **both**:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op`
   (every in-flight TMA read stays strictly inside `InputCellOf`, covering `tensor_map_q`,
   `tensor_map_weights`, 3D `tensor_map_kv`, and 2D `tensor_map_kv_scales`). -/
theorem sgrid_frame_and_footprint_safe
    {L : Launch 𝕜} {regs : Fin L.nctaid.size → Fin 640 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hSafe : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafePagedMqaLaunch L sz i)
    (hm8 : M₀.CellsLe8)
    (hNoStraddle : ∀ a base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hSchedCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ (sm : Fin (sz.S + 1)) (col : Fin 2),
        ∃ v, M₀.rd ((paramInt L 48 .w64).toNat + (sm.val * 2 + col.val) * 4) = some ⟨.w32, v⟩)
    (hCtxCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ b : Fin sz.B, ∃ v, M₀.rd ((paramInt L 16 .w64).toNat + b.val * 4) = some ⟨.w32, v⟩)
    (hBtCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ (b : Fin sz.B) (k : Fin sz.MB),
        ∃ v, M₀.rd ((paramInt L 32 .w64).toNat + (b.val * (paramInt L 8 .w32).toNat + k.val) * 4) = some ⟨.w32, v⟩ ∧
          v.Fits .w32)
    {g : SGridConfig 𝕜 L.nctaid.size 640}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (InputCellOf L M₀) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, _, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, _⟩ := hSp'
  have F₀ := extract_concrete_pre hL hSp hpre₀
  have T₀ := extract_concrete_tma hSp hpre₀ F₀
  have hSafe₀ := hSafe sz₀ s₀ i₀ hpre₀
  have hc_lt_S : ∀ c : Fin L.nctaid.size, c.val < sz₀.S := fun c => by
    have hlt := c.isLt
    simp only [Dim3.size, F₀.hgx, F₀.hgy, F₀.hgz, Nat.mul_one] at hlt; exact hlt
  let ctaTrips (c : Fin L.nctaid.size) : Nat :=
    let sm : Fin sz₀.S := ⟨c.val, hc_lt_S c⟩
    linIdx i₀ (i₀.schedule_meta sm.succ 0) (i₀.schedule_meta sm.succ 1) -
    linIdx i₀ (i₀.schedule_meta sm.castSucc 0) (i₀.schedule_meta sm.castSucc 1)
  let Kw : Fin L.nctaid.size → Nat → Nat := fun c w => if w < 16 then 2 else 2 + ctaTrips c
  let ss : Fin L.nctaid.size → Nat → Nat → Nat := fun _ _ φ =>
    if φ = 0 then 17 else if φ = 1 then 42 else 258
  let sp : Fin L.nctaid.size → Nat → Nat → Val 𝕜 → Prop := fun _ w φ v =>
    if φ = 0 then v.bits? .w32 = some (w : ℤ) ∧ v.Fits .w32
    else if φ = 1 then v.bits? .w32 = some ((roleIdOfWarp w : ℕ) : ℤ) ∧ v.Fits .w32
    else ValidPage L M₀ v
  have hsafe : ∀ (c : Fin L.nctaid.size) (tid : Fin 640),
      SafeStmtExt (L.cta c.val) M₀ tid.val (OutputCellOf L M₀) (InputCellOf L M₀) adList
        (Kw c (tid.val / 32)) (ss c (tid.val / 32)) (sp c (tid.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => Kw c (tid.val / 32) ≤ φ) := by
    intro c tid
    let sm : Fin sz₀.S := ⟨c.val, hc_lt_S c⟩
    obtain ⟨⟨hsq, _⟩, _, _⟩ := sched_bounds F₀.hNn F₀.hSPLIT F₀.hSched hSafe₀ sm
    have hK2 : 2 ≤ Kw c (tid.val / 32) := by dsimp only [Kw]; split_ifs <;> omega
    have hKmath : tid.val < 512 → Kw c (tid.val / 32) = 2 := fun h => by
      dsimp only [Kw]; split_ifs <;> omega
    refine full_body_safe_aux body preCert_eq mathCert_eq body_asyncDsts_sub
      hL hSp hpre₀ F₀ hSafe₀ hNoStraddle (hSchedCells sz₀ s₀ i₀ hpre₀) (hCtxCells sz₀ s₀ i₀ hpre₀)
      c tid sm rfl hsq hK2 hKmath rfl rfl (fun _ => rfl) (fun _ => by simp [sp]) (fun _ => by simp [sp]) ?_
    intro s0 s1 s2 s3 s4 c13 sTma sMath sRet hst h512 hadTma
    have htf : extractTmaFootprintCert (.seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq (.ite c13 sTma sMath) sRet)))))) =
        some expectedTmaFootprintCert := by rw [← hst]; exact tmaFootprintCert_eq
    have hKtma : Kw c (tid.val / 32) = 2 + ctaTrips c := by dsimp only [Kw]; split_ifs <;> omega
    rw [hKtma]
    exact tma_branch_safe_footprint_aux (ss := ss c (tid.val / 32)) (sp := sp c (tid.val / 32))
      sTma hL hSp hpre₀ F₀ T₀ hSafe hNoStraddle (hCtxCells sz₀ s₀ i₀ hpre₀) (hBtCells sz₀ s₀ i₀ hpre₀)
      c tid h512 sm rfl hsq (fun k => by simp [ss, show 2 + k ≠ 0 by omega, show 2 + k ≠ 1 by omega])
      (fun k v => by simp [sp, show 2 + k ≠ 0 by omega, show 2 + k ≠ 1 by omega]) hadTma
      (fun _ _ _ _ _ _ _ _ => htf)
  obtain ⟨_, hinv⟩ := sgrid_ext_sound (Kw := Kw) (ss := ss) (sp := sp) adList_all_b32 hm8 hsafe g hsteps
  refine ⟨fun a hfar_mem => ?_,
    fun c op hop => asyncOpAllowed_mono_ad_local (fun p hp => by rw [← adList_eq] at hp; exact List.mem_eraseDups.mp hp) (hinv.inflight c op hop)⟩
  change g.global.rd a = M₀.rd a
  have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
    dsimp only [Addr] at *
    rcases h with h | h
    · right; exact_mod_cast h
    · left; exact_mod_cast h
  exact hinv.mem.rd_eq_of_far8 hm8 hfar_aw (fun base d lo hi => hNoStraddle a base d lo hi)

end PublicTheorems

#print axioms sgrid_frame
#print axioms sgrid_frame_and_footprint_safe

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Concrete
