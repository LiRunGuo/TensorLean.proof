import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.FootprintCertExt
import Reconstruct.SummaryTactic
import Reconstruct.StructuralReplay

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnFwdCombine` (`e190de16ea`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled `sm90` PTX
of `cutlass::device_kernel<flash::FlashAttnFwdCombine<(16,64), kLogMaxSplits=8, 256, 1, Is_even_K=0, Varlen=1, bf16, fp32, Sm90>>`
directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for standard non-dynamic `Varlen=1` launches (`scheduler_params.algo = 0` (`STANDARD`),
`params.num_splits_dynamic_ptr = 0`, `params.varlen_batch_idx_ptr = 0`, covering BOTH
`params.seqused = 0` and `params.seqused ≠ 0` with `cu_seqlens[b]`, `cu_seqlens[b+1]`, and
`seqused[b]` read-only `.w32` loads tracked via `Reconstruct.FootprintCertExt` and on-device
CUTLASS `FastDivmod(seqlen)` verified from first principles).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«e190de16ea».Concrete

/-! ## 1. Compiled PTX & Structural Kernel-Checked `fpExecStmtExt` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def tEq32 (off : Nat) : SymTerm := .app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param off .w32)) (.const 0)
private def tEq64 (off : Nat) : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)

private def assumesBase : List (SymTerm × Bool) := [
  (tEq32 288, true),
  (tEq64 224, true),
  (tEq64 216, true),
  (tEq64 200, false)
]

private def assumesNoSeq : List (SymTerm × Bool) := assumesBase ++ [(tEq64 208, true)]
private def assumesWithSeq : List (SymTerm × Bool) := assumesBase ++ [(tEq64 208, false)]

private def roHintsNoSeq : List FpRoLoadHint := [
  { site := 172, varIds := [100] },
  { site := 180, varIds := [101] },
  { site := 181, varIds := [102] }
]

private def roHintsWithSeq : List FpRoLoadHint := [
  { site := 172, varIds := [100] },
  { site := 177, varIds := [103] }
]

private def tRoCuAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64))
    (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4))

private def tRoCuNextAddr : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) tRoCuAddr (.const 4)

private def tRoSeqAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 208 .w64))
    (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4))

private def tSeqNoSeq : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.iter 102)) (.var (.iter 101))

private def tSeqWithSeq : SymTerm := .var (.iter 103)

private def tRowDiv : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 28))

private def tRow : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 4))
    (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const 4))

private def tColMod : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.ibin .and ⟨.b, .w32⟩) tRowDiv (.const 4294967280))

private def tCol4 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) tColMod (.const 2)

private def tLimit (tSeqlen : SymTerm) : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) tSeqlen

private def tLimPlus15 (tSeqlen : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (tLimit tSeqlen) (.const 15)

private def cxGuard (tSeqlen : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
    (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (tLimPlus15 tSeqlen)
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31))
          (.const 28)))
      (.const 4)))

-- On-device CUTLASS `FastDivmod(d)` DAG (exact match to compiled sm90 PTX)
private def bitTest32 (td : SymTerm) (mask : ℤ) : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) td (.const mask)) (.const 0)

private def bitTest15 (td : SymTerm) : SymTerm :=
  .app2 (.setp .lt ⟨.s, .w16⟩) (.app1 (.cvt false .w32 false .w16 .w16) td) (.const 0)

private def tClzChain (td : SymTerm) : List ℕ → SymTerm → SymTerm
  | [], rest => rest
  | k :: ks, rest =>
    .app3 .selp (bitTest32 td ((2 ^ k : ℕ) : ℤ)) (.const ((31 - k : ℕ) : ℤ)) (tClzChain td ks rest)

private def clzLoBits : List ℕ := [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
private def clzHiBits : List ℕ := [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16]

private def tClz32 (td : SymTerm) : SymTerm :=
  let s31 := .app3 .selp (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) td (.const 1)) (.const 1)) (.const 31) (.const 32)
  let s17 := tClzChain td clzLoBits s31
  let s16 := .app3 .selp (bitTest15 td) (.const 16) s17
  let s1  := tClzChain td clzHiBits s16
  .app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) td (.const 0)) (.const 0) s1

private def tLogBase (td : SymTerm) : SymTerm :=
  .app3 .selp
    (.app2 (.setp .eq ⟨.s, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) td (.const 4294967295)) td)
      (.const 0))
    (.const 31) (.const 32)

private def tShiftP (td : SymTerm) : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (tLogBase td) (tClz32 td)

private def tFdmMult (td : SymTerm) : SymTerm :=
  let d64 := .app1 (.cvt false .w32 false .w64 .w64) td
  let sh  := .app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 31)
  let num := .app2 (.ibin .add ⟨.s, .w64⟩)
               (.app2 (.ibin .add ⟨.s, .w64⟩) d64 (.app2 (.shl ⟨.b, .w64⟩) (.const 1) sh))
               (.const 18446744073709551615)
  let hiZ := .app2 (.setp .eq ⟨.s, .w64⟩)
               (.app2 (.ibin .and ⟨.b, .w64⟩) num (.const 18446744069414584320))
               (.const 0)
  let q32 := .app1 (.cvt false .w32 false .w64 .w64)
               (.app2 (.ibin .div ⟨.u, .w32⟩)
                 (.app1 (.cvt false .w64 false .w32 .w32) num)
                 (.app1 (.cvt false .w64 false .w32 .w32) d64))
  let q64 := .app2 (.ibin .div ⟨.u, .w64⟩) num d64
  let q   := .app1 (.cvt false .w64 false .w32 .w32) (.app3 .selp hiZ q32 q64)
  .app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) td (.const 1)) (.const 0) q

private def tFdmShift (td : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) td (.const 1))
    (.const 0)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 4294967295))

private def tHead (tSeqlen : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) tSeqlen (.const 1))
    tRow
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .mulHi ⟨.u, .w32⟩) tRow (tFdmMult tSeqlen))
      (tFdmShift tSeqlen))

private def tSeq (tSeqlen : SymTerm) : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tRow
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (tHead tSeqlen) tSeqlen)

private def tHeadG (tSeqlen : SymTerm) : SymTerm :=
  .app3 .selp
    (.app2 (.setp .lt ⟨.s, .w32⟩) tRow (tLimit tSeqlen))
    (tHead tSeqlen)
    (.const 4294967295)

private def semGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidZ))
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidZ)) (.const 4294967295)))
      (.app2 (.pbin .or)
        (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY))
          (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidY)) (.const 4294967295)))
        (.app2 (.pbin .or)
          (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
            (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidX)) (.const 4294967295)))
          (.app2 (.pbin .or)
            (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 0))
            (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 232 .w64)) (.const 0))))))

private def lseGuard (tSeqlen : SymTerm) : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) tColMod (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) tRow (tLimit tSeqlen)))

private def lseAddr (tSeqlen : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 152 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) (tHead tSeqlen)))
          (.var (.iter 100)))
        (.app1 (.cvt true .w32 true .w64 .w64) (tSeq tSeqlen)))
      (.const 2))

private def oGuard (tSeqlen : SymTerm) : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .lt ⟨.s, .w32⟩) (tHeadG tSeqlen) (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) tCol4
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32))
          (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)))))

private def oAddr (tSeqlen : SymTerm) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)))
            (.app1 (.cvt true .w32 true .w64 .w64) tCol4))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 100))
              (.app1 (.cvt true .w32 true .w64 .w64) (tSeq tSeqlen)))))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) (tHeadG tSeqlen))))
      (.const 1))

private abbrev RoProj := SymTerm × ITy × Width × List Nat

private def projectRo (ro : SymRoLoad) : RoProj :=
  (ro.addr, ro.loadTy, ro.dstWidth, ro.varIds)

private structure ExtractedFp where
  exited   : Bool
  shfls    : List SymShflVC
  loops    : List SymLoopVCExt
  roLoads  : List RoProj
  semPc0   : Option SymTerm
  semAddr  : SymTerm
  semW     : Width
  semCnt   : Nat
  lsePc0   : Option SymTerm
  lsePcCx  : Option SymTerm
  lseAddr  : SymTerm
  lseW     : Width
  lseCnt   : Nat
  oPc0     : Option SymTerm
  oPcCx    : Option SymTerm
  oAddr    : SymTerm
  oW       : Width
  oCnt     : Nat

private def extractFp (lseCxIdx oCxIdx : Nat) (o : Option FpExecOutExt) : Option ExtractedFp :=
  match o with
  | some out =>
    match out.ops with
    | [.memStore _ pcSem addrSem wSem cntSem,
       .memStore _ pcLse addrLse wLse cntLse,
       .memStore _ pcO   addrO   wO   cntO] =>
      some {
        exited  := out.exited, shfls := out.shfls, loops := out.loops,
        roLoads := out.roLoads.map projectRo,
        semPc0  := pcSem[0]?, semAddr := addrSem, semW := wSem, semCnt := cntSem,
        lsePc0  := pcLse[0]?, lsePcCx := pcLse[lseCxIdx]?, lseAddr := addrLse, lseW := wLse, lseCnt := cntLse,
        oPc0    := pcO[0]?,   oPcCx   := pcO[oCxIdx]?,     oAddr   := addrO,   oW   := wO,   oCnt   := cntO
      }
    | _ => none
  | none => none

private def expectedRoNoSeq : List RoProj := [
  (tRoCuAddr,     ⟨.s, .w32⟩, .w64, [100]),
  (tRoCuAddr,     ⟨.u, .w32⟩, .w32, [101]),
  (tRoCuNextAddr, ⟨.u, .w32⟩, .w32, [102])
]

private def expectedRoWithSeq : List RoProj := [
  (tRoCuAddr,  ⟨.s, .w32⟩, .w64, [100]),
  (tRoSeqAddr, ⟨.u, .w32⟩, .w32, [103])
]

private def expectedExtracted (tSeqlen : SymTerm) (ros : List RoProj) : ExtractedFp := {
  exited  := true, shfls := [], loops := [], roLoads := ros,
  semPc0  := some semGuard, semAddr := .var (.param 232 .w64), semW := .w32, semCnt := 1,
  lsePc0  := some (lseGuard tSeqlen), lsePcCx := some (cxGuard tSeqlen), lseAddr := lseAddr tSeqlen, lseW := .w32, lseCnt := 1,
  oPc0    := some (oGuard tSeqlen),   oPcCx   := some (cxGuard tSeqlen), oAddr   := oAddr tSeqlen,   oW   := .w32, oCnt   := 2
}

set_option maxHeartbeats 16000000 in
private theorem fp_noSeq_extracted :
    extractFp 4 3 (fpExecStmtExt adList [] assumesNoSeq roHintsNoSeq [] .empty [] 0 body) =
      some (expectedExtracted tSeqNoSeq expectedRoNoSeq) := rfl

set_option maxHeartbeats 16000000 in
private theorem fp_withSeq_extracted :
    extractFp 4 3 (fpExecStmtExt adList [] assumesWithSeq roHintsWithSeq [] .empty [] 0 body) =
      some (expectedExtracted tSeqWithSeq expectedRoWithSeq) := rfl

private theorem of_extractFp {lseCxIdx oCxIdx : Nat} {o : Option FpExecOutExt}
    {tSeqlen : SymTerm} {ros : List RoProj}
    (h : extractFp lseCxIdx oCxIdx o = some (expectedExtracted tSeqlen ros)) :
    ∃ out, o = some out ∧
      out.exited = true ∧ out.shfls = [] ∧ out.loops = [] ∧
      (∀ ro ∈ out.roLoads, projectRo ro ∈ ros) ∧
      ∀ op ∈ out.ops,
        (∃ site pc, op = .memStore site pc (.var (.param 232 .w64)) .w32 1 ∧ pc[0]? = some semGuard) ∨
        (∃ site pc, op = .memStore site pc (lseAddr tSeqlen) .w32 1 ∧
          pc[0]? = some (lseGuard tSeqlen) ∧ pc[lseCxIdx]? = some (cxGuard tSeqlen)) ∨
        (∃ site pc, op = .memStore site pc (oAddr tSeqlen) .w32 2 ∧
          pc[0]? = some (oGuard tSeqlen) ∧ pc[oCxIdx]? = some (cxGuard tSeqlen)) := by
  cases o with
  | none => cases h
  | some out =>
    unfold extractFp at h
    dsimp only at h
    cases hops : out.ops with
    | nil => rw [hops] at h; cases h
    | cons op0 r0 =>
      cases op0 with
      | load _ _ _ _ _ | store _ _ _ _ _ => rw [hops] at h; cases h
      | memStore s0 pc0 a0 w0 c0 =>
        cases r0 with
        | nil => rw [hops] at h; cases h
        | cons op1 r1 =>
          cases op1 with
          | load _ _ _ _ _ | store _ _ _ _ _ => rw [hops] at h; cases h
          | memStore s1 pc1 a1 w1 c1 =>
            cases r1 with
            | nil => rw [hops] at h; cases h
            | cons op2 r2 =>
              cases op2 with
              | load _ _ _ _ _ | store _ _ _ _ _ => rw [hops] at h; cases h
              | memStore s2 pc2 a2 w2 c2 =>
                cases r2 with
                | cons _ _ => rw [hops] at h; cases h
                | nil =>
                  rw [hops] at h
                  injection h with h
                  dsimp only [expectedExtracted] at h
                  have hex  : out.exited = true := congrArg ExtractedFp.exited h
                  have hsh  : out.shfls = [] := congrArg ExtractedFp.shfls h
                  have hlp  : out.loops = [] := congrArg ExtractedFp.loops h
                  have hro  : out.roLoads.map projectRo = ros := congrArg ExtractedFp.roLoads h
                  have hs0  : pc0[0]? = some semGuard := congrArg ExtractedFp.semPc0 h
                  have ha0  : a0 = .var (.param 232 .w64) := congrArg ExtractedFp.semAddr h
                  have hw0  : w0 = .w32 := congrArg ExtractedFp.semW h
                  have hc0  : c0 = 1 := congrArg ExtractedFp.semCnt h
                  have hl0  : pc1[0]? = some (lseGuard tSeqlen) := congrArg ExtractedFp.lsePc0 h
                  have hlc  : pc1[lseCxIdx]? = some (cxGuard tSeqlen) := congrArg ExtractedFp.lsePcCx h
                  have ha1  : a1 = lseAddr tSeqlen := congrArg ExtractedFp.lseAddr h
                  have hw1  : w1 = .w32 := congrArg ExtractedFp.lseW h
                  have hc1  : c1 = 1 := congrArg ExtractedFp.lseCnt h
                  have ho0  : pc2[0]? = some (oGuard tSeqlen) := congrArg ExtractedFp.oPc0 h
                  have hoc  : pc2[oCxIdx]? = some (cxGuard tSeqlen) := congrArg ExtractedFp.oPcCx h
                  have ha2  : a2 = oAddr tSeqlen := congrArg ExtractedFp.oAddr h
                  have hw2  : w2 = .w32 := congrArg ExtractedFp.oW h
                  have hc2  : c2 = 2 := congrArg ExtractedFp.oCnt h
                  subst ha0; subst hw0; subst hc0
                  subst ha1; subst hw1; subst hc1
                  subst ha2; subst hw2; subst hc2
                  refine ⟨out, rfl, hex, hsh, hlp, fun ro hmem => hro ▸ List.mem_map_of_mem hmem, fun op hop => ?_⟩
                  rw [hops] at hop
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                  rcases hop with rfl | rfl | rfl
                  · exact Or.inl ⟨s0, pc0, rfl, hs0⟩
                  · exact Or.inr (Or.inl ⟨s1, pc1, rfl, hl0, hlc⟩)
                  · exact Or.inr (Or.inr ⟨s2, pc2, rfl, ho0, hoc⟩)

/-! ## 2. Pure-Integer `SymTerm` Evaluation & On-Device `FastDivmod` Proof -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b => !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c => (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c
  | .unknown => false

private theorem evalVal_eq_map_int_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureInt t = true →
      t.evalVal (fun v => (env v).map Val.int) M₀ = (t.eval env).map Val.int
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by cases h
  | .app1 f a, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData env (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    have hcut : ∀ s w, f ≠ .cutValue s w := by intro s w heq; subst heq; cases h.1.1.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      cases hb : b.eval env with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int h.1.1.1 hcut _ M₀ za zb
  | .app3 f a b c, h => by
    simp only [isPureInt, Bool.and_eq_true] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihc := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    cases f with
    | selp =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq]
        split_ifs <;> rfl
    | madLo _ | madWide _ | bfe _ | prmt =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        cases hb : b.eval env with
        | none => rfl
        | some zb =>
          cases hc : c.eval env with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int (𝕜 := 𝕜) rfl za zb zc
    | _ => cases h.1.1.1

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_of_evalInt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M₀ t = some z) : t.evalVal env M₀ = some (.int z) := by
  unfold evalInt at h
  cases hv : t.evalVal env M₀ with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | int z' => simp at h; subst h; rfl
    | num _ _ | pair _ _ => simp at h

private theorem eval_of_evalInt_pure {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map Val.int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; injection hv with hv; injection hv with hv; subst hv; rfl

private theorem evalInt_const (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (c : ℤ) :
    evalInt env M₀ (.const c) = some c := rfl

private theorem evalInt_pnot {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {z : ℤ}
    (ha : evalInt env M₀ a = some z) (hz : z = 0 ∨ z = 1) :
    evalInt env M₀ (.app1 .pnot a) = some (if z = 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some, Option.some.injEq]
  rcases hz with rfl | rfl <;> rfl

private theorem evalInt_pbin_or {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.pbin .or) a b) = some (if ((x == 1) || (y == 1)) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq]

private theorem evalInt_setp_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (c : Cmp)
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (toSigned .w32 x) (toSigned .w32 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Option.map_some]

private theorem evalInt_setp_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (c : Cmp)
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, .w64⟩) a b) =
      some (if c.eval (toSigned .w64 x) (toSigned .w64 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Option.map_some]

private theorem evalInt_setp_s64_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt_setp_s64 .eq ha (evalInt_const env M₀ 0)]
  congr 1
  have hts0 : toSigned .w64 0 = 0 := by decide
  have hiff : toSigned .w64 x = 0 ↔ x = 0 := by
    dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp [Cmp.eval, hts0, hiff]

private theorem evalInt_setp_s32_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt_setp_s32 .eq ha (evalInt_const env M₀ 0)]
  congr 1
  have hts0 : toSigned .w32 0 = 0 := by decide
  have hiff : toSigned .w32 x = 0 ↔ x = 0 := by
    dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp [Cmp.eval, hts0, hiff]

private theorem evalInt_selp {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {p a b : SymTerm} {zp za zb : ℤ}
    (hp : evalInt env M₀ p = some zp) (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp p a b) = some (if zp = 1 then za else zb) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hp, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some]
  by_cases h : zp = 1
  · subst h; simp
  · simp [h]

private theorem evalInt_add32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w32 x + toSigned .w32 y) % 2 ^ 32 = (x + y) % 2 ^ 32
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

private theorem evalInt_sub32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w32 x - toSigned .w32 y) % 2 ^ 32 = (x - y) % 2 ^ 32
  rw [Int.sub_emod, hmod x, hmod y, ← Int.sub_emod]

private theorem evalInt_mulLo32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) (hxy : x * y < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]; exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hxy

private theorem evalInt_shl32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (bas : Basic)
    {a : SymTerm} {x : ℤ} {k : ℕ} (hk : k ≤ 32) (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shl ⟨bas, .w32⟩) a (.const (k : ℤ))) = some ((x * 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]

private theorem evalInt_shr32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (bas : Basic)
    {a : SymTerm} {x : ℤ} {k : ℕ} (hk : k ≤ 32) (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shr ⟨bas, .w32⟩) a (.const (k : ℤ))) =
      some (((if bas = .s then toSigned .w32 x else x) / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]

private theorem evalInt_and_b32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℕ} (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a b) = some ((x &&& y : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]
  have hxm : ((x : ℤ) % 2 ^ 32).toNat = x := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) (by omega), Int.toNat_natCast]
  have hym : ((y : ℤ) % 2 ^ 32).toNat = y := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg y) (by omega), Int.toNat_natCast]
  rw [hxm, hym]
  have hle : x &&& y ≤ x := Nat.and_le_left
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_and_mask_low4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {t : ℕ} (ha : evalInt env M₀ a = some (t : ℤ)) (ht : t < 256) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 4294967280)) = some (((t / 16) * 16 : ℕ) : ℤ) := by
  have h := evalInt_and_b32 ha (evalInt_const env M₀ 4294967280) (by omega) (by decide)
  rw [h]; congr 1
  have hbit : ∀ k : Fin 256, k.val &&& 4294967280 = (k.val / 16) * 16 := by decide
  exact_mod_cast hbit ⟨t, ht⟩

private theorem evalInt_mulWide_s32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℕ} (ha : evalInt env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 31)
    (c : ℕ) (hc : c < 2 ^ 31) :
    evalInt env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) a (.const (c : ℤ))) = some ((x : ℤ) * (c : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 (x : ℤ) = (x : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sc : toSigned .w32 (c : ℤ) = (c : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sc]
  have hlt : (x : ℤ) * (c : ℤ) < 2 ^ 64 := by
    have : (x : ℤ) * (c : ℤ) < 2 ^ 31 * 2 ^ 31 := by nlinarith
    omega
  exact Int.emod_eq_of_lt (mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg c)) hlt

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    ne_eq, not_true_eq_false, and_false, Width.bits, Option.map_some, Option.some.injEq]
  have hts : toSigned .w32 (x % 2 ^ 32) = x := by
    rw [Int.emod_eq_of_lt hx0 (by omega)]; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [hts, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
    false_and, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) = some (x % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
    false_and, ↓reduceIte, Option.map_some, Option.some.injEq]
  have h1 : (x % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 32 := by
    have hd : (2 ^ 32 : ℤ) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
    exact Int.emod_emod_of_dvd x hd
  rw [h1, Int.emod_emod]

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

private theorem evalInt_add64_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ} (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

private theorem evalInt_shl64_1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) a (.const 1)) = some ((x * 2) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Option.map_some, Option.some.injEq]
  rfl

private theorem evalInt_shl64_2 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) a (.const 2)) = some ((x * 4) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
    Option.map_some, Option.some.injEq]
  rfl

-- Bit-level & on-device CUTLASS `FastDivmod(d)` lemmas

private theorem nat_lt_pow_succ_log2 (d : ℕ) (hd : 1 ≤ d) : d < 2 ^ (Nat.log2 d + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

private theorem nat_testBit_eq_false_of_lt {d k : ℕ} (hlt : d < 2 ^ k) : d.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl

private theorem evalInt_bitTest32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d k : ℕ} (hd : evalInt env M₀ td = some (d : ℤ))
    (hdlt : d < 2 ^ 31) (hk : k ≤ 30) :
    evalInt env M₀ (bitTest32 td ((2 ^ k : ℕ) : ℤ)) =
      some (if d.testBit k then 1 else 0) := by
  unfold bitTest32
  have h2k : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hand := evalInt_and_b32 hd (evalInt_const env M₀ ((2 ^ k : ℕ) : ℤ)) (by omega) h2k
  rw [evalInt_setp_s32 .ne hand (evalInt_const env M₀ 0)]
  have hle : d &&& 2 ^ k ≤ d := Nat.and_le_left
  have hs : toSigned .w32 ((d &&& 2 ^ k : ℕ) : ℤ) = ((d &&& 2 ^ k : ℕ) : ℤ) := by
    dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have s0 : toSigned .w32 0 = 0 := by decide
  rw [hs, s0]
  congr 1
  have hiff : (d &&& 2 ^ k) ≠ 0 ↔ d.testBit k = true := by
    constructor
    · intro hne
      by_contra htb
      have htb' : d.testBit k = false := Bool.eq_false_iff.mpr htb
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hik : k = i
      · subst hik; simp [htb']
      · simp [hik]
    · intro htb h0
      have := congrArg (fun n => n.testBit k) h0
      simp [Nat.testBit_and, Nat.testBit_two_pow, htb] at this
  by_cases ht : d.testBit k = true
  · have hneN : d &&& 2 ^ k ≠ 0 := hiff.mpr ht
    simp [Cmp.eval, ht, hneN]
  · have heq : d &&& 2 ^ k = 0 := by
      by_contra hne; exact ht (hiff.mp hne)
    simp [Cmp.eval, ht, heq]

private theorem evalInt_bitTest15 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d : ℕ} (hd : evalInt env M₀ td = some (d : ℤ)) (hdlt : d < 2 ^ 31) :
    evalInt env M₀ (bitTest15 td) = some (if d.testBit 15 then 1 else 0) := by
  unfold bitTest15
  have hcvt : evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16) td) = some ((d % 2 ^ 16 : ℕ) : ℤ) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hd]
    simp only [Option.bind_eq_bind, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
      false_and, Option.map_some, Option.some.injEq]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg d) (by omega)]
    have h1 : (d : ℤ) % 2 ^ 16 = ((d % 2 ^ 16 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod d (2 ^ 16)).symm
    rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hcvt]
  simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have s0 : toSigned .w16 0 = 0 := by decide
  rw [s0]
  have htb : d.testBit 15 = true ↔ 2 ^ 15 ≤ d % 2 ^ 16 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : d / 2 ^ 15 % 2 = (d % 2 ^ 16) / 2 ^ 15 := by omega
    rw [hdiv]; simp only [decide_eq_true_eq]; omega
  have hts : toSigned .w16 ((d % 2 ^ 16 : ℕ) : ℤ) < 0 ↔ 2 ^ 15 ≤ d % 2 ^ 16 := by
    dsimp [toSigned, Width.bits]
    split_ifs <;> omega
  by_cases h : d.testBit 15 = true
  · have hlt : toSigned .w16 ((d % 2 ^ 16 : ℕ) : ℤ) < 0 := hts.mpr (htb.mp h)
    simp only [h, hlt, decide_true, ↓reduceIte]
  · have hnlt : ¬ (toSigned .w16 ((d % 2 ^ 16 : ℕ) : ℤ) < 0) := fun hc => h (htb.mpr (hts.mp hc))
    simp only [h, hnlt, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem testBit_log2_high (d k : ℕ) (hd : 1 ≤ d) (hgt : Nat.log2 d < k) :
    d.testBit k = false := by
  have hlt : d < 2 ^ k := lt_of_lt_of_le (nat_lt_pow_succ_log2 d hd)
    (Nat.pow_le_pow_right (by decide) hgt)
  exact nat_testBit_eq_false_of_lt hlt

private theorem testBit_log2_self (d : ℕ) (hd : 1 ≤ d) :
    d.testBit (Nat.log2 d) = true := by
  have h1 : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le (by omega)
  have h2 : d < 2 ^ (Nat.log2 d + 1) := nat_lt_pow_succ_log2 d hd
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hq : d / 2 ^ Nat.log2 d = 1 := by
    have hpow : 2 ^ (Nat.log2 d + 1) = 2 * 2 ^ Nat.log2 d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ Nat.log2 d := Nat.pow_pos (by decide)
    apply le_antisymm
    · have : d / 2 ^ Nat.log2 d < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith)
      omega
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
  rw [hq]

private theorem clz_step_val (d k : ℕ) (hd : 1 ≤ d) (hrem : ℤ)
    (hbelow : Nat.log2 d < k → hrem = ((31 - Nat.log2 d : ℕ) : ℤ))
    (hle : Nat.log2 d ≤ k) :
    (if (if d.testBit k then (1 : ℤ) else 0) = 1 then ((31 - k : ℕ) : ℤ) else hrem) =
      ((31 - Nat.log2 d : ℕ) : ℤ) := by
  by_cases heq : Nat.log2 d = k
  · subst heq; simp [testBit_log2_self d hd]
  · have hlt : Nat.log2 d < k := by omega
    simp [testBit_log2_high d k hd hlt, hbelow hlt]

private theorem evalInt_clzChain {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d : ℕ} (hd : evalInt env M₀ td = some (d : ℤ))
    (hdpos : 1 ≤ d) (hdlt : d < 2 ^ 31) :
    ∀ (ks : List ℕ) (hi lo : ℕ) (tRest : SymTerm) (r : ℤ),
      ks = (List.range (hi - lo)).reverse.map (· + (lo + 1)) →
      hi ≤ 30 → lo ≤ hi →
      evalInt env M₀ tRest = some r →
      (Nat.log2 d ≤ lo → r = ((31 - Nat.log2 d : ℕ) : ℤ)) →
      ∃ r', evalInt env M₀ (tClzChain td ks tRest) = some r' ∧
        (Nat.log2 d ≤ hi → r' = ((31 - Nat.log2 d : ℕ) : ℤ)) := by
  intro ks
  induction ks with
  | nil =>
    intro hi lo tRest r hks _ hle hr hbel
    have heq : hi = lo := by
      have hlen := congrArg List.length hks
      simp at hlen; omega
    subst heq
    exact ⟨r, hr, hbel⟩
  | cons k rest ih =>
    intro hi lo tRest r hks hhi hlo hr hbel
    have hgt : lo < hi := by
      by_contra hc; have : hi - lo = 0 := by omega
      rw [this] at hks; simp at hks
    have hsplit : hi - lo = (hi - 1 - lo) + 1 := by omega
    rw [hsplit, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons] at hks
    injection hks with hk hrest
    have hk_eq : k = hi := by omega
    subst hi
    obtain ⟨rRest, heRest, hoRest⟩ := ih (k - 1) lo tRest r hrest (by omega) (by omega) hr hbel
    refine ⟨_, evalInt_selp (evalInt_bitTest32 hd hdlt hhi) (evalInt_const env M₀ _) heRest, fun hle => ?_⟩
    exact clz_step_val d k hdpos rRest (fun hlt => hoRest (by omega)) hle

private theorem evalInt_clz32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d : ℕ} (hd : evalInt env M₀ td = some (d : ℤ))
    (hdpos : 1 ≤ d) (hdlt : d < 2 ^ 31) :
    evalInt env M₀ (tClz32 td) = some ((31 - Nat.log2 d : ℕ) : ℤ) := by
  have hL30 : Nat.log2 d ≤ 30 := by
    by_contra h
    have h1 : 2 ^ 31 ≤ 2 ^ Nat.log2 d := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le (by omega)
    omega
  unfold tClz32
  have hb0 : evalInt env M₀ (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) td (.const 1)) (.const 1)) =
      some (if d.testBit 0 then 1 else 0) := by
    have hand := evalInt_and_b32 hd (evalInt_const env M₀ 1) (by omega) (by decide)
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hand]
    simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, ITy.read,
      reduceCtorEq, Option.map_some, Option.some.injEq]
    have htb : d.testBit 0 = true ↔ d &&& 1 = 1 := by
      rw [Nat.testBit_zero, Nat.and_one_is_mod]; simp [decide_eq_true_eq]
    by_cases h : d.testBit 0 = true
    · simp [h, htb.mp h]
    · have hne : d &&& 1 ≠ 1 := fun hc => h (htb.mpr hc)
      have hneZ : ((d &&& 1 : ℕ) : ℤ) ≠ 1 := by exact_mod_cast hne
      simp only [h, hneZ, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hs31 := evalInt_selp hb0 (evalInt_const env M₀ 31) (evalInt_const env M₀ 32)
  have h0_ok : Nat.log2 d ≤ 0 → (if (if d.testBit 0 then (1 : ℤ) else 0) = 1 then (31 : ℤ) else 32) = ((31 - Nat.log2 d : ℕ) : ℤ) := by
    intro hle; have h0 : Nat.log2 d = 0 := by omega
    rw [h0]; have := testBit_log2_self d hdpos; rw [h0] at this; simp [this]
  obtain ⟨r17, he17, ho17⟩ := evalInt_clzChain hd hdpos hdlt clzLoBits 14 0 _ _ rfl (by decide) (by decide) hs31 h0_ok
  have he16 := evalInt_selp (evalInt_bitTest15 hd hdlt) (evalInt_const env M₀ 16) he17
  have ho16 : Nat.log2 d ≤ 15 → (if (if d.testBit 15 then (1 : ℤ) else 0) = 1 then (16 : ℤ) else r17) = ((31 - Nat.log2 d : ℕ) : ℤ) :=
    fun hle => clz_step_val d 15 hdpos r17 (fun h => ho17 (by omega)) hle
  obtain ⟨r1, he1, ho1⟩ := evalInt_clzChain hd hdpos hdlt clzHiBits 30 15 _ _ rfl (by decide) (by decide) he16 ho16
  have hneg : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) td (.const 0)) = some 0 := by
    rw [evalInt_setp_s32 .lt hd (evalInt_const env M₀ 0)]
    have sd : toSigned .w32 (d : ℤ) = (d : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have s0 : toSigned .w32 0 = 0 := by decide
    rw [sd, s0]; simp [Cmp.eval, show ¬ ((d : ℤ) < 0) by omega]
  rw [evalInt_selp hneg (evalInt_const env M₀ 0) he1]
  simp only [show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, ho1 hL30]

private theorem evalInt_shiftP {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d : ℕ} (hd : evalInt env M₀ td = some (d : ℤ))
    (hdpos : 1 ≤ d) (hdlt : d < 2 ^ 31) :
    evalInt env M₀ (tShiftP td) = some ((if d = 2 ^ Nat.log2 d then Nat.log2 d else Nat.log2 d + 1 : ℕ) : ℤ) := by
  have hL30 : Nat.log2 d ≤ 30 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ Nat.log2 d := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le (by omega)
    omega
  have hdm1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) td (.const 4294967295)) = some ((d - 1 : ℕ) : ℤ) := by
    rw [evalInt_add32 hd (evalInt_const env M₀ 4294967295)]
    apply congrArg some
    rw [Nat.cast_sub hdpos, Nat.cast_one]
    rw [show (d : ℤ) + 4294967295 = ((d : ℤ) - 1) + 2 ^ 32 by ring, Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand := evalInt_and_b32 hdm1 hd (by omega) (by omega)
  have hpow2_iff : (d - 1) &&& d = 0 ↔ d = 2 ^ Nat.log2 d := by
    have hle : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le (by omega)
    have hlt : d < 2 ^ (Nat.log2 d + 1) := nat_lt_pow_succ_log2 d hdpos
    constructor
    · intro h0
      by_contra hne
      have hdm1_ge : 2 ^ Nat.log2 d ≤ d - 1 := by omega
      have hlog_eq : Nat.log2 (d - 1) = Nat.log2 d := by
        apply le_antisymm
        · by_contra hc
          have h1 : 2 ^ (Nat.log2 d + 1) ≤ 2 ^ Nat.log2 (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ Nat.log2 (d - 1) ≤ d - 1 := Nat.log2_self_le (by omega)
          omega
        · exact (Nat.le_log2 (by omega)).mpr hdm1_ge
      have htb1 := testBit_log2_self d hdpos
      have htb2 : (d - 1).testBit (Nat.log2 d) = true := by
        rw [← hlog_eq]; exact testBit_log2_self (d - 1) (by omega)
      have := congrArg (fun n => n.testBit (Nat.log2 d)) h0
      simp [Nat.testBit_and, htb1, htb2] at this
    · intro heq
      rw [heq]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hik : Nat.log2 d = i
      · subst hik
        have hlt_pow : 2 ^ Nat.log2 d - 1 < 2 ^ Nat.log2 d :=
          Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
        have : (2 ^ Nat.log2 d - 1).testBit (Nat.log2 d) = false :=
          nat_testBit_eq_false_of_lt hlt_pow
        simp [this]
      · simp [hik]
  have hlogBase : evalInt env M₀ (tLogBase td) = some (if d = 2 ^ Nat.log2 d then 31 else 32) := by
    unfold tLogBase
    have heq0 := evalInt_setp_s32_zero hand (Int.natCast_nonneg _) (by have : (d - 1) &&& d ≤ d - 1 := Nat.and_le_left; omega)
    rw [evalInt_selp heq0 (evalInt_const env M₀ 31) (evalInt_const env M₀ 32)]
    apply congrArg some
    by_cases h : d = 2 ^ Nat.log2 d
    · have h0 : (((d - 1) &&& d : ℕ) : ℤ) = 0 := by exact_mod_cast hpow2_iff.mpr h
      simp only [h0, ↓reduceIte]; split_ifs; rfl
    · have hne : (((d - 1) &&& d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (fun hc => h (hpow2_iff.mp hc))
      simp only [hne, ↓reduceIte, show (0 : ℤ) ≠ 1 by decide]; split_ifs; rfl
  have hclz := evalInt_clz32 hd hdpos hdlt
  unfold tShiftP
  rw [evalInt_sub32 hlogBase hclz]
  congr 1
  split_ifs <;> omega

private theorem mask_hi32_testBit {k : ℕ} (hk1 : 32 ≤ k) (hk2 : k < 64) :
    (18446744069414584320 : ℕ).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hmask : (18446744069414584320 : ℕ) = (2 ^ 32 - 1) * 2 ^ 32 := by decide
  rw [hmask]
  have hk_split : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hk_split, Nat.mul_comm (2 ^ 32 - 1) (2 ^ 32), Nat.mul_div_mul_left _ _ (by decide)]
  have hpow : 2 ^ 32 = 2 ^ (64 - k) * 2 ^ (k - 32) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (k - 32) := Nat.pow_pos (by decide)
  have hq : (2 ^ 32 - 1) / 2 ^ (k - 32) = 2 ^ (64 - k) - 1 := by
    have h1 : 1 ≤ 2 ^ (64 - k) := Nat.one_le_pow _ _ (by decide)
    apply le_antisymm
    · have hlt : 2 ^ 32 - 1 < 2 ^ (64 - k) * 2 ^ (k - 32) := by omega
      have := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
      omega
    · refine (Nat.le_div_iff_mul_le hpos).mpr ?_
      have : (2 ^ (64 - k) - 1) * 2 ^ (k - 32) + 2 ^ (k - 32) = 2 ^ (64 - k) * 2 ^ (k - 32) := by
        conv_rhs => rw [show 2 ^ (64 - k) = (2 ^ (64 - k) - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
  rw [hq]
  have heven : 2 ^ (64 - k) = 2 * 2 ^ (64 - k - 1) := by
    conv_lhs => rw [show 64 - k = (64 - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpos2 : 1 ≤ 2 ^ (64 - k - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem evalInt_fastDivmod_device {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td : SymTerm} {d row : ℕ}
    (hd : evalInt env M₀ td = some (d : ℤ))
    (hrow : evalInt env M₀ tRow = some (row : ℤ))
    (hdpos : 1 ≤ d) (hdlt : d < 2 ^ 31) (hrowlt : row < 2 ^ 31) :
    evalInt env M₀ (tHead td) = some ((row / d : ℕ) : ℤ) := by
  have heq1 := evalInt_setp_s32 .eq hd (evalInt_const env M₀ 1)
  have sd : toSigned .w32 (d : ℤ) = (d : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have s1 : toSigned .w32 1 = 1 := by decide
  rw [sd, s1] at heq1
  have hL30 : Nat.log2 d ≤ 30 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ Nat.log2 d := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le (by omega)
    omega
  set p : ℕ := if d = 2 ^ Nat.log2 d then Nat.log2 d else Nat.log2 d + 1
  have hp_ev : evalInt env M₀ (tShiftP td) = some (p : ℤ) := evalInt_shiftP hd hdpos hdlt
  have hp_le31 : p ≤ 31 := by dsimp only [p]; split_ifs <;> omega
  have hsh_ev : evalInt env M₀ (tFdmShift td) = some (if d = 1 then 0 else ((p - 1 : ℕ) : ℤ)) := by
    unfold tFdmShift
    have hpm1 := evalInt_add32 hp_ev (evalInt_const env M₀ 4294967295)
    rw [evalInt_selp heq1 (evalInt_const env M₀ 0) hpm1]
    congr 1
    by_cases h1 : d = 1
    · simp [Cmp.eval, h1]
    · have hp1 : 1 ≤ p := by
        dsimp only [p]
        by_cases hlog : Nat.log2 d = 0
        · have h2 : d < 2 ^ (0 + 1) := hlog ▸ nat_lt_pow_succ_log2 d hdpos
          omega
        · split_ifs <;> omega
      have hne : (d : ℤ) ≠ 1 := by exact_mod_cast h1
      simp only [Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte, show (0 : ℤ) ≠ 1 by decide, h1]
      rw [Nat.cast_sub hp1, Nat.cast_one]
      rw [show (p : ℤ) + 4294967295 = ((p : ℤ) - 1) + 2 ^ 32 by ring, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have hmult_ev : ∃ m : ℕ, m < 2 ^ 32 ∧
      evalInt env M₀ (tFdmMult td) = some (m : ℤ) ∧
      (2 ≤ d → m = (2 ^ (p + 31) + d - 1) / d) := by
    unfold tFdmMult
    have hd64 := evalInt_cvt_u32_u64 hd (Int.natCast_nonneg d) (by omega)
    have hsh31 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 31)) = some ((p + 31 : ℕ) : ℤ) := by
      rw [evalInt_add32 hp_ev (evalInt_const env M₀ 31)]; congr 1; push_cast
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h1sh : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) (.const 1) (.app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 31))) =
        some ((2 ^ (p + 31) : ℕ) : ℤ) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsh31]
      simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, Int.toNat_natCast,
        Nat.min_eq_left (show p + 31 ≤ 64 by omega), Option.map_some, Option.some.injEq]
      have hlt64 : 2 ^ (p + 31) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have h1 : (1 : ℤ) * 2 ^ (p + 31) = ((2 ^ (p + 31) : ℕ) : ℤ) := by push_cast; ring
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt64)
    have hpow_le62 : 2 ^ (p + 31) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) td)
        (.app2 (.shl ⟨.b, .w64⟩) (.const 1) (.app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 31)))) =
        some ((d + 2 ^ (p + 31) : ℕ) : ℤ) := by
      rw [evalInt_add64 hd64 h1sh]; apply congrArg some
      have hlt64 : d + 2 ^ (p + 31) < 2 ^ 64 := by
        have h62 : 2 ^ 62 + 2 ^ 31 < 2 ^ 64 := by decide
        omega
      rw [← Nat.cast_add]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt64)
    let tNum : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) td)
        (.app2 (.shl ⟨.b, .w64⟩) (.const 1) (.app2 (.ibin .add ⟨.s, .w32⟩) (tShiftP td) (.const 31))))
      (.const 18446744073709551615)
    have hnum_ev : evalInt env M₀ tNum = some ((2 ^ (p + 31) + d - 1 : ℕ) : ℤ) := by
      dsimp only [tNum]
      rw [evalInt_add64 hadd1 (evalInt_const env M₀ 18446744073709551615)]; apply congrArg some
      have hpos2 : 1 ≤ 2 ^ (p + 31) := Nat.one_le_pow _ _ (by decide)
      have hlt64 : 2 ^ (p + 31) + d - 1 < 2 ^ 64 := by
        have h62 : 2 ^ 62 + 2 ^ 31 < 2 ^ 64 := by decide
        omega
      have hcast : ((2 ^ (p + 31) + d - 1 : ℕ) : ℤ) = ((d + 2 ^ (p + 31) : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
      rw [hcast, show ((d + 2 ^ (p + 31) : ℕ) : ℤ) + 18446744073709551615 =
          (((d + 2 ^ (p + 31) : ℕ) : ℤ) - 1) + 2 ^ 64 by ring, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by rw [← hcast]; exact_mod_cast hlt64)
    set N : ℕ := 2 ^ (p + 31) + d - 1
    have hN_lt : N < 2 ^ 64 := by
      have h62 : 2 ^ 62 + 2 ^ 31 < 2 ^ 64 := by decide
      omega
    have hand64 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w64⟩) tNum (.const 18446744069414584320)) =
        some ((N &&& 18446744069414584320 : ℕ) : ℤ) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hnum_ev]
      simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, bitsOf,
        reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]
      have hNm : ((N : ℤ) % 2 ^ 64).toNat = N := by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg N) (by exact_mod_cast hN_lt), Int.toNat_natCast]
      have hMm : ((18446744069414584320 : ℤ) % 2 ^ 64).toNat = 18446744069414584320 := by decide
      rw [hNm, hMm]
      have hle : N &&& 18446744069414584320 ≤ N := Nat.and_le_left
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    have hhiZ := evalInt_setp_s64_zero hand64 (Int.natCast_nonneg _)
      (by have : N &&& 18446744069414584320 ≤ N := Nat.and_le_left; omega)
    have hnum32 := evalInt_cvt_u64_u32 hnum_ev
    have hd32 : evalInt env M₀ (.app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt false .w32 false .w64 .w64) td)) =
        some (d : ℤ) := by
      rw [evalInt_cvt_u64_u32 hd64, Int.emod_eq_of_lt (Int.natCast_nonneg d) (by omega)]
    have hdiv32 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩)
        (.app1 (.cvt false .w64 false .w32 .w32) tNum)
        (.app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt false .w32 false .w64 .w64) td))) =
        some ((((N % 2 ^ 32 : ℕ) / d : ℕ) : ℤ)) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hnum32, evalVal_of_evalInt hd32]
      simp only [Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        reduceCtorEq, Width.bits]
      have hdn0 : (d : ℤ) ≠ 0 := by omega
      simp only [hdn0, false_and, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hm : (N : ℤ) % 2 ^ 32 = ((N % 2 ^ 32 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod N (2 ^ 32)).symm
      rw [hm]
      have htd : ((N % 2 ^ 32 : ℕ) : ℤ).tdiv (d : ℤ) = (((N % 2 ^ 32) / d : ℕ) : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast (Int.natCast_ediv (N % 2 ^ 32) d).symm
      rw [htd]
      have hle : (N % 2 ^ 32) / d ≤ N % 2 ^ 32 := Nat.div_le_self _ _
      have hlt : (((N % 2 ^ 32) / d : ℕ) : ℤ) < 2 ^ 32 := by omega
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
    have hq32 := evalInt_cvt_u32_u64 hdiv32 (Int.natCast_nonneg _)
      (by have : (N % 2 ^ 32) / d ≤ N % 2 ^ 32 := Nat.div_le_self _ _; omega)
    have hq64 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) tNum (.app1 (.cvt false .w32 false .w64 .w64) td)) =
        some ((N / d : ℕ) : ℤ) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hnum_ev, evalVal_of_evalInt hd64]
      simp only [Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
        reduceCtorEq, Width.bits]
      have hdn0 : (d : ℤ) ≠ 0 := by omega
      simp only [hdn0, false_and, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      have htd : (N : ℤ).tdiv (d : ℤ) = ((N / d : ℕ) : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast (Int.natCast_ediv N d).symm
      rw [htd]
      have hle : N / d ≤ N := Nat.div_le_self _ _
      have hlt : ((N / d : ℕ) : ℤ) < 2 ^ 64 := by omega
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
    have hsel_q := evalInt_selp hhiZ hq32 hq64
    have hq_u32 := evalInt_cvt_u64_u32 hsel_q
    have hfin := evalInt_selp heq1 (evalInt_const env M₀ 0) hq_u32
    by_cases h1 : d = 1
    · refine ⟨0, by decide, ?_, fun h2 => by omega⟩
      rw [hfin]; simp [Cmp.eval, h1]
    · have h2 : 2 ≤ d := by omega
      have hp1 : 1 ≤ p := by
        dsimp only [p]
        by_cases hlog : Nat.log2 d = 0
        · have : d < 2 ^ (0 + 1) := hlog ▸ nat_lt_pow_succ_log2 d hdpos
          omega
        · split_ifs <;> omega
      have hpow_hi : 2 ^ (p - 1) < d := by
        dsimp only [p]
        have hle := Nat.log2_self_le (show d ≠ 0 by omega)
        split_ifs with heq
        · conv_rhs => rw [heq]
          exact Nat.pow_lt_pow_right (by decide) (by
            by_cases hlog : Nat.log2 d = 0
            · rw [hlog] at heq; omega
            · omega)
        · have : Nat.log2 d + 1 - 1 = Nat.log2 d := by omega
          rw [this]; omega
      have hN_ge32 : 2 ^ 32 ≤ N := by
        have : 2 ^ 32 ≤ 2 ^ (p + 31) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hand_ne0 : N &&& 18446744069414584320 ≠ 0 := by
        intro h0
        have hlogN : 32 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).mpr hN_ge32
        have hlogN_lt : Nat.log2 N < 64 := by
          by_contra hc
          have : 2 ^ 64 ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
          omega
        have htbN := testBit_log2_self N (by omega)
        have htbM := mask_hi32_testBit hlogN hlogN_lt
        have := congrArg (fun n => n.testBit (Nat.log2 N)) h0
        simp [Nat.testBit_and, htbN, htbM] at this
      have hq_lt32 : N / d < 2 ^ 32 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hpow_split : 2 ^ (p + 31) = 2 ^ 32 * 2 ^ (p - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hdm1 : 2 ^ (p - 1) ≤ d - 1 := by omega
        have hmul : 2 ^ (p + 31) ≤ 2 ^ 32 * (d - 1) := by
          rw [hpow_split]; exact Nat.mul_le_mul_left _ hdm1
        have hmul2 : 2 ^ 32 * (d - 1) + d = 2 ^ 32 * d - (2 ^ 32 - d) := by
          have : 2 ^ 32 * d = 2 ^ 32 * (d - 1) + 2 ^ 32 := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          omega
        omega
      refine ⟨N / d, hq_lt32, ?_, fun _ => rfl⟩
      rw [hfin]
      have hne1 : (d : ℤ) ≠ 1 := by omega
      have hand_ne0Z : ((N &&& 18446744069414584320 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hand_ne0
      simp only [Cmp.eval, hne1, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (0 : ℤ) ≠ 1 by decide, hand_ne0Z]
      congr 1; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hq_lt32)
  obtain ⟨m, hm_lt32, hm_ev, hm_eq⟩ := hmult_ev
  have hmulHi : evalInt env M₀ (.app2 (.ibin .mulHi ⟨.u, .w32⟩) tRow (tFdmMult td)) =
      some ((row * m / 2 ^ 32 : ℕ) : ℤ) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt hrow, evalVal_of_evalInt hm_ev, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
      reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]
    have hmul : (row : ℤ) * (m : ℤ) = ((row * m : ℕ) : ℤ) := by push_cast; rfl
    rw [hmul]
    have hdiv : ((row * m : ℕ) : ℤ) / (2 ^ 32 : ℤ) = ((row * m / 2 ^ 32 : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_ediv (row * m) (2 ^ 32)).symm
    rw [hdiv]
    have hlt32 : row * m / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; nlinarith
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt32)
  have hshr_ev : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .mulHi ⟨.u, .w32⟩) tRow (tFdmMult td)) (tFdmShift td)) =
      some ((row * m / 2 ^ 32 / 2 ^ (if d = 1 then 0 else p - 1) : ℕ) : ℤ) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt hmulHi, evalVal_of_evalInt hsh_ev, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, reduceCtorEq,
      Width.bits, Option.map_some, Option.some.injEq]
    have hk_eq : (if d = 1 then (0 : ℤ) else ((p - 1 : ℕ) : ℤ)).toNat = if d = 1 then 0 else p - 1 := by
      split_ifs <;> simp
    have hk_le : (if d = 1 then 0 else p - 1) ≤ 32 := by split_ifs <;> omega
    rw [hk_eq, Nat.min_eq_left hk_le]
    have hdiv : ((row * m / 2 ^ 32 : ℕ) : ℤ) / (2 ^ (if d = 1 then 0 else p - 1) : ℤ) =
        ((row * m / 2 ^ 32 / 2 ^ (if d = 1 then 0 else p - 1) : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_ediv (row * m / 2 ^ 32) (2 ^ (if d = 1 then 0 else p - 1))).symm
    rw [hdiv]
    have hlt32 : row * m / 2 ^ 32 / 2 ^ (if d = 1 then 0 else p - 1) < 2 ^ 32 := by
      have h1 : row * m / 2 ^ 32 / 2 ^ (if d = 1 then 0 else p - 1) ≤ row * m / 2 ^ 32 := Nat.div_le_self _ _
      have h2 : row * m / 2 ^ 32 < 2 ^ 32 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; nlinarith
      omega
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt32)
  unfold tHead
  rw [evalInt_selp heq1 hrow hshr_ev]
  congr 1
  by_cases h1 : d = 1
  · subst h1; simp [Cmp.eval]
  · have h2 : 2 ≤ d := by omega
    have hne : (d : ℤ) ≠ 1 := by omega
    simp only [Cmp.eval, hne, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (0 : ℤ) ≠ 1 by decide, h1]
    have hp1 : 1 ≤ p := by
      dsimp only [p]
      by_cases hlog : Nat.log2 d = 0
      · have : d < 2 ^ (0 + 1) := hlog ▸ nat_lt_pow_succ_log2 d hdpos
        omega
      · split_ifs <;> omega
    have hd_le_pow : d ≤ 2 ^ p := by
      dsimp only [p]
      have hlt := nat_lt_pow_succ_log2 d hdpos
      split_ifs with heq
      · exact le_of_eq heq
      · omega
    have hm_def : m = (2 ^ (p + 31) + d - 1) / d := hm_eq h2
    have hdiv_comb : row * m / 2 ^ 32 / 2 ^ (p - 1) = row * m / 2 ^ (p + 31) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [hdiv_comb]
    congr 1
    have hmd_lo : 2 ^ (p + 31) ≤ m * d := by
      rw [hm_def]
      have hdm := Nat.div_add_mod (2 ^ (p + 31) + d - 1) d
      have hrm := Nat.mod_lt (2 ^ (p + 31) + d - 1) (show 0 < d by omega)
      have hmul_c : (2 ^ (p + 31) + d - 1) / d * d = d * ((2 ^ (p + 31) + d - 1) / d) := Nat.mul_comm _ _
      omega
    have hmd_hi : m * d ≤ 2 ^ (p + 31) + d - 1 := by
      rw [hm_def]; exact Nat.div_mul_le_self _ _
    set q := row / d
    set r := row % d
    have hqr : row = q * d + r := by
      have := Nat.div_add_mod row d; rw [Nat.mul_comm] at this; exact this.symm
    have hr_lt : r < d := Nat.mod_lt row (by omega)
    have hlo : q * 2 ^ (p + 31) ≤ row * m := by
      calc q * 2 ^ (p + 31) ≤ q * (m * d) := Nat.mul_le_mul_left q hmd_lo
        _ = (q * d) * m := by ring
        _ ≤ row * m := Nat.mul_le_mul_right m (by omega)
    have hhi : row * m < (q + 1) * 2 ^ (p + 31) := by
      have hmul_d : row * m * d < (q + 1) * 2 ^ (p + 31) * d := by
        have hstep1 : row * m * d ≤ row * (2 ^ (p + 31) + d - 1) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left row hmd_hi
        have hpow_eq : 2 ^ (p + 31) = 2 ^ 31 * 2 ^ p := by
          rw [← Nat.pow_add]; congr 1; omega
        have hsmall : row * (d - 1) < 2 ^ (p + 31) := by
          rw [hpow_eq]
          calc row * (d - 1) < 2 ^ 31 * (d - 1 + 1) := by nlinarith
            _ = 2 ^ 31 * d := by rw [show d - 1 + 1 = d by omega]
            _ ≤ 2 ^ 31 * 2 ^ p := Nat.mul_le_mul_left _ hd_le_pow
        have hr_le : r ≤ d - 1 := by omega
        have hstep2 : row * (2 ^ (p + 31) + d - 1) = row * 2 ^ (p + 31) + row * (d - 1) := by
          have : 2 ^ (p + 31) + d - 1 = 2 ^ (p + 31) + (d - 1) := by omega
          rw [this, Nat.mul_add]
        have hstep3 : row * 2 ^ (p + 31) ≤ (q * d + (d - 1)) * 2 ^ (p + 31) := by
          exact Nat.mul_le_mul_right _ (by omega)
        have hstep4 : (q * d + (d - 1)) * 2 ^ (p + 31) + 2 ^ (p + 31) = (q + 1) * 2 ^ (p + 31) * d := by
          have : q * d + (d - 1) + 1 = (q + 1) * d := by
            have : q * d + d = (q + 1) * d := by ring
            omega
          calc (q * d + (d - 1)) * 2 ^ (p + 31) + 2 ^ (p + 31)
              = (q * d + (d - 1) + 1) * 2 ^ (p + 31) := by ring
            _ = (q + 1) * d * 2 ^ (p + 31) := by rw [this]
            _ = (q + 1) * 2 ^ (p + 31) * d := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul_d
    apply le_antisymm
    · have hlt : row * m / 2 ^ (p + 31) < q + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi
      omega
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr hlo

-- Modular 64-bit address identities for LSE and O
private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod64_lse (p152 p160 h cu s : ℤ) :
    (p152 + ((p160 * h % 2 ^ 64 + cu) % 2 ^ 64 + s) % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64 =
      (p152 + (cu + s + h * signedBits .w64 p160) * 4) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hs1 : (h * signedBits .w64 p160) % 2 ^ 64 = (h * p160) % 2 ^ 64 := by
    rw [Int.mul_emod, hs p160, ← Int.mul_emod]
  have hL : (((p160 * h % 2 ^ 64 + cu) % 2 ^ 64 + s) % 2 ^ 64) = (p160 * h + cu + s) % 2 ^ 64 := by
    simp only [emod_add_l, emod_add_r]
  have hR : (cu + s + h * signedBits .w64 p160) % 2 ^ 64 = (cu + s + h * p160) % 2 ^ 64 := by
    rw [Int.add_emod _ (h * signedBits .w64 p160), hs1, ← Int.add_emod]
  have hL2 : (p152 + (p160 * h + cu + s) % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64 =
      (p152 + (p160 * h + cu + s) * 4) % 2 ^ 64 := by
    rw [emod_add_r, Int.add_emod p152, Int.mul_emod _ 4, Int.emod_emod, ← Int.mul_emod _ 4, ← Int.add_emod p152]
  have hR2 : (p152 + (cu + s + h * signedBits .w64 p160) * 4) % 2 ^ 64 =
      (p152 + (cu + s + h * p160) * 4) % 2 ^ 64 := by
    rw [Int.add_emod p152, Int.mul_emod _ 4, hR, ← Int.mul_emod _ 4, ← Int.add_emod p152]
  rw [hL, hL2, hR2]
  congr 1; congr 1; ring

private theorem mod64_o (p120 p128 p136 cy128 col4 cu s h : ℤ) :
    (p120 + (((cy128 + col4) % 2 ^ 64 + p128 * ((cu + s) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 +
        p136 * h % 2 ^ 64) % 2 ^ 64 * 2 % 2 ^ 64) % 2 ^ 64 =
      (p120 + (cu * signedBits .w64 p128 + s * signedBits .w64 p128 +
        h * signedBits .w64 p136 + (cy128 + col4)) * 2) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hm128 : p128 * ((cu + s) % 2 ^ 64) % 2 ^ 64 = (p128 * (cu + s)) % 2 ^ 64 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hs_cu : (cu * signedBits .w64 p128) % 2 ^ 64 = (cu * p128) % 2 ^ 64 := by
    rw [Int.mul_emod, hs p128, ← Int.mul_emod]
  have hs_s : (s * signedBits .w64 p128) % 2 ^ 64 = (s * p128) % 2 ^ 64 := by
    rw [Int.mul_emod, hs p128, ← Int.mul_emod]
  have hs_h : (h * signedBits .w64 p136) % 2 ^ 64 = (h * p136) % 2 ^ 64 := by
    rw [Int.mul_emod, hs p136, ← Int.mul_emod]
  have hL : (((cy128 + col4) % 2 ^ 64 + p128 * ((cu + s) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 +
      p136 * h % 2 ^ 64) % 2 ^ 64 = (cy128 + col4 + p128 * (cu + s) + p136 * h) % 2 ^ 64 := by
    rw [hm128]; simp only [emod_add_l, emod_add_r]
  have hR : (cu * signedBits .w64 p128 + s * signedBits .w64 p128 +
      h * signedBits .w64 p136 + (cy128 + col4)) % 2 ^ 64 =
      (cu * p128 + s * p128 + h * p136 + (cy128 + col4)) % 2 ^ 64 := by
    rw [Int.add_emod _ (cy128 + col4), Int.add_emod _ (h * signedBits .w64 p136),
      Int.add_emod (cu * signedBits .w64 p128), hs_cu, hs_s, hs_h,
      ← Int.add_emod (cu * p128), ← Int.add_emod _ (h * p136), ← Int.add_emod _ (cy128 + col4)]
  have hL2 : (p120 + (cy128 + col4 + p128 * (cu + s) + p136 * h) % 2 ^ 64 * 2 % 2 ^ 64) % 2 ^ 64 =
      (p120 + (cy128 + col4 + p128 * (cu + s) + p136 * h) * 2) % 2 ^ 64 := by
    rw [emod_add_r, Int.add_emod p120, Int.mul_emod _ 2, Int.emod_emod, ← Int.mul_emod _ 2, ← Int.add_emod p120]
  have hR2 : (p120 + (cu * signedBits .w64 p128 + s * signedBits .w64 p128 +
      h * signedBits .w64 p136 + (cy128 + col4)) * 2) % 2 ^ 64 =
      (p120 + (cu * p128 + s * p128 + h * p136 + (cy128 + col4)) * 2) % 2 ^ 64 := by
    rw [Int.add_emod p120, Int.mul_emod _ 2, hR, ← Int.mul_emod _ 2, ← Int.add_emod p120]
  rw [hL, hL2, hR2]
  congr 1; congr 1; ring

/-! ## 3. Precondition Extraction, Output Cells (`O`, `LSE`), & `OutputsApart` for `cu_seqlens` / `seqused` -/

private theorem lit0_toString : (Layout.Expr.lit 0).toString = "0" := by decide
private theorem lit1_toString : (Layout.Expr.lit 1).toString = "1" := by decide
private theorem lit2_toString : (Layout.Expr.lit 2).toString = "2" := by decide
private theorem lit3_toString : (Layout.Expr.lit 3).toString = "3" := by decide
private theorem expr_get_lit0 (s : String) : (Layout.Expr.get (.var s) (.lit 0)).toString = s ++ "[0]" := by
  rw [expr_get_var_toString, lit0_toString]; simp [String.append_assoc]
private theorem expr_get_lit1 (s : String) : (Layout.Expr.get (.var s) (.lit 1)).toString = s ++ "[1]" := by
  rw [expr_get_var_toString, lit1_toString]; simp [String.append_assoc]
private theorem expr_get_lit2 (s : String) : (Layout.Expr.get (.var s) (.lit 2)).toString = s ++ "[2]" := by
  rw [expr_get_var_toString, lit2_toString]; simp [String.append_assoc]
private theorem expr_get_lit3 (s : String) : (Layout.Expr.get (.var s) (.lit 3)).toString = s ++ "[3]" := by
  rw [expr_get_var_toString, lit3_toString]; simp [String.append_assoc]

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm (params[0]'(by decide)).name off ty hbind (params[0]'(by decide)) (List.getElem_mem _) rfl
  have hoff : (params[0]'(by decide)).offset + off = off := Nat.zero_add off
  rw [hoff] at h
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hpw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hgy        : (L.nctaid.y : ℤ) = ((sz.Dv : ℤ) + 63) / 64
  hgz        : L.nctaid.z = sz.B
  hB_eq      : paramInt L 0 .w32 = (sz.B : ℤ)
  hB_lt      : (sz.B : ℤ) < 2 ^ 31
  hH_eq      : paramInt L 88 .w32 = (sz.H : ℤ)
  hH_lt      : (sz.H : ℤ) < 2 ^ 31
  hDv_eq     : paramInt L 20 .w32 = (sz.Dv : ℤ)
  hDv_lt     : (sz.Dv : ℤ) < 2 ^ 31
  hDv_mod4   : sz.Dv % 4 = 0
  hTotalQ_H  : signedBits .w32 (paramInt L 80 .w32) * (sz.H : ℤ) < 2 ^ 31
  h200_ne    : paramInt L 200 .w64 ≠ 0
  h200_bnd   : 0 ≤ paramInt L 200 .w64 ∧ paramInt L 200 .w64 < 2 ^ 64
  h208_bnd   : 0 ≤ paramInt L 208 .w64 ∧ paramInt L 208 .w64 < 2 ^ 64
  hload_120  : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hload_128  : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136  : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_152  : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hload_160  : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_200  : MemRead.load L.param 200 .w64 = some (.int (paramInt L 200 .w64))
  hload_208  : MemRead.load L.param 208 .w64 = some (.int (paramInt L 208 .w64))
  hload_224  : MemRead.load L.param 224 .w64 = some (.int 0)
  hload_232  : MemRead.load L.param 232 .w64 = some (.int 0)
  hbatch     : ∀ b : Fin sz.B, ∃ cu0 cu1 : ℤ,
    0 ≤ cu0 ∧ cu0 ≤ cu1 ∧ cu1 < 2 ^ 31 ∧
    cu1 ≤ signedBits .w32 (paramInt L 80 .w32) ∧
    (sz.H : ℤ) * (sz.seqlen_q b : ℤ) < 2 ^ 31 ∧
    MemRead.intAt? M₀ (paramInt L 200 .w64 + (b.val : ℤ) * 4).toNat .w32 = some cu0 ∧
    MemRead.intAt? M₀ (paramInt L 200 .w64 + ((b.val + 1 : ℕ) : ℤ) * 4).toNat .w32 = some cu1 ∧
    (paramInt L 208 .w64 = 0 → (sz.seqlen_q b : ℤ) = cu1 - cu0) ∧
    (paramInt L 208 .w64 ≠ 0 →
      MemRead.intAt? M₀ (paramInt L 208 .w64 + (b.val : ℤ) * 4).toNat .w32 = some (sz.seqlen_q b : ℤ) ∧
      (sz.seqlen_q b : ℤ) ≤ cu1 - cu0)

private theorem mem_intAt?_bounds {M₀ : Mem 𝕜} (hM : MemIntFits M₀) {a : Addr} {z : ℤ}
    (h : MemRead.intAt? M₀ a .w32 = some z) : 0 ≤ z ∧ z < 2 ^ 32 := by
  unfold MemRead.intAt? at h
  cases hl : MemRead.load M₀ a .w32 with
  | none => rw [hl] at h; cases h
  | some v =>
    rw [hl] at h
    cases v with
    | int z' =>
      injection h with hz; subst hz
      exact hM a .w32 z' hl
    | num _ _ | pair _ _ => cases h

set_option maxHeartbeats 4000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hM : MemIntFits M₀)
    (h224 : MemRead.load L.param 224 .w64 = some (.int 0))
    (h288 : MemRead.load L.param 288 .w32 = some (.int 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  have hp0   := cuda_param_facts hC "params.b" 0 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp20  := cuda_param_facts hC "params.shape_O_partial[1]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp80  := cuda_param_facts hC "params.shape_LSE_partial[0]" 80 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp88  := cuda_param_facts hC "params.shape_LSE_partial[2]" 88 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp120 := cuda_param_facts hC "params.ptr_O" 120 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp128 := cuda_param_facts hC "params.stride_O[0]" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp136 := cuda_param_facts hC "params.stride_O[2]" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp152 := cuda_param_facts hC "params.ptr_LSE" 152 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp160 := cuda_param_facts hC "params.stride_LSE[1]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp200 := cuda_param_facts hC "params.cu_seqlens" 200 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp208 := cuda_param_facts hC "params.seqused" 208 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp232 := cuda_param_facts hC "params.semaphore_to_reset" 232 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, h224]
  have hint288 : MemRead.intAt? L.param 288 .w32 = some 0 := by simp [MemRead.intAt?, h288]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnFwdCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨hspec_pre, hlower⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_, _, hv_seq, _, hv_B, hv_H, hv_Dv, hv_d4, _, _, _,
    _, _, hv_cu_ne, _, _, _, _, hv_cu_mono, hv_seq_le, hv_cu_tot,
    _, _, hv_sem0, _, _, hv_ml, _, _, hv_g, _, _, _⟩
  have hB_sb : signedBits .w32 (paramInt L 0 .w32) = (sz.B : ℤ) := by
    have h := hv_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp0.2.1] at h
    exact h
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by have := hspec_pre.1; omega
  have hB_eq : paramInt L 0 .w32 = (sz.B : ℤ) := by
    have h1 := hp0.2.2.1; have h2 := hp0.2.2.2
    dsimp [signedBits, Width.bits] at hB_sb h2; split_ifs at hB_sb <;> omega
  have hH_sb : signedBits .w32 (paramInt L 88 .w32) = (sz.H : ℤ) := by
    have h := hv_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp88.2.1] at h
    exact h
  have hH_eq_lt : paramInt L 88 .w32 = (sz.H : ℤ) ∧ (sz.H : ℤ) < 2 ^ 31 := by
    have h1 := hp88.2.2.1; have h2 := hp88.2.2.2
    dsimp [signedBits, Width.bits] at hH_sb h2; split_ifs at hH_sb <;> omega
  have hDv_sb : signedBits .w32 (paramInt L 20 .w32) = (sz.Dv : ℤ) := by
    have h := hv_Dv ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1] at h
    exact h
  have hDv_eq_lt : paramInt L 20 .w32 = (sz.Dv : ℤ) ∧ (sz.Dv : ℤ) < 2 ^ 31 := by
    have h1 := hp20.2.2.1; have h2 := hp20.2.2.2
    dsimp [signedBits, Width.bits] at hDv_sb h2; split_ifs at hDv_sb <;> omega
  have hDv_mod4 : sz.Dv % 4 = 0 := by
    have h := hv_d4 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1, hDv_sb] at h
    omega
  have h200_ne : paramInt L 200 .w64 ≠ 0 := by
    have h := hv_cu_ne ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp200.2.1] at h
    exact h
  have h232_eq0 : paramInt L 232 .w64 = 0 := by
    have h := hv_sem0 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp232.2.1] at h
    exact h
  have hload_232 : MemRead.load L.param 232 .w64 = some (.int 0) := by
    have := hp232.1; rwa [h232_eq0] at this
  have hTotalQ_H : signedBits .w32 (paramInt L 80 .w32) * (sz.H : ℤ) < 2 ^ 31 := by
    have h := hv_ml ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp80.2.1, hp88.2.1, hH_sb] at h
    exact h
  have hgy : (L.nctaid.y : ℤ) = ((sz.Dv : ℤ) + 63) / 64 := by
    have hy := hv_g ⟨⟨1, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1, hDv_sb] at hy
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hy
    omega
  have hgz : L.nctaid.z = sz.B := by
    have hz := hv_g ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp0.2.1, hB_sb, hint288] at hz
    omega
  have hbatch : ∀ b : Fin sz.B, ∃ cu0 cu1 : ℤ,
      0 ≤ cu0 ∧ cu0 ≤ cu1 ∧ cu1 < 2 ^ 31 ∧
      cu1 ≤ signedBits .w32 (paramInt L 80 .w32) ∧
      (sz.H : ℤ) * (sz.seqlen_q b : ℤ) < 2 ^ 31 ∧
      MemRead.intAt? M₀ (paramInt L 200 .w64 + (b.val : ℤ) * 4).toNat .w32 = some cu0 ∧
      MemRead.intAt? M₀ (paramInt L 200 .w64 + ((b.val + 1 : ℕ) : ℤ) * 4).toNat .w32 = some cu1 ∧
      (paramInt L 208 .w64 = 0 → (sz.seqlen_q b : ℤ) = cu1 - cu0) ∧
      (paramInt L 208 .w64 ≠ 0 →
        MemRead.intAt? M₀ (paramInt L 208 .w64 + (b.val : ℤ) * 4).toNat .w32 = some (sz.seqlen_q b : ℤ) ∧
        (sz.seqlen_q b : ℤ) ≤ cu1 - cu0) := by
    intro b
    have hmo := hv_cu_mono ⟨b, ()⟩
    have hto := hv_cu_tot ⟨b, ()⟩
    have hsl := hv_seq_le ⟨b, ()⟩
    have hsq := hv_seq ⟨b, ()⟩
    have hnn_b0 : 0 ≤ paramInt L 200 .w64 + (b.val : ℤ) * 4 := by have := hp200.2.2.1; omega
    have hnn_b1 : 0 ≤ paramInt L 200 .w64 + ((b.val : ℤ) + 1) * 4 := by have := hp200.2.2.1; omega
    have hnn_sb : 0 ≤ paramInt L 208 .w64 + (b.val : ℤ) * 4 := by have := hp208.2.2.1; omega
    have hnl_b0 : ¬ (paramInt L 200 .w64 + (b.val : ℤ) * 4 < 0) := Int.not_lt.mpr hnn_b0
    have hnl_b1 : ¬ (paramInt L 200 .w64 + ((b.val : ℤ) + 1) * 4 < 0) := Int.not_lt.mpr hnn_b1
    have hnl_sb : ¬ (paramInt L 208 .w64 + (b.val : ℤ) * 4 < 0) := Int.not_lt.mpr hnn_sb
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp200.2.1, hp208.2.1, h200_ne,
      hnn_b0, hnn_b1, hnn_sb, hnl_b0, hnl_b1, hnl_sb] at hmo
    have haddr1 : (paramInt L 200 .w64 + ((b.val : ℤ) + 1) * 4).toNat =
        (paramInt L 200 .w64 + ((b.val + 1 : ℕ) : ℤ) * 4).toNat := by push_cast; rfl
    cases hcu0 : MemRead.intAt? M₀ (paramInt L 200 .w64 + (b.val : ℤ) * 4).toNat .w32 with
    | none => simp [hcu0] at hmo
    | some cu0 =>
      simp only [hcu0, Option.map_some, Option.bind_some] at hmo
      have h0_le : 0 ≤ signedBits .w32 cu0 := by
        by_contra h
        simp [h] at hmo
      cases hcu1 : MemRead.intAt? M₀ (paramInt L 200 .w64 + ((b.val : ℤ) + 1) * 4).toNat .w32 with
      | none => simp [h0_le, hcu1] at hmo
      | some cu1 =>
        simp only [h0_le, ↓reduceIte, hcu1, Option.map_some, Option.bind_some] at hmo
        have h01_le : signedBits .w32 cu0 ≤ signedBits .w32 cu1 := by
          by_contra h
          simp [h] at hmo
        have hb0 := mem_intAt?_bounds hM hcu0
        have hb1 := mem_intAt?_bounds hM hcu1
        have hmo_cu : 0 ≤ signedBits .w32 cu0 ∧ signedBits .w32 cu0 ≤ signedBits .w32 cu1 := ⟨h0_le, h01_le⟩
        have hcu0_lt31 : cu0 < 2 ^ 31 := by
          dsimp [signedBits, Width.bits] at hmo_cu; split_ifs at hmo_cu <;> omega
        have hcu1_lt31 : cu1 < 2 ^ 31 := by
          dsimp [signedBits, Width.bits] at hmo_cu; split_ifs at hmo_cu <;> omega
        have hsb0 : signedBits .w32 cu0 = cu0 := by dsimp [signedBits, Width.bits]; split_ifs <;> omega
        have hsb1 : signedBits .w32 cu1 = cu1 := by dsimp [signedBits, Width.bits]; split_ifs <;> omega
        rw [hsb0, hsb1] at hmo_cu
        have hcu1_le_tot : cu1 ≤ signedBits .w32 (paramInt L 80 .w32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
            expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
            Option.isSome_some, params, binding, hp80.2.1, hp200.2.1, h200_ne,
            hnn_b1, hnl_b1, hcu1, hsb1] at hto
          exact hto
        have hno_seq : paramInt L 208 .w64 = 0 → (sz.seqlen_q b : ℤ) = cu1 - cu0 := by
          intro h208z
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
            expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
            Option.isSome_some, params, binding, hp200.2.1, hp208.2.1, hint224, h200_ne, h208z,
            hnn_b0, hnn_b1, hnl_b0, hnl_b1, hcu0, hcu1, hsb0, hsb1] at hsq
          exact hsq.symm
        have hwith_seq : paramInt L 208 .w64 ≠ 0 →
            MemRead.intAt? M₀ (paramInt L 208 .w64 + (b.val : ℤ) * 4).toNat .w32 = some (sz.seqlen_q b : ℤ) ∧
            (sz.seqlen_q b : ℤ) ≤ cu1 - cu0 := by
          intro h208nz
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
            expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
            Option.isSome_some, params, binding, hp200.2.1, hp208.2.1, hint224, h200_ne, h208nz,
            hnn_b0, hnn_b1, hnn_sb, hnl_b0, hnl_b1, hnl_sb, hcu0, hcu1, hsb0, hsb1] at hsq hsl
          cases hsqM : MemRead.intAt? M₀ (paramInt L 208 .w64 + (b.val : ℤ) * 4).toNat .w32 with
          | none => simp [hsqM] at hsq
          | some sv =>
            simp only [hsqM, Option.map_some, Option.bind_some] at hsq hsl
            have hbsv := mem_intAt?_bounds hM hsqM
            have hsv_eq : signedBits .w32 sv = (sz.seqlen_q b : ℤ) := by
              rcases hsq with h | ⟨_, hc, _⟩
              · simp only [Option.some.injEq, SrcValue.int.injEq] at h; omega
              · cases hc
            have hsv_raw : sv = (sz.seqlen_q b : ℤ) := by
              dsimp [signedBits, Width.bits] at hsv_eq; split_ifs at hsv_eq <;> omega
            have hsv_le : (sz.seqlen_q b : ℤ) ≤ cu1 - cu0 := by
              rw [hsv_eq] at hsl
              by_contra hlt
              simp [hlt] at hsl
            exact ⟨hsv_raw ▸ rfl, hsv_le⟩
        have hH_seq_lt : (sz.H : ℤ) * (sz.seqlen_q b : ℤ) < 2 ^ 31 := by
          have hseq_le : (sz.seqlen_q b : ℤ) ≤ cu1 := by
            by_cases h208z : paramInt L 208 .w64 = 0
            · have := hno_seq h208z; omega
            · have := (hwith_seq h208z).2; omega
          have hseq_tot : (sz.seqlen_q b : ℤ) ≤ signedBits .w32 (paramInt L 80 .w32) := le_trans hseq_le hcu1_le_tot
          have hmul_le : (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ≤ signedBits .w32 (paramInt L 80 .w32) * (sz.H : ℤ) := by
            nlinarith [Int.natCast_nonneg sz.H]
          omega
        exact ⟨cu0, cu1, hmo_cu.1, hmo_cu.2, hcu1_lt31, hcu1_le_tot, hH_seq_lt,
          rfl, by rw [← haddr1]; exact hcu1, hno_seq, hwith_seq⟩
  exact ⟨hgy, hgz, hB_eq, hB_lt, hH_eq_lt.1, hH_eq_lt.2, hDv_eq_lt.1, hDv_eq_lt.2, hDv_mod4,
    hTotalQ_H, h200_ne, ⟨hp200.2.2.1, hp200.2.2.2⟩, ⟨hp208.2.2.1, hp208.2.2.2⟩,
    hp120.1, hp128.1, hp136.1, hp152.1, hp160.1, hp200.1, hp208.1, h224, hload_232, hbatch⟩

private theorem outputCell_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz)
    (b h row : ℕ) (hb : b < sz.B) (hh : h < sz.H) (hrow : row < sz.seqlen_q ⟨b, hb⟩)
    {cu0 : ℤ} (hcu0 : MemRead.intAt? M₀ (paramInt L 200 .w64 + (b : ℤ) * 4).toNat .w32 = some cu0)
    (hcu0_nn : 0 ≤ cu0) (hcu0_lt : cu0 < 2 ^ 31) :
    let aZ : ℤ := paramInt L 152 .w64 +
      (cu0 + (row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w32 := by
  intro aZ
  have hint152 : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64) := by simp [MemRead.intAt?, F.hload_152]
  have hint160 : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64) := by simp [MemRead.intAt?, F.hload_160]
  have hint200 : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64) := by simp [MemRead.intAt?, F.hload_200]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  have hsb_cu : signedBits .w32 cu0 = cu0 := by dsimp [signedBits, Width.bits]; split_ifs <;> omega
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hrow⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, beq_self_eq_true, params, binding,
    hint152, hint160, hint200, hint224, F.h200_ne, hcu0, hsb_cu]
  exact ⟨by have := F.h200_bnd.1; omega, rfl⟩

private theorem outputCell_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : row < sz.seqlen_q ⟨b, hb⟩) (hh : h < sz.H) (hd : d < sz.Dv)
    {cu0 : ℤ} (hcu0 : MemRead.intAt? M₀ (paramInt L 200 .w64 + (b : ℤ) * 4).toNat .w32 = some cu0)
    (hcu0_nn : 0 ≤ cu0) (hcu0_lt : cu0 < 2 ^ 31) :
    let aZ : ℤ := paramInt L 120 .w64 +
      (cu0 * signedBits .w64 (paramInt L 128 .w64) +
       (row : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
       (h : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d : ℤ)) * 2
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w16 := by
  intro aZ
  have hint120 : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64) := by simp [MemRead.intAt?, F.hload_120]
  have hint128 : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64) := by simp [MemRead.intAt?, F.hload_128]
  have hint136 : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64) := by simp [MemRead.intAt?, F.hload_136]
  have hint200 : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64) := by simp [MemRead.intAt?, F.hload_200]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  have hsb_cu : signedBits .w32 cu0 = cu0 := by dsimp [signedBits, Width.bits]; split_ifs <;> omega
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hrow⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, beq_self_eq_true, params, binding,
    hint120, hint128, hint136, hint200, hint224, F.h200_ne, hcu0, hsb_cu]
  exact ⟨by have := F.h200_bnd.1; omega, rfl⟩

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

/-- Every global write in `FlashAttnFwdCombine` (`e190de16ea`) is either a 32-bit `LSE` write or a 32-bit packed `bf16` `O` write (two adjacent 16-bit `OutputCell`s). -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32 ∨
    (OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w16 ∧
     OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b : ℤ) + 2) .w16)

-- View 18 reads `cu_seqlens[b]` unconditionally; View 2 (`seqlen_q[b]`) reads `cu_seqlens[b+1]`
-- (when `seqused = 0`) and `seqused[b]` (when `seqused ≠ 0`) unconditionally.
private theorem roCu0_in_input18 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) (b : Fin sz.B) :
    ∃ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout ∧
      ∃ view, layout.inputs[18]? = some view ∧
      ∃ e : view.shape.Index,
        (paramInt L 200 .w64 + (b.val : ℤ) * 4, Width.w32) ∈ cellsRead binding params L M₀ (view.expr e) := by
  have hint200 : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64) := by simp [MemRead.intAt?, F.hload_200]
  refine ⟨_, rfl, _, rfl, ⟨b, ()⟩, ?_⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.expr, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [Option.map_none, cast_eq]
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, hint200, F.h200_ne]
  simp

private theorem roCu1_in_input2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) (b : Fin sz.B) (h208z : paramInt L 208 .w64 = 0) :
    ∃ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout ∧
      ∃ view, layout.inputs[2]? = some view ∧
      ∃ e : view.shape.Index,
        (paramInt L 200 .w64 + ((b.val + 1 : ℕ) : ℤ) * 4, Width.w32) ∈ cellsRead binding params L M₀ (view.expr e) := by
  have hint200 : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64) := by simp [MemRead.intAt?, F.hload_200]
  have hint208 : MemRead.intAt? L.param 208 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_208, h208z]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  refine ⟨_, rfl, _, rfl, ⟨b, ()⟩, ?_⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.expr, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [Option.map_none, cast_eq]
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, hint200, hint208, hint224, F.h200_ne]
  have h1 : paramInt L 200 .w64 + ((b.val : ℤ) + 1) * 4 = paramInt L 200 .w64 + ((b.val + 1 : ℕ) : ℤ) * 4 := by
    push_cast; rfl
  rw [h1]; simp

private theorem roSeq_in_input2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) (b : Fin sz.B) (h208nz : paramInt L 208 .w64 ≠ 0) :
    ∃ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout ∧
      ∃ view, layout.inputs[2]? = some view ∧
      ∃ e : view.shape.Index,
        (paramInt L 208 .w64 + (b.val : ℤ) * 4, Width.w32) ∈ cellsRead binding params L M₀ (view.expr e) := by
  have hint208 : MemRead.intAt? L.param 208 .w64 = some (paramInt L 208 .w64) := by simp [MemRead.intAt?, F.hload_208]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  refine ⟨_, rfl, _, rfl, ⟨b, ()⟩, ?_⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.expr, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [Option.map_none, cast_eq]
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, hint208, hint224, h208nz]
  simp

private theorem roCell_bounds_and_disjoint {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hpre_sz : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcrim : CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hoap : OutputsApart ((memSpec (𝕜 := 𝕜)).spec sz) params binding (memSpec (𝕜 := 𝕜)).stateViews L M₀)
    {vIdx : Nat} {layout view} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (hv : layout.inputs[vIdx]? = some view) {e : view.shape.Index} {p : ℤ}
    (hmem : (p, Width.w32) ∈ cellsRead binding params L M₀ (view.expr e)) :
    (0 ≤ p ∧ p + 4 ≤ 2 ^ 64) ∧
    (∀ (bb : Addr) (wb : Width), AllowedWrite L M₀ bb wb →
      bb + wb.bytes ≤ p.toNat ∨ p.toNat + 4 ≤ bb) := by
  have hv_mem : view ∈ layout.inputs := List.mem_of_getElem? hv
  have hin := (hcrim layout hlay).1 view hv_mem e (p, .w32) hmem
  have hw : Width.w32.bytes = 4 := rfl
  rw [hw] at hin
  refine ⟨hin, fun bb wb haw => ?_⟩
  rcases haw with ⟨rfl, hoc⟩
  have hpZ : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg hin.1
  rcases hoc sz s i hpre_sz with hcell | ⟨hcellA, hcellB⟩
  · rcases hcell with ⟨layout', hlay', oview, hov, fl, hfl, idx, target, hev, htw⟩
    rw [hlay] at hlay'; injection hlay' with hle; subst hle
    obtain ⟨oi, hoi⟩ := List.mem_iff_getElem?.mp hov
    have ho_ap := (hoap layout hlay oi oview hoi idx (bb : ℤ) .w32 ⟨fl, hfl, target, hev, htw⟩).2.2.1
      vIdx view hv e (p, .w32) hmem
    dsimp only at ho_ap
    rw [hw] at ho_ap ⊢
    rcases ho_ap with h1 | h2
    · left
      have h1' : ((bb + 4 : ℕ) : ℤ) ≤ ((p.toNat : ℕ) : ℤ) := by rw [hpZ]; push_cast; exact h1
      exact_mod_cast h1'
    · right
      have h2' : ((p.toNat + 4 : ℕ) : ℤ) ≤ (bb : ℤ) := by push_cast; rw [hpZ]; exact h2
      exact_mod_cast h2'
  · rcases hcellA with ⟨layoutA, hlayA, oviewA, hovA, flA, hflA, idxA, targetA, hevA, htwA⟩
    rw [hlay] at hlayA; injection hlayA with hleA; subst hleA
    obtain ⟨oiA, hoiA⟩ := List.mem_iff_getElem?.mp hovA
    have ho_apA := (hoap layout hlay oiA oviewA hoiA idxA (bb : ℤ) .w16 ⟨flA, hflA, targetA, hevA, htwA⟩).2.2.1
      vIdx view hv e (p, .w32) hmem
    rcases hcellB with ⟨layoutB, hlayB, oviewB, hovB, flB, hflB, idxB, targetB, hevB, htwB⟩
    rw [hlay] at hlayB; injection hlayB with hleB; subst hleB
    obtain ⟨oiB, hoiB⟩ := List.mem_iff_getElem?.mp hovB
    have ho_apB := (hoap layout hlay oiB oviewB hoiB idxB ((bb : ℤ) + 2) .w16 ⟨flB, hflB, targetB, hevB, htwB⟩).2.2.1
      vIdx view hv e (p, .w32) hmem
    have hw16 : Width.w16.bytes = 2 := rfl
    dsimp only at ho_apA ho_apB
    rw [hw, hw16] at ho_apA ho_apB; rw [hw]
    rcases ho_apA with h1 | h2
    · rcases ho_apB with h3 | h4
      · left
        have h3' : ((bb + 4 : ℕ) : ℤ) ≤ ((p.toNat : ℕ) : ℤ) := by rw [hpZ]; push_cast; omega
        exact_mod_cast h3'
      · omega
    · right
      have h2' : ((p.toNat + 4 : ℕ) : ℤ) ≤ (bb : ℤ) := by push_cast; rw [hpZ]; exact h2
      exact_mod_cast h2'

/-! ## 4. Parameterized Evaluation of Static Assumptions & All 3 Store Sites -/

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (ht : t < 256)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hnx : env (.sreg .nctaidX) = some (L.nctaid.x : ℤ))
    (hny : env (.sreg .nctaidY) = some (L.nctaid.y : ℤ))
    (hnz : env (.sreg .nctaidZ) = some (L.nctaid.z : ℤ))
    (hp20  : env (.param 20 .w32)  = some (paramInt L 20 .w32))
    (hp88  : env (.param 88 .w32)  = some (paramInt L 88 .w32))
    (hp120 : env (.param 120 .w64) = some (paramInt L 120 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp152 : env (.param 152 .w64) = some (paramInt L 152 .w64))
    (hp160 : env (.param 160 .w64) = some (paramInt L 160 .w64))
    (hp232 : env (.param 232 .w64) = some 0)
    (cu0 : ℤ) (hcu0_env : env (.iter 100) = some cu0)
    (tSeqlen : SymTerm) (hpSeq : isPureInt tSeqlen = true)
    (hseq_ev : evalInt (fun v => (env v).map Val.int) M₀ tSeqlen = some (sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℤ))
    (hH_seq_lt : (sz.H : ℤ) * (sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℤ) < 2 ^ 31)
    (hcx_lt31 : cid.x < 2 ^ 31) :
    let bF : Fin sz.B := ⟨cid.z, F.hgz ▸ hcz_lt⟩
    let row : ℕ := cid.x * 16 + t / 16
    let col : ℕ := (t % 16) * 4
    let seq : ℕ := sz.seqlen_q bF
    semGuard.eval env = some 0 ∧
    ((cxGuard tSeqlen).eval env ≠ some 0 →
      (row : ℤ) < 2 ^ 31 ∧
      (lseGuard tSeqlen).eval env = some (if t % 16 = 0 ∧ row < sz.H * seq then 1 else 0) ∧
      (row < sz.H * seq →
        (lseAddr tSeqlen).eval env =
          some ((paramInt L 152 .w64 +
            (cu0 + ((row % seq : ℕ) : ℤ) +
             ((row / seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64)) ∧
      (oGuard tSeqlen).eval env = some (if row < sz.H * seq ∧ cid.y * 64 + col < sz.Dv then 1 else 0) ∧
      (row < sz.H * seq →
        (oAddr tSeqlen).eval env =
          some ((paramInt L 120 .w64 +
            (cu0 * signedBits .w64 (paramInt L 128 .w64) +
             ((row % seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
             ((row / seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
             ((cid.y * 64 + col : ℕ) : ℤ)) * 2) % 2 ^ 64))) := by
  intro bF row col seq
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hcy_b : cid.y * 64 < sz.Dv := by
    have hlt : (cid.y : ℤ) < ((sz.Dv : ℤ) + 63) / 64 := by rw [← F.hgy]; exact_mod_cast hcy_lt
    omega
  have hH_lt := F.hH_lt
  have hDv_lt := F.hDv_lt
  have hB_lt := F.hB_lt
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_ev  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcz]
  have hnx_ev  : evalInt venv M₀ (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hnx]
  have hny_ev  : evalInt venv M₀ (.var (.sreg .nctaidY)) = some (L.nctaid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hny]
  have hnz_ev  : evalInt venv M₀ (.var (.sreg .nctaidZ)) = some (L.nctaid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hnz]
  have hp20_ev  : evalInt venv M₀ (.var (.param 20 .w32))  = some (sz.Dv : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp20, F.hDv_eq]
  have hp88_ev  : evalInt venv M₀ (.var (.param 88 .w32))  = some (sz.H : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp88, F.hH_eq]
  have hp120_ev : evalInt venv M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp120]
  have hp128_ev : evalInt venv M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp128]
  have hp136_ev : evalInt venv M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp136]
  have hp152_ev : evalInt venv M₀ (.var (.param 152 .w64)) = some (paramInt L 152 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp152]
  have hp160_ev : evalInt venv M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp160]
  have hp232_ev : evalInt venv M₀ (.var (.param 232 .w64)) = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp232]
  have hcu0_ev  : evalInt venv M₀ (.var (.iter 100)) = some cu0 := by simp [evalInt, SymTerm.evalVal, venv, hcu0_env]
  have hp_cx    : isPureInt (cxGuard tSeqlen) = true := by simp [cxGuard, tLimPlus15, tLimit, isPureInt, Fn1.isData, Fn2.isData, hpSeq]
  have hp_lseG  : isPureInt (lseGuard tSeqlen) = true := by simp [lseGuard, tColMod, tRowDiv, tRow, tLimit, isPureInt, Fn1.isData, Fn2.isData, hpSeq]
  have hp_clzCh : ∀ ks r, isPureInt r = true → isPureInt (tClzChain tSeqlen ks r) = true := by
    intro ks; induction ks with
    | nil => intro _ hr; exact hr
    | cons _ _ ih => intro r hr; simp [tClzChain, bitTest32, isPureInt, Fn2.isData, hpSeq, ih r hr]
  have hp_clz   : isPureInt (tClz32 tSeqlen) = true := by
    unfold tClz32
    let rLo : SymTerm := .app3 .selp (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tSeqlen (.const 1)) (.const 1)) (.const 31) (.const 32)
    have hs31 : isPureInt rLo = true := by simp [rLo, isPureInt, Fn2.isData, hpSeq]
    have hs17 := hp_clzCh clzLoBits rLo hs31
    have hs16 : isPureInt (.app3 .selp (bitTest15 tSeqlen) (.const 16) (tClzChain tSeqlen clzLoBits rLo)) = true := by
      simp [bitTest15, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hs17]
    have hs1 := hp_clzCh clzHiBits _ hs16
    simpa [rLo, isPureInt, Fn2.isData, hpSeq] using hs1
  have hp_shP   : isPureInt (tShiftP tSeqlen) = true := by simp [tShiftP, tLogBase, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_clz]
  have hp_mult  : isPureInt (tFdmMult tSeqlen) = true := by simp [tFdmMult, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_shP]
  have hp_sh    : isPureInt (tFdmShift tSeqlen) = true := by simp [tFdmShift, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_shP]
  have hp_head  : isPureInt (tHead tSeqlen) = true := by simp [tHead, tRow, tRowDiv, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_mult, hp_sh]
  have hp_seq   : isPureInt (tSeq tSeqlen) = true := by simp [tSeq, tRow, tRowDiv, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_head]
  have hp_hg    : isPureInt (tHeadG tSeqlen) = true := by simp [tHeadG, tRow, tRowDiv, tLimit, isPureInt, Fn1.isData, Fn2.isData, hpSeq, hp_head]
  have hp_lseA  : isPureInt (lseAddr tSeqlen) = true := by simp [lseAddr, isPureInt, Fn1.isData, Fn2.isData, hp_head, hp_seq]
  have hp_oG    : isPureInt (oGuard tSeqlen) = true := by simp [oGuard, tCol4, tColMod, tRowDiv, isPureInt, Fn1.isData, Fn2.isData, hp_hg]
  have hp_oA    : isPureInt (oAddr tSeqlen) = true := by simp [oAddr, tCol4, tColMod, tRowDiv, isPureInt, Fn1.isData, Fn2.isData, hp_seq, hp_hg]
  constructor
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold semGuard
    have h0 := evalInt_setp_s64_zero hp232_ev (by decide) (by decide)
    have h1 := evalInt_setp_s32 .ne htid_ev (evalInt_const venv M₀ 0)
    have h2 := evalInt_setp_s32 .ne hcx_ev (evalInt_add32 hnx_ev (evalInt_const venv M₀ 4294967295))
    have h3 := evalInt_setp_s32 .ne hcy_ev (evalInt_add32 hny_ev (evalInt_const venv M₀ 4294967295))
    have h4 := evalInt_setp_s32 .ne hcz_ev (evalInt_add32 hnz_ev (evalInt_const venv M₀ 4294967295))
    have hor1 := evalInt_pbin_or h1 h0
    simp only [↓reduceIte, beq_self_eq_true, Bool.or_true] at hor1
    have hor2 := evalInt_pbin_or h2 hor1
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hor2
    have hor3 := evalInt_pbin_or h3 hor2
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hor3
    have hor4 := evalInt_pbin_or h4 hor3
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hor4
    rw [evalInt_pnot hor4 (Or.inr rfl)]
    rfl
  · intro hcxG
    have hseq_lt31 : (seq : ℤ) < 2 ^ 31 := by
      obtain ⟨_, cu1, _, _, hcu1_lt, _, _, _, _, hno, hwi⟩ := F.hbatch bF
      by_cases hz : paramInt L 208 .w64 = 0
      · have := hno hz; omega
      · have := (hwi hz).2; omega
    have htLimit_ev : evalInt venv M₀ (tLimit tSeqlen) = some ((sz.H * seq : ℕ) : ℤ) := by
      unfold tLimit
      rw [evalInt_mulLo32 hp88_ev hseq_ev (Int.natCast_nonneg _) hH_lt (Int.natCast_nonneg _) hseq_lt31 (by omega)]
      push_cast; rfl
    have hcx_bound : cid.x * 16 + 15 < 2 ^ 31 ∧ 0 < sz.H * seq := by
      have hp15 := evalInt_add32 htLimit_ev (evalInt_const venv M₀ 15)
      set lim : ℕ := sz.H * seq
      have hlim_lt : (lim : ℤ) < 2 ^ 31 := by exact_mod_cast hH_seq_lt
      have hp15_eq : evalInt venv M₀ (tLimPlus15 tSeqlen) = some (((lim + 15 : ℕ) : ℤ)) := by
        unfold tLimPlus15; rw [hp15]; congr 1; push_cast; omega
      have scx : toSigned .w32 (cid.x : ℤ) = (cid.x : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
      by_cases hwrap : lim + 15 < 2 ^ 31
      · have hshr31 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) = some 0 := by
          change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const ((31 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .s (k := 31) (by decide) hp15_eq]; congr 1
          have hts : toSigned .w32 ((lim + 15 : ℕ) : ℤ) = ((lim + 15 : ℕ) : ℤ) := by
            dsimp [toSigned, Width.bits]; split_ifs <;> omega
          simp only [↓reduceIte, hts]; omega
        have hshr28 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28)) = some 0 := by
          change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const ((28 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .u (k := 28) (by decide) hshr31]; rfl
        have hadd : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (tLimPlus15 tSeqlen)
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28))) =
            some ((lim + 15 : ℕ) : ℤ) := by
          rw [evalInt_add32 hp15_eq hshr28]; congr 1; omega
        have hdiv16 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) (tLimPlus15 tSeqlen)
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28)))
            (.const 4)) = some (((lim + 15) / 16 : ℕ) : ℤ) := by
          change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) _ (.const ((4 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .s (k := 4) (by decide) hadd]; congr 1
          have hts : toSigned .w32 ((lim + 15 : ℕ) : ℤ) = ((lim + 15 : ℕ) : ℤ) := by
            dsimp [toSigned, Width.bits]; split_ifs <;> omega
          simp only [↓reduceIte, hts]
          have hd16 : ((lim + 15 : ℕ) : ℤ) / 2 ^ 4 = (((lim + 15) / 16 : ℕ) : ℤ) := by
            exact_mod_cast (Int.natCast_ediv (lim + 15) 16).symm
          rw [hd16]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
        have hcmp := evalInt_setp_s32 .ge hcx_ev hdiv16
        have hcx_eval := eval_of_evalInt_pure (M₀ := M₀) hp_cx (evalInt_pnot hcmp (by split_ifs <;> simp))
        rw [hcx_eval] at hcxG
        have sq : toSigned .w32 (((lim + 15) / 16 : ℕ) : ℤ) = (((lim + 15) / 16 : ℕ) : ℤ) := by
          dsimp [toSigned, Width.bits]; split_ifs <;> omega
        rw [scx, sq] at hcxG
        have hlt_q : (cid.x : ℤ) < (((lim + 15) / 16 : ℕ) : ℤ) := by
          by_contra hge
          have hge_ev : Cmp.eval .ge (cid.x : ℤ) (((lim + 15) / 16 : ℕ) : ℤ) = true := by
            simp only [Cmp.eval, decide_eq_true_eq]; omega
          simp only [hge_ev, ↓reduceIte, show (1 : ℤ) ≠ 0 by decide] at hcxG
          exact hcxG rfl
        exact ⟨by omega, by omega⟩
      · exfalso
        have hshr31 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) = some 4294967295 := by
          change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const ((31 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .s (k := 31) (by decide) hp15_eq]; congr 1
          have hts : toSigned .w32 ((lim + 15 : ℕ) : ℤ) = ((lim + 15 : ℕ) : ℤ) - 2 ^ 32 := by
            dsimp [toSigned, Width.bits]; split_ifs <;> omega
          simp only [↓reduceIte, hts]; omega
        have hshr28 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28)) = some 15 := by
          change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const ((28 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .u (k := 28) (by decide) hshr31]; rfl
        have hadd : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (tLimPlus15 tSeqlen)
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28))) =
            some ((lim + 30 : ℕ) : ℤ) := by
          rw [evalInt_add32 hp15_eq hshr28]; congr 1; push_cast; omega
        have hdiv16 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) (tLimPlus15 tSeqlen)
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (tLimPlus15 tSeqlen) (.const 31)) (.const 28)))
            (.const 4)) =
            some (((((lim + 30 : ℕ) : ℤ) - 2 ^ 32) / 2 ^ 4) % 2 ^ 32) := by
          change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) _ (.const ((4 : ℕ) : ℤ))) = _
          rw [evalInt_shr32 .s (k := 4) (by decide) hadd]; congr 1
          have hts : toSigned .w32 ((lim + 30 : ℕ) : ℤ) = ((lim + 30 : ℕ) : ℤ) - 2 ^ 32 := by
            dsimp [toSigned, Width.bits]; split_ifs <;> omega
          simp only [↓reduceIte, hts]
        have hcmp := evalInt_setp_s32 .ge hcx_ev hdiv16
        have hcx_eval := eval_of_evalInt_pure (M₀ := M₀) hp_cx (evalInt_pnot hcmp (by split_ifs <;> simp))
        rw [hcx_eval] at hcxG
        have hneg_q : toSigned .w32 (((((lim + 30 : ℕ) : ℤ) - 2 ^ 32) / 2 ^ 4) % 2 ^ 32) < 0 := by
          dsimp [toSigned, Width.bits]; split_ifs <;> omega
        rw [scx] at hcxG
        have hge : Cmp.eval .ge (cid.x : ℤ) (toSigned .w32 (((((lim + 30 : ℕ) : ℤ) - 2 ^ 32) / 2 ^ 4) % 2 ^ 32)) = true := by
          simp only [Cmp.eval, decide_eq_true_eq]; omega
        simp only [hge, ↓reduceIte, show (1 : ℤ) ≠ 0 by decide] at hcxG
        exact hcxG rfl
    have hrow_lt31 : (row : ℤ) < 2 ^ 31 := by dsimp only [row]; omega
    have hseq_pos_all : 1 ≤ seq := by
      have : seq ≠ 0 := fun h0 => by have := hcx_bound.2; rw [h0] at this; simp at this
      omega
    have htRowDiv_ev : evalInt venv M₀ tRowDiv = some (t : ℤ) := by
      unfold tRowDiv
      have h1 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) = some 0 := by
        change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const ((31 : ℕ) : ℤ))) = some 0
        rw [evalInt_shr32 .s (k := 31) (by decide) htid_ev]
        congr 1; dsimp [toSigned, Width.bits]; split_ifs <;> omega
      have h2 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) (.const 28)) = some 0 := by
        change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) (.const ((28 : ℕ) : ℤ))) = some 0
        rw [evalInt_shr32 .u (k := 28) (by decide) h1]; rfl
      rw [evalInt_add32 htid_ev h2]; congr 1; omega
    have htRow_ev : evalInt venv M₀ tRow = some (row : ℤ) := by
      unfold tRow
      have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 4)) = some ((cid.x * 16 : ℕ) : ℤ) := by
        change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((4 : ℕ) : ℤ))) = _
        rw [evalInt_shl32 .b (k := 4) (by decide) hcx_ev]; congr 1; push_cast; omega
      have hshr : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const 4)) = some ((t / 16 : ℕ) : ℤ) := by
        change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const ((4 : ℕ) : ℤ))) = _
        rw [evalInt_shr32 .s (k := 4) (by decide) htRowDiv_ev]
        congr 1; dsimp [toSigned, Width.bits]; split_ifs <;> omega
      rw [evalInt_add32 hsh hshr]; congr 1; dsimp only [row]; push_cast; omega
    have htColMod_ev : evalInt venv M₀ tColMod = some ((t % 16 : ℕ) : ℤ) := by
      unfold tColMod
      have hand := evalInt_and_mask_low4 htRowDiv_ev ht
      rw [evalInt_sub32 htid_ev hand]; congr 1; push_cast; omega
    have htCol4_ev : evalInt venv M₀ tCol4 = some (col : ℤ) := by
      unfold tCol4
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) tColMod (.const ((2 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 .b (k := 2) (by decide) htColMod_ev]
      congr 1; dsimp only [col]; push_cast; omega
    have hHead_all : evalInt venv M₀ (tHead tSeqlen) = some ((row / seq : ℕ) : ℤ) :=
      evalInt_fastDivmod_device hseq_ev htRow_ev hseq_pos_all (by exact_mod_cast hseq_lt31) (by exact_mod_cast hrow_lt31)
    have hSeq_ev : row < sz.H * seq → evalInt venv M₀ (tSeq tSeqlen) = some ((row % seq : ℕ) : ℤ) := by
      intro hlt
      have hseq_pos : 0 < seq := by omega
      have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
      have hq_lt31 : ((row / seq : ℕ) : ℤ) < 2 ^ 31 := by omega
      have hmul_le : ((row / seq : ℕ) : ℤ) * (seq : ℤ) ≤ (row : ℤ) := by
        have := Nat.mul_div_le row seq; rw [Nat.mul_comm] at this; exact_mod_cast this
      unfold tSeq
      have hmul := evalInt_mulLo32 hHead_all hseq_ev (Int.natCast_nonneg _) hq_lt31
        (Int.natCast_nonneg _) hseq_lt31 (lt_of_le_of_lt hmul_le (by omega))
      rw [evalInt_sub32 htRow_ev hmul]
      congr 1
      have hdm : (row / seq) * seq + row % seq = row := by
        have := Nat.div_add_mod row seq; rw [Nat.mul_comm] at this; exact this
      have : (row : ℤ) - ((row / seq : ℕ) : ℤ) * (seq : ℤ) = ((row % seq : ℕ) : ℤ) := by
        have hdmZ : (((row / seq) * seq + row % seq : ℕ) : ℤ) = (row : ℤ) := by exact_mod_cast hdm
        push_cast at hdmZ; omega
      rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    have hlim_lt31 : ((sz.H * seq : ℕ) : ℤ) < 2 ^ 31 := by exact_mod_cast hH_seq_lt
    have hHeadG_ev : evalInt venv M₀ (tHeadG tSeqlen) =
        some (if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else 4294967295) := by
      unfold tHeadG
      have hcmp := evalInt_setp_s32 .lt htRow_ev htLimit_ev
      have sr : toSigned .w32 (row : ℤ) = (row : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
      have sl : toSigned .w32 ((sz.H * seq : ℕ) : ℤ) = ((sz.H * seq : ℕ) : ℤ) := by
        dsimp [toSigned, Width.bits]; split_ifs <;> omega
      rw [sr, sl] at hcmp
      by_cases hlt : row < sz.H * seq
      · have hltZ : (row : ℤ) < ((sz.H * seq : ℕ) : ℤ) := by exact_mod_cast hlt
        have hcmp1 : evalInt venv M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow (tLimit tSeqlen)) = some 1 := by
          rw [hcmp]; simp only [Cmp.eval, hltZ, decide_true, ↓reduceIte]
        rw [evalInt_selp hcmp1 hHead_all (evalInt_const venv M₀ 4294967295)]
        simp only [hlt, ↓reduceIte]
      · have hltZ : ¬((row : ℤ) < ((sz.H * seq : ℕ) : ℤ)) := by exact_mod_cast hlt
        have hcmp0 : evalInt venv M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow (tLimit tSeqlen)) = some 0 := by
          rw [hcmp]; simp only [Cmp.eval, hltZ, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalInt_selp hcmp0 hHead_all (evalInt_const venv M₀ 4294967295)]
        simp only [hlt, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
    refine ⟨hrow_lt31, ?_, ?_, ?_, ?_⟩
    · apply eval_of_evalInt_pure (M₀ := M₀) hp_lseG
      unfold lseGuard
      have h1 := evalInt_setp_s32 .ne htColMod_ev (evalInt_const venv M₀ 0)
      have h2 := evalInt_setp_s32 .ge htRow_ev htLimit_ev
      have sc : toSigned .w32 ((t % 16 : ℕ) : ℤ) = ((t % 16 : ℕ) : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
      have s0 : toSigned .w32 0 = 0 := by decide
      have sr : toSigned .w32 (row : ℤ) = (row : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
      have sl : toSigned .w32 ((sz.H * seq : ℕ) : ℤ) = ((sz.H * seq : ℕ) : ℤ) := by
        dsimp [toSigned, Width.bits]; split_ifs <;> omega
      rw [sc, s0] at h1; rw [sr, sl] at h2
      rw [evalInt_pnot (evalInt_pbin_or h1 h2) (by split_ifs <;> simp)]
      apply congrArg some
      by_cases hm : t % 16 = 0 <;> by_cases hr : row < sz.H * seq
      · have hgeF : ¬(((sz.H * seq : ℕ) : ℤ) ≤ (row : ℤ)) := by
          have : (row : ℤ) < ((sz.H * seq : ℕ) : ℤ) := by exact_mod_cast hr
          omega
        simp only [Cmp.eval, hm, hr, and_self, hgeF, decide_false, Bool.false_eq_true, ↓reduceIte,
          show decide (((0 : ℕ) : ℤ) ≠ 0) = false from rfl,
          show ((0 : ℤ) == 1) = false from rfl, Bool.or_false]
      · have hrZ : ((sz.H * seq : ℕ) : ℤ) ≤ (row : ℤ) := by exact_mod_cast Nat.le_of_not_lt hr
        simp only [Cmp.eval, hm, hr, and_false, hrZ, decide_true, ↓reduceIte,
          beq_self_eq_true, Bool.or_true, show (1 : ℤ) ≠ 0 by decide]
      · have hne1 : decide (((t % 16 : ℕ) : ℤ) ≠ 0) = true := decide_eq_true (by exact_mod_cast hm)
        simp only [Cmp.eval, hm, hr, false_and, hne1, ↓reduceIte, beq_self_eq_true,
          Bool.true_or, show (1 : ℤ) ≠ 0 by decide]
      · have hne1 : decide (((t % 16 : ℕ) : ℤ) ≠ 0) = true := decide_eq_true (by exact_mod_cast hm)
        simp only [Cmp.eval, hm, hr, false_and, hne1, ↓reduceIte, beq_self_eq_true,
          Bool.true_or, show (1 : ℤ) ≠ 0 by decide]
    · intro hlt
      apply eval_of_evalInt_pure (M₀ := M₀) hp_lseA
      unfold lseAddr
      have hseq_pos : 0 < seq := by omega
      have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
      have hr_lt : row % seq < seq := Nat.mod_lt row hseq_pos
      have hc_h := evalInt_cvt_s32_s64 hHead_all (Int.natCast_nonneg _) (by omega)
      have hc_s := evalInt_cvt_s32_s64 (hSeq_ev hlt) (Int.natCast_nonneg _) (by omega)
      have hm1 := evalInt_mulLo64 hp160_ev hc_h
      have ha1 := evalInt_add64 hm1 hcu0_ev
      have ha2 := evalInt_add64 ha1 hc_s
      have hsh := evalInt_shl64_2 ha2
      rw [evalInt_add64 hp152_ev hsh]
      congr 1
      exact mod64_lse (paramInt L 152 .w64) (paramInt L 160 .w64) ((row / seq : ℕ) : ℤ) cu0 ((row % seq : ℕ) : ℤ)
    · apply eval_of_evalInt_pure (M₀ := M₀) hp_oG
      unfold oGuard
      have h1 := evalInt_setp_s32 .lt hHeadG_ev (evalInt_const venv M₀ 0)
      have hcy64 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)) =
          some ((cid.y * 64 : ℕ) : ℤ) := by
        change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const ((6 : ℕ) : ℤ))) = _
        rw [evalInt_shl32 .b (k := 6) (by decide) hcy_ev]; congr 1; push_cast; omega
      have hsub : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32))
          (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6))) = some ((sz.Dv - cid.y * 64 : ℕ) : ℤ) := by
        rw [evalInt_sub32 hp20_ev hcy64]; congr 1; omega
      have h2 := evalInt_setp_s32 .ge htCol4_ev hsub
      have s0 : toSigned .w32 0 = 0 := by decide
      have sc4 : toSigned .w32 (col : ℤ) = (col : ℤ) := by
        dsimp [toSigned, Width.bits, col]; split_ifs <;> omega
      have ssub : toSigned .w32 ((sz.Dv - cid.y * 64 : ℕ) : ℤ) = ((sz.Dv - cid.y * 64 : ℕ) : ℤ) := by
        dsimp [toSigned, Width.bits]; split_ifs <;> omega
      have shg : toSigned .w32 (if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else 4294967295) =
          if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else -1 := by
        split_ifs with hr
        · have hseq_pos : 0 < seq := by omega
          have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hr)
          dsimp [toSigned, Width.bits]; split_ifs <;> omega
        · decide
      rw [shg, s0] at h1; rw [sc4, ssub] at h2
      rw [evalInt_pnot (evalInt_pbin_or h1 h2) (by split_ifs <;> simp)]
      apply congrArg some
      by_cases hr : row < sz.H * seq <;> by_cases hc : cid.y * 64 + col < sz.Dv
      · have h1f : ¬(((row / seq : ℕ) : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
        have h2f : ¬(((sz.Dv - cid.y * 64 : ℕ) : ℤ) ≤ (col : ℤ)) := by omega
        simp only [Cmp.eval, hr, hc, and_self, h1f, h2f, decide_false, Bool.false_eq_true,
          ↓reduceIte, show ((0 : ℤ) == 1) = false from rfl, Bool.or_false]
      · have h2t : ((sz.Dv - cid.y * 64 : ℕ) : ℤ) ≤ (col : ℤ) := by omega
        simp only [Cmp.eval, hr, hc, and_false, h2t, decide_true, ↓reduceIte, beq_self_eq_true,
          Bool.or_true, show (1 : ℤ) ≠ 0 by decide]
      · simp only [Cmp.eval, hr, hc, false_and, ↓reduceIte, show (-1 : ℤ) < 0 by decide, decide_true,
          beq_self_eq_true, Bool.true_or, show (1 : ℤ) ≠ 0 by decide]
      · simp only [Cmp.eval, hr, hc, false_and, ↓reduceIte, show (-1 : ℤ) < 0 by decide, decide_true,
          beq_self_eq_true, Bool.true_or, show (1 : ℤ) ≠ 0 by decide]
    · intro hlt
      apply eval_of_evalInt_pure (M₀ := M₀) hp_oA
      unfold oAddr
      have hseq_pos : 0 < seq := by omega
      have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
      have hr_lt : row % seq < seq := Nat.mod_lt row hseq_pos
      have hcy64 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)) =
          some ((cid.y * 64 : ℕ) : ℤ) := by
        change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const ((6 : ℕ) : ℤ))) = _
        rw [evalInt_shl32 .b (k := 6) (by decide) hcy_ev]; congr 1; push_cast; omega
      have hc_y64 := evalInt_cvt_s32_s64 hcy64 (Int.natCast_nonneg _) (by omega)
      have hc_c4 := evalInt_cvt_s32_s64 htCol4_ev (Int.natCast_nonneg _) (by dsimp only [col]; omega)
      have hc_s := evalInt_cvt_s32_s64 (hSeq_ev hlt) (Int.natCast_nonneg _) (by omega)
      have hhg_pos : evalInt venv M₀ (tHeadG tSeqlen) = some ((row / seq : ℕ) : ℤ) := by
        simp [hHeadG_ev, hlt]
      have hc_h := evalInt_cvt_s32_s64 hhg_pos (Int.natCast_nonneg _) (by omega)
      have ha1 := evalInt_add64 hc_y64 hc_c4
      have hcus := evalInt_add64 hcu0_ev hc_s
      have hm0 := evalInt_mulLo64 hp128_ev hcus
      have ha2 := evalInt_add64 ha1 hm0
      have hm2 := evalInt_mulLo64 hp136_ev hc_h
      have ha3 := evalInt_add64 ha2 hm2
      have hsh := evalInt_shl64_1 ha3
      rw [evalInt_add64 hp120_ev hsh]
      congr 1
      rw [mod64_o (paramInt L 120 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64)
        ((cid.y * 64 : ℕ) : ℤ) (col : ℤ) cu0 ((row % seq : ℕ) : ℤ) ((row / seq : ℕ) : ℤ)]
      push_cast; rfl

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-3 `FlashAttnFwdCombine` (`e190de16ea`, `Varlen=1`):
For ANY standard non-dynamic `Varlen=1` launch `L` (`scheduler_params.algo = 0`,
`num_splits_dynamic_ptr = 0`, `varlen_batch_idx_ptr = 0`, covering both `seqused = 0` and
`seqused ≠ 0`) satisfying `CudaLaunchFits memSpec L`, `MemIntFits M₀`, and `memSpec.pre L M₀`,
with `M₀.CellsLe8`, `.w32` cells backing `cu_seqlens`/`seqused`, and no `.pair` cell strictly
straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g` from
`SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hM : MemIntFits M₀)
    (hpre : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (h216 : MemRead.load L.param 216 .w64 = some (.int 0))
    (h224 : MemRead.load L.param 224 .w64 = some (.int 0))
    (h288 : MemRead.load L.param 288 .w32 = some (.int 0))
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hCuCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ b ≤ sz.B, ∃ v, M₀.rd (paramInt L 200 .w64 + (b : ℤ) * 4).toNat = some ⟨.w32, v⟩)
    (hSeqCells : ∀ (sz : Sizes) s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      paramInt L 208 .w64 ≠ 0 →
      ∀ b < sz.B, ∃ v, M₀.rd (paramInt L 208 .w64 + (b : ℤ) * 4).toNat = some ⟨.w32, v⟩)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨hntid_eq, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hAll⟩ := hpre
  obtain ⟨hvim₀, hoap₀, _, _, hcrim₀, _, _⟩ := hAll sz₀ s₀ i₀ hpre₀
  have F₀ := extract_pre_facts hC hM h224 h288 hpre₀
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
  have hfinish :
      ((∀ a, (∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
          (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
          g.global.rd a = M₀.rd a) ∧
       (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
          AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op)) →
      (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
      (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
        AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
    rintro ⟨hframe8, hinf⟩
    refine ⟨?_, hinf⟩
    intro a ha
    have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
      intro b w haw
      rcases haw with ⟨rfl, hoc⟩
      rcases hoc sz₀ s₀ i₀ hpre₀ with h32 | ⟨h16a, h16b⟩
      · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl h32)
        have hw : Width.w32.bytes = 4 := rfl
        rw [hw] at hdisj ⊢
        rcases hdisj with h1 | h2
        · right; exact_mod_cast h1
        · left; exact_mod_cast h2
      · have hda := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl h16a)
        have hdb := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2) .w16 (Or.inl h16b)
        have hw16 : Width.w16.bytes = 2 := rfl
        have hw32 : Width.w32.bytes = 4 := rfl
        rw [hw16] at hda hdb; rw [hw32]
        rcases hda with h1 | h2
        · right; exact_mod_cast h1
        · rcases hdb with h3 | h4
          · omega
          · have hle : (b : ℤ) + 4 ≤ (a : ℤ) := by push_cast at h4; omega
            left; exact_mod_cast hle
    exact hframe8 a hfar (hnp a)
  apply hfinish
  have mk_store_valid :
      ∀ (c : Fin m) (tid : Fin n) (env : Var → Option ℤ) (tSeqlen : SymTerm) (cu0₀ : ℤ),
        let cid := (L.cta c.val).ctaid
        env (.sreg .tidX) = some (tid.val : ℤ) →
        env (.sreg .ctaidX) = some (cid.x : ℤ) →
        env (.sreg .ctaidY) = some (cid.y : ℤ) →
        env (.sreg .ctaidZ) = some (cid.z : ℤ) →
        env (.sreg .nctaidX) = some (L.nctaid.x : ℤ) →
        env (.sreg .nctaidY) = some (L.nctaid.y : ℤ) →
        env (.sreg .nctaidZ) = some (L.nctaid.z : ℤ) →
        env (.param 20 .w32) = some (paramInt L 20 .w32) →
        env (.param 88 .w32) = some (paramInt L 88 .w32) →
        env (.param 120 .w64) = some (paramInt L 120 .w64) →
        env (.param 128 .w64) = some (paramInt L 128 .w64) →
        env (.param 136 .w64) = some (paramInt L 136 .w64) →
        env (.param 152 .w64) = some (paramInt L 152 .w64) →
        env (.param 160 .w64) = some (paramInt L 160 .w64) →
        env (.param 232 .w64) = some 0 →
        env (.iter 100) = some cu0₀ →
        isPureInt tSeqlen = true →
        (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
          ∀ hb : cid.z < sz.B,
            evalInt (fun v => (env v).map Val.int) M₀ tSeqlen = some (sz.seqlen_q ⟨cid.z, hb⟩ : ℤ) ∧
            0 ≤ cu0₀ ∧ cu0₀ < 2 ^ 31 ∧
            MemRead.intAt? M₀ (paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cu0₀) →
        ∀ op : SymTmaOp,
          ((∃ site pc, op = .memStore site pc (.var (.param 232 .w64)) .w32 1 ∧ pc[0]? = some semGuard) ∨
           (∃ site pc, op = .memStore site pc (lseAddr tSeqlen) .w32 1 ∧
              pc[0]? = some (lseGuard tSeqlen) ∧ pc[4]? = some (cxGuard tSeqlen)) ∨
           (∃ site pc, op = .memStore site pc (oAddr tSeqlen) .w32 2 ∧
              pc[0]? = some (oGuard tSeqlen) ∧ pc[3]? = some (cxGuard tSeqlen))) →
          op.Valid env (L.cta c.val) (AllowedWrite L M₀) (fun _ _ => True) := by
    intro c tid env tSeqlen cu0₀ cid
      htx hcx hcy hcz hnx hny hnz hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232 hcu0_e hpSeq hSeqAll
      op hop
    obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
    let b₀ : Fin sz₀.B := ⟨cid.z, F₀.hgz ▸ hcz_lt⟩
    have htid_lt : tid.val < 256 := hn ▸ tid.isLt
    have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx_lt hC.2.1
    obtain ⟨_, _, _, _, _, _, hH_seq₀, _, _, _, _⟩ := F₀.hbatch b₀
    have hS₀ := hSeqAll sz₀ s₀ i₀ hpre₀ (F₀.hgz ▸ hcz_lt)
    have hev₀ := eval_all_ops (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
      htx hcx hcy hcz hnx hny hnz hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232
      cu0₀ hcu0_e tSeqlen hpSeq hS₀.1 hH_seq₀ hcx_lt31
    rcases hop with ⟨site, pc, rfl, hpc0⟩ | ⟨site, pc, rfl, hpc0, hpcCx⟩ | ⟨site, pc, rfl, hpc0, hpcCx⟩
    · intro hpc
      exact absurd hev₀.1 (hpc semGuard (List.mem_of_getElem? hpc0))
    · intro hpc
      have hcx_ne := hpc (cxGuard tSeqlen) (List.mem_of_getElem? hpcCx)
      have hev₀' := hev₀.2 hcx_ne
      have hgd_ne := hpc (lseGuard tSeqlen) (List.mem_of_getElem? hpc0)
      rw [hev₀'.2.1] at hgd_ne
      have hcond₀ : tid.val % 16 = 0 ∧ cid.x * 16 + tid.val / 16 < sz₀.H * sz₀.seqlen_q b₀ := by
        split_ifs at hgd_ne with h
        · exact h
        · exact absurd rfl hgd_ne
      have haddr₀ := hev₀'.2.2.1 hcond₀.2
      refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨rfl, fun sz s i hpre_sz => ?_⟩
      have F := extract_pre_facts hC hM h224 h288 hpre_sz
      have hvim := (hAll sz s i hpre_sz).1
      let bF : Fin sz.B := ⟨cid.z, F.hgz ▸ hcz_lt⟩
      obtain ⟨_, _, _, _, _, _, hH_seq, _, _, _, _⟩ := F.hbatch bF
      have hS := hSeqAll sz s i hpre_sz (F.hgz ▸ hcz_lt)
      have hev := (eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
        htx hcx hcy hcz hnx hny hnz hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232
        cu0₀ hcu0_e tSeqlen hpSeq hS.1 hH_seq hcx_lt31).2 hcx_ne
      have hgd_ne' := hpc (lseGuard tSeqlen) (List.mem_of_getElem? hpc0)
      rw [hev.2.1] at hgd_ne'
      have hcond : tid.val % 16 = 0 ∧ cid.x * 16 + tid.val / 16 < sz.H * sz.seqlen_q bF := by
        split_ifs at hgd_ne' with h
        · exact h
        · exact absurd rfl hgd_ne'
      have hseq_pos : 0 < sz.seqlen_q bF := by
        by_contra h0; have : sz.seqlen_q bF = 0 := by omega
        have hc2 := hcond.2; rw [this] at hc2; omega
      have hh_lt : (cid.x * 16 + tid.val / 16) / sz.seqlen_q bF < sz.H :=
        (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hcond.2)
      have hr_lt : (cid.x * 16 + tid.val / 16) % sz.seqlen_q bF < sz.seqlen_q bF :=
        Nat.mod_lt _ hseq_pos
      have hoc := outputCell_lse (M₀ := M₀) F cid.z
        ((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF)
        ((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF)
        (F.hgz ▸ hcz_lt) hh_lt hr_lt hS.2.2.2 hS.2.1 hS.2.2.1
      have hmem := outputCell_inMem hvim hoc
      have heq := Option.some.inj (haddr₀.symm.trans (hev.2.2.1 hcond.2))
      have hmod : (paramInt L 152 .w64 +
          (cu0₀ + (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) *
             signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64 =
          paramInt L 152 .w64 +
          (cu0₀ + (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) *
             signedBits .w64 (paramInt L 160 .w64)) * 4 := by
        have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hmem
        exact Int.emod_eq_of_lt hmem.1 (by omega)
      have hpZ_eq : ((((paramInt L 152 .w64 +
          (cu0₀ + (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q b₀ : ℕ) : ℤ) +
           (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q b₀ : ℕ) : ℤ) *
             signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64).toNat + 0 * Width.w32.bytes : ℕ) : ℤ) =
          paramInt L 152 .w64 +
          (cu0₀ + (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) *
             signedBits .w64 (paramInt L 160 .w64)) * 4 := by
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
      exact Or.inl (by rwa [hpZ_eq])
    · intro hpc
      have hcx_ne := hpc (cxGuard tSeqlen) (List.mem_of_getElem? hpcCx)
      have hev₀' := hev₀.2 hcx_ne
      have hgd_ne := hpc (oGuard tSeqlen) (List.mem_of_getElem? hpc0)
      rw [hev₀'.2.2.2.1] at hgd_ne
      have hcond₀ : cid.x * 16 + tid.val / 16 < sz₀.H * sz₀.seqlen_q b₀ ∧
          cid.y * 64 + (tid.val % 16) * 4 < sz₀.Dv := by
        split_ifs at hgd_ne with h
        · exact h
        · exact absurd rfl hgd_ne
      have haddr₀ := hev₀'.2.2.2.2 hcond₀.1
      refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
      refine ⟨rfl, fun sz s i hpre_sz => ?_⟩
      have F := extract_pre_facts hC hM h224 h288 hpre_sz
      have hvim := (hAll sz s i hpre_sz).1
      let bF : Fin sz.B := ⟨cid.z, F.hgz ▸ hcz_lt⟩
      obtain ⟨_, _, _, _, _, _, hH_seq, _, _, _, _⟩ := F.hbatch bF
      have hS := hSeqAll sz s i hpre_sz (F.hgz ▸ hcz_lt)
      have hev := (eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
        htx hcx hcy hcz hnx hny hnz hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232
        cu0₀ hcu0_e tSeqlen hpSeq hS.1 hH_seq hcx_lt31).2 hcx_ne
      have hgd_ne' := hpc (oGuard tSeqlen) (List.mem_of_getElem? hpc0)
      rw [hev.2.2.2.1] at hgd_ne'
      have hcond : cid.x * 16 + tid.val / 16 < sz.H * sz.seqlen_q bF ∧
          cid.y * 64 + (tid.val % 16) * 4 < sz.Dv := by
        split_ifs at hgd_ne' with h
        · exact h
        · exact absurd rfl hgd_ne'
      have hseq_pos : 0 < sz.seqlen_q bF := by
        by_contra h0; have : sz.seqlen_q bF = 0 := by omega
        have hc1 := hcond.1; rw [this] at hc1; omega
      have hh_lt : (cid.x * 16 + tid.val / 16) / sz.seqlen_q bF < sz.H :=
        (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hcond.1)
      have hr_lt : (cid.x * 16 + tid.val / 16) % sz.seqlen_q bF < sz.seqlen_q bF :=
        Nat.mod_lt _ hseq_pos
      have hd_lt0 : cid.y * 64 + (tid.val % 16) * 4 + 2 * j < sz.Dv := by
        have hd4 := F.hDv_mod4; omega
      have hd_lt1 : cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1) < sz.Dv := by
        have hd4 := F.hDv_mod4; omega
      have hoc0 := outputCell_o (M₀ := M₀) F cid.z
        ((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF)
        ((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF)
        (cid.y * 64 + (tid.val % 16) * 4)
        (F.hgz ▸ hcz_lt) hr_lt hh_lt hcond.2 hS.2.2.2 hS.2.1 hS.2.2.1
      have hocA := outputCell_o (M₀ := M₀) F cid.z
        ((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF)
        ((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF)
        (cid.y * 64 + (tid.val % 16) * 4 + 2 * j)
        (F.hgz ▸ hcz_lt) hr_lt hh_lt hd_lt0 hS.2.2.2 hS.2.1 hS.2.2.1
      have hocB := outputCell_o (M₀ := M₀) F cid.z
        ((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF)
        ((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF)
        (cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1))
        (F.hgz ▸ hcz_lt) hr_lt hh_lt hd_lt1 hS.2.2.2 hS.2.1 hS.2.2.1
      have hmem0 := outputCell_inMem hvim hoc0
      have heq := Option.some.inj (haddr₀.symm.trans (hev.2.2.2.2 hcond.1))
      have hmod : (paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64 =
          paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2 := by
        have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hmem0
        exact Int.emod_eq_of_lt hmem0.1 (by omega)
      have hpZ_eq0 : ((((paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q b₀ : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q b₀ : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w32.bytes : ℕ) : ℤ) =
          paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 + 2 * j : ℕ) : ℤ)) * 2 := by
        have hw32 : Width.w32.bytes = 4 := rfl
        rw [hw32, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
        push_cast; ring
      have hpZ_eq1 : ((((paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q b₀ : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q b₀ : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w32.bytes : ℕ) : ℤ) + 2 =
          paramInt L 120 .w64 +
          (cu0₀ * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) % sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((cid.x * 16 + tid.val / 16) / sz.seqlen_q bF : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1) : ℕ) : ℤ)) * 2 := by
        rw [hpZ_eq0]; push_cast; ring
      exact Or.inr ⟨by rwa [hpZ_eq0], by rwa [hpZ_eq1]⟩
  have mk_rd_cell : ∀ {a : Addr} {val : ℤ},
      (∃ v, M₀.rd a = some ⟨.w32, v⟩) → MemRead.intAt? M₀ a .w32 = some val →
      M₀.rd a = some ⟨.w32, .int val⟩ := by
    intro a val ⟨v, hv⟩ hint
    have hca : MemRead.cellAt? M₀ a .w32 = some v := by
      unfold MemRead.cellAt?; rw [show MemRead.rd M₀ a = M₀.rd a from rfl, hv]; simp
    have hld : MemRead.load M₀ a .w32 = some v := by unfold MemRead.load; rw [hca]; rfl
    unfold MemRead.intAt? at hint; rw [hld] at hint
    cases v with
    | int z => injection hint with hz; subst hz; exact hv
    | num _ _ | pair _ _ => cases hint
  by_cases h208_z : paramInt L 208 .w64 = 0
  · -- Case 1: `params.seqused = 0` (`NO_SEQ`)
    obtain ⟨out, hfp, hexited, hshfls, hloops, hros_mem, hops_mem⟩ := of_extractFp fp_noSeq_extracted
    have hmain :=
      sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
        (AW := AllowedWrite L M₀) (AR := fun _ _ => True) (sp := fun _ _ _ _ => True)
        hfp (by simp [hexited])
        (fun c tid => by
          let cid := (L.cta c.val).ctaid
          obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
          have htid_lt : tid.val < 256 := hn ▸ tid.isLt
          let b₀ : Fin sz₀.B := ⟨cid.z, F₀.hgz ▸ hcz_lt⟩
          obtain ⟨cu0, cu1, hcu0_nn, hcu01, hcu1_lt, _, _, hcu0_mem, hcu1_mem, hseq_eq, _⟩ := F₀.hbatch b₀
          let env : Var → Option ℤ := fun
            | .sreg .tidX    => some (tid.val : ℤ)
            | .sreg .ctaidX  => some (cid.x : ℤ)
            | .sreg .ctaidY  => some (cid.y : ℤ)
            | .sreg .ctaidZ  => some (cid.z : ℤ)
            | .sreg .nctaidX => some (L.nctaid.x : ℤ)
            | .sreg .nctaidY => some (L.nctaid.y : ℤ)
            | .sreg .nctaidZ => some (L.nctaid.z : ℤ)
            | .param off w   =>
              match MemRead.load L.param off w with
              | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
              | _ => none
            | .iter 100      => some cu0
            | .iter 101      => some cu0
            | .iter 102      => some cu1
            | _ => none
          have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_nctaid : (L.cta c.val).nctaid = L.nctaid := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hnx_lt32 : L.nctaid.x < 2 ^ 32 := lt_trans hC.2.1 (by decide)
          have hny_lt32 : L.nctaid.y < 2 ^ 32 := lt_trans hC.2.2.1 (by decide)
          have hnz_lt32 : L.nctaid.z < 2 ^ 32 := lt_trans hC.2.2.2.1 (by decide)
          have hcx_lt32 : cid.x < 2 ^ 32 := lt_trans hcx_lt hnx_lt32
          have hcy_lt32 : cid.y < 2 ^ 32 := lt_trans hcy_lt hny_lt32
          have hcz_lt32 : cid.z < 2 ^ 32 := lt_trans hcz_lt hnz_lt32
          have hok : FpEnvOk (L.cta c.val) tid.val env := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [env] at hz
              · subst hz; simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htid_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
            sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env, SReg.width] at hw hz
            param := fun off w v hv z hz => by
              rw [hcta_param] at hv; change MemRead.load L.param off w = some v at hv
              simp only [env] at hz; rw [hv] at hz
              cases v with
              | int z' =>
                simp only at hz; split_ifs at hz with hfit
                injection hz with hz; subst hz
                exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2], by simp [Val.Fits, hfit.1, hfit.2]⟩
              | num _ _ | pair _ _ => cases hz
          }
          have mk_p : ∀ nm off ty w,
              binding nm = some (.param (params[0]'(by decide)).name off ty) →
              ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
              env (.param off w) = some (paramInt L off w) := by
            intro nm off ty w hb hw hnf
            have hf := cuda_param_facts hC nm off ty w hb hw hnf
            dsimp only [env]; rw [hf.1]; simp [hf.2.2.1, hf.2.2.2]
          have hp20  := mk_p "params.shape_O_partial[1]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
          have hp88  := mk_p "params.shape_LSE_partial[2]" 88 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
          have hp120 := mk_p "params.ptr_O" 120 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp128 := mk_p "params.stride_O[0]" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp136 := mk_p "params.stride_O[2]" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp152 := mk_p "params.ptr_LSE" 152 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp160 := mk_p "params.stride_LSE[1]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp200 := mk_p "params.cu_seqlens" 200 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp208 := mk_p "params.seqused" 208 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp216 : env (.param 216 .w64) = some 0 := by dsimp only [env]; rw [h216]; simp [Width.bits]
          have hp224 : env (.param 224 .w64) = some 0 := by dsimp only [env]; rw [h224]; simp [Width.bits]
          have hp232 : env (.param 232 .w64) = some 0 := by dsimp only [env]; rw [F₀.hload_232]; simp [Width.bits]
          have hp288 : env (.param 288 .w32) = some 0 := by dsimp only [env]; rw [h288]; simp [Width.bits]
          have hAssumes : ∀ p ∈ assumesNoSeq, p.1.eval env = some (if p.2 then 1 else 0) := by
            intro p hp
            have hp288_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 288 .w32)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp288]; rfl
            have hp224_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 224 .w64)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp224]; rfl
            have hp216_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 216 .w64)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp216]; rfl
            have hp200_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp200]; rfl
            have hp208_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 208 .w64)) = some (paramInt L 208 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp208]; rfl
            dsimp only [assumesNoSeq, assumesBase] at hp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with (rfl | rfl | rfl | rfl) | rfl
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s32_zero hp288_ev (by decide) (by decide))
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp224_ev (by decide) (by decide))
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp216_ev (by decide) (by decide))
            · have h : (tEq64 200).eval env = some (if paramInt L 200 .w64 = 0 then 1 else 0) :=
                eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp200_ev F₀.h200_bnd.1 F₀.h200_bnd.2)
              simpa [F₀.h200_ne] using h
            · have h : (tEq64 208).eval env = some (if paramInt L 208 .w64 = 0 then 1 else 0) :=
                eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp208_ev F₀.h208_bnd.1 F₀.h208_bnd.2)
              simpa [h208_z] using h
          have hSeqAll : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
              ∀ hb : cid.z < sz.B,
                evalInt (fun v => (env v).map Val.int) M₀ tSeqNoSeq = some (sz.seqlen_q ⟨cid.z, hb⟩ : ℤ) ∧
                0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧
                MemRead.intAt? M₀ (paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cu0 := by
            intro sz s i hpre_sz hb
            have F := extract_pre_facts hC hM h224 h288 hpre_sz
            obtain ⟨cu0', cu1', _, _, _, _, _, hcu0', hcu1', hsq', _⟩ := F.hbatch ⟨cid.z, hb⟩
            have he0 : cu0' = cu0 := Option.some.inj (hcu0'.symm.trans hcu0_mem)
            have he1 : cu1' = cu1 := Option.some.inj (hcu1'.symm.trans hcu1_mem)
            have hsq_eq : (sz.seqlen_q ⟨cid.z, hb⟩ : ℤ) = cu1 - cu0 := by rw [hsq' h208_z, he0, he1]
            refine ⟨?_, hcu0_nn, by omega, hcu0_mem⟩
            unfold tSeqNoSeq
            have h101 : evalInt (fun v => (env v).map Val.int) M₀ (.var (.iter 101)) = some cu0 := by
              simp [evalInt, SymTerm.evalVal, env]
            have h102 : evalInt (fun v => (env v).map Val.int) M₀ (.var (.iter 102)) = some cu1 := by
              simp [evalInt, SymTerm.evalVal, env]
            rw [evalInt_sub32 h102 h101, Int.emod_eq_of_lt (by omega) (by omega), ← hsq_eq]
          obtain ⟨lay0, hlay0, view18, hv18, e18, hmem_cu0⟩ := roCu0_in_input18 F₀ b₀
          obtain ⟨lay1, hlay1, view2, hv2, e2, hmem_cu1⟩ := roCu1_in_input2 F₀ b₀ h208_z
          obtain ⟨hcu0_memBnd, hcu0_disj⟩ := roCell_bounds_and_disjoint hpre₀ hcrim₀ hoap₀ hlay0 hv18 hmem_cu0
          obtain ⟨hcu1_memBnd, hcu1_disj⟩ := roCell_bounds_and_disjoint hpre₀ hcrim₀ hoap₀ hlay1 hv2 hmem_cu1
          dsimp only [b₀] at hcu0_memBnd hcu1_memBnd
          have hcz_lt31 : cid.z < 2 ^ 31 := lt_trans (F₀.hgz ▸ hcz_lt) (by exact_mod_cast F₀.hB_lt)
          have hRoCu_ev : tRoCuAddr.eval env = some (paramInt L 200 .w64 + (cid.z : ℤ) * 4) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            unfold tRoCuAddr
            have hp200_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp200]; rfl
            have hcz_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
              simp [evalInt, SymTerm.evalVal, env]
            have hmul := evalInt_mulWide_s32_const hcz_ev hcz_lt31 4 (by decide)
            change evalInt (fun v => (env v).map Val.int) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64))
              (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const ((4 : ℕ) : ℤ)))) = _
            rw [evalInt_add64 hp200_ev hmul]
            apply congrArg some
            push_cast
            exact Int.emod_eq_of_lt hcu0_memBnd.1 (by omega)
          have hRoCuNext_ev : tRoCuNextAddr.eval env = some (paramInt L 200 .w64 + ((cid.z + 1 : ℕ) : ℤ) * 4) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            unfold tRoCuNextAddr
            have hcu_ev : evalInt (fun v => (env v).map Val.int) M₀ tRoCuAddr = some (paramInt L 200 .w64 + (cid.z : ℤ) * 4) := by
              rw [evalInt, evalVal_eq_map_int_eval (by rfl), hRoCu_ev]; rfl
            rw [evalInt_add64_b hcu_ev (evalInt_const _ _ 4)]
            have h1 : paramInt L 200 .w64 + (cid.z : ℤ) * 4 + 4 = paramInt L 200 .w64 + ((cid.z + 1 : ℕ) : ℤ) * 4 := by
              push_cast; ring
            rw [h1, Int.emod_eq_of_lt hcu1_memBnd.1 (by omega)]
          have hRdCu0 : M₀.rd (paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat = some ⟨.w32, .int cu0⟩ :=
            mk_rd_cell (hCuCells sz₀ s₀ i₀ hpre₀ cid.z (le_of_lt b₀.isLt)) hcu0_mem
          have hRdCu1 : M₀.rd (paramInt L 200 .w64 + ((cid.z + 1 : ℕ) : ℤ) * 4).toNat = some ⟨.w32, .int cu1⟩ :=
            mk_rd_cell (hCuCells sz₀ s₀ i₀ hpre₀ (cid.z + 1) b₀.isLt) hcu1_mem
          refine ⟨env, hok, hAssumes,
            fun op hop => mk_store_valid c tid env tSeqNoSeq cu0 rfl rfl rfl rfl rfl rfl rfl
              hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232 rfl (by rfl) hSeqAll op (hops_mem op hop),
            ?_, (by rw [hshfls]; intro _ h; cases h), (by rw [hloops]; intro _ h; cases h)⟩
          intro ro hro _
          have hpm := hros_mem ro hro
          simp only [expectedRoNoSeq, projectRo, List.mem_cons, List.not_mem_nil, or_false] at hpm
          rcases ro with ⟨rsite, rpc, raddr, rty, rdw, rvids⟩
          rcases hpm with h | h | h
          · injection h with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
            subst h1; subst h3; subst h5; subst h6
            refine ⟨(paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat, ?_, ?_⟩
            · rw [hRoCu_ev, Int.toNat_of_nonneg hcu0_memBnd.1]
            · intro idx vid hvid
              cases idx with
              | succ _ => simp at hvid
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                simp only [Nat.zero_mul, Nat.add_zero]
                refine ⟨hcu0_disj, hnp _, .int cu0, .int cu0, hRdCu0, ?_, ?_⟩
                · simp only [ITy.widen, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
                    show (32 : ℕ) < 64 by decide, Option.some.injEq, Val.int.injEq]
                  have hts : toSigned .w32 cu0 = cu0 := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
                  rw [hts, Int.emod_eq_of_lt hcu0_nn (by omega)]
                · intro z hz; dsimp only [SymTerm.eval, env] at hz; injection hz with hz; subst hz
                  exact ⟨rfl, by simp only [Val.Fits, Width.bits]; omega⟩
          · injection h with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
            subst h1; subst h3; subst h5; subst h6
            refine ⟨(paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat, ?_, ?_⟩
            · rw [hRoCu_ev, Int.toNat_of_nonneg hcu0_memBnd.1]
            · intro idx vid hvid
              cases idx with
              | succ _ => simp at hvid
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                simp only [Nat.zero_mul, Nat.add_zero]
                refine ⟨hcu0_disj, hnp _, .int cu0, .int cu0, hRdCu0, ?_, ?_⟩
                · simp [ITy.widen, ITy.read, Width.bits, Int.emod_eq_of_lt hcu0_nn (by omega : cu0 < 2 ^ 32)]
                · intro z hz; dsimp only [SymTerm.eval, env] at hz; injection hz with hz; subst hz
                  exact ⟨rfl, by simp only [Val.Fits, Width.bits]; omega⟩
          · injection h with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
            subst h1; subst h3; subst h5; subst h6
            refine ⟨(paramInt L 200 .w64 + ((cid.z + 1 : ℕ) : ℤ) * 4).toNat, ?_, ?_⟩
            · rw [hRoCuNext_ev, Int.toNat_of_nonneg hcu1_memBnd.1]
            · intro idx vid hvid
              cases idx with
              | succ _ => simp at hvid
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                simp only [Nat.zero_mul, Nat.add_zero]
                refine ⟨hcu1_disj, hnp _, .int cu1, .int cu1, hRdCu1, ?_, ?_⟩
                · simp [ITy.widen, ITy.read, Width.bits, Int.emod_eq_of_lt (by omega : 0 ≤ cu1) (by omega : cu1 < 2 ^ 32)]
                · intro z hz; dsimp only [SymTerm.eval, env] at hz; injection hz with hz; subst hz
                  exact ⟨rfl, by simp only [Val.Fits, Width.bits]; omega⟩)
        hm8 hsteps
    exact ⟨hmain.2.1, hmain.2.2⟩
  · -- Case 2: `params.seqused ≠ 0` (`WITH_SEQ`)
    obtain ⟨out, hfp, hexited, hshfls, hloops, hros_mem, hops_mem⟩ := of_extractFp fp_withSeq_extracted
    have hmain :=
      sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
        (AW := AllowedWrite L M₀) (AR := fun _ _ => True) (sp := fun _ _ _ _ => True)
        hfp (by simp [hexited])
        (fun c tid => by
          let cid := (L.cta c.val).ctaid
          obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
          have htid_lt : tid.val < 256 := hn ▸ tid.isLt
          let b₀ : Fin sz₀.B := ⟨cid.z, F₀.hgz ▸ hcz_lt⟩
          obtain ⟨cu0, cu1, hcu0_nn, hcu01, hcu1_lt, _, _, hcu0_mem, _, _, hwith_seq⟩ := F₀.hbatch b₀
          obtain ⟨hseq_mem, hseq_le⟩ := hwith_seq h208_z
          let sv : ℤ := (sz₀.seqlen_q b₀ : ℤ)
          let env : Var → Option ℤ := fun
            | .sreg .tidX    => some (tid.val : ℤ)
            | .sreg .ctaidX  => some (cid.x : ℤ)
            | .sreg .ctaidY  => some (cid.y : ℤ)
            | .sreg .ctaidZ  => some (cid.z : ℤ)
            | .sreg .nctaidX => some (L.nctaid.x : ℤ)
            | .sreg .nctaidY => some (L.nctaid.y : ℤ)
            | .sreg .nctaidZ => some (L.nctaid.z : ℤ)
            | .param off w   =>
              match MemRead.load L.param off w with
              | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
              | _ => none
            | .iter 100      => some cu0
            | .iter 103      => some sv
            | _ => none
          have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_nctaid : (L.cta c.val).nctaid = L.nctaid := by unfold Launch.cta; simp [hcluster, Dim3.size]
          have hnx_lt32 : L.nctaid.x < 2 ^ 32 := lt_trans hC.2.1 (by decide)
          have hny_lt32 : L.nctaid.y < 2 ^ 32 := lt_trans hC.2.2.1 (by decide)
          have hnz_lt32 : L.nctaid.z < 2 ^ 32 := lt_trans hC.2.2.2.1 (by decide)
          have hcx_lt32 : cid.x < 2 ^ 32 := lt_trans hcx_lt hnx_lt32
          have hcy_lt32 : cid.y < 2 ^ 32 := lt_trans hcy_lt hny_lt32
          have hcz_lt32 : cid.z < 2 ^ 32 := lt_trans hcz_lt hnz_lt32
          have hok : FpEnvOk (L.cta c.val) tid.val env := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [env] at hz
              · subst hz; simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htid_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                  show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
              · subst hz; simp [Launch.sreg, hcta_nctaid] at hv; subst hv; exact ⟨rfl, by omega⟩
            sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env, SReg.width] at hw hz
            param := fun off w v hv z hz => by
              rw [hcta_param] at hv; change MemRead.load L.param off w = some v at hv
              simp only [env] at hz; rw [hv] at hz
              cases v with
              | int z' =>
                simp only at hz; split_ifs at hz with hfit
                injection hz with hz; subst hz
                exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2], by simp [Val.Fits, hfit.1, hfit.2]⟩
              | num _ _ | pair _ _ => cases hz
          }
          have mk_p : ∀ nm off ty w,
              binding nm = some (.param (params[0]'(by decide)).name off ty) →
              ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
              env (.param off w) = some (paramInt L off w) := by
            intro nm off ty w hb hw hnf
            have hf := cuda_param_facts hC nm off ty w hb hw hnf
            dsimp only [env]; rw [hf.1]; simp [hf.2.2.1, hf.2.2.2]
          have hp20  := mk_p "params.shape_O_partial[1]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
          have hp88  := mk_p "params.shape_LSE_partial[2]" 88 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
          have hp120 := mk_p "params.ptr_O" 120 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp128 := mk_p "params.stride_O[0]" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp136 := mk_p "params.stride_O[2]" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp152 := mk_p "params.ptr_LSE" 152 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp160 := mk_p "params.stride_LSE[1]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
          have hp200 := mk_p "params.cu_seqlens" 200 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp208 := mk_p "params.seqused" 208 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
          have hp216 : env (.param 216 .w64) = some 0 := by dsimp only [env]; rw [h216]; simp [Width.bits]
          have hp224 : env (.param 224 .w64) = some 0 := by dsimp only [env]; rw [h224]; simp [Width.bits]
          have hp232 : env (.param 232 .w64) = some 0 := by dsimp only [env]; rw [F₀.hload_232]; simp [Width.bits]
          have hp288 : env (.param 288 .w32) = some 0 := by dsimp only [env]; rw [h288]; simp [Width.bits]
          have hAssumes : ∀ p ∈ assumesWithSeq, p.1.eval env = some (if p.2 then 1 else 0) := by
            intro p hp
            have hp288_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 288 .w32)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp288]; rfl
            have hp224_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 224 .w64)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp224]; rfl
            have hp216_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 216 .w64)) = some 0 := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp216]; rfl
            have hp200_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp200]; rfl
            have hp208_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 208 .w64)) = some (paramInt L 208 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp208]; rfl
            dsimp only [assumesWithSeq, assumesBase] at hp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with (rfl | rfl | rfl | rfl) | rfl
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s32_zero hp288_ev (by decide) (by decide))
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp224_ev (by decide) (by decide))
            · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp216_ev (by decide) (by decide))
            · have h : (tEq64 200).eval env = some (if paramInt L 200 .w64 = 0 then 1 else 0) :=
                eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp200_ev F₀.h200_bnd.1 F₀.h200_bnd.2)
              simpa [F₀.h200_ne] using h
            · have h : (tEq64 208).eval env = some (if paramInt L 208 .w64 = 0 then 1 else 0) :=
                eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp208_ev F₀.h208_bnd.1 F₀.h208_bnd.2)
              simpa [h208_z] using h
          have hSeqAll : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
              ∀ hb : cid.z < sz.B,
                evalInt (fun v => (env v).map Val.int) M₀ tSeqWithSeq = some (sz.seqlen_q ⟨cid.z, hb⟩ : ℤ) ∧
                0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧
                MemRead.intAt? M₀ (paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cu0 := by
            intro sz s i hpre_sz hb
            have F := extract_pre_facts hC hM h224 h288 hpre_sz
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hwi'⟩ := F.hbatch ⟨cid.z, hb⟩
            have hsv_eq : (sz.seqlen_q ⟨cid.z, hb⟩ : ℤ) = sv := Option.some.inj ((hwi' h208_z).1.symm.trans hseq_mem)
            refine ⟨?_, hcu0_nn, by omega, hcu0_mem⟩
            simp [tSeqWithSeq, evalInt, SymTerm.evalVal, env, hsv_eq]
          obtain ⟨lay0, hlay0, view18, hv18, e18, hmem_cu0⟩ := roCu0_in_input18 F₀ b₀
          obtain ⟨lay2, hlay2, view2, hv2, e2, hmem_seq⟩ := roSeq_in_input2 F₀ b₀ h208_z
          obtain ⟨hcu0_memBnd, hcu0_disj⟩ := roCell_bounds_and_disjoint hpre₀ hcrim₀ hoap₀ hlay0 hv18 hmem_cu0
          obtain ⟨hseq_memBnd, hseq_disj⟩ := roCell_bounds_and_disjoint hpre₀ hcrim₀ hoap₀ hlay2 hv2 hmem_seq
          dsimp only [b₀] at hcu0_memBnd hseq_memBnd
          have hcz_lt31 : cid.z < 2 ^ 31 := lt_trans (F₀.hgz ▸ hcz_lt) (by exact_mod_cast F₀.hB_lt)
          have hRoCu_ev : tRoCuAddr.eval env = some (paramInt L 200 .w64 + (cid.z : ℤ) * 4) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            unfold tRoCuAddr
            have hp200_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp200]; rfl
            have hcz_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
              simp [evalInt, SymTerm.evalVal, env]
            have hmul := evalInt_mulWide_s32_const hcz_ev hcz_lt31 4 (by decide)
            change evalInt (fun v => (env v).map Val.int) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64))
              (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const ((4 : ℕ) : ℤ)))) = _
            rw [evalInt_add64 hp200_ev hmul]
            apply congrArg some
            push_cast
            exact Int.emod_eq_of_lt hcu0_memBnd.1 (by omega)
          have hRoSeq_ev : tRoSeqAddr.eval env = some (paramInt L 208 .w64 + (cid.z : ℤ) * 4) := by
            apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
            unfold tRoSeqAddr
            have hp208_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.param 208 .w64)) = some (paramInt L 208 .w64) := by
              dsimp only [evalInt, SymTerm.evalVal]; rw [hp208]; rfl
            have hcz_ev : evalInt (fun v => (env v).map Val.int) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
              simp [evalInt, SymTerm.evalVal, env]
            have hmul := evalInt_mulWide_s32_const hcz_ev hcz_lt31 4 (by decide)
            change evalInt (fun v => (env v).map Val.int) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 208 .w64))
              (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const ((4 : ℕ) : ℤ)))) = _
            rw [evalInt_add64 hp208_ev hmul]
            apply congrArg some
            push_cast
            exact Int.emod_eq_of_lt hseq_memBnd.1 (by omega)
          have hRdCu0 : M₀.rd (paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat = some ⟨.w32, .int cu0⟩ :=
            mk_rd_cell (hCuCells sz₀ s₀ i₀ hpre₀ cid.z (le_of_lt b₀.isLt)) hcu0_mem
          have hRdSeq : M₀.rd (paramInt L 208 .w64 + (cid.z : ℤ) * 4).toNat = some ⟨.w32, .int sv⟩ :=
            mk_rd_cell (hSeqCells sz₀ s₀ i₀ hpre₀ h208_z cid.z b₀.isLt) hseq_mem
          refine ⟨env, hok, hAssumes,
            fun op hop => mk_store_valid c tid env tSeqWithSeq cu0 rfl rfl rfl rfl rfl rfl rfl
              hp20 hp88 hp120 hp128 hp136 hp152 hp160 hp232 rfl (by rfl) hSeqAll op (hops_mem op hop),
            ?_, (by rw [hshfls]; intro _ h; cases h), (by rw [hloops]; intro _ h; cases h)⟩
          intro ro hro _
          have hpm := hros_mem ro hro
          simp only [expectedRoWithSeq, projectRo, List.mem_cons, List.not_mem_nil, or_false] at hpm
          rcases ro with ⟨rsite, rpc, raddr, rty, rdw, rvids⟩
          rcases hpm with h | h
          · injection h with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
            subst h1; subst h3; subst h5; subst h6
            refine ⟨(paramInt L 200 .w64 + (cid.z : ℤ) * 4).toNat, ?_, ?_⟩
            · rw [hRoCu_ev, Int.toNat_of_nonneg hcu0_memBnd.1]
            · intro idx vid hvid
              cases idx with
              | succ _ => simp at hvid
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                simp only [Nat.zero_mul, Nat.add_zero]
                refine ⟨hcu0_disj, hnp _, .int cu0, .int cu0, hRdCu0, ?_, ?_⟩
                · simp only [ITy.widen, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
                    show (32 : ℕ) < 64 by decide, Option.some.injEq, Val.int.injEq]
                  have hts : toSigned .w32 cu0 = cu0 := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
                  rw [hts, Int.emod_eq_of_lt hcu0_nn (by omega)]
                · intro z hz; dsimp only [SymTerm.eval, env] at hz; injection hz with hz; subst hz
                  exact ⟨rfl, by simp only [Val.Fits, Width.bits]; omega⟩
          · injection h with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
            subst h1; subst h3; subst h5; subst h6
            refine ⟨(paramInt L 208 .w64 + (cid.z : ℤ) * 4).toNat, ?_, ?_⟩
            · rw [hRoSeq_ev, Int.toNat_of_nonneg hseq_memBnd.1]
            · intro idx vid hvid
              cases idx with
              | succ _ => simp at hvid
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvid; subst hvid
                simp only [Nat.zero_mul, Nat.add_zero]
                refine ⟨hseq_disj, hnp _, .int sv, .int sv, hRdSeq, ?_, ?_⟩
                · simp [ITy.widen, ITy.read, Width.bits, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : sv < 2 ^ 32)]
                · intro z hz; dsimp only [SymTerm.eval, env] at hz; injection hz with hz; subst hz
                  exact ⟨rfl, by simp only [Val.Fits, Width.bits]; omega⟩)
        hm8 hsteps
    exact ⟨hmain.2.1, hmain.2.2⟩

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_3.FlashAttnFwdCombine.«e190de16ea».Concrete
