import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm90.flash_bwd_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (`1eb1a555e6`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`flash::flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel<Traits<128, 64, 128, 8, 2, 4, 2, false, false, bf16>, Is_dropout=false, Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=true, Has_softcap=false>`
(`sm90`) directly via `sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for ALL fixed-length launches (`params.cu_seqlens_q = 0`, which by `memSpec.pre` implies
`params.cu_seqlens_k = 0`) — covering BOTH non-deterministic (`deterministic = 0`) and
deterministic (`deterministic = 1`) launches, all 32 `stv.global` (`dK`/`dV`) writes in the outer
`n_block` loop (`site = 227`), and all 32 `atom.global` (`dQ_accum`) writes in the inner `m_block`
subloop (`site = 860`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN5flash44flash_bwd_dq_dk_dv_loop_seqk_parallel_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EELb0ELb0ELb0ELb0ELb0ELb1ELb0EEEvNS_16Flash_bwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec
   flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In)

namespace FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.«1eb1a555e6».Concrete

/-! ## 1. Compiled PTX, Loop Invariant Hints, and Kernel-Checked `fpExecStmtExt` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash44flash_bwd_dq_dk_dv_loop_seqk_parallel_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EELb0ELb0ELb0ELb0ELb0ELb1ELb0EEEvNS_16Flash_bwd_paramsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def eq0 (off : Nat) : SymTerm :=
  .app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param off .w64)) (.const 0)
private def ne0 (off : Nat) : SymTerm :=
  .app2 (.setp .ne { basic := .s, width := .w64 }) (.var (.param off .w64)) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) :=
  [(eq0 224, true), (ne0 224, false),
   (eq0 232, true), (ne0 232, false),
   (eq0 240, true), (ne0 240, false),
   (eq0 248, true), (ne0 248, false),
   (eq0 264, true), (ne0 264, false)]

private def w32k (i : Nat) : RegKey := (tyCode (.bits .w32), i)
private def w64k (i : Nat) : RegKey := (tyCode (.bits .w64), i)

/-- Outer loop 227 invariant for `n_block` (`r6998 = ctaidX + iter 0 * nctaidX`). -/
private def nBlockTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.var (.sreg .ctaidX))
    (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.var (.iter 0))
      (.var (.sreg .nctaidX)))

/-- Inner loop 860 invariant for `m_block` (`r7007 = ((seqlen_q + 63) >> 6) - 1 - iter 1`). -/
private def mBlockInitTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.app2 (.shr { basic := .u, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
      (.const 6))
    (.const 4294967295)

private def mBlockTerm : SymTerm :=
  .app2 (.ibin .sub { basic := .s, width := .w32 }) mBlockInitTerm (.var (.iter 1))

private def dqRowStride32 : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32))

private def dqStep64 : SymTerm :=
  .app2 (.mulWide { basic := .s, width := .w32 })
    (.app1 (.iun .neg { basic := .s, width := .w32 })
      (.app2 (.shl { basic := .b, width := .w32 }) dqRowStride32 (.const 6)))
    (.const 4)

/-- Clean entry address for `rd517` at iteration 0 of subloop 860 (equal in value to `sEntry(rd517)`). -/
private def dqEntryTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    (.var (.param 504 .w64))
    (.app2 (.shl { basic := .b, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.app1 (.cvt true .w32 true .w64 .w64) dqRowStride32)
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32))))
                (.app1 (.cvt true .w32 true .w64 .w64)
                  (.app2 (.ibin .add { basic := .s, width := .w32 })
                    (.app2 (.shl { basic := .b, width := .w32 })
                      (.app2 (.shr { basic := .u, width := .w32 })
                        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                        (.const 6))
                      (.const 6))
                    (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5))))))
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.sreg .ctaidZ)))))
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.sreg .tidX)) (.const 31))))
        (.app3 .selp
          (.app2 (.setp .eq { basic := .s, width := .w16 })
            (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 632 .w8)))
            (.const 0))
          (.const 0)
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.var (.param 640 .w64))
            (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))))))
      (.const 2))

private def dqPtrTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w64 })
    dqEntryTerm
    (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 1)) dqStep64)

private def loopHints : List FpLoopHintExt :=
  [{ site := 227, iterVar := 0, invModified := [(w32k 6998, nBlockTerm)] },
   { site := 860, iterVar := 1, invModified := [(w32k 7007, mBlockTerm), (w64k 517, dqPtrTerm)] }]

/-! ### Fast structural `SymTerm` checkers (no `BEq SymTerm` / `DecidableEq` in kernel `rfl`) -/

private def isS32 : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32)) => true
  | _ => false

private def isDqStep64 : SymTerm → Bool
  | .app2 (.mulWide { basic := .s, width := .w32 })
      (.app1 (.iun .neg { basic := .s, width := .w32 })
        (.app2 (.shl { basic := .b, width := .w32 }) s (.const 6)))
      (.const 4) => isS32 s
  | _ => false

private def isMBlockInit : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
        (.const 6))
      (.const 4294967295) => true
  | _ => false

private def isMBlockTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) m (.var (.iter 1)) => isMBlockInit m
  | _ => false

private def isDqEntryTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 504 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.app1 (.cvt true .w32 true .w64 .w64) s)
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                    (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))
                    (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32))))
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.ibin .add { basic := .s, width := .w32 })
                      (.app2 (.shl { basic := .b, width := .w32 })
                        (.app2 (.shr { basic := .u, width := .w32 })
                          (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                          (.const 6))
                        (.const 6))
                      (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5))))))
              (.app1 (.cvt true .w32 true .w64 .w64)
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.sreg .ctaidZ)))))
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.sreg .tidX)) (.const 31))))
          (.app3 .selp
            (.app2 (.setp .eq { basic := .s, width := .w16 })
              (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 632 .w8)))
              (.const 0))
            (.const 0)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.var (.param 640 .w64))
              (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))))))
        (.const 2)) => isS32 s
  | _ => false

private def isDqPtrTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 }) e
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 1)) st) =>
    isDqEntryTerm e && isDqStep64 st
  | _ => false

private def isDqBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 }) p st => isDqPtrTerm p && isDqStep64 st
  | _ => false

private def dqElemOff : SymTerm → Option (Nat × Nat)
  | .const 32 => some (0, 32)
  | .const 64 => some (0, 64)
  | .const 96 => some (0, 96)
  | .app2 (.shl { basic := .b, width := .w32 }) s (.const 3) => if isS32 s then some (8, 0) else none
  | .app2 (.shl { basic := .b, width := .w32 }) s (.const 4) => if isS32 s then some (16, 0) else none
  | .app2 (.shl { basic := .b, width := .w32 }) s (.const 5) => if isS32 s then some (32, 0) else none
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) s (.const 24) => if isS32 s then some (24, 0) else none
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) s (.const 40) => if isS32 s then some (40, 0) else none
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) s (.const 48) => if isS32 s then some (48, 0) else none
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) s (.const 56) => if isS32 s then some (56, 0) else none
  | .app2 (.ibin .add { basic := .s, width := .w32 }) a b =>
    match dqElemOff a, dqElemOff b with
    | some (r1, c1), some (r2, c2) => some (r1 + r2, c1 + c2)
    | _, _ => none
  | _ => none

private def dqConstCol? : SymTerm → Option Nat
  | .const 128 => some 32
  | .const 256 => some 64
  | .const 384 => some 96
  | _ => none

private def checkL860Addr (addr : SymTerm) : Bool :=
  if isDqBase addr then true
  else
    match addr with
    | .app2 (.ibin .add { basic := .s, width := .w64 }) b (.app2 (.mulWide { basic := .s, width := .w32 }) e (.const 4)) =>
      isDqBase b &&
        match dqElemOff e with
        | some (r, c) => decide (r ≤ 56) && decide (c ≤ 96)
        | none => false
    | .app2 (.ibin .add { basic := .s, width := .w64 }) b k =>
      match dqConstCol? k with
      | none => false
      | some c2 =>
        if isDqBase b then decide (c2 ≤ 96)
        else
          match b with
          | .app2 (.ibin .add { basic := .s, width := .w64 }) b0 (.app2 (.mulWide { basic := .s, width := .w32 }) e (.const 4)) =>
            isDqBase b0 &&
              match dqElemOff e with
              | some (r, c1) => decide (r ≤ 56) && decide (c1 + c2 ≤ 96)
              | none => false
          | _ => false
    | _ => false

private def checkL860Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 1 => checkL860Addr addr
  | _ => false

/-- Check `tidX / 8` signed-div-by-8 PTX pattern. -/
private def isTidDiv8 : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.var (.sreg .tidX))
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 31))
          (.const 29)))
      (.const 3) => true
  | _ => false

/-- Check `(tidX % 8) << 3` PTX pattern. -/
private def isTidMod8Shl3 : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.var (.sreg .tidX))
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.var (.sreg .tidX))
            (.app2 (.shr { basic := .u, width := .w32 })
              (.app2 (.shr { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 31))
              (.const 29)))
          (.const 4294967288)))
      (.const 3) => true
  | _ => false

/-- Check `tidX / 32` signed-div-by-32 PTX pattern. -/
private def isTidDiv32 : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.var (.sreg .tidX))
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 31))
          (.const 27)))
      (.const 5) => true
  | _ => false

/-- Check `tidX % 32` signed-rem-by-32 PTX pattern. -/
private def isTidMod32 : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.var (.sreg .tidX))
      (.app2 (.ibin .and { basic := .b, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.var (.sreg .tidX))
          (.app2 (.shr { basic := .u, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 31))
            (.const 27)))
        (.const 4294967264)) => true
  | _ => false

private def isNBlockTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
        (.var (.iter 0))
        (.var (.sreg .nctaidX))) => true
  | _ => false

private def isSeqkRem : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .sub { basic := .s, width := .w32 }) (.var (.param 184 .w32)) (.const 0))
        (.app3 .selp
          (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 264 .w64)) (.const 0))
          (.const 0)
          (.var (.param 188 .w32))))
      (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)) => isNBlockTerm nb
  | _ => false

private def rowGuardOff? : SymTerm → Option Nat
  | .app1 .pnot
      (.app2 (.setp .ge { basic := .s, width := .w32 })
        (.app1 (.cvt false .w64 false .w32 .w32)
          (.app1 (.cvt true .w32 true .w64 .w64) td8))
        rem) =>
    if isTidDiv8 td8 && isSeqkRem rem then some 0 else none
  | .app1 .pnot
      (.app2 (.setp .ge { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const 32))
        rem) =>
    if isTidDiv8 td8 && isSeqkRem rem then some 32 else none
  | .app1 .pnot
      (.app2 (.setp .ge { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const 64))
        rem) =>
    if isTidDiv8 td8 && isSeqkRem rem then some 64 else none
  | .app1 .pnot
      (.app2 (.setp .ge { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const 96))
        rem) =>
    if isTidDiv8 td8 && isSeqkRem rem then some 96 else none
  | _ => none

private def rowAddrOff? : SymTerm → Option Nat
  | .app1 (.cvt true .w32 true .w64 .w64) td8 =>
    if isTidDiv8 td8 then some 0 else none
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) td8) (.const 32) =>
    if isTidDiv8 td8 then some 32 else none
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) td8) (.const 64) =>
    if isTidDiv8 td8 then some 64 else none
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) td8) (.const 96) =>
    if isTidDiv8 td8 then some 96 else none
  | _ => none

private def isDkDvBaseAddr (pBase pBatch pRow pHead : Nat) (rOff : Nat) : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param pb .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.var (.param pr1 .w64))
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7))))
                (.app1 (.cvt true .w32 true .w64 .w64) col))
              (.app3 .selp
                (.app2 (.setp .eq { basic := .s, width := .w32 })
                  (.app3 .selp
                    (.app2 (.pbin .or)
                      (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 232 .w64)) (.const 0))
                      (.app2 (.setp .eq { basic := .s, width := .w16 })
                        (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 442 .w8)))
                        (.const 0)))
                    (.const 4294967295) _)
                  (.const 4294967295))
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                    (.var (.param pbs .w64))
                    (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))
                  (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                    (.var (.param pr2 .w64))
                    (.const 0)))
                _))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.var (.param ph .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.var (.param pr3 .w64))
            rowT))
        (.const 1)) =>
    Nat.beq pb pBase && Nat.beq pbs pBatch && Nat.beq pr1 pRow && Nat.beq pr2 pRow &&
    Nat.beq pr3 pRow && Nat.beq ph pHead && isNBlockTerm nb && isTidMod8Shl3 col &&
    (match rowAddrOff? rowT with | some r => Nat.beq r rOff | none => false)
  | _ => false

private def isDkOrDvAddr (rOff : Nat) (addr : SymTerm) : Bool :=
  let checkBase (t : SymTerm) : Bool :=
    isDkDvBaseAddr 488 560 584 608 rOff t || isDkDvBaseAddr 496 568 592 616 rOff t
  if checkBase addr then true
  else
    match addr with
    | .app2 (.ibin .add { basic := .b, width := .w64 }) t (.const 128) => checkBase t
    | _ => false

private def checkL227Op : SymTmaOp → Bool
  | .memStore _ (pc0 :: _) addr .w64 2 =>
    match rowGuardOff? pc0 with
    | some rOff => isDkOrDvAddr rOff addr
    | none => false
  | _ => false

private def isCeilDiv128 (t : SymTerm) : Bool :=
  match t with
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 184 .w32)) (.const 127))
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 184 .w32)) (.const 127))
            (.const 31))
          (.const 25)))
      (.const 7) => true
  | _ => false

private def isCeilDiv64 (t : SymTerm) : Bool :=
  match t with
  | .app2 (.shr { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
        (.app2 (.shr { basic := .u, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
            (.const 31))
          (.const 26)))
      (.const 6) => true
  | _ => false

private def isL860EntryR7007 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) cd (.const 4294967295) => isCeilDiv64 cd
  | _ => false

private def isL860EntryRd517 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 504 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.shl { basic := .b, width := .w32 }) s1 (.const 6)))
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.sreg .ctaidZ)))))
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.app2 (.mulWide { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32)))
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.app3 .selp
                      (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 224 .w64)) (.const 0))
                      (.const 0) _)
                    (.app1 (.cvt true .w32 true .w64 .w64)
                      (.app2 (.ibin .add { basic := .s, width := .w32 })
                        (.app2 (.ibin .and { basic := .b, width := .w32 })
                          (.app2 (.ibin .add { basic := .s, width := .w32 })
                            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                            (.app2 (.shr { basic := .u, width := .w32 })
                              (.app2 (.shr { basic := .s, width := .w32 })
                                (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                                (.const 31))
                              (.const 26)))
                          (.const 4294967232))
                        (.const 4294967232))))))
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.app2 (.mulWide { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32)))
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32)))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))))
            (.app3 .selp
              (.app2 (.setp .eq { basic := .s, width := .w16 })
                (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 632 .w8)))
                (.const 0))
              (.const 0)
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.var (.param 640 .w64))
                (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))))))
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app3 (.madLo { basic := .s, width := .w32 }) s2 td32 tm32)))
        (.const 2)) => isS32 s1 && isS32 s2 && isTidDiv32 td32 && isTidMod32 tm32
  | _ => false

private def checkL860 : SymLoopVCExt → Bool
  | .mk 860 1 [] (.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 1)) :: _)
      sEntry [((3, 7007), mInv), ((4, 517), dqInv)] sBody
      (.app2 (.setp .gt { basic := .s, width := .w32 }) mCond (.const 0))
      false sOps [] [] =>
    isMBlockTerm mInv && isDqPtrTerm dqInv && isMBlockTerm mCond &&
    isL860EntryR7007 (sEntry.get (.bits .w32) 7007) &&
    isL860EntryRd517 (sEntry.get (.bits .w64) 517) &&
    (match sBody.get (.bits .w32) 7007 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) m (.const 4294967295) => isMBlockTerm m
     | _ => false) &&
    isDqBase (sBody.get (.bits .w64) 517) &&
    sOps.all checkL860Op
  | _ => false

private def checkL227 : SymLoopVCExt → Bool
  | .mk 227 0 [] [.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) cd1)]
      entryRegs [((3, 6998), nbInv)] bodyRegs
      (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) nbCond (.var (.sreg .nctaidX)))
        cd2)
      false ops [] [sc] =>
    isCeilDiv128 cd1 && isCeilDiv128 cd2 &&
    isNBlockTerm nbInv && isNBlockTerm nbCond &&
    (match entryRegs.get (.bits .w32) 6998 with
     | .var (.sreg .ctaidX) => true | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6998 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) nb (.var (.sreg .nctaidX)) => isNBlockTerm nb
     | _ => false) &&
    ops.all checkL227Op &&
    checkL860 sc
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints fixedAssumes [] [] FpTree.empty [] 0 body with
  | some out =>
    out.exited && out.ops.isEmpty && out.roLoads.isEmpty && out.shfls.isEmpty &&
    match out.loops with
    | [vc] => checkL227 vc
    | _ => false
  | none => false

private theorem checkOut_eq : checkOut = true := by rfl

/-! ## 2. Launch Precondition Extraction & Output Cell Bridges -/

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hbind (params[0]'(by decide)) (List.Mem.head _) rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hpw
    have hoff : (params[0]'(by decide)).offset + off = off := Nat.zero_add off
    rw [hoff] at hc
    have hld : MemRead.load L.param off w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by
      simp [MemRead.intAt?, hld]
    have hz : paramInt L off w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hz]
    exact ⟨hld, hint, h0, hlt⟩

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgy      : L.nctaid.y = sz.B
  hgz      : L.nctaid.z = sz.Hk * sz.G
  hgx_det  : paramInt L 632 .w8 ≠ 0 → 0 < L.nctaid.x ∧ L.nctaid.x ≤ 132
  hgx_ndet : paramInt L 632 .w8 = 0 → (L.nctaid.x : ℤ) = (paramInt L 184 .w32 + 127) / 128
  hB_eq    : paramInt L 176 .w32 = (sz.B : ℤ)
  hH_eq    : paramInt L 96 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ)
  hB_lt    : (sz.B : ℤ) < 2 ^ 31
  hH_lt    : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31
  hD_eq    : sz.D = 128
  hp204_eq : paramInt L 204 .w32 = 128
  hlq_pos  : 0 ≤ paramInt L 180 .w32
  hlq_lt   : paramInt L 180 .w32 < 2 ^ 31
  hlk_eq   : paramInt L 184 .w32 = (sz.Lk : ℤ)
  hlk_lt   : (sz.Lk : ℤ) < 2 ^ 31
  hrnd_eq  : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128
  hrnd_lt  : paramInt L 196 .w32 < 2 ^ 31
  hdet_b   : 0 ≤ paramInt L 632 .w8 ∧ paramInt L 632 .w8 ≤ 1
  hp188_0  : paramInt L 188 .w32 = 0
  hp224_0  : paramInt L 224 .w64 = 0
  hp232_0  : paramInt L 232 .w64 = 0
  hp240_0  : paramInt L 240 .w64 = 0
  hp248_0  : paramInt L 248 .w64 = 0
  hp264_0  : paramInt L 264 .w64 = 0
  hp442_1  : paramInt L 442 .w8 = 1
  hseq_q   : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 ∧ sz.seqlen_q b ≤ 131072
  hseq_k   : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.Lk : ℤ) ∧ sz.seqlen_k b ≤ 131072
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hload_188 : MemRead.load L.param 188 .w32 = some (.int 0)
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hload_204 : MemRead.load L.param 204 .w32 = some (.int 128)
  hload_224 : MemRead.load L.param 224 .w64 = some (.int 0)
  hload_232 : MemRead.load L.param 232 .w64 = some (.int 0)
  hload_240 : MemRead.load L.param 240 .w64 = some (.int 0)
  hload_248 : MemRead.load L.param 248 .w64 = some (.int 0)
  hload_264 : MemRead.load L.param 264 .w64 = some (.int 0)
  hload_442 : MemRead.load L.param 442 .w8 = some (.int 1)
  hload_488 : MemRead.load L.param 488 .w64 = some (.int (paramInt L 488 .w64))
  hload_496 : MemRead.load L.param 496 .w64 = some (.int (paramInt L 496 .w64))
  hload_504 : MemRead.load L.param 504 .w64 = some (.int (paramInt L 504 .w64))
  hload_560 : MemRead.load L.param 560 .w64 = some (.int (paramInt L 560 .w64))
  hload_568 : MemRead.load L.param 568 .w64 = some (.int (paramInt L 568 .w64))
  hload_584 : MemRead.load L.param 584 .w64 = some (.int (paramInt L 584 .w64))
  hload_592 : MemRead.load L.param 592 .w64 = some (.int (paramInt L 592 .w64))
  hload_608 : MemRead.load L.param 608 .w64 = some (.int (paramInt L 608 .w64))
  hload_616 : MemRead.load L.param 616 .w64 = some (.int (paramInt L 616 .w64))
  hload_632 : MemRead.load L.param 632 .w8 = some (.int (paramInt L 632 .w8))
  hload_640 : MemRead.load L.param 640 .w64 = some (.int (paramInt L 640 .w64))
  hbnd_488  : 0 ≤ paramInt L 488 .w64 ∧ paramInt L 488 .w64 < 2 ^ 64
  hbnd_496  : 0 ≤ paramInt L 496 .w64 ∧ paramInt L 496 .w64 < 2 ^ 64
  hbnd_504  : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ 64
  hbnd_560  : 0 ≤ paramInt L 560 .w64 ∧ paramInt L 560 .w64 < 2 ^ 64
  hbnd_568  : 0 ≤ paramInt L 568 .w64 ∧ paramInt L 568 .w64 < 2 ^ 64
  hbnd_584  : 0 ≤ paramInt L 584 .w64 ∧ paramInt L 584 .w64 < 2 ^ 64
  hbnd_592  : 0 ≤ paramInt L 592 .w64 ∧ paramInt L 592 .w64 < 2 ^ 64
  hbnd_608  : 0 ≤ paramInt L 608 .w64 ∧ paramInt L 608 .w64 < 2 ^ 64
  hbnd_616  : 0 ≤ paramInt L 616 .w64 ∧ paramInt L 616 .w64 < 2 ^ 64
  hbnd_640  : 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 64

set_option maxHeartbeats 4000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hHost : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 ∧
      paramInt L 632 .w8 ≤ 1 ∧ (paramInt L 632 .w8 ≠ 0 → L.nctaid.x ≤ 132) ∧
      (paramInt L 224 .w64 = 0 → paramInt L 232 .w64 = 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  rcases hHost with ⟨hlq_pos, hlq_lt, hdet_le1, hgx_le132, hcu_imp⟩
  have hp96  := cuda_param_facts hC "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp100 := cuda_param_facts hC "params.h_k" 100 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp104 := cuda_param_facts hC "params.h_h_k_ratio" 104 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp184 := cuda_param_facts hC "params.seqlen_k" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp196 := cuda_param_facts hC "params.seqlen_q_rounded" 196 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp204 := cuda_param_facts hC "params.d_rounded" 204 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp212 := cuda_param_facts hC "params.total_q" 212 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp224 := cuda_param_facts hC "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp232 := cuda_param_facts hC "params.cu_seqlens_k" 232 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp240 := cuda_param_facts hC "params.leftpad_k" 240 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp248 := cuda_param_facts hC "params.seqused_k" 248 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp442 := cuda_param_facts hC "params.is_seqlens_k_cumulative" 442 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have hp464 := cuda_param_facts hC "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have hp488 := cuda_param_facts hC "params.dk_ptr" 488 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp496 := cuda_param_facts hC "params.dv_ptr" 496 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp504 := cuda_param_facts hC "params.dq_accum_ptr" 504 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp560 := cuda_param_facts hC "params.dk_batch_stride" 560 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp568 := cuda_param_facts hC "params.dv_batch_stride" 568 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp584 := cuda_param_facts hC "params.dk_row_stride" 584 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp592 := cuda_param_facts hC "params.dv_row_stride" 592 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp608 := cuda_param_facts hC "params.dk_head_stride" 608 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp616 := cuda_param_facts hC "params.dv_head_stride" 616 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp632 := cuda_param_facts hC "params.deterministic" 632 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have hp640 := cuda_param_facts hC "params.dq_accum_split_stride" 640 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp224_0 : paramInt L 224 .w64 = 0 := by
    have h1 := hp224.1; rw [hcu0] at h1; injection h1 with h1; injection h1 with h1; exact h1.symm
  obtain ⟨hPre, hInputs⟩ := hpre
  have hq_cap_all := hPre.2.2.2.2.2.2.2.2.2.2.2.1
  have hlk_cap_all := hPre.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec,
    Spec.Lowering.lower] at hInputs
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hInputs
  rcases hInputs with ⟨_c0, _c1, _c2, c3, c4, _c5, _c6, _c7, _c8, _c9, _c10, _c11, _c12, _c13,
    _c14, _c15, c16, c17, c18, c19, c20, c21, _c22, _c23, c24, c25, _c26, _c27, _c28, _c29,
    c30, c31, c32, c33, _c34, _c35, _c36, _c37, _c38, c39, _c40, _c41⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp96.2.1, hp100.2.1, hp104.2.1, hp176.2.1, hp180.2.1, hp184.2.1, hp188.2.1, hp192.2.1,
    hp196.2.1, hp204.2.1, hp212.2.1, hp224.2.1, hp232.2.1, hp240.2.1, hp248.2.1, hp264.2.1,
    hp442.2.1, hp464.2.1, hp632.2.1, hp640.2.1] at c16 c17 c18 c19 c20 c21 c24 c25 c30 c31 c32 c33 c39
  have hB_eq : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31 := by
    have := hp176.2.2; dsimp [signedBits, Width.bits] at c17 this; split_ifs at c17 <;> omega
  have hH_eq : paramInt L 96 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ) ∧ ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 := by
    have := hp96.2.2; dsimp [signedBits, Width.bits] at c18 this; split_ifs at c18 <;> omega
  have hlk_eq : paramInt L 184 .w32 = (sz.Lk : ℤ) ∧ (sz.Lk : ℤ) < 2 ^ 31 := by
    have := hp184.2.2; dsimp [signedBits, Width.bits] at c16 this; split_ifs at c16 <;> omega
  have hD_eq : sz.D = 128 := by
    have := hp192.2.2; dsimp [signedBits, Width.bits] at c21 c39 this; split_ifs at c21 c39 <;> omega
  have hp192_eq : paramInt L 192 .w32 = 128 := by
    have := hp192.2.2; dsimp [signedBits, Width.bits] at c21 this; split_ifs at c21 <;> omega
  have hp204_eq : paramInt L 204 .w32 = 128 := by
    have := hp204.2.2; rw [hp192_eq] at c24
    dsimp [signedBits, Width.bits] at c24 this; split_ifs at c24 <;> omega
  have hlq_bounds : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := ⟨hlq_pos, hlq_lt⟩
  have hlq_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hrnd_eq : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128 ∧ paramInt L 196 .w32 < 2 ^ 31 := by
    have := hp196.2.2; rw [hlq_sb] at c25
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at c25
    dsimp [signedBits, Width.bits] at c25 this; split_ifs at c25 <;> omega
  have hp188_0 : paramInt L 188 .w32 = 0 := by
    have := hp188.2.2; dsimp [signedBits, Width.bits] at c30 this; split_ifs at c30 <;> omega
  have hp232_0 : paramInt L 232 .w64 = 0 := hcu_imp hp224_0
  have hp240_0 : paramInt L 240 .w64 = 0 := c30.2.1
  have hp248_0 : paramInt L 248 .w64 = 0 := c30.1
  have hp264_0 : paramInt L 264 .w64 = 0 := c30.2.2.1
  have hp442_1 : paramInt L 442 .w8 = 1 := c31
  have hdet_b : 0 ≤ paramInt L 632 .w8 ∧ paramInt L 632 .w8 ≤ 1 := ⟨hp632.2.2.1, hdet_le1⟩
  have hgy : L.nctaid.y = sz.B := by omega
  have hgz : L.nctaid.z = sz.Hk * sz.G := by omega
  have hlk_sb : signedBits .w32 (paramInt L 184 .w32) = paramInt L 184 .w32 := by
    have h0 : 0 ≤ paramInt L 184 .w32 := by rw [hlk_eq.1]; exact Int.natCast_nonneg _
    have h1 : paramInt L 184 .w32 < 2 ^ 31 := by rw [hlk_eq.1]; exact hlk_eq.2
    clear c16 c17 c18 c19 c20 c21 c24 c25 c30 c31 c32 c33 c39
    unfold signedBits; simp only [Width.bits]; split_ifs <;> omega
  have hgx_det : paramInt L 632 .w8 ≠ 0 → 0 < L.nctaid.x ∧ L.nctaid.x ≤ 132 := by
    intro hne
    refine ⟨?_, hgx_le132 hne⟩
    rcases c32 with ⟨_, hpos⟩ | h0
    · exact Nat.cast_pos.mp hpos
    · exact absurd h0 hne
  have hgx_ndet : paramInt L 632 .w8 = 0 → (L.nctaid.x : ℤ) = (paramInt L 184 .w32 + 127) / 128 := by
    intro h0
    rcases c33.1 with hne | ⟨_, heq⟩
    · exact absurd h0 hne
    · rw [hlk_sb, show paramInt L 184 .w32 + 128 - 1 = paramInt L 184 .w32 + 127 by ring,
          Int.tdiv_eq_ediv_of_nonneg (by omega)] at heq
      exact heq
  have hseq_q : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 ∧ sz.seqlen_q b ≤ 131072 := by
    intro b
    have hcb := c3 ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp224.2.1, hp180.2.1, hp224_0, hlq_sb] at hcb
    exact ⟨by omega, (hq_cap_all b).2⟩
  have hseq_k : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.Lk : ℤ) ∧ sz.seqlen_k b ≤ 131072 := by
    intro b
    have hcb := c4 ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp232.2.1, hp184.2.1, hp232_0, hlk_sb] at hcb
    exact ⟨by omega, (hlk_cap_all b).2⟩
  exact {
    hgy := hgy, hgz := hgz, hgx_det := hgx_det, hgx_ndet := hgx_ndet
    hB_eq := hB_eq.1, hH_eq := hH_eq.1, hB_lt := hB_eq.2, hH_lt := hH_eq.2
    hD_eq := hD_eq, hp204_eq := hp204_eq
    hlq_pos := hlq_bounds.1, hlq_lt := hlq_bounds.2
    hlk_eq := hlk_eq.1, hlk_lt := hlk_eq.2
    hrnd_eq := hrnd_eq.1, hrnd_lt := hrnd_eq.2
    hdet_b := hdet_b, hp188_0 := hp188_0, hp224_0 := hp224_0, hp232_0 := hp232_0
    hp240_0 := hp240_0, hp248_0 := hp248_0, hp264_0 := hp264_0, hp442_1 := hp442_1
    hseq_q := hseq_q, hseq_k := hseq_k
    hload_96 := hp96.1, hload_176 := hp176.1, hload_180 := hp180.1, hload_184 := hp184.1
    hload_188 := hp188_0 ▸ hp188.1, hload_196 := hp196.1, hload_204 := hp204_eq ▸ hp204.1
    hload_224 := hcu0, hload_232 := hp232_0 ▸ hp232.1, hload_240 := hp240_0 ▸ hp240.1
    hload_248 := hp248_0 ▸ hp248.1, hload_264 := hp264_0 ▸ hp264.1, hload_442 := hp442_1 ▸ hp442.1
    hload_488 := hp488.1, hload_496 := hp496.1, hload_504 := hp504.1
    hload_560 := hp560.1, hload_568 := hp568.1, hload_584 := hp584.1, hload_592 := hp592.1
    hload_608 := hp608.1, hload_616 := hp616.1, hload_632 := hp632.1, hload_640 := hp640.1
    hbnd_488 := hp488.2.2, hbnd_496 := hp496.2.2, hbnd_504 := hp504.2.2
    hbnd_560 := hp560.2.2, hbnd_568 := hp568.2.2, hbnd_584 := hp584.2.2, hbnd_592 := hp592.2.2
    hbnd_608 := hp608.2.2, hbnd_616 := hp616.2.2, hbnd_640 := hp640.2.2 }

private theorem outputBufferCell_dq_accum {L : Launch 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (idx : ℤ) (hidx0 : 0 ≤ idx)
    (hidx_lt : idx < (if paramInt L 632 .w8 ≠ 0 then (L.nctaid.x : ℤ) else 1) *
      ((sz.B : ℤ) * paramInt L 196 .w32) * ((sz.Hk * sz.G : ℕ) : ℤ) * 128) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 504 .w64 + idx * 4) .w32 := by
  have hint96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32) := by simp [MemRead.intAt?, F.hload_96]
  have hint176 : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32) := by simp [MemRead.intAt?, F.hload_176]
  have hint196 : MemRead.intAt? L.param 196 .w32 = some (paramInt L 196 .w32) := by simp [MemRead.intAt?, F.hload_196]
  have hint204 : MemRead.intAt? L.param 204 .w32 = some 128 := by simp [MemRead.intAt?, F.hload_204]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  have hint504 : MemRead.intAt? L.param 504 .w64 = some (paramInt L 504 .w64) := by simp [MemRead.intAt?, F.hload_504]
  have hint632 : MemRead.intAt? L.param 632 .w8 = some (paramInt L 632 .w8) := by simp [MemRead.intAt?, F.hload_632]
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [F.hB_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hB_lt <;> omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    rw [F.hH_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hH_lt <;> omega
  have hrnd_sb : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := by
    have h0 : 0 ≤ paramInt L 196 .w32 := by rw [F.hrnd_eq]; have := F.hlq_pos; omega
    dsimp [signedBits, Width.bits]; split_ifs <;> have := F.hrnd_lt <;> omega
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec]
  refine ⟨_, rfl, _, List.Mem.head _, Or.inr ?_⟩
  refine ⟨paramInt L 504 .w64, .float .fp32,
    (if paramInt L 632 .w8 ≠ 0 then (L.nctaid.x : ℤ) else 1) *
      ((sz.B : ℤ) * paramInt L 196 .w32) * ((sz.Hk * sz.G : ℕ) : ℤ) * 128,
    ?_, rfl, idx, hidx0, hidx_lt, rfl⟩
  dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    hint96, hint176, hint196, hint204, hint224, hint504, hint632, hB_sb, hH_sb, hrnd_sb]
  by_cases hdet : paramInt L 632 .w8 = 0 <;> simp [hdet] <;> left <;> decide

private theorem outputCell_dk {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b j h d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hh : h < sz.Hk * sz.G) (hd : d < 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 488 .w64 +
        ((b : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
         (j : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
         (h : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (d : ℤ)) * 2) .w16 := by
  have hint232 : MemRead.intAt? L.param 232 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_232]
  have hint488 : MemRead.intAt? L.param 488 .w64 = some (paramInt L 488 .w64) := by simp [MemRead.intAt?, F.hload_488]
  have hint560 : MemRead.intAt? L.param 560 .w64 = some (paramInt L 560 .w64) := by simp [MemRead.intAt?, F.hload_560]
  have hint584 : MemRead.intAt? L.param 584 .w64 = some (paramInt L 584 .w64) := by simp [MemRead.intAt?, F.hload_584]
  have hint608 : MemRead.intAt? L.param 608 .w64 = some (paramInt L 608 .w64) := by simp [MemRead.intAt?, F.hload_608]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨h, hh⟩, ⟨d, by rw [F.hD_eq]; exact hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, Spec.Layout.outputs]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
    Spec.Shape.at, Option.isSome_some, hint232, hint488, hint560, hint584, hint608]

private theorem outputCell_dv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b j h d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hh : h < sz.Hk * sz.G) (hd : d < 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 496 .w64 +
        ((b : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
         (j : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
         (h : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (d : ℤ)) * 2) .w16 := by
  have hint232 : MemRead.intAt? L.param 232 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_232]
  have hint496 : MemRead.intAt? L.param 496 .w64 = some (paramInt L 496 .w64) := by simp [MemRead.intAt?, F.hload_496]
  have hint568 : MemRead.intAt? L.param 568 .w64 = some (paramInt L 568 .w64) := by simp [MemRead.intAt?, F.hload_568]
  have hint592 : MemRead.intAt? L.param 592 .w64 = some (paramInt L 592 .w64) := by simp [MemRead.intAt?, F.hload_592]
  have hint616 : MemRead.intAt? L.param 616 .w64 = some (paramInt L 616 .w64) := by simp [MemRead.intAt?, F.hload_616]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨h, hh⟩, ⟨d, by rw [F.hD_eq]; exact hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, Spec.Layout.outputs]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
    Spec.Shape.at, Option.isSome_some, hint232, hint496, hint568, hint592, hint616]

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

private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  (w = .w32 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (b : ℤ) .w32) ∨
  (w = .w64 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ k < 4, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 * k : ℕ) : ℤ) .w16)

/-! ## 3. Symbolic Arithmetic Evaluation Lemmas -/

private theorem toSigned_w32_of_bounds {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 31) :
    toSigned .w32 z = z := by
  unfold toSigned; simp [Width.bits]; omega

private theorem toSigned_w64_of_bounds {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 63) :
    toSigned .w64 z = z := by
  unfold toSigned; simp [Width.bits]; omega

private theorem toSigned_w64_eq_signedBits {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) :
    toSigned .w64 z = signedBits .w64 z := by
  unfold toSigned signedBits; split_ifs <;> omega

private theorem add_toSigned_w64_mod (a b : ℤ) (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb1 : b < 2 ^ 64) :
    (toSigned .w64 a + toSigned .w64 b) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  unfold toSigned; simp [Width.bits]; split_ifs <;> omega

private theorem mul_toSigned_w64_mod (a b : ℤ) :
    (toSigned .w64 a * toSigned .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := by
  unfold toSigned
  split_ifs <;> simp only [Width.bits]
  · rw [show (a - 2 ^ 64) * (b - 2 ^ 64) = a * b + (2 ^ 64 - a - b) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]
  · rw [show (a - 2 ^ 64) * b = a * b + (-b) * 2 ^ 64 by ring, Int.add_mul_emod_self_right]
  · rw [show a * (b - 2 ^ 64) = a * b + (-a) * 2 ^ 64 by ring, Int.add_mul_emod_self_right]

private theorem dk_dv_col_lt (t cOff j k4 : Nat) (hc : cOff = 0 ∨ cOff = 64) (hj : j < 2) (hk4 : k4 < 4) :
    (t % 8) * 8 + cOff + (j * 4 + k4) < 128 := by
  have hm8 : t % 8 < 8 := Nat.mod_lt _ (by decide)
  rcases hc with rfl | rfl <;> omega

private theorem emod_add2_left (a b c m : ℤ) :
    ((a % m + b) % m + c) % m = (a + b + c) % m := by
  have h1 : (a % m + b) % m = (a + b) % m := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_mul_add_left (a b c m : ℤ) :
    a * ((b % m + c) % m) % m = a * (b + c) % m := by
  have h1 : (b % m + c) % m = (b + c) % m := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem emod_add_mul2 (b x m : ℤ) :
    (b + (x % m * 2) % m) % m = (b + x * 2) % m := by
  have h1 : (x % m * 2) % m = (x * 2) % m := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_sum5 (a1 a2 a3 a4 a5 m : ℤ) :
    ((((a1 % m + a2) % m + a3 % m) % m + a4 % m) % m + a5 % m) % m =
    (a1 + a2 + a3 + a4 + a5) % m := by
  have h1 : (a1 % m + a2) % m = (a1 + a2) % m := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h2 : ((a1 + a2) % m + a3 % m) % m = (a1 + a2 + a3) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h3 : ((a1 + a2 + a3) % m + a4 % m) % m = (a1 + a2 + a3 + a4) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  rw [h1, h2, h3, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_entry_6 (b s1 s2 s3 s4 s5 s6 m : ℤ) :
    (b + ((((((s1 + s2) % m + s3 % m) % m + s4 % m) % m + s5 % m) % m + s6) % m * 4) % m) % m =
    (b + (s1 + s2 + s3 + s4 + s5 + s6) * 4) % m := by
  have h1 : ((s1 + s2) % m + s3 % m) % m = (s1 + s2 + s3) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h2 : ((s1 + s2 + s3) % m + s4 % m) % m = (s1 + s2 + s3 + s4) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h3 : ((s1 + s2 + s3 + s4) % m + s5 % m) % m = (s1 + s2 + s3 + s4 + s5) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h4 : ((s1 + s2 + s3 + s4 + s5) % m + s6) % m = (s1 + s2 + s3 + s4 + s5 + s6) % m := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h5 : ((s1 + s2 + s3 + s4 + s5 + s6) % m * 4) % m = ((s1 + s2 + s3 + s4 + s5 + s6) * 4) % m := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [h1, h2, h3, h4, h5, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_entry_4 (b a1 a2 a3 a4 m : ℤ) :
    (b + ((((a1 % m + a2) % m + a3) % m + a4 % m) % m * 4) % m) % m =
    (b + (a1 + a2 + a3 + a4) * 4) % m := by
  have h1 : (a1 % m + a2) % m = (a1 + a2) % m := by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h2 : ((a1 + a2) % m + a3) % m = (a1 + a2 + a3) % m := by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h3 : ((a1 + a2 + a3) % m + a4 % m) % m = (a1 + a2 + a3 + a4) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h4 : ((a1 + a2 + a3 + a4) % m * 4) % m = ((a1 + a2 + a3 + a4) * 4) % m := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [h1, h2, h3, h4, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem eval_isS32 {env : Var → Option ℤ} {H : Nat}
    (hp204 : env (.param 204 .w32) = some 128)
    (hp96 : env (.param 96 .w32) = some (H : ℤ))
    (hH : (128 : ℤ) * (H : ℤ) < 2 ^ 31)
    {t : SymTerm} (ht : isS32 t = true) :
    t.eval env = some (128 * (H : ℤ)) := by
  unfold isS32 at ht; split at ht
  · simp [SymTerm.eval, hp204, hp96, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases ht

private theorem eval_isDqStep64 {env : Var → Option ℤ} {H : Nat}
    (hp204 : env (.param 204 .w32) = some 128)
    (hp96 : env (.param 96 .w32) = some (H : ℤ))
    (hH : (8192 : ℤ) * (H : ℤ) < 2 ^ 31)
    {t : SymTerm} (ht : isDqStep64 t = true) :
    t.eval env = some ((-(64 * (128 * (H : ℤ)) * 4)) % 2 ^ 64) := by
  unfold isDqStep64 at ht; split at ht
  · next s =>
    have hs := eval_isS32 hp204 hp96 (by omega) ht
    have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) s (.const 6)).eval env =
        some (64 * (128 * (H : ℤ))) := by
      change (SymTerm.eval env s).bind (fun a => (SymTerm.eval env (.const 6)).bind
        (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
      rw [hs]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]
      omega
    have hneg : (SymTerm.app1 (.iun .neg { basic := .s, width := .w32 })
        (.app2 (.shl { basic := .b, width := .w32 }) s (.const 6))).eval env =
        some ((-(64 * (128 * (H : ℤ)))) % 2 ^ 32) := by
      change (SymTerm.eval env _).bind (Fn1.evalIn env (.iun .neg { basic := .s, width := .w32 })) = _
      rw [hsh]; simp [Fn1.evalIn, Fn1.eval, ITy.read, Width.bits, toSigned]
    change (SymTerm.eval env _).bind (fun a => (SymTerm.eval env (.const 4)).bind
      (Fn2.eval (.mulWide { basic := .s, width := .w32 }) a)) = _
    rw [hneg]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, Width.dbl, toSigned]
    split_ifs <;> omega
  · cases ht

private theorem eval_dqElemOff {env : Var → Option ℤ} {H : Nat}
    (hp204 : env (.param 204 .w32) = some 128)
    (hp96 : env (.param 96 .w32) = some (H : ℤ))
    (hH : (8192 : ℤ) * (H : ℤ) < 2 ^ 31) :
    ∀ {e : SymTerm} {r c : Nat}, dqElemOff e = some (r, c) →
      r ≤ 56 → c ≤ 96 →
      e.eval env = some ((r : ℤ) * (128 * (H : ℤ)) + (c : ℤ)) := by
  intro e
  induction e with
  | unknown | var _ | app1 _ _ | app3 _ _ _ _ => intro _ _ h _ _; cases h
  | const z =>
    intro r c h _ _
    rcases (show z = 32 ∨ z = 64 ∨ z = 96 ∨ (z ≠ 32 ∧ z ≠ 64 ∧ z ≠ 96) by omega) with rfl | rfl | rfl | ⟨h1, h2, h3⟩
    · simp only [dqElemOff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SymTerm.eval]
    · simp only [dqElemOff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SymTerm.eval]
    · simp only [dqElemOff, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SymTerm.eval]
    · unfold dqElemOff at h; simp [h1, h2, h3] at h
  | app2 f a b iha ihb =>
    intro r c h hr hc
    cases f with
    | shl ity =>
      cases ity with
      | mk bs wd =>
        cases bs <;> try (cases h)
        cases wd <;> try (cases h)
        cases b with
        | const z =>
          rcases (show z = 3 ∨ z = 4 ∨ z = 5 ∨ (z ≠ 3 ∧ z ≠ 4 ∧ z ≠ 5) by omega) with rfl | rfl | rfl | ⟨h1, h2, h3⟩
          · simp only [dqElemOff] at h; split_ifs at h with hs
            injection h with h; injection h with hr' hc'; subst hr'; subst hc'
            have hsa := eval_isS32 hp204 hp96 (by omega) hs
            change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 3)).bind
              (Fn2.eval (.shl { basic := .b, width := .w32 }) x)) = _
            rw [hsa]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
          · simp only [dqElemOff] at h; split_ifs at h with hs
            injection h with h; injection h with hr' hc'; subst hr'; subst hc'
            have hsa := eval_isS32 hp204 hp96 (by omega) hs
            change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 4)).bind
              (Fn2.eval (.shl { basic := .b, width := .w32 }) x)) = _
            rw [hsa]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
          · simp only [dqElemOff] at h; split_ifs at h with hs
            injection h with h; injection h with hr' hc'; subst hr'; subst hc'
            have hsa := eval_isS32 hp204 hp96 (by omega) hs
            change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 5)).bind
              (Fn2.eval (.shl { basic := .b, width := .w32 }) x)) = _
            rw [hsa]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
          · unfold dqElemOff at h; simp [h1, h2, h3] at h
        | _ => cases h
    | ibin op ity =>
      cases ity with
      | mk bs wd =>
        cases bs <;> try (simp [dqElemOff] at h)
        cases wd <;> try (simp [dqElemOff] at h)
        cases op with
        | mulLo =>
          cases b with
          | const z =>
            rcases (show z = 24 ∨ z = 40 ∨ z = 48 ∨ z = 56 ∨ (z ≠ 24 ∧ z ≠ 40 ∧ z ≠ 48 ∧ z ≠ 56) by omega) with
              rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
            · change (if isS32 a = true then some (24, 0) else none) = some (r, c) at h
              split_ifs at h with hs
              injection h with h; injection h with hr' hc'; subst hr'; subst hc'
              have hsa := eval_isS32 hp204 hp96 (by omega) hs
              change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 24)).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x)) = _
              rw [hsa]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
            · change (if isS32 a = true then some (40, 0) else none) = some (r, c) at h
              split_ifs at h with hs
              injection h with h; injection h with hr' hc'; subst hr'; subst hc'
              have hsa := eval_isS32 hp204 hp96 (by omega) hs
              change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 40)).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x)) = _
              rw [hsa]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
            · change (if isS32 a = true then some (48, 0) else none) = some (r, c) at h
              split_ifs at h with hs
              injection h with h; injection h with hr' hc'; subst hr'; subst hc'
              have hsa := eval_isS32 hp204 hp96 (by omega) hs
              change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 48)).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x)) = _
              rw [hsa]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
            · change (if isS32 a = true then some (56, 0) else none) = some (r, c) at h
              split_ifs at h with hs
              injection h with h; injection h with hr' hc'; subst hr'; subst hc'
              have hsa := eval_isS32 hp204 hp96 (by omega) hs
              change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env (.const 56)).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x)) = _
              rw [hsa]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
            · unfold dqElemOff at h; simp [h1, h2, h3, h4] at h
          | _ => simp [dqElemOff] at h
        | add =>
          unfold dqElemOff at h
          rcases ha : dqElemOff a with _ | ⟨r1, c1⟩
          · simp [ha] at h
          · rcases hb : dqElemOff b with _ | ⟨r2, c2⟩
            · simp [ha, hb] at h
            · simp [ha, hb] at h
              obtain ⟨rfl, rfl⟩ := h
              have hva := iha ha (by omega) (by omega)
              have hvb := ihb hb (by omega) (by omega)
              change (SymTerm.eval env a).bind (fun x => (SymTerm.eval env b).bind
                (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) x)) = _
              rw [hva, hvb]
              have hnn1 : 0 ≤ (r1 : ℤ) * (128 * (H : ℤ)) + (c1 : ℤ) := by positivity
              have hnn2 : 0 ≤ (r2 : ℤ) * (128 * (H : ℤ)) + (c2 : ℤ) := by positivity
              have hb1 : (r1 : ℤ) * (128 * (H : ℤ)) + (c1 : ℤ) < 2 ^ 31 := by nlinarith
              have hb2 : (r2 : ℤ) * (128 * (H : ℤ)) + (c2 : ℤ) < 2 ^ 31 := by nlinarith
              have hbt : ((r1 + r2 : Nat) : ℤ) * (128 * (H : ℤ)) + ((c1 + c2 : Nat) : ℤ) < 2 ^ 31 := by
                push_cast; nlinarith
              have hsum : ((r1 + r2 : Nat) : ℤ) * (128 * (H : ℤ)) + ((c1 + c2 : Nat) : ℤ) =
                  ((r1 : ℤ) * (128 * (H : ℤ)) + (c1 : ℤ)) + ((r2 : ℤ) * (128 * (H : ℤ)) + (c2 : ℤ)) := by
                push_cast; ring
              simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
              rw [toSigned_w32_of_bounds hnn1 hb1, toSigned_w32_of_bounds hnn2 hb2, ← hsum,
                  Int.emod_eq_of_lt (by linarith) (by linarith)]
        | _ => simp [dqElemOff] at h
    | _ => simp [dqElemOff] at h

private theorem eval_tid_div8 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (ht : t < 256)
    {u : SymTerm} (hu : isTidDiv8 u = true) :
    u.eval env = some ((t / 8 : Nat) : ℤ) := by
  unfold isTidDiv8 at hu; split at hu
  · simp [SymTerm.eval, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem tid_mod8_shl3_val (t : Nat) (ht : t < 256) :
    ((t : ℤ) - ((bitsOf .w32 (((t : ℤ) + (t : ℤ) / 2147483648 % 4294967296 / 536870912 % 4294967296) % 4294967296) &&&
      bitsOf .w32 4294967288 : Nat) : ℤ) % 4294967296) % 4294967296 * 8 % 4294967296 = ((t % 8 * 8 : Nat) : ℤ) := by
  interval_cases t <;> decide

private theorem tid_mod8_bits_lt (t : Nat) (ht : t < 256) :
    ((bitsOf .w32 (((t : ℤ) + (t : ℤ) / 2147483648 % 4294967296 / 536870912 % 4294967296) % 4294967296) &&&
      bitsOf .w32 4294967288 : Nat) : ℤ) % 4294967296 < 2147483648 := by
  interval_cases t <;> decide

private theorem tid_mod32_val (t : Nat) (ht : t < 256) :
    ((t : ℤ) - ((bitsOf .w32 (((t : ℤ) + (t : ℤ) / 2147483648 % 4294967296 / 134217728 % 4294967296) % 4294967296) &&&
      bitsOf .w32 4294967264 : Nat) : ℤ) % 4294967296) % 4294967296 = ((t % 32 : Nat) : ℤ) := by
  interval_cases t <;> decide

private theorem tid_mod32_bits_lt (t : Nat) (ht : t < 256) :
    ((bitsOf .w32 (((t : ℤ) + (t : ℤ) / 2147483648 % 4294967296 / 134217728 % 4294967296) % 4294967296) &&&
      bitsOf .w32 4294967264 : Nat) : ℤ) % 4294967296 < 2147483648 := by
  interval_cases t <;> decide

private theorem tid_bits_and_31 (t : Nat) (ht : t < 256) :
    bitsOf .w32 (t : ℤ) &&& bitsOf .w32 31 = t % 32 := by
  interval_cases t <;> decide

private theorem mask64_testBit_lt6 (k : Nat) (hk : k < 6) :
    (4294967232 : Nat).testBit k = false := by
  interval_cases k <;> decide

private theorem mask64_testBit_ge6 (k : Nat) (hk1 : 6 ≤ k) (hk2 : k < 32) :
    (4294967232 : Nat).testBit k = true := by
  interval_cases k <;> decide

private theorem bits_and_mask64_nat (v : Nat) (hv : v < 2 ^ 32) :
    v &&& 4294967232 = v / 64 * 64 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk6 : k < 6
  · have h1 := mask64_testBit_lt6 k hk6
    have h2 : (v / 64 * 64).testBit k = false := by
      rw [show v / 64 * 64 = (v / 64) <<< 6 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
      simp [show ¬(6 ≤ k) by omega]
    simp [h1, h2]
  · by_cases hk32 : k < 32
    · have h1 := mask64_testBit_ge6 k (by omega) hk32
      have h2 : (v / 64 * 64).testBit k = v.testBit k := by
        rw [show v / 64 * 64 = (v / 64) <<< 6 by rw [Nat.shiftLeft_eq],
            Nat.testBit_shiftLeft, show v / 64 = v >>> 6 by rw [Nat.shiftRight_eq_div_pow],
            Nat.testBit_shiftRight]
        simp [show 6 ≤ k by omega, Nat.add_sub_cancel' (show 6 ≤ k by omega)]
      simp [h1, h2]
    · have h1 : v.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : (v / 64 * 64).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show v / 64 * 64 < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2]

private theorem eval_tid_mod8_shl3 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (ht : t < 256)
    {u : SymTerm} (hu : isTidMod8Shl3 u = true) :
    u.eval env = some (((t % 8) * 8 : Nat) : ℤ) := by
  unfold isTidMod8Shl3 at hu; split at hu
  · have hlt := tid_mod8_bits_lt t ht
    have hval := tid_mod8_shl3_val t ht
    simp [SymTerm.eval, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem eval_tid_div32 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (ht : t < 256)
    {u : SymTerm} (hu : isTidDiv32 u = true) :
    u.eval env = some ((t / 32 : Nat) : ℤ) := by
  unfold isTidDiv32 at hu; split at hu
  · simp [SymTerm.eval, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem eval_tid_mod32 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (ht : t < 256)
    {u : SymTerm} (hu : isTidMod32 u = true) :
    u.eval env = some ((t % 32 : Nat) : ℤ) := by
  unfold isTidMod32 at hu; split at hu
  · have hlt := tid_mod32_bits_lt t ht
    have hval := tid_mod32_val t ht
    simp [SymTerm.eval, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem eval_ceilDiv128 {env : Var → Option ℤ} {lk : ℤ}
    (hp184 : env (.param 184 .w32) = some lk) (hlk0 : 0 ≤ lk) (hlk_lt : lk ≤ 131072)
    {u : SymTerm} (hu : isCeilDiv128 u = true) :
    u.eval env = some ((lk + 127) / 128) := by
  unfold isCeilDiv128 at hu; split at hu
  · simp [SymTerm.eval, hp184, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem eval_ceilDiv64 {env : Var → Option ℤ} {lq : ℤ}
    (hp180 : env (.param 180 .w32) = some lq) (hlq0 : 0 ≤ lq) (hlq_lt : lq ≤ 131072)
    {u : SymTerm} (hu : isCeilDiv64 u = true) :
    u.eval env = some ((lq + 63) / 64) := by
  unfold isCeilDiv64 at hu; split at hu
  · simp [SymTerm.eval, hp180, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

/-! ## 4. Main Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

private theorem checkL227_elim {vc : SymLoopVCExt} (h : checkL227 vc = true) :
    ∃ cd1 entryRegs nbInv bodyRegs nbCond cd2 ops sc,
      vc = .mk 227 0 [] [.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) cd1)]
             entryRegs [((3, 6998), nbInv)] bodyRegs
             (.app2 (.setp .lt { basic := .s, width := .w32 })
               (.app2 (.ibin .add { basic := .s, width := .w32 }) nbCond (.var (.sreg .nctaidX)))
               cd2)
             false ops [] [sc] ∧
      isCeilDiv128 cd1 = true ∧ isCeilDiv128 cd2 = true ∧
      isNBlockTerm nbInv = true ∧ isNBlockTerm nbCond = true ∧
      (match entryRegs.get (.bits .w32) 6998 with
       | .var (.sreg .ctaidX) => true | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6998 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) nb (.var (.sreg .nctaidX)) => isNBlockTerm nb
       | _ => false) = true ∧
      (∀ op ∈ ops, checkL227Op op = true) ∧
      checkL860 sc = true := by
  unfold checkL227 at h
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, _, rfl, h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
      h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

set_option maxHeartbeats 4000000 in
private theorem valid_l227_op
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (F₀ : ConcretePreFacts L sz₀)
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ ∧
      (8192 : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 ∧
      (paramInt L 632 .w8 ≠ 0 →
        paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * 128) ∧
      -- Host invariants from `mha_bwd` (`flash_api.cpp:855, :868, :928, :954–955, :959, :992`,
      -- `flash_bwd_launch_template.h:77–80`, `flash.h:146`):
      0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 ∧
      paramInt L 632 .w8 ≤ 1 ∧ (paramInt L 632 .w8 ≠ 0 → L.nctaid.x ≤ 132) ∧
      (paramInt L 224 .w64 = 0 → paramInt L 232 .w64 = 0))
    {cid : Dim3} {tidVal k : Nat}
    (htid_lt : tidVal < 256)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (hB_pos : cid.y < sz₀.B) (hH_pos : cid.z < sz₀.Hk * sz₀.G)
    (hInvk : (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) < ((sz₀.Lk : ℤ) + 127) / 128)
    (hk_nb_lt : (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) < 1025)
    (hknx0 : 0 ≤ (k : ℤ) * (L.nctaid.x : ℤ))
    {env envK : Var → Option ℤ}
    (hK_agree : ∀ v, v ≠ .iter 0 → envK v = env v)
    (htx_env : env (.sreg .tidX) = some (tidVal : ℤ))
    (hcy_env : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz_env : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hnb_ev : ∀ u, isNBlockTerm u = true → u.eval envK = some ((cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ)))
    (hp184 : env (.param 184 .w32) = some (sz₀.Lk : ℤ))
    (hp188 : env (.param 188 .w32) = some 0)
    (hp232 : env (.param 232 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0)
    (hp442 : env (.param 442 .w8) = some 1)
    (hp488 : env (.param 488 .w64) = some (paramInt L 488 .w64))
    (hp496 : env (.param 496 .w64) = some (paramInt L 496 .w64))
    (hp560 : env (.param 560 .w64) = some (paramInt L 560 .w64))
    (hp568 : env (.param 568 .w64) = some (paramInt L 568 .w64))
    (hp584 : env (.param 584 .w64) = some (paramInt L 584 .w64))
    (hp592 : env (.param 592 .w64) = some (paramInt L 592 .w64))
    (hp608 : env (.param 608 .w64) = some (paramInt L 608 .w64))
    (hp616 : env (.param 616 .w64) = some (paramInt L 616 .w64))
    {Lcta : Launch 𝕜} {op : SymTmaOp} (hop_ok : checkL227Op op = true) :
    op.Valid envK Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  have hK_p : ∀ {off w z}, env (.param off w) = some z → envK (.param off w) = some z :=
    fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
  have hK_sr : ∀ {sr z}, env (.sreg sr) = some z → envK (.sreg sr) = some z :=
    fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
  have hlk_cap : (sz₀.Lk : ℤ) ≤ 131072 := by
    have ⟨heq, hle⟩ := F₀.hseq_k ⟨cid.y, hB_pos⟩; omega
  unfold checkL227Op at hop_ok
  split at hop_ok
  · next site pc0 pcTail addr =>
    rcases hrg : rowGuardOff? pc0 with _ | rOff
    · simp [hrg] at hop_ok
    · simp only [hrg] at hop_ok
      intro hpc_op
      have hgd_op := hpc_op _ List.mem_cons_self
      -- Evaluate `pc0` to get `(cid.x + k * nctaidX) * 128 + (tid / 8 + rOff) < sz₀.Lk`
      have hrow_lt_lk : ((cid.x + k * L.nctaid.x) * 128 + (tidVal / 8 + rOff) : Nat) < sz₀.Lk := by
        have hrem_ev : ∀ u, isSeqkRem u = true →
            u.eval envK = some ((sz₀.Lk : ℤ) - ((cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ)) * 128) := by
          intro u hu; unfold isSeqkRem at hu; split at hu
          · next nb =>
            have hnb := hnb_ev nb hu
            have hp184K := hK_p hp184; have hp264K := hK_p hp264; have hp188K := hK_p hp188
            have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)).eval envK =
                some (((cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ)) * 128) := by
              change (SymTerm.eval envK nb).bind (fun a => (SymTerm.eval envK (.const 7)).bind
                (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
              rw [hnb]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
            have hsel : (SymTerm.app3 .selp
                (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 264 .w64)) (.const 0))
                (.const 0) (.var (.param 188 .w32))).eval envK = some 0 := by
              simp [SymTerm.eval, hp264K, Fn2.eval, Cmp.eval, toSigned, Width.bits]
            change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK _).bind
              (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) a)) = _
            rw [hsh]
            have hlhs : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
                (.app2 (.ibin .sub { basic := .s, width := .w32 }) (.var (.param 184 .w32)) (.const 0))
                (.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 264 .w64)) (.const 0))
                  (.const 0) (.var (.param 188 .w32)))).eval envK = some (sz₀.Lk : ℤ) := by
              change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK _).bind
                (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
              rw [hsel]
              simp [SymTerm.eval, hp184K, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
              split_ifs <;> omega
            rw [hlhs]
            simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
            split_ifs <;> omega
          · cases hu
        have hguard_add : ∀ (off : Nat) (td8 rem : SymTerm),
            off ≤ 96 → isTidDiv8 td8 = true → isSeqkRem rem = true →
            (SymTerm.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const (off : ℤ))) rem)).eval envK ≠ some 0 →
            ((cid.x + k * L.nctaid.x) * 128 + (tidVal / 8 + off) : Nat) < sz₀.Lk := by
          intro off td8 rem hoff htd8 hrem hgd_a
          have htd := eval_tid_div8 (hK_sr htx_env) htid_lt htd8
          have hrm := hrem_ev rem hrem
          by_contra hge
          have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const (off : ℤ))) rem).eval envK = some 1 := by
            change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK rem).bind
              (Fn2.eval (.setp .ge { basic := .s, width := .w32 }) a)) = some 1
            rw [hrm]
            have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) td8 (.const (off : ℤ))).eval envK =
                some (((tidVal / 8 : Nat) : ℤ) + (off : ℤ)) := by
              change (SymTerm.eval envK td8).bind (fun a => (SymTerm.eval envK (.const (off : ℤ))).bind
                (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
              rw [htd]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
              split_ifs <;> omega
            rw [hadd]
            simp [Fn2.eval, Cmp.eval, toSigned, Width.bits]
            split_ifs <;> omega
          apply hgd_a
          change (SymTerm.eval envK _).bind (Fn1.evalIn envK .pnot) = some 0
          rw [hsp]; rfl
        unfold rowGuardOff? at hrg
        split at hrg
        · next td8 rem =>
          split_ifs at hrg with hcond
          simp only [Bool.and_eq_true] at hcond
          injection hrg with hr0; subst hr0
          have htd := eval_tid_div8 (hK_sr htx_env) htid_lt hcond.1
          have hrm := hrem_ev rem hcond.2
          by_contra hge
          have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 })
              (.app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) td8)) rem).eval envK = some 1 := by
            change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK rem).bind
              (Fn2.eval (.setp .ge { basic := .s, width := .w32 }) a)) = some 1
            rw [hrm]
            have hcvt : (SymTerm.app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) td8)).eval envK =
                some ((tidVal / 8 : Nat) : ℤ) := by
              change ((SymTerm.eval envK td8).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64))).bind
                (Fn1.evalIn envK (.cvt false .w64 false .w32 .w32)) = _
              rw [htd]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
            rw [hcvt]
            simp [Fn2.eval, Cmp.eval, toSigned, Width.bits]
            split_ifs <;> omega
          apply hgd_op
          change (SymTerm.eval envK _).bind (Fn1.evalIn envK .pnot) = some 0
          rw [hsp]; rfl
        · next td8 rem =>
          split_ifs at hrg with hcond
          simp only [Bool.and_eq_true] at hcond
          injection hrg with hr0; subst hr0
          exact hguard_add 32 td8 rem (by decide) hcond.1 hcond.2 hgd_op
        · next td8 rem =>
          split_ifs at hrg with hcond
          simp only [Bool.and_eq_true] at hcond
          injection hrg with hr0; subst hr0
          exact hguard_add 64 td8 rem (by decide) hcond.1 hcond.2 hgd_op
        · next td8 rem =>
          split_ifs at hrg with hcond
          simp only [Bool.and_eq_true] at hcond
          injection hrg with hr0; subst hr0
          exact hguard_add 96 td8 rem (by decide) hcond.1 hcond.2 hgd_op
        · cases hrg
      -- Evaluate `addr` for either dK or dV (with cOff ∈ {0, 64})
      have heval_base : ∀ {pBase pBatch pRow pHead : Nat} {t : SymTerm},
          isDkDvBaseAddr pBase pBatch pRow pHead rOff t = true →
          ∀ (bV bsV rsV hsV : ℤ),
            env (.param pBase .w64) = some bV →
            env (.param pBatch .w64) = some bsV →
            env (.param pRow .w64) = some rsV →
            env (.param pHead .w64) = some hsV →
            0 ≤ bV ∧ bV < 2 ^ 64 → 0 ≤ bsV ∧ bsV < 2 ^ 64 →
            0 ≤ rsV ∧ rsV < 2 ^ 64 → 0 ≤ hsV ∧ hsV < 2 ^ 64 →
            t.eval envK = some ((bV +
              ((cid.y : ℤ) * signedBits .w64 bsV +
               (((cid.x + k * L.nctaid.x) * 128 + (tidVal / 8 + rOff) : Nat) : ℤ) * signedBits .w64 rsV +
               (cid.z : ℤ) * signedBits .w64 hsV +
               (((tidVal % 8) * 8 : Nat) : ℤ)) * 2) % 2 ^ 64) := by
        intro pBase pBatch pRow pHead t ht bV bsV rsV hsV hbV hbsV hrsV hhsV hbb hsb hrb hhb
        unfold isDkDvBaseAddr at ht
        split at ht
        · next pb pr1 nb col alt1 pbs pr2 alt2 ph pr3 rowT =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at ht
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpb, hpbs⟩, hpr1⟩, hpr2⟩, hpr3⟩, hph⟩, hnb⟩, hcol⟩, hrowT⟩ := ht
          subst pb pbs pr1 pr2 pr3 ph
          have hnb_v := hnb_ev nb hnb
          have hcol_v := eval_tid_mod8_shl3 (hK_sr htx_env) htid_lt hcol
          have hrow_v : rowT.eval envK = some (((tidVal / 8 + rOff : Nat) : ℤ)) := by
            rcases hro : rowAddrOff? rowT with _ | rVal
            · simp [hro] at hrowT
            · simp only [hro, Nat.beq_eq] at hrowT; subst hrowT
              unfold rowAddrOff? at hro
              split at hro
              · next td8 =>
                split_ifs at hro with htd
                injection hro with hr0; subst hr0
                have ht_ev := eval_tid_div8 (hK_sr htx_env) htid_lt htd
                change (SymTerm.eval envK td8).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
                rw [ht_ev]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
              all_goals (
                first
                | cases hro
                | (next td8 =>
                    split_ifs at hro with htd
                    injection hro with hr0; subst hr0
                    have ht_ev := eval_tid_div8 (hK_sr htx_env) htid_lt htd
                    have hcvt : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) td8).eval envK = some ((tidVal / 8 : Nat) : ℤ) := by
                      change (SymTerm.eval envK td8).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
                      rw [ht_ev]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
                    change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK (.const _)).bind
                      (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
                    rw [hcvt]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
                    split_ifs <;> omega))
          have h1 : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pRow .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)))).eval envK =
              some ((signedBits .w64 rsV * (((cid.x + k * L.nctaid.x) * 128 : Nat) : ℤ)) % 2 ^ 64) := by
            have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7)).eval envK =
                some (((cid.x + k * L.nctaid.x) * 128 : Nat) : ℤ) := by
              change (SymTerm.eval envK nb).bind (fun a => (SymTerm.eval envK (.const 7)).bind
                (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
              rw [hnb_v]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
            have hcv : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7))).eval envK =
                some (((cid.x + k * L.nctaid.x) * 128 : Nat) : ℤ) := by
              change (SymTerm.eval envK _).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
              rw [hsh]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
            change (SymTerm.eval envK (.var (.param pRow .w64))).bind (fun a => (SymTerm.eval envK _).bind
              (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
            rw [hcv, show SymTerm.eval envK (.var (.param pRow .w64)) = some rsV from hK_p hrsV]
            simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned_w64_eq_signedBits hrb.1 hrb.2]
            rw [toSigned_w64_of_bounds (by omega) (by omega)]
          have h2 : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) col).eval envK =
              some (((tidVal % 8) * 8 : Nat) : ℤ) := by
            change (SymTerm.eval envK col).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
            rw [hcol_v]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
          let tSel : SymTerm := SymTerm.app3 .selp
              (.app2 (.setp .eq { basic := .s, width := .w32 })
                (.app3 .selp
                  (.app2 (.pbin .or)
                    (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 232 .w64)) (.const 0))
                    (.app2 (.setp .eq { basic := .s, width := .w16 })
                      (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 442 .w8))) (.const 0)))
                  (.const 4294967295) alt1)
                (.const 4294967295))
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pBatch .w64))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pRow .w64)) (.const 0))) alt2
          have h3 : tSel.eval envK =
              some ((signedBits .w64 bsV * (cid.y : ℤ)) % 2 ^ 64) := by
            dsimp only [tSel]
            have hp232K := hK_p hp232; have hp442K := hK_p hp442
            have hcond_sel : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 })
                (.app3 .selp
                  (.app2 (.pbin .or)
                    (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 232 .w64)) (.const 0))
                    (.app2 (.setp .eq { basic := .s, width := .w16 })
                      (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 442 .w8))) (.const 0)))
                  (.const 4294967295) alt1)
                (.const 4294967295)).eval envK = some 1 := by
              simp [SymTerm.eval, hp232K, hp442K, Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, toSigned, Width.bits]
            change (SymTerm.eval envK _).bind (fun c => if c = 1 then SymTerm.eval envK _ else SymTerm.eval envK alt2) = _
            rw [hcond_sel]; simp only [Option.bind_some, ↓reduceIte]
            have hbsK := hK_p hbsV; have hrsK := hK_p hrsV
            have hcyK : envK (.sreg .ctaidY) = some (cid.y : ℤ) := hK_sr hcy_env
            have hcy31 : (cid.y : ℤ) < 2 ^ 31 := by have := F₀.hB_lt; rw [F₀.hgy] at hcy_lt; omega
            have hcy_m32 : (cid.y : ℤ) % 2 ^ 32 = (cid.y : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
            have hcy_m64 : (cid.y : ℤ) % 2 ^ 64 = (cid.y : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
            simp only [SymTerm.eval, hbsK, hrsK, hcyK, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
              Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            rw [hcy_m32, toSigned_w32_of_bounds (by omega) hcy31, Int.emod_emod, hcy_m64,
                toSigned_w64_of_bounds (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                toSigned_w64_eq_signedBits hsb.1 hsb.2,
                toSigned_w64_eq_signedBits hrb.1 hrb.2,
                show toSigned .w64 0 = 0 by decide, mul_zero, Int.zero_emod]
            rw [add_toSigned_w64_mod _ 0 (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by decide) (by decide),
                add_zero, Int.emod_emod]
          have h4 : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pHead .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))).eval envK =
              some ((signedBits .w64 hsV * (cid.z : ℤ)) % 2 ^ 64) := by
            have hhsK := hK_p hhsV; have hczK : envK (.sreg .ctaidZ) = some (cid.z : ℤ) := hK_sr hcz_env
            have hcz31 : (cid.z : ℤ) < 2 ^ 31 := by have := F₀.hH_lt; rw [F₀.hgz] at hcz_lt; omega
            have hcz_m32 : (cid.z : ℤ) % 2 ^ 32 = (cid.z : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
            have hcz_m64 : (cid.z : ℤ) % 2 ^ 64 = (cid.z : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
            simp only [SymTerm.eval, hhsK, hczK, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
              Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            rw [hcz_m32, toSigned_w32_of_bounds (by omega) hcz31, Int.emod_emod, hcz_m64,
                toSigned_w64_of_bounds (show 0 ≤ (cid.z : ℤ) by omega) (by omega),
                toSigned_w64_eq_signedBits hhb.1 hhb.2]
          have h5 : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pRow .w64)) rowT).eval envK =
              some ((signedBits .w64 rsV * ((tidVal / 8 + rOff : Nat) : ℤ)) % 2 ^ 64) := by
            change (SymTerm.eval envK (.var (.param pRow .w64))).bind (fun a => (SymTerm.eval envK rowT).bind
              (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
            rw [hrow_v, show SymTerm.eval envK (.var (.param pRow .w64)) = some rsV from hK_p hrsV]
            simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned_w64_eq_signedBits hrb.1 hrb.2]
            rw [toSigned_w64_of_bounds (by omega) (by omega)]
          -- Combine all 5 terms mod 2^64
          have hbK := hK_p hbV
          have hsum : (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pRow .w64))
                      (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.shl { basic := .b, width := .w32 }) nb (.const 7))))
                    (.app1 (.cvt true .w32 true .w64 .w64) col))
                  tSel)
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pHead .w64))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param pRow .w64)) rowT)).eval envK =
              some (((cid.y : ℤ) * signedBits .w64 bsV +
                (((cid.x + k * L.nctaid.x) * 128 + (tidVal / 8 + rOff) : Nat) : ℤ) * signedBits .w64 rsV +
                (cid.z : ℤ) * signedBits .w64 hsV +
                (((tidVal % 8) * 8 : Nat) : ℤ)) % 2 ^ 64) := by
            change (((((SymTerm.eval envK _).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
              (SymTerm.eval envK tSel).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
              (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
              (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
            rw [h1, h2, h3, h4, h5]
            simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
            rw [emod_sum5]; congr 1; push_cast; ring
          change (SymTerm.eval envK (.var (.param pBase .w64))).bind (fun b0 =>
            ((SymTerm.eval envK _).bind fun s0 =>
              (SymTerm.eval envK (.const 1)).bind (Fn2.eval (.shl { basic := .b, width := .w64 }) s0)).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) b0)) = _
          rw [show SymTerm.eval envK (.var (.param pBase .w64)) = some bV from hbK, hsum]
          simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
            Option.map_some, Option.some.injEq, ↓reduceIte,
            show min (1 : ℤ).toNat 64 = 1 by decide, show (2 : ℤ) ^ 1 = 2 by decide]
          rw [add_toSigned_w64_mod _ _ hbb.1 hbb.2 (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
          exact emod_add_mul2 _ _ _
        · cases ht
      -- Dispatch dK/dV and cOff ∈ {0, 64}
      let jRow : Nat := (cid.x + k * L.nctaid.x) * 128 + (tidVal / 8 + rOff)
      have hj_lt₀ : jRow < sz₀.seqlen_k ⟨cid.y, hB_pos⟩ := by
        have ⟨heq, _⟩ := F₀.hseq_k ⟨cid.y, hB_pos⟩; omega
      have hfinish_dk_dv : ∀ (isDV : Bool) (cOff : Nat) (hcOff : cOff = 0 ∨ cOff = 64),
          addr.eval envK = some (((if isDV then paramInt L 496 .w64 else paramInt L 488 .w64) +
            ((cid.y : ℤ) * signedBits .w64 (if isDV then paramInt L 568 .w64 else paramInt L 560 .w64) +
             (jRow : ℤ) * signedBits .w64 (if isDV then paramInt L 592 .w64 else paramInt L 584 .w64) +
             (cid.z : ℤ) * signedBits .w64 (if isDV then paramInt L 616 .w64 else paramInt L 608 .w64) +
             (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2) % 2 ^ 64) →
          Width.w64.bytes ≤ 8 ∧ ∃ pZ, addr.eval envK = some pZ ∧
            ∀ j < 2, AllowedWrite L M₀ (pZ.toNat + j * Width.w64.bytes) .w64 := by
        intro isDV cOff hcOff haddr_ev
        refine ⟨by decide, _, haddr_ev, fun j hj => Or.inr ⟨rfl, fun sz' s' i' hpre' k4 hk4 => ?_⟩⟩
        have F' := extract_pre_facts hC hcu0 (hpre_all sz' s' i' hpre').2.2.2.2 hpre'
        have hvm' := (hpre_all sz' s' i' hpre').1
        have hB_eq : sz'.B = sz₀.B := by
          have h1 := F'.hB_eq; rw [F₀.hB_eq] at h1; omega
        have hH_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by
          have h1 := F'.hH_eq; rw [F₀.hH_eq] at h1; omega
        have hLk_eq : sz'.Lk = sz₀.Lk := by
          have h1 := F'.hlk_eq; rw [F₀.hlk_eq] at h1; omega
        have hb' : cid.y < sz'.B := by omega
        have hh' : cid.z < sz'.Hk * sz'.G := by omega
        have hj' : jRow < sz'.seqlen_k ⟨cid.y, hb'⟩ := by
          have ⟨heq, _⟩ := F'.hseq_k ⟨cid.y, hb'⟩; omega
        have hd_lt : (tidVal % 8) * 8 + cOff + (j * 4 + k4) < 128 :=
          dk_dv_col_lt tidVal cOff j k4 hcOff hj hk4
        cases isDV with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hoc0 := outputCell_dk (M₀ := M₀) F' hb' hj' hh' (show (tidVal % 8) * 8 + cOff < 128 by rcases hcOff with rfl | rfl <;> omega)
          have hoc := outputCell_dk (M₀ := M₀) F' hb' hj' hh' hd_lt
          have hm0 := outputCell_inMem hvm' hoc0
          have hmod : (paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hm0
            exact Int.emod_eq_of_lt hm0.1 (by omega)
          rw [hmod]
          have hnat : ((paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2).toNat : ℤ) =
              paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2 := Int.toNat_of_nonneg hm0.1
          have heq_addr : (((paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2).toNat + j * Width.w64.bytes + 2 * k4 : Nat) : ℤ) =
              paramInt L 488 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 584 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) +
               (((tidVal % 8) * 8 + cOff + (j * 4 + k4) : Nat) : ℤ)) * 2 := by
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw64, Nat.cast_add, Nat.cast_add, hnat]; push_cast; ring
          rw [heq_addr]; exact hoc
        | true =>
          simp only [↓reduceIte]
          have hoc0 := outputCell_dv (M₀ := M₀) F' hb' hj' hh' (show (tidVal % 8) * 8 + cOff < 128 by rcases hcOff with rfl | rfl <;> omega)
          have hoc := outputCell_dv (M₀ := M₀) F' hb' hj' hh' hd_lt
          have hm0 := outputCell_inMem hvm' hoc0
          have hmod : (paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hm0
            exact Int.emod_eq_of_lt hm0.1 (by omega)
          rw [hmod]
          have hnat : ((paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2).toNat : ℤ) =
              paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2 := Int.toNat_of_nonneg hm0.1
          have heq_addr : (((paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff : Nat) : ℤ)) * 2).toNat + j * Width.w64.bytes + 2 * k4 : Nat) : ℤ) =
              paramInt L 496 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) +
               (jRow : ℤ) * signedBits .w64 (paramInt L 592 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) +
               (((tidVal % 8) * 8 + cOff + (j * 4 + k4) : Nat) : ℤ)) * 2 := by
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw64, Nat.cast_add, Nat.cast_add, hnat]; push_cast; ring
          rw [heq_addr]; exact hoc
      unfold isDkOrDvAddr at hop_ok
      dsimp only at hop_ok
      by_cases hbase : (isDkDvBaseAddr 488 560 584 608 rOff addr || isDkDvBaseAddr 496 568 592 616 rOff addr) = true
      · simp only [Bool.or_eq_true] at hbase
        rcases hbase with hdk | hdv
        · exact hfinish_dk_dv false 0 (Or.inl rfl)
            (heval_base hdk _ _ _ _ hp488 hp560 hp584 hp608 F₀.hbnd_488 F₀.hbnd_560 F₀.hbnd_584 F₀.hbnd_608)
        · exact hfinish_dk_dv true 0 (Or.inl rfl)
            (heval_base hdv _ _ _ _ hp496 hp568 hp592 hp616 F₀.hbnd_496 F₀.hbnd_568 F₀.hbnd_592 F₀.hbnd_616)
      · simp only [hbase, ↓reduceIte] at hop_ok
        cases addr with
        | app2 f t c128 =>
          cases f with
          | ibin op ity =>
            cases op <;> try (simp at hop_ok)
            cases ity with
            | mk bs wd =>
              cases bs <;> try (simp at hop_ok)
              cases wd <;> try (simp at hop_ok)
              cases c128 with
              | const z =>
                by_cases hz : z = 128
                · subst hz
                  simp only [Bool.or_eq_true] at hop_ok
                  rcases hop_ok with hdk | hdv
                  · have htv := heval_base hdk _ _ _ _ hp488 hp560 hp584 hp608 F₀.hbnd_488 F₀.hbnd_560 F₀.hbnd_584 F₀.hbnd_608
                    refine hfinish_dk_dv false 64 (Or.inr rfl) ?_
                    change (SymTerm.eval envK t).bind (fun a => (SymTerm.eval envK (.const 128)).bind
                      (Fn2.eval (.ibin .add { basic := .b, width := .w64 }) a)) = _
                    rw [htv]; simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
                    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; dsimp only [jRow]; push_cast; ring
                  · have htv := heval_base hdv _ _ _ _ hp496 hp568 hp592 hp616 F₀.hbnd_496 F₀.hbnd_568 F₀.hbnd_592 F₀.hbnd_616
                    refine hfinish_dk_dv true 64 (Or.inr rfl) ?_
                    change (SymTerm.eval envK t).bind (fun a => (SymTerm.eval envK (.const 128)).bind
                      (Fn2.eval (.ibin .add { basic := .b, width := .w64 }) a)) = _
                    rw [htv]; simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
                    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; dsimp only [jRow]; push_cast; ring
                · simp [hz] at hop_ok
              | _ => simp at hop_ok
          | _ => simp at hop_ok
        | _ => simp at hop_ok
  · cases hop_ok

set_option maxHeartbeats 4000000 in
private theorem valid_l860
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (F₀ : ConcretePreFacts L sz₀)
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hH32₀ : (8192 : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) < 2 ^ 31)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ ∧
      (8192 : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 ∧
      (paramInt L 632 .w8 ≠ 0 →
        paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * 128) ∧
      -- Host invariants from `mha_bwd` (`flash_api.cpp:855, :868, :928, :954–955, :959, :992`,
      -- `flash_bwd_launch_template.h:77–80`, `flash.h:146`):
      0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 ∧
      paramInt L 632 .w8 ≤ 1 ∧ (paramInt L 632 .w8 ≠ 0 → L.nctaid.x ≤ 132) ∧
      (paramInt L 224 .w64 = 0 → paramInt L 232 .w64 = 0))
    {cid : Dim3} {tidVal : Nat}
    (htid_lt : tidVal < 256)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (hB_pos : cid.y < sz₀.B) (hH_pos : cid.z < sz₀.Hk * sz₀.G)
    (hcx_lt32 : cid.x < 2 ^ 32)
    {env envK : Var → Option ℤ}
    (hK_agree : ∀ v, v ≠ .iter 0 → envK v = env v)
    (htx_env : env (.sreg .tidX) = some (tidVal : ℤ))
    (hcx_env : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy_env : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz_env : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp96 : env (.param 96 .w32) = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp196 : env (.param 196 .w32) = some (paramInt L 196 .w32))
    (hp204 : env (.param 204 .w32) = some 128)
    (hp224 : env (.param 224 .w64) = some 0)
    (hp504 : env (.param 504 .w64) = some (paramInt L 504 .w64))
    (hp632 : env (.param 632 .w8) = some (paramInt L 632 .w8))
    (hp640 : env (.param 640 .w64) = some (paramInt L 640 .w64))
    {Lcta : Launch 𝕜} {sl : SymLoopVCExt} (hsc860 : checkL860 sl = true) :
    sl.Valid envK Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  have hK_p : ∀ {off w z}, env (.param off w) = some z → envK (.param off w) = some z :=
    fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
  have hK_sr : ∀ {sr z}, env (.sreg sr) = some z → envK (.sreg sr) = some z :=
    fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
  have hlq_cap : paramInt L 180 .w32 ≤ 131072 := by
    have ⟨heq, hle⟩ := F₀.hseq_q ⟨cid.y, hB_pos⟩; omega
  unfold checkL860 at hsc860
  split at hsc860
  · next pc860Tail sEntry mInv dqInv sBody mCond sOps =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hsc860
    obtain ⟨⟨⟨⟨⟨⟨⟨hmInv, hdqInv⟩, hmCond⟩, hEnt7007⟩, hEnt517⟩, hBod7007⟩, hBod517⟩, hsOps⟩ := hsc860
    unfold SymLoopVCExt.Valid
    intro hpc860
    have hgd_lq := hpc860 _ List.mem_cons_self
    have hlq_ge1 : 1 ≤ paramInt L 180 .w32 := by
      by_contra hlt
      have hsp : (SymTerm.app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 1)).eval envK = some 1 := by
        have hp180K := hK_p hp180
        simp [SymTerm.eval, hp180K, Fn2.eval, Cmp.eval, toSigned, Width.bits]
        split_ifs <;> have := F₀.hlq_pos <;> omega
      apply hgd_lq
      change (SymTerm.eval envK _).bind (Fn1.evalIn envK .pnot) = some 0
      rw [hsp]; rfl
    let nMBlocks : Nat := ((paramInt L 180 .w32 + 63) / 64).toNat
    have hnM_eq : (nMBlocks : ℤ) = (paramInt L 180 .w32 + 63) / 64 :=
      Int.toNat_of_nonneg (by omega)
    have hnM_pos : 0 < nMBlocks := by omega
    have hnM_le_rnd : (nMBlocks : ℤ) * 64 ≤ paramInt L 196 .w32 := by
      rw [F₀.hrnd_eq, hnM_eq]; omega
    let detOff : ℤ := if paramInt L 632 .w8 = 0 then 0 else paramInt L 640 .w64 * (cid.x : ℤ)
    let H0 : Nat := sz₀.Hk * sz₀.G
    let S0 : ℤ := 128 * (H0 : ℤ)
    let dqEntryIdx : ℤ :=
      detOff + ((cid.y : ℤ) * paramInt L 196 .w32 + (nMBlocks : ℤ) * 64 + ((tidVal / 32 : Nat) : ℤ)) * S0 +
      (cid.z : ℤ) * 128 + ((tidVal % 32 : Nat) : ℤ)
    -- Helper: evaluate `dqEntryTerm` in any env extending `envK`
    have hev_dqEntry : ∀ (e' : Var → Option ℤ),
        (∀ v, v ≠ .iter 1 → e' v = envK v) →
        ∀ u, isDqEntryTerm u = true →
        u.eval e' = some ((paramInt L 504 .w64 + dqEntryIdx * 4) % 2 ^ 64) := by
      intro e' he' u hu
      unfold isDqEntryTerm at hu; split at hu
      · next s =>
        have heP : ∀ {off w z}, env (.param off w) = some z → e' (.param off w) = some z :=
          fun h => by rw [he' _ (by intro hc; cases hc)]; exact hK_p h
        have heSR : ∀ {sr z}, env (.sreg sr) = some z → e' (.sreg sr) = some z :=
          fun h => by rw [he' _ (by intro hc; cases hc)]; exact hK_sr h
        have hs_ev := eval_isS32 (heP hp204) (heP hp96) (by omega) hu
        have h504 := heP hp504; have h196 := heP hp196; have h180 := heP hp180
        have h204 := heP hp204; have h632 := heP hp632; have h640 := heP hp640
        have htx : e' (.sreg .tidX) = some (tidVal : ℤ) := by
          rw [he' _ (by intro hc; cases hc)]; exact hK_sr htx_env
        have hcx : e' (.sreg .ctaidX) = some (cid.x : ℤ) := by
          rw [he' _ (by intro hc; cases hc)]; exact hK_sr hcx_env
        have hcy : e' (.sreg .ctaidY) = some (cid.y : ℤ) := by
          rw [he' _ (by intro hc; cases hc)]; exact hK_sr hcy_env
        have hcz : e' (.sreg .ctaidZ) = some (cid.z : ℤ) := by
          rw [he' _ (by intro hc; cases hc)]; exact hK_sr hcz_env
        have hdet_ev : (SymTerm.app3 .selp
            (.app2 (.setp .eq { basic := .s, width := .w16 })
              (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 632 .w8))) (.const 0))
            (.const 0)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 640 .w64))
              (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))))).eval e' =
            some (detOff % 2 ^ 64) := by
          dsimp only [detOff]
          by_cases hd0 : paramInt L 632 .w8 = 0
          · simp [hd0, SymTerm.eval, h632, Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, toSigned, Width.bits]
          · have hd1 : paramInt L 632 .w8 = 1 := by have := F₀.hdet_b; omega
            simp only [hd0, ↓reduceIte, SymTerm.eval, h632, h640, hcx, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Width.bits,
              Option.map_some, Option.some.injEq, reduceCtorEq, Bool.false_eq_true, false_and, hd1]
            rw [show (1 : ℤ) % 2 ^ 8 % 2 ^ 16 % 2 ^ 16 = 1 by decide,
                show toSigned .w16 1 = 1 by decide,
                show toSigned .w16 0 = 0 by decide,
                show (cid.x : ℤ) % 2 ^ 32 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega),
                show (cid.x : ℤ) % 2 ^ 64 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega),
                show (cid.x : ℤ) % 2 ^ 64 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega)]
            simp only [show ¬((1 : ℤ) = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
              show ¬((0 : ℤ) = 1) by decide, Option.some.injEq]
            exact mul_toSigned_w64_mod _ _
        have hnM_sh : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.shl { basic := .b, width := .w32 })
              (.app2 (.shr { basic := .u, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                (.const 6))
              (.const 6))
            (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5))).eval e' =
            some ((nMBlocks : ℤ) * 64 + ((tidVal / 32 : Nat) : ℤ)) := by
          simp [SymTerm.eval, h180, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
          split_ifs <;> omega
        have hrow_tot : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (.app1 (.cvt true .w32 true .w64 .w64) s)
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))
                (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32))))
              (.app1 (.cvt true .w32 true .w64 .w64)
                (.app2 (.ibin .add { basic := .s, width := .w32 })
                  (.app2 (.shl { basic := .b, width := .w32 })
                    (.app2 (.shr { basic := .u, width := .w32 })
                      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                      (.const 6))
                    (.const 6))
                  (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5)))))).eval e' =
            some ((S0 * ((cid.y : ℤ) * paramInt L 196 .w32 + (nMBlocks : ℤ) * 64 + ((tidVal / 32 : Nat) : ℤ))) % 2 ^ 64) := by
          change (SymTerm.eval e' (.app1 (.cvt true .w32 true .w64 .w64) s)).bind (fun a =>
            ((SymTerm.eval e' _).bind fun x => (SymTerm.eval e' _).bind
              (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) x)).bind
            (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
          have hcs : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) s).eval e' = some S0 := by
            change (SymTerm.eval e' s).bind (Fn1.evalIn e' (.cvt true .w32 true .w64 .w64)) = _
            rw [hs_ev]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits, S0, H0]; split_ifs <;> omega
          have hcr : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .add { basic := .s, width := .w32 })
                (.app2 (.shl { basic := .b, width := .w32 })
                  (.app2 (.shr { basic := .u, width := .w32 })
                    (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                    (.const 6))
                  (.const 6))
                (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5)))).eval e' =
              some ((nMBlocks : ℤ) * 64 + ((tidVal / 32 : Nat) : ℤ)) := by
            change (SymTerm.eval e' _).bind (Fn1.evalIn e' (.cvt true .w32 true .w64 .w64)) = _
            rw [hnM_sh]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
          have hbm : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))
              (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32)))).eval e' =
              some (((cid.y : ℤ) * paramInt L 196 .w32) % 2 ^ 64) := by
            have hcy31 : (cid.y : ℤ) < 2 ^ 31 := by have := F₀.hB_lt; rw [F₀.hgy] at hcy_lt; omega
            have hrnd0 : 0 ≤ paramInt L 196 .w32 := by rw [F₀.hrnd_eq]; omega
            have hrnd31 : paramInt L 196 .w32 < 2 ^ 31 := F₀.hrnd_lt
            simp only [SymTerm.eval, hcy, h196, Option.bind_eq_bind, Option.bind_some,
              Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
              Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
            rw [Int.emod_eq_of_lt (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                toSigned_w32_of_bounds (show 0 ≤ (cid.y : ℤ) by omega) hcy31,
                Int.emod_emod,
                Int.emod_eq_of_lt (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                toSigned_w64_of_bounds (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                Int.emod_eq_of_lt hrnd0 (by omega),
                toSigned_w32_of_bounds hrnd0 hrnd31,
                Int.emod_emod,
                Int.emod_eq_of_lt hrnd0 (by omega),
                toSigned_w64_of_bounds hrnd0 (by omega)]
          rw [hcs, hbm, hcr]
          simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
          rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
          rw [mul_toSigned_w64_mod, emod_mul_add_left]
          congr 1; ring
        have hhead_ev : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.sreg .ctaidZ)))).eval e' =
            some (128 * (cid.z : ℤ)) := by
          have hcz31 : 128 * (cid.z : ℤ) < 2 ^ 31 := by rw [F₀.hgz] at hcz_lt; omega
          simp [SymTerm.eval, h204, hcz, Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
          split_ifs <;> omega
        have hcol_ev : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.sreg .tidX)) (.const 31))).eval e' =
            some ((tidVal % 32 : Nat) : ℤ) := by
          have hmod32 := tid_bits_and_31 tidVal htid_lt
          simp [SymTerm.eval, htx, Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, hmod32]
          split_ifs <;> omega
        -- Assemble all 4 inner summands + shl 2 + base 504
        change (SymTerm.eval e' (.var (.param 504 .w64))).bind (fun b0 =>
          ((((((SymTerm.eval e' _).bind fun a => (SymTerm.eval e' _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
            (SymTerm.eval e' _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
            (SymTerm.eval e' _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun s0 =>
            (SymTerm.eval e' (.const 2)).bind (Fn2.eval (.shl { basic := .b, width := .w64 }) s0))).bind
          (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) b0)) = _
        rw [show SymTerm.eval e' (.var (.param 504 .w64)) = some (paramInt L 504 .w64) from h504]
        rw [hrow_tot, hhead_ev, hcol_ev, hdet_ev]
        simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
          Option.map_some, Option.some.injEq, ↓reduceIte,
          show min (2 : ℤ).toNat 64 = 2 by decide, show (2 : ℤ) ^ 2 = 4 by decide]
        rw [add_toSigned_w64_mod (S0 * ((cid.y : ℤ) * paramInt L 196 .w32 + (nMBlocks : ℤ) * 64 + ((tidVal / 32 : Nat) : ℤ)) % 2 ^ 64)
              (128 * (cid.z : ℤ)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by have := F₀.hH_lt; rw [F₀.hgz] at hcz_lt; omega)]
        rw [add_toSigned_w64_mod _ ((tidVal % 32 : Nat) : ℤ) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
        rw [add_toSigned_w64_mod _ (detOff % 2 ^ 64) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
        rw [add_toSigned_w64_mod (paramInt L 504 .w64) _ F₀.hbnd_504.1 F₀.hbnd_504.2 (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
        rw [emod_entry_4]
        congr 1; dsimp only [dqEntryIdx]; ring
      · cases hu
    have hev_dqPtr : ∀ (j1 : Nat) (e' : Var → Option ℤ),
        (∀ v, v ≠ .iter 1 → e' v = envK v) → e' (.iter 1) = some (j1 : ℤ) →
        ∀ u, isDqPtrTerm u = true →
        u.eval e' = some ((paramInt L 504 .w64 + (dqEntryIdx - (j1 : ℤ) * 64 * S0) * 4) % 2 ^ 64) := by
      intro j1 e' he' hj1 u hu
      unfold isDqPtrTerm at hu; split at hu
      · next eT stT =>
        simp only [Bool.and_eq_true] at hu
        have he_ev := hev_dqEntry e' he' eT hu.1
        have hst_ev := eval_isDqStep64 (env := e')
          (by rw [he' _ (by intro hc; cases hc)]; exact hK_p hp204)
          (by rw [he' _ (by intro hc; cases hc)]; exact hK_p hp96)
          hH32₀ hu.2
        change (SymTerm.eval e' eT).bind (fun a =>
          ((SymTerm.eval e' (.var (.iter 1))).bind fun i1 => (SymTerm.eval e' stT).bind
            (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) i1)).bind
          (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
        rw [he_ev, show SymTerm.eval e' (.var (.iter 1)) = some (j1 : ℤ) from hj1, hst_ev]
        simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
        rw [mul_toSigned_w64_mod]
        rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
        have hmul_m : ((j1 : ℤ) * ((-(64 * (128 * (H0 : ℤ)) * 4)) % 2 ^ 64)) % 2 ^ 64 =
            ((j1 : ℤ) * (-(64 * (128 * (H0 : ℤ)) * 4))) % 2 ^ 64 := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        rw [hmul_m, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
        congr 1; dsimp only [S0, H0]; ring
      · cases hu
    have hev_mBlock : ∀ (j1 : Nat) (e' : Var → Option ℤ),
        (∀ v, v ≠ .iter 1 → e' v = envK v) → e' (.iter 1) = some (j1 : ℤ) →
        j1 < nMBlocks →
        ∀ u, isMBlockTerm u = true →
        u.eval e' = some ((nMBlocks - 1 - j1 : Nat) : ℤ) := by
      intro j1 e' he' hj1 hjlt u hu
      unfold isMBlockTerm at hu; split at hu
      · next mI =>
        unfold isMBlockInit at hu; split at hu
        · have h180 : e' (.param 180 .w32) = some (paramInt L 180 .w32) := by
            rw [he' _ (by intro hc; cases hc)]; exact hK_p hp180
          simp [SymTerm.eval, h180, hj1, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
          split_ifs <;> omega
        · cases hu
      · cases hu
    -- Subloop 860 invariant: `k1 < nMBlocks`
    let Inv860 : Nat → Prop := fun k1 => k1 < nMBlocks
    refine ⟨Inv860, hnM_pos, ?_, ?_⟩
    · -- Entry conditions for r7007 and rd517
      intro τ idx tInv hlk z hz
      dsimp only [List.lookup] at hlk
      by_cases h1 : ((tyCode τ, idx) == (3, 7007)) = true
      · rw [h1] at hlk; dsimp only at hlk
        simp only [beq_iff_eq] at h1
        injection hlk with htInv; subst htInv
        have hτ : τ = .bits .w32 ∧ idx = 7007 := by
          cases τ with
          | pred => simp [tyCode] at h1
          | bits w => cases w <;> simp [tyCode] at h1; exact ⟨rfl, h1⟩
        obtain ⟨rfl, rfl⟩ := hτ
        have hm0 := hev_mBlock 0 (updEnv envK (.iter 1) (some 0))
          (fun v hv => by simp [updEnv, hv]) (by simp [updEnv]) hnM_pos mInv hmInv
        rw [hm0, Option.some.injEq] at hz; subst hz
        unfold isL860EntryR7007 at hEnt7007; split at hEnt7007
        · next cd heq_er =>
          rw [heq_er]
          have hcd_ev := eval_ceilDiv64 (hK_p hp180) F₀.hlq_pos hlq_cap hEnt7007
          change (SymTerm.eval envK cd).bind (fun a => (SymTerm.eval envK (.const 4294967295)).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
          rw [hcd_ev]
          simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
          split_ifs <;> omega
        · cases hEnt7007
      · have h1f : ((tyCode τ, idx) == (3, 7007)) = false := by
          cases hb : ((tyCode τ, idx) == (3, 7007)) <;> simp_all
        rw [h1f] at hlk; dsimp only at hlk
        by_cases h2 : ((tyCode τ, idx) == (4, 517)) = true
        · rw [h2] at hlk; dsimp only at hlk
          simp only [beq_iff_eq] at h2
          injection hlk with htInv; subst htInv
          have hτ : τ = .bits .w64 ∧ idx = 517 := by
            cases τ with
            | pred => simp [tyCode] at h2
            | bits w => cases w <;> simp [tyCode] at h2; exact ⟨rfl, h2⟩
          obtain ⟨rfl, rfl⟩ := hτ
          have hdq0 := hev_dqPtr 0 (updEnv envK (.iter 1) (some 0))
            (fun v hv => by simp [updEnv, hv]) (by simp [updEnv]) dqInv hdqInv
          rw [hdq0, Option.some.injEq] at hz; subst hz
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          -- Evaluate `sEntry.get .w64 517` = `(paramInt L 504 .w64 + dqEntryIdx * 4) % 2^64`
          unfold isL860EntryRd517 at hEnt517; split at hEnt517
          · next s1 alt3 s2 td32 tm32 heq_er =>
            rw [heq_er]
            simp only [Bool.and_eq_true] at hEnt517
            obtain ⟨⟨⟨hs1, hs2⟩, htd32⟩, htm32⟩ := hEnt517
            have hs1_ev := eval_isS32 (hK_p hp204) (hK_p hp96) (by omega) hs1
            have hs2_ev := eval_isS32 (hK_p hp204) (hK_p hp96) (by omega) hs2
            have htd_ev := eval_tid_div32 (hK_sr htx_env) htid_lt htd32
            have htm_ev := eval_tid_mod32 (hK_sr htx_env) htid_lt htm32
            have h504K := hK_p hp504; have h204K := hK_p hp204; have h96K := hK_p hp96
            have h224K := hK_p hp224; have h180K := hK_p hp180; have h196K := hK_p hp196
            have h632K := hK_p hp632; have h640K := hK_p hp640
            have hcxK : envK (.sreg .ctaidX) = some (cid.x : ℤ) := hK_sr hcx_env
            have hcyK : envK (.sreg .ctaidY) = some (cid.y : ℤ) := hK_sr hcy_env
            have hczK : envK (.sreg .ctaidZ) = some (cid.z : ℤ) := hK_sr hcz_env
            have hm_s1 : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
                (.app2 (.shl { basic := .b, width := .w32 }) s1 (.const 6))).eval envK = some (64 * S0) := by
              have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) s1 (.const 6)).eval envK = some (64 * S0) := by
                change (SymTerm.eval envK s1).bind (fun a => (SymTerm.eval envK (.const 6)).bind
                  (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
                rw [hs1_ev]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, S0, H0]; omega
              change (SymTerm.eval envK _).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
              rw [hsh]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits, S0, H0]; split_ifs <;> omega
            have hm_hd : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.sreg .ctaidZ)))).eval envK =
                some (128 * (cid.z : ℤ)) := by
              have hcz31 : 128 * (cid.z : ℤ) < 2 ^ 31 := by rw [F₀.hgz] at hcz_lt; omega
              simp [SymTerm.eval, h204K, hczK, Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
              split_ifs <;> omega
            have hm_mwS : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32))).eval envK =
                some S0 := by
              simp [SymTerm.eval, h204K, h96K, Fn2.eval, ITy.read, Width.bits, Width.dbl, toSigned, S0, H0]
              split_ifs <;> omega
            have hm_blk : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.app2 (.mulWide { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32)))
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 224 .w64)) (.const 0)) (.const 0) alt3)
                  (.app1 (.cvt true .w32 true .w64 .w64)
                    (.app2 (.ibin .add { basic := .s, width := .w32 })
                      (.app2 (.ibin .and { basic := .b, width := .w32 })
                        (.app2 (.ibin .add { basic := .s, width := .w32 })
                          (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                          (.app2 (.shr { basic := .u, width := .w32 })
                            (.app2 (.shr { basic := .s, width := .w32 })
                              (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                              (.const 31))
                            (.const 26)))
                        (.const 4294967232))
                      (.const 4294967232))))).eval envK =
                some ((S0 * (((nMBlocks : ℤ) - 1) * 64)) % 2 ^ 64) := by
              have hsel0 : (SymTerm.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 224 .w64)) (.const 0)) (.const 0) alt3).eval envK = some 0 := by
                simp [SymTerm.eval, h224K, Fn2.eval, Cmp.eval, toSigned, Width.bits]
              have hand64 : ((bitsOf .w32 (paramInt L 180 .w32 + 63) &&& bitsOf .w32 4294967232 : Nat) : ℤ) = (nMBlocks : ℤ) * 64 := by
                have h0 : 0 ≤ paramInt L 180 .w32 + 63 := by omega
                have hlt : paramInt L 180 .w32 + 63 < 2 ^ 32 := by omega
                set v : Nat := (paramInt L 180 .w32 + 63).toNat
                have hv : (v : ℤ) = paramInt L 180 .w32 + 63 := Int.toNat_of_nonneg h0
                have hbv : bitsOf .w32 (paramInt L 180 .w32 + 63) = v := by
                  unfold bitsOf; simp only [Width.bits, Int.emod_eq_of_lt h0 hlt]; rfl
                have hbm : bitsOf .w32 4294967232 = 4294967232 := by decide
                rw [hbv, hbm, bits_and_mask64_nat v (by omega)]
                have : (v / 64 : Nat) = nMBlocks := by omega
                rw [this]; push_cast; omega
              have hcv_blk : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
                  (.app2 (.ibin .add { basic := .s, width := .w32 })
                    (.app2 (.ibin .and { basic := .b, width := .w32 })
                      (.app2 (.ibin .add { basic := .s, width := .w32 })
                        (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                        (.app2 (.shr { basic := .u, width := .w32 })
                          (.app2 (.shr { basic := .s, width := .w32 })
                            (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63))
                            (.const 31))
                          (.const 26)))
                      (.const 4294967232))
                    (.const 4294967232))).eval envK = some (((nMBlocks : ℤ) - 1) * 64) := by
                have hadd63 : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63)).eval envK =
                    some (paramInt L 180 .w32 + 63) := by
                  simp only [SymTerm.eval, h180K, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval,
                    ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                  rw [toSigned_w32_of_bounds (by omega) (by omega), show toSigned .w32 63 = 63 by decide,
                      Int.emod_eq_of_lt (by omega) (by omega)]
                have hsh0 : (SymTerm.app2 (.shr { basic := .u, width := .w32 })
                    (.app2 (.shr { basic := .s, width := .w32 })
                      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 180 .w32)) (.const 63)) (.const 31)) (.const 26)).eval envK = some 0 := by
                  change ((SymTerm.eval envK _).bind fun a => (SymTerm.eval envK (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) a)).bind
                    (fun b => (SymTerm.eval envK (.const 26)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) b)) = _
                  rw [hadd63]
                  simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_some, Fn2.eval, ITy.read, Width.bits,
                    Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte,
                    show min (31 : ℤ).toNat 32 = 31 by decide, show min (26 : ℤ).toNat 32 = 26 by decide]
                  rw [toSigned_w32_of_bounds (by omega) (by omega),
                      Int.ediv_eq_zero_of_lt (by omega) (by omega),
                      show (0 : ℤ) % 2 ^ 32 = 0 by decide]
                change ((((SymTerm.eval envK _).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)).bind
                  fun b => (SymTerm.eval envK (.const 4294967232)).bind (Fn2.eval (.ibin .and { basic := .b, width := .w32 }) b)).bind
                  fun c => (SymTerm.eval envK (.const 4294967232)).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) c)).bind
                  (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
                rw [hadd63, hsh0]
                simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Fn2.eval,
                  IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq,
                  ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                rw [show toSigned .w32 0 = 0 by decide, add_zero,
                    toSigned_w32_of_bounds (z := paramInt L 180 .w32 + 63) (by omega) (by omega),
                    Int.emod_eq_of_lt (a := paramInt L 180 .w32 + 63) (by omega) (by omega), hand64,
                    Int.emod_eq_of_lt (a := (nMBlocks : ℤ) * 64) (by omega) (by omega),
                    toSigned_w32_of_bounds (z := (nMBlocks : ℤ) * 64) (by omega) (by omega),
                    show toSigned .w32 4294967232 = -64 by decide,
                    show (nMBlocks : ℤ) * 64 + -64 = ((nMBlocks : ℤ) - 1) * 64 by ring,
                    Int.emod_eq_of_lt (a := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega),
                    Int.emod_eq_of_lt (a := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega),
                    toSigned_w32_of_bounds (z := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega),
                    Int.emod_emod,
                    Int.emod_eq_of_lt (a := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega)]
              change (SymTerm.eval envK _).bind (fun a =>
                ((SymTerm.eval envK _).bind fun x => (SymTerm.eval envK _).bind
                  (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) x)).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
              rw [hm_mwS, hsel0, hcv_blk]
              simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
              rw [toSigned_w64_of_bounds (z := S0) (by dsimp [S0]; omega) (by dsimp [S0, H0]; omega),
                  show toSigned .w64 0 = 0 by decide,
                  toSigned_w64_of_bounds (z := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega),
                  zero_add,
                  Int.emod_eq_of_lt (a := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega),
                  toSigned_w64_of_bounds (z := ((nMBlocks : ℤ) - 1) * 64) (by omega) (by omega)]
            have hm_bat : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (.app2 (.mulWide { basic := .s, width := .w32 }) (.var (.param 204 .w32)) (.var (.param 96 .w32)))
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32)))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))).eval envK =
                some ((S0 * (paramInt L 196 .w32 * (cid.y : ℤ))) % 2 ^ 64) := by
              change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK _).bind
                (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
              rw [hm_mwS]
              have hcy31 : (cid.y : ℤ) < 2 ^ 31 := by have := F₀.hB_lt; rw [F₀.hgy] at hcy_lt; omega
              have hrnd0 : 0 ≤ paramInt L 196 .w32 := by rw [F₀.hrnd_eq]; omega
              have hbm : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 196 .w32)))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))).eval envK =
                  some ((paramInt L 196 .w32 * (cid.y : ℤ)) % 2 ^ 64) := by
                have hrnd31 : paramInt L 196 .w32 < 2 ^ 31 := F₀.hrnd_lt
                simp only [SymTerm.eval, h196K, hcyK, Option.bind_eq_bind, Option.bind_some,
                  Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                  Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                rw [Int.emod_eq_of_lt hrnd0 (by omega),
                    toSigned_w32_of_bounds hrnd0 hrnd31,
                    Int.emod_emod,
                    Int.emod_eq_of_lt hrnd0 (by omega),
                    toSigned_w64_of_bounds hrnd0 (by omega),
                    Int.emod_eq_of_lt (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                    toSigned_w32_of_bounds (show 0 ≤ (cid.y : ℤ) by omega) hcy31,
                    Int.emod_emod,
                    Int.emod_eq_of_lt (show 0 ≤ (cid.y : ℤ) by omega) (by omega),
                    toSigned_w64_of_bounds (show 0 ≤ (cid.y : ℤ) by omega) (by omega)]
              rw [hbm]
              simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
              rw [mul_toSigned_w64_mod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
            have hm_det : (SymTerm.app3 .selp
                (.app2 (.setp .eq { basic := .s, width := .w16 })
                  (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 632 .w8))) (.const 0))
                (.const 0)
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 640 .w64))
                  (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))))).eval envK =
                some (detOff % 2 ^ 64) := by
              dsimp only [detOff]
              by_cases hd0 : paramInt L 632 .w8 = 0
              · simp [hd0, SymTerm.eval, h632K, Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, toSigned, Width.bits]
              · have hd1 : paramInt L 632 .w8 = 1 := by have := F₀.hdet_b; omega
                simp only [hd0, ↓reduceIte, SymTerm.eval, h632K, h640K, hcxK, Option.bind_eq_bind, Option.bind_some,
                  Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Width.bits,
                  Option.map_some, Option.some.injEq, reduceCtorEq, Bool.false_eq_true, false_and, hd1]
                rw [show (1 : ℤ) % 2 ^ 8 % 2 ^ 16 % 2 ^ 16 = 1 by decide,
                    show toSigned .w16 1 = 1 by decide,
                    show toSigned .w16 0 = 0 by decide,
                    show (cid.x : ℤ) % 2 ^ 32 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega),
                    show (cid.x : ℤ) % 2 ^ 64 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega),
                    show (cid.x : ℤ) % 2 ^ 64 = (cid.x : ℤ) from Int.emod_eq_of_lt (by omega) (by omega)]
                simp only [show ¬((1 : ℤ) = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
                  show ¬((0 : ℤ) = 1) by decide, Option.some.injEq]
                exact mul_toSigned_w64_mod _ _
            have hmad_nn : 0 ≤ S0 * ((tidVal / 32 : Nat) : ℤ) + ((tidVal % 32 : Nat) : ℤ) :=
              Int.add_nonneg (Int.mul_nonneg (by dsimp [S0]; omega) (by omega)) (by omega)
            have hmad_lt31 : S0 * ((tidVal / 32 : Nat) : ℤ) + ((tidVal % 32 : Nat) : ℤ) < 2 ^ 31 := by
              have ht7 : ((tidVal / 32 : Nat) : ℤ) ≤ 7 := by omega
              have hS0_nn : 0 ≤ S0 := by dsimp [S0]; omega
              have hS0_ub : S0 * ((tidVal / 32 : Nat) : ℤ) ≤ S0 * 7 := by nlinarith
              dsimp [S0, H0] at hS0_ub ⊢; omega
            have hm_mad : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
                (.app3 (.madLo { basic := .s, width := .w32 }) s2 td32 tm32)).eval envK =
                some (S0 * ((tidVal / 32 : Nat) : ℤ) + ((tidVal % 32 : Nat) : ℤ)) := by
              have hmd : (SymTerm.app3 (.madLo { basic := .s, width := .w32 }) s2 td32 tm32).eval envK =
                  some (S0 * ((tidVal / 32 : Nat) : ℤ) + ((tidVal % 32 : Nat) : ℤ)) := by
                change (SymTerm.eval envK s2).bind (fun a => (SymTerm.eval envK td32).bind fun b =>
                  (SymTerm.eval envK tm32).bind (Fn3.eval (.madLo { basic := .s, width := .w32 }) a b)) = _
                rw [hs2_ev, htd_ev, htm_ev]
                simp only [Option.bind_eq_bind, Option.bind_some, Fn3.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                have hS0_eq : 128 * ((sz₀.Hk * sz₀.G : Nat) : ℤ) = S0 := rfl
                rw [hS0_eq]
                exact Int.emod_eq_of_lt hmad_nn (by omega)
              change (SymTerm.eval envK _).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
              rw [hmd]
              simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits,
                Option.map_some, Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
              rw [Int.emod_eq_of_lt hmad_nn (by omega),
                  toSigned_w32_of_bounds hmad_nn hmad_lt31,
                  Int.emod_emod, Int.emod_eq_of_lt hmad_nn (by omega)]
            -- Combine all 6 summands + shl 2 + base 504
            change (SymTerm.eval envK (.var (.param 504 .w64))).bind (fun b0 =>
              ((((((((SymTerm.eval envK _).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
                (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
                (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
                (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun a =>
                (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind fun s0 =>
                (SymTerm.eval envK (.const 2)).bind (Fn2.eval (.shl { basic := .b, width := .w64 }) s0))).bind
              (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) b0)) = _
            rw [show SymTerm.eval envK (.var (.param 504 .w64)) = some (paramInt L 504 .w64) from h504K]
            rw [hm_s1, hm_hd, hm_blk, hm_bat, hm_det, hm_mad]
            simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
              Option.map_some, Option.some.injEq, ↓reduceIte,
              show min (2 : ℤ).toNat 64 = 2 by decide, show (2 : ℤ) ^ 2 = 4 by decide]
            rw [add_toSigned_w64_mod _ _ F₀.hbnd_504.1 F₀.hbnd_504.2 (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) hmad_nn (by omega)]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
            rw [add_toSigned_w64_mod _ _ (by dsimp [S0]; omega) (by dsimp [S0, H0]; omega) (by omega) (by rw [F₀.hgz] at hcz_lt; omega)]
            rw [emod_entry_6]; congr 1; dsimp only [dqEntryIdx]; ring
          · cases hEnt517
        · have h2f : ((tyCode τ, idx) == (4, 517)) = false := by
            cases hb : ((tyCode τ, idx) == (4, 517)) <;> simp_all
          rw [h2f] at hlk; cases hlk
    · -- Subloop 860 step for iteration `k1 < nMBlocks`
      intro k1 hk1
      dsimp only [Inv860] at hk1
      let envK1 := updEnv envK (.iter 1) (some (k1 : ℤ))
      have hK1_agree : ∀ v, v ≠ .iter 1 → envK1 v = envK v := fun v hv => by simp [envK1, updEnv, hv]
      have hK1_p : ∀ {off w z}, env (.param off w) = some z → envK1 (.param off w) = some z :=
        fun h => by rw [hK1_agree _ (by intro hc; cases hc)]; exact hK_p h
      have hev_dqBase : ∀ u, isDqBase u = true →
          u.eval envK1 = some ((paramInt L 504 .w64 + (dqEntryIdx - ((k1 + 1 : Nat) : ℤ) * 64 * S0) * 4) % 2 ^ 64) := by
        intro u hu
        unfold isDqBase at hu; split at hu
        · next pT stT =>
          simp only [Bool.and_eq_true] at hu
          have hp_ev := hev_dqPtr k1 envK1 hK1_agree (by simp [envK1, updEnv]) pT hu.1
          have hst_ev := eval_isDqStep64 (hK1_p hp204) (hK1_p hp96) hH32₀ hu.2
          change (SymTerm.eval envK1 pT).bind (fun a => (SymTerm.eval envK1 stT).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
          rw [hp_ev, hst_ev]
          simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
          rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
          rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          congr 1; dsimp only [S0, H0]; push_cast; ring
        · cases hu
      refine ⟨envK1, fun v hv => hK1_agree v (hv 1 List.mem_cons_self), by simp [envK1, updEnv],
        ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
      · -- All 32 `dQ_accum` `atom.global` ops in Subloop 860
        intro op hop_mem
        have hop_ok := hsOps op hop_mem
        unfold checkL860Op at hop_ok
        split at hop_ok
        · next site pc addr =>
          intro _hpc
          -- Extract `(rOff, cOff)` with `rOff ≤ 56`, `cOff ≤ 96` and evaluate `addr`!
          have haddr_rc : ∃ (rOff cOff : Nat), rOff ≤ 56 ∧ cOff ≤ 96 ∧
              addr.eval envK1 = some ((paramInt L 504 .w64 +
                (dqEntryIdx - ((k1 + 1 : Nat) : ℤ) * 64 * S0 + (rOff : ℤ) * S0 + (cOff : ℤ)) * 4) % 2 ^ 64) := by
            unfold checkL860Addr at hop_ok
            rcases hb0 : isDqBase addr with _ | _
            · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hop_ok
              split at hop_ok
              · next b e =>
                simp only [Bool.and_eq_true] at hop_ok
                rcases he_eq : dqElemOff e with _ | ⟨r, c⟩
                · simp [he_eq] at hop_ok
                · simp only [he_eq, Bool.and_eq_true, decide_eq_true_eq] at hop_ok
                  obtain ⟨hb, hr, hc⟩ := hop_ok
                  have hbv := hev_dqBase b hb
                  have hev := eval_dqElemOff (hK1_p hp204) (hK1_p hp96) hH32₀ he_eq hr hc
                  refine ⟨r, c, hr, hc, ?_⟩
                  have hrc_nn : 0 ≤ (r : ℤ) * S0 + (c : ℤ) := by dsimp [S0]; positivity
                  have hrc_lt : (r : ℤ) * S0 + (c : ℤ) < 2 ^ 31 := by
                    have hrZ : (r : ℤ) ≤ 56 := by exact_mod_cast hr
                    have hcZ : (c : ℤ) ≤ 96 := by exact_mod_cast hc
                    have hH0_nn : (0 : ℤ) ≤ ((sz₀.Hk * sz₀.G : Nat) : ℤ) := by positivity
                    have hmul : (r : ℤ) * S0 ≤ 7168 * ((sz₀.Hk * sz₀.G : Nat) : ℤ) := by
                      dsimp [S0, H0]; nlinarith
                    omega
                  have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 }) e (.const 4)).eval envK1 =
                      some (((r : ℤ) * S0 + (c : ℤ)) * 4) := by
                    change (SymTerm.eval envK1 e).bind (fun a => (SymTerm.eval envK1 (.const 4)).bind
                      (Fn2.eval (.mulWide { basic := .s, width := .w32 }) a)) = _
                    rw [hev]; simp only [SymTerm.eval, Option.bind_some, Fn2.eval, ITy.read, Width.bits, Width.dbl, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
                    rw [toSigned_w32_of_bounds hrc_nn hrc_lt, show toSigned .w32 4 = 4 by decide,
                        Int.emod_eq_of_lt (by linarith) (by linarith)]
                  change (SymTerm.eval envK1 b).bind (fun a => (SymTerm.eval envK1 _).bind
                    (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
                  rw [hbv, hmw]
                  simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                  rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by linarith) (by linarith)]
                  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
              · next b kConst _ =>
                rcases hkc : dqConstCol? kConst with _ | c2
                · simp [hkc] at hop_ok
                · simp only [hkc] at hop_ok
                  have hkConst_eq : kConst = .const ((c2 * 4 : Nat) : ℤ) := by
                    unfold dqConstCol? at hkc; split at hkc <;> simp at hkc <;> subst hkc <;> rfl
                  rcases hb1 : isDqBase b with _ | _
                  · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hop_ok
                    split at hop_ok
                    · next b0 e =>
                      simp only [Bool.and_eq_true] at hop_ok
                      rcases he_eq : dqElemOff e with _ | ⟨r, c1⟩
                      · simp [he_eq] at hop_ok
                      · simp only [he_eq, Bool.and_eq_true, decide_eq_true_eq] at hop_ok
                        obtain ⟨hb0', hr, hc12⟩ := hop_ok
                        have hbv := hev_dqBase b0 hb0'
                        have hev := eval_dqElemOff (hK1_p hp204) (hK1_p hp96) hH32₀ he_eq hr (by omega)
                        refine ⟨r, c1 + c2, hr, hc12, ?_⟩
                        have hrc_nn : 0 ≤ (r : ℤ) * S0 + (c1 : ℤ) := by dsimp [S0]; positivity
                        have hrc_lt : (r : ℤ) * S0 + (c1 : ℤ) < 2 ^ 31 := by
                          have hrZ : (r : ℤ) ≤ 56 := by exact_mod_cast hr
                          have hc1Z : (c1 : ℤ) ≤ 96 := by exact_mod_cast (show c1 ≤ 96 by omega)
                          have hH0_nn : (0 : ℤ) ≤ ((sz₀.Hk * sz₀.G : Nat) : ℤ) := by positivity
                          have hmul : (r : ℤ) * S0 ≤ 7168 * ((sz₀.Hk * sz₀.G : Nat) : ℤ) := by
                            dsimp [S0, H0]; nlinarith
                          omega
                        have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 }) e (.const 4)).eval envK1 =
                            some (((r : ℤ) * S0 + (c1 : ℤ)) * 4) := by
                          change (SymTerm.eval envK1 e).bind (fun a => (SymTerm.eval envK1 (.const 4)).bind
                            (Fn2.eval (.mulWide { basic := .s, width := .w32 }) a)) = _
                          rw [hev]; simp only [SymTerm.eval, Option.bind_some, Fn2.eval, ITy.read, Width.bits, Width.dbl, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
                          rw [toSigned_w32_of_bounds hrc_nn hrc_lt, show toSigned .w32 4 = 4 by decide,
                              Int.emod_eq_of_lt (by linarith) (by linarith)]
                        rw [hkConst_eq]
                        change ((SymTerm.eval envK1 b0).bind fun a => (SymTerm.eval envK1 _).bind
                          (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind (fun x =>
                          (SymTerm.eval envK1 (.const _)).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) x)) = _
                        rw [hbv, hmw]
                        simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                        rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
                        rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by linarith) (by linarith)]
                        rw [emod_add2_left]; congr 1; push_cast; ring
                    · cases hop_ok
                  · simp only [hb1, ↓reduceIte, decide_eq_true_eq] at hop_ok
                    have hbv := hev_dqBase b hb1
                    refine ⟨0, c2, by decide, hop_ok, ?_⟩
                    rw [hkConst_eq]
                    change (SymTerm.eval envK1 b).bind (fun a => (SymTerm.eval envK1 (.const _)).bind
                      (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)) = _
                    rw [hbv]; simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                    rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
                    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
              · cases hop_ok
            · exact ⟨0, 0, by decide, by decide, by
                have h := hev_dqBase addr hb0
                rw [h]; congr 1; congr 1; push_cast; ring⟩
          obtain ⟨rOff, cOff, hrOff, hcOff, haddr_ev⟩ := haddr_rc
          refine ⟨by decide, _, haddr_ev, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
          refine Or.inl ⟨rfl, fun sz' s' i' hpre' => ?_⟩
          have ⟨_, hobp', _, hsplit', hHost'⟩ := hpre_all sz' s' i' hpre'
          have F' := extract_pre_facts hC hcu0 hHost' hpre'
          have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hB_eq; rw [F₀.hB_eq] at h1; omega
          have hH_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by have h1 := F'.hH_eq; rw [F₀.hH_eq] at h1; omega
          let mBlk : ℤ := (nMBlocks : ℤ) - 1 - (k1 : ℤ)
          let rowInB : ℤ := mBlk * 64 + ((tidVal / 32 : Nat) : ℤ) + (rOff : ℤ)
          let colInH : ℤ := ((tidVal % 32 : Nat) : ℤ) + (cOff : ℤ)
          let idx : ℤ := detOff + ((cid.y : ℤ) * paramInt L 196 .w32 + rowInB) * S0 + (cid.z : ℤ) * 128 + colInH
          have hidx_eq : dqEntryIdx - ((k1 + 1 : Nat) : ℤ) * 64 * S0 + (rOff : ℤ) * S0 + (cOff : ℤ) = idx := by
            dsimp only [dqEntryIdx, idx, rowInB, mBlk, colInH]; push_cast; ring
          have hrow_b : 0 ≤ rowInB ∧ rowInB < paramInt L 196 .w32 := by
            dsimp only [rowInB, mBlk]; omega
          have hcol_b : 0 ≤ colInH ∧ colInH < 128 := by
            dsimp only [colInH]; omega
          have hdet_split : detOff = (if paramInt L 632 .w8 ≠ 0 then (cid.x : ℤ) else 0) *
              ((sz'.B : ℤ) * paramInt L 196 .w32 * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128) := by
            dsimp only [detOff]
            by_cases hd0 : paramInt L 632 .w8 = 0
            · simp [hd0]
            · simp only [hd0, ne_eq, not_false_eq_true, ↓reduceIte]
              rw [hsplit' hd0]; ring
          have hinner_b : 0 ≤ ((cid.y : ℤ) * paramInt L 196 .w32 + rowInB) * S0 + (cid.z : ℤ) * 128 + colInH ∧
              ((cid.y : ℤ) * paramInt L 196 .w32 + rowInB) * S0 + (cid.z : ℤ) * 128 + colInH <
              (sz'.B : ℤ) * paramInt L 196 .w32 * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128 := by
            have h1 : (cid.y : ℤ) * paramInt L 196 .w32 + rowInB ≤ ((sz'.B : ℤ) - 1) * paramInt L 196 .w32 + (paramInt L 196 .w32 - 1) := by
              have : (cid.y : ℤ) ≤ (sz'.B : ℤ) - 1 := by omega
              have hrnd0 : 0 ≤ paramInt L 196 .w32 := by omega
              nlinarith
            have h2 : (cid.z : ℤ) * 128 + colInH < S0 := by
              dsimp only [S0, H0]; omega
            have hS0_eq : S0 = ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128 := by
              dsimp only [S0, H0]; rw [hH_eq]; ring
            have hS0_nn : 0 ≤ S0 := by dsimp [S0]; omega
            have hbm_nn : 0 ≤ (cid.y : ℤ) * paramInt L 196 .w32 + rowInB := by
              have hrnd0 : 0 ≤ paramInt L 196 .w32 := by omega
              nlinarith
            refine ⟨by nlinarith, ?_⟩
            rw [show (sz'.B : ℤ) * paramInt L 196 .w32 * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128 =
              ((sz'.B : ℤ) * paramInt L 196 .w32) * S0 by rw [hS0_eq]; ring]
            nlinarith
          have hidx0 : 0 ≤ idx := by
            dsimp only [idx]; rw [hdet_split]
            have : 0 ≤ (if paramInt L 632 .w8 ≠ 0 then (cid.x : ℤ) else 0) *
                ((sz'.B : ℤ) * paramInt L 196 .w32 * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128) := by
              split_ifs
              · have : 0 ≤ paramInt L 196 .w32 := by omega
                positivity
              · simp
            omega
          have hidx_lt : idx < (if paramInt L 632 .w8 ≠ 0 then (L.nctaid.x : ℤ) else 1) *
              ((sz'.B : ℤ) * paramInt L 196 .w32) * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128 := by
            dsimp only [idx]; rw [hdet_split]
            by_cases hd0 : paramInt L 632 .w8 = 0
            · simp only [hd0, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add, one_mul]
              linarith [hinner_b.2]
            · simp only [hd0, ne_eq, not_false_eq_true, ↓reduceIte]
              have hcx1 : (cid.x : ℤ) + 1 ≤ (L.nctaid.x : ℤ) := by omega
              have hblk_nn : 0 ≤ (sz'.B : ℤ) * paramInt L 196 .w32 * ((sz'.Hk * sz'.G : ℕ) : ℤ) * 128 := by
                have : 0 ≤ paramInt L 196 .w32 := by omega
                positivity
              nlinarith [hinner_b.2]
          have hbc := outputBufferCell_dq_accum F' idx hidx0 hidx_lt
          have hmem := outputBufferCell_inMem hobp' hbc
          have hw4 : Width.w32.bytes = 4 := rfl
          rw [hw4] at hmem
          rw [hidx_eq, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
          exact hbc
        · cases hop_ok
      · -- Subloop 860 continuation (`sCond ≠ some 0` ⇒ `k1 + 1 < nMBlocks` and bodyRegs match `k1 + 1`)
        intro _ hcond_ne
        have hm_ev := hev_mBlock k1 envK1 hK1_agree (by simp [envK1, updEnv]) hk1 mCond hmCond
        have hk1_lt : k1 + 1 < nMBlocks := by
          by_contra hge
          apply hcond_ne
          change (SymTerm.eval envK1 mCond).bind (fun a => (SymTerm.eval envK1 (.const 0)).bind
            (Fn2.eval (.setp .gt { basic := .s, width := .w32 }) a)) = some 0
          rw [hm_ev]
          simp [SymTerm.eval, Fn2.eval, Cmp.eval, toSigned, Width.bits]
          split_ifs <;> omega
        refine ⟨hk1_lt, fun τ idx tInv hlk z hz => ?_⟩
        dsimp only [List.lookup] at hlk
        by_cases h1 : ((tyCode τ, idx) == (3, 7007)) = true
        · rw [h1] at hlk; dsimp only at hlk
          simp only [beq_iff_eq] at h1
          injection hlk with htInv; subst htInv
          have hτ : τ = .bits .w32 ∧ idx = 7007 := by
            cases τ with
            | pred => simp [tyCode] at h1
            | bits w => cases w <;> simp [tyCode] at h1; exact ⟨rfl, h1⟩
          obtain ⟨rfl, rfl⟩ := hτ
          have hm1 := hev_mBlock (k1 + 1) (updEnv envK (.iter 1) (some ((k1 + 1 : Nat) : ℤ)))
            (fun v hv => by simp [updEnv, hv]) (by simp [updEnv]) hk1_lt mInv hmInv
          rw [hm1, Option.some.injEq] at hz; subst hz
          split at hBod7007
          · next m heq_br =>
            rw [heq_br]
            have hm_cur := hev_mBlock k1 envK1 hK1_agree (by simp [envK1, updEnv]) hk1 m hBod7007
            change (SymTerm.eval envK1 m).bind (fun a => (SymTerm.eval envK1 (.const 4294967295)).bind
              (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
            rw [hm_cur]
            simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
            split_ifs <;> omega
          · cases hBod7007
        · have h1f : ((tyCode τ, idx) == (3, 7007)) = false := by
            cases hb : ((tyCode τ, idx) == (3, 7007)) <;> simp_all
          rw [h1f] at hlk; dsimp only at hlk
          by_cases h2 : ((tyCode τ, idx) == (4, 517)) = true
          · rw [h2] at hlk; dsimp only at hlk
            simp only [beq_iff_eq] at h2
            injection hlk with htInv; subst htInv
            have hτ : τ = .bits .w64 ∧ idx = 517 := by
              cases τ with
              | pred => simp [tyCode] at h2
              | bits w => cases w <;> simp [tyCode] at h2; exact ⟨rfl, h2⟩
            obtain ⟨rfl, rfl⟩ := hτ
            have hdq1 := hev_dqPtr (k1 + 1) (updEnv envK (.iter 1) (some ((k1 + 1 : Nat) : ℤ)))
              (fun v hv => by simp [updEnv, hv]) (by simp [updEnv]) dqInv hdqInv
            rw [hdq1, Option.some.injEq] at hz; subst hz
            exact hev_dqBase _ hBod517
          · have h2f : ((tyCode τ, idx) == (4, 517)) = false := by
              cases hb : ((tyCode τ, idx) == (4, 517)) <;> simp_all
            rw [h2f] at hlk; cases hlk
  · cases hsc860

set_option maxHeartbeats 4000000 in
/-- **Main Concrete Theorem** for FA-2 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (`1eb1a555e6`):
For ANY fixed-length launch `L` (`params.cu_seqlens_q = 0`, covering both deterministic and
non-deterministic modes) satisfying `CudaLaunchFits memSpec L`, where the 32-bit `dq_accum` block
stride does not overflow `int32` (`8192 * H < 2^31`, i.e., `H < 262144`) and deterministic launches
set `dq_accum_split_stride = B * seqlen_q_rounded * H * 128`, any initial global memory `M₀` with
`M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address, EVERY multi-CTA
`SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hcu0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ ∧
      (8192 : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 ∧
      (paramInt L 632 .w8 ≠ 0 →
        paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * ((sz.Hk * sz.G : ℕ) : ℤ) * 128) ∧
      -- Host invariants from `mha_bwd` (`flash_api.cpp:855, :868, :928, :954–955, :959, :992`,
      -- `flash_bwd_launch_template.h:77–80`, `flash.h:146`):
      0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 ∧
      paramInt L 632 .w8 ≤ 1 ∧ (paramInt L 632 .w8 ≠ 0 → L.nctaid.x ≤ 132) ∧
      (paramInt L 224 .w64 = 0 → paramInt L 232 .w64 = 0))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  have hchk := checkOut_eq
  unfold checkOut at hchk
  cases hfp : fpExecStmtExt adList loopHints fixedAssumes [] [] FpTree.empty [] 0 body with
  | none => simp [hfp] at hchk
  | some out =>
    rw [hfp] at hchk
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨⟨⟨⟨hexOut, hopsNil⟩, hroNil⟩, hshNil⟩, hloops_chk⟩ := hchk
    cases hl : out.loops with
    | nil => simp [hl] at hloops_chk
    | cons vc rest =>
      cases rest with
      | cons _ _ => simp [hl] at hloops_chk
      | nil =>
        rw [hl] at hloops_chk
        obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
        have ⟨hvm₀, hobp₀, hH32₀, hsplit₀, hHost₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
        have F₀ := extract_pre_facts hC hcu0 hHost₀ hpre₀
        have hntid_eq : L.ntid = some ⟨256, 1, 1⟩ := hC.1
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
            (hints := loopHints) (assumes := fixedAssumes) (roHints := []) (shflSites := [])
            (sp := fun _ _ _ _ => True)
            hfp
            (by rw [hexOut]; intro h; cases h)
            (fun c tid => by
              set cid := (L.cta c.val).ctaid
              obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
              change cid.x < L.nctaid.x at hcx_lt
              change cid.y < L.nctaid.y at hcy_lt
              change cid.z < L.nctaid.z at hcz_lt
              have htid_lt : tid.val < 256 := hn ▸ tid.isLt
              have hcta_param : (L.cta c.val).param = L.param := by
                unfold Launch.cta; simp [hcluster, Dim3.size]
              have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
                unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
              have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
                unfold Launch.cta; simp [hcluster, Dim3.size]
              have hcta_nctaid : (L.cta c.val).nctaid = L.nctaid := by
                unfold Launch.cta; simp [hcluster, Dim3.size]
              have hgx_lt31 : L.nctaid.x < 2 ^ 31 := hC.2.1
              have hcx_lt32 : cid.x < 2 ^ 32 := by omega
              have hcy_lt32 : cid.y < 2 ^ 32 := by
                rw [F₀.hgy] at hcy_lt; have := F₀.hB_lt; omega
              have hcz_lt32 : cid.z < 2 ^ 32 := by
                rw [F₀.hgz] at hcz_lt; have := F₀.hH_lt; omega
              let env : Var → Option ℤ := fun v =>
                match v with
                | .sreg .tidX => some (tid.val : ℤ)
                | .sreg .ctaidX => some (cid.x : ℤ)
                | .sreg .ctaidY => some (cid.y : ℤ)
                | .sreg .ctaidZ => some (cid.z : ℤ)
                | .sreg .nctaidX => some (L.nctaid.x : ℤ)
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
                    simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                      Dim3.size] at hv
                    rw [Nat.mod_eq_of_lt htid_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
                  · subst hz
                    simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                      show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                    subst hv; exact ⟨rfl, hcx_lt32⟩
                  · subst hz
                    simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                      show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                    subst hv; exact ⟨rfl, hcy_lt32⟩
                  · subst hz
                    simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                      show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                    subst hv; exact ⟨rfl, hcz_lt32⟩
                  · subst hz
                    simp [Launch.sreg, hcta_nctaid] at hv
                    subst hv; exact ⟨rfl, by omega⟩
                sreg64 := fun sr hw _ _ _ hz => by
                  cases sr <;> simp [env, SReg.width] at hw hz
                param := fun off w v hv z hz => by
                  rw [hcta_param] at hv
                  have hv' : MemRead.load L.param off w = some v := hv
                  simp only [env] at hz
                  rw [hv'] at hz
                  cases v with
                  | int z' =>
                    simp only at hz
                    split_ifs at hz with hfit
                    injection hz with hz; subst hz
                    exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2],
                      by simp [Val.Fits, hfit.1, hfit.2]⟩
                  | num _ _ | pair _ _ => cases hz
              }
              have hparam_env : ∀ {off w z}, MemRead.load L.param off w = some (.int z) →
                  0 ≤ z → z < 2 ^ w.bits → env (.param off w) = some z := by
                intro off w z hl h0 hlt
                dsimp only [env]; rw [hl]; simp [h0, hlt]
              have hp96  : env (.param 96 .w32)  = some ((sz₀.Hk * sz₀.G : ℕ) : ℤ) :=
                hparam_env (F₀.hH_eq ▸ F₀.hload_96) (by omega) (by have := F₀.hH_lt; simp [Width.bits]; omega)
              have hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32) :=
                hparam_env F₀.hload_180 F₀.hlq_pos (by have := F₀.hlq_lt; simp [Width.bits]; omega)
              have hp184 : env (.param 184 .w32) = some (sz₀.Lk : ℤ) :=
                hparam_env (F₀.hlk_eq ▸ F₀.hload_184) (by omega) (by have := F₀.hlk_lt; simp [Width.bits]; omega)
              have hp188 : env (.param 188 .w32) = some 0 := hparam_env F₀.hload_188 (by decide) (by decide)
              have hp196 : env (.param 196 .w32) = some (paramInt L 196 .w32) :=
                hparam_env F₀.hload_196 (by rw [F₀.hrnd_eq]; have := F₀.hlq_pos; omega) (by have := F₀.hrnd_lt; simp [Width.bits]; omega)
              have hp204 : env (.param 204 .w32) = some 128 := hparam_env F₀.hload_204 (by decide) (by decide)
              have hp224 : env (.param 224 .w64) = some 0 := hparam_env F₀.hload_224 (by decide) (by decide)
              have hp232 : env (.param 232 .w64) = some 0 := hparam_env F₀.hload_232 (by decide) (by decide)
              have hp240 : env (.param 240 .w64) = some 0 := hparam_env F₀.hload_240 (by decide) (by decide)
              have hp248 : env (.param 248 .w64) = some 0 := hparam_env F₀.hload_248 (by decide) (by decide)
              have hp264 : env (.param 264 .w64) = some 0 := hparam_env F₀.hload_264 (by decide) (by decide)
              have hp442 : env (.param 442 .w8)  = some 1 := hparam_env F₀.hload_442 (by decide) (by decide)
              have hp488 : env (.param 488 .w64) = some (paramInt L 488 .w64) :=
                hparam_env F₀.hload_488 F₀.hbnd_488.1 F₀.hbnd_488.2
              have hp496 : env (.param 496 .w64) = some (paramInt L 496 .w64) :=
                hparam_env F₀.hload_496 F₀.hbnd_496.1 F₀.hbnd_496.2
              have hp504 : env (.param 504 .w64) = some (paramInt L 504 .w64) :=
                hparam_env F₀.hload_504 F₀.hbnd_504.1 F₀.hbnd_504.2
              have hp560 : env (.param 560 .w64) = some (paramInt L 560 .w64) :=
                hparam_env F₀.hload_560 F₀.hbnd_560.1 F₀.hbnd_560.2
              have hp568 : env (.param 568 .w64) = some (paramInt L 568 .w64) :=
                hparam_env F₀.hload_568 F₀.hbnd_568.1 F₀.hbnd_568.2
              have hp584 : env (.param 584 .w64) = some (paramInt L 584 .w64) :=
                hparam_env F₀.hload_584 F₀.hbnd_584.1 F₀.hbnd_584.2
              have hp592 : env (.param 592 .w64) = some (paramInt L 592 .w64) :=
                hparam_env F₀.hload_592 F₀.hbnd_592.1 F₀.hbnd_592.2
              have hp608 : env (.param 608 .w64) = some (paramInt L 608 .w64) :=
                hparam_env F₀.hload_608 F₀.hbnd_608.1 F₀.hbnd_608.2
              have hp616 : env (.param 616 .w64) = some (paramInt L 616 .w64) :=
                hparam_env F₀.hload_616 F₀.hbnd_616.1 F₀.hbnd_616.2
              have hp632 : env (.param 632 .w8) = some (paramInt L 632 .w8) :=
                hparam_env F₀.hload_632 F₀.hdet_b.1 (by have := F₀.hdet_b.2; simp [Width.bits]; omega)
              have hp640 : env (.param 640 .w64) = some (paramInt L 640 .w64) :=
                hparam_env F₀.hload_640 F₀.hbnd_640.1 F₀.hbnd_640.2
              have hass : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0) := by
                intro p hp
                simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [eq0, ne0, SymTerm.eval, hp224, hp232, hp240, hp248, hp264, Fn2.eval, Cmp.eval, toSigned, Width.bits]
              have hB_pos : cid.y < sz₀.B := by rw [← F₀.hgy]; exact hcy_lt
              have hH_pos : cid.z < sz₀.Hk * sz₀.G := by rw [← F₀.hgz]; exact hcz_lt
              have hlk_cap : (sz₀.Lk : ℤ) ≤ 131072 := by
                have ⟨heq, hle⟩ := F₀.hseq_k ⟨cid.y, hB_pos⟩; omega
              have hlq_cap : paramInt L 180 .w32 ≤ 131072 := by
                have ⟨heq, hle⟩ := F₀.hseq_q ⟨cid.y, hB_pos⟩; omega
              refine ⟨env, hok, hass,
                (by rw [hopsNil]; intro _ h; cases h),
                (by rw [hroNil]; intro _ h; cases h),
                (by rw [hshNil]; intro _ h; cases h),
                ?_⟩
              rw [hl]
              intro vc' hvc_mem
              simp only [List.mem_singleton] at hvc_mem; subst hvc_mem
              obtain ⟨cd1, entryRegs, nbInv, bodyRegs, nbCond, cd2, ops, sc, rfl,
                hcd1, hcd2, hnbInv, hnbCond, hent6998, hbod6998, hops227, hsc860⟩ :=
                checkL227_elim hloops_chk
              unfold SymLoopVCExt.Valid
              intro hpc227
              have hgd227 := hpc227 _ List.mem_cons_self
              have hcd1_ev := eval_ceilDiv128 hp184 (by omega) hlk_cap hcd1
              have hcx_lt_nb : (cid.x : ℤ) < ((sz₀.Lk : ℤ) + 127) / 128 := by
                by_contra hge
                have hge' : ((sz₀.Lk : ℤ) + 127) / 128 ≤ (cid.x : ℤ) := by omega
                have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) cd1).eval env = some 1 := by
                  change (SymTerm.eval env (.var (.sreg .ctaidX))).bind (fun a => (SymTerm.eval env cd1).bind
                    (Fn2.eval (.setp .ge { basic := .s, width := .w32 }) a)) = some 1
                  rw [hcd1_ev]
                  simp [SymTerm.eval, env, Fn2.eval, Cmp.eval, toSigned, Width.bits]
                  split_ifs <;> omega
                apply hgd227
                change (SymTerm.eval env _).bind (Fn1.evalIn env .pnot) = some 0
                rw [hsp]; rfl
              -- Loop 227 invariant: `cid.x + k * L.nctaid.x < (Lk + 127) / 128`
              let Inv227 : Nat → Prop := fun k => (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) < ((sz₀.Lk : ℤ) + 127) / 128
              refine ⟨Inv227, by dsimp [Inv227]; omega, ?_, ?_⟩
              · -- Entry condition for r6998
                intro τ idx tInv hlk z hz
                dsimp only [List.lookup] at hlk
                by_cases hkey : ((tyCode τ, idx) == (3, 6998)) = true
                · rw [hkey] at hlk; dsimp only at hlk
                  simp only [beq_iff_eq] at hkey
                  injection hlk with htInv; subst htInv
                  have hτ : τ = .bits .w32 ∧ idx = 6998 := by
                    cases τ with
                    | pred => simp [tyCode] at hkey
                    | bits w => cases w <;> simp [tyCode] at hkey; exact ⟨rfl, hkey⟩
                  obtain ⟨rfl, rfl⟩ := hτ
                  split at hent6998
                  · rename_i heq_er; rw [heq_er]
                    unfold isNBlockTerm at hnbInv; split at hnbInv
                    · simp [SymTerm.eval, updEnv, env, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned] at hz ⊢
                      split_ifs at hz <;> omega
                    · cases hnbInv
                  · cases hent6998
                · have hkf : ((tyCode τ, idx) == (3, 6998)) = false := by
                    cases hb : ((tyCode τ, idx) == (3, 6998)) <;> simp_all
                  rw [hkf] at hlk; cases hlk
              · -- Loop 227 step for iteration `k`
                intro k hInvk
                dsimp only [Inv227] at hInvk
                let envK := updEnv env (.iter 0) (some (k : ℤ))
                have hknx0 : 0 ≤ (k : ℤ) * (L.nctaid.x : ℤ) := by positivity
                have hk_nb_lt : (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) < 1025 := by omega
                have hnb_ev : ∀ u, isNBlockTerm u = true → u.eval envK = some ((cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ)) := by
                  intro u hu; unfold isNBlockTerm at hu; split at hu
                  · simp [SymTerm.eval, envK, updEnv, env, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
                    have h1 : (k : ℤ) * (L.nctaid.x : ℤ) < 1025 := by omega
                    have h2 : (k : ℤ) < 2 ^ 31 := by
                      by_cases hx0 : L.nctaid.x = 0
                      · omega
                      · nlinarith
                    split_ifs <;> omega
                  · cases hu
                have hK_agree : ∀ v, v ≠ .iter 0 → envK v = env v := fun v hv => by simp [envK, updEnv, hv]
                have hK_p : ∀ {off w z}, env (.param off w) = some z → envK (.param off w) = some z :=
                  fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
                have hK_sr : ∀ {sr z}, env (.sreg sr) = some z → envK (.sreg sr) = some z :=
                  fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
                refine ⟨envK, fun v hv => hK_agree v (hv 0 List.mem_cons_self), by simp [envK, updEnv], ?_, (fun _ h => nomatch h), ?_, ?_⟩
                · -- All 32 dK/dV `stv.global` ops in Loop 227
                  intro op hop_mem
                  exact valid_l227_op F₀ hC hcu0 hpre_all htid_lt hcx_lt hcy_lt hcz_lt hB_pos hH_pos
                    hInvk hk_nb_lt hknx0 hK_agree rfl rfl rfl hnb_ev
                    hp184 hp188 hp232 hp264 hp442 hp488 hp496 hp560 hp568 hp584 hp592 hp608 hp616
                    (hops227 op hop_mem)
                · -- Subloop 860 (all 32 `dQ_accum` `atom.global` ops)
                  intro sl hsl
                  simp only [List.mem_singleton] at hsl; subst hsl
                  exact valid_l860 F₀ hC hcu0 hH32₀ hpre_all htid_lt hcx_lt hcy_lt hcz_lt hB_pos hH_pos
                    hcx_lt32 hK_agree rfl rfl rfl rfl hp96 hp180 hp196 hp204 hp224 hp504 hp632 hp640 hsc860
                · -- Loop 227 continuation (`cond ≠ some 0` ⇒ `Inv227 (k + 1)` and `bodyRegs r6998` matches `k + 1`)
                  intro _ hcond_ne
                  have hdist : ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) = (k : ℤ) * (L.nctaid.x : ℤ) + (L.nctaid.x : ℤ) := by
                    push_cast; ring
                  have hcd2_ev := eval_ceilDiv128 (hK_p hp184) (by omega) hlk_cap hcd2
                  have hnb_c := hnb_ev nbCond hnbCond
                  have hnext_lt : (cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) < ((sz₀.Lk : ℤ) + 127) / 128 := by
                    by_contra hge
                    apply hcond_ne
                    have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) nbCond (.var (.sreg .nctaidX))).eval envK =
                        some (((cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) + (L.nctaid.x : ℤ)) % 2 ^ 32) := by
                      change (SymTerm.eval envK nbCond).bind (fun a => (SymTerm.eval envK (.var (.sreg .nctaidX))).bind
                        (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
                      rw [hnb_c, show SymTerm.eval envK (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) from hK_sr rfl]
                      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
                      split_ifs <;> omega
                    change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK cd2).bind
                      (Fn2.eval (.setp .lt { basic := .s, width := .w32 }) a)) = some 0
                    rw [hadd, hcd2_ev]
                    simp [Fn2.eval, Cmp.eval, toSigned, Width.bits]
                    have hgx_bound : (L.nctaid.x : ℤ) ≤ 1025 := by
                      by_cases hd0 : paramInt L 632 .w8 = 0
                      · have := F₀.hgx_ndet hd0; rw [F₀.hlk_eq] at this; omega
                      · have := F₀.hgx_det hd0; omega
                    rw [hdist] at hge
                    split_ifs <;> omega
                  refine ⟨hnext_lt, fun τ idx tInv hlk z hz => ?_⟩
                  dsimp only [List.lookup] at hlk
                  by_cases h1 : ((tyCode τ, idx) == (3, 6998)) = true
                  · rw [h1] at hlk; dsimp only at hlk
                    simp only [beq_iff_eq] at h1
                    injection hlk with htInv; subst htInv
                    have hτ : τ = .bits .w32 ∧ idx = 6998 := by
                      cases τ with
                      | pred => simp [tyCode] at h1
                      | bits w => cases w <;> simp [tyCode] at h1; exact ⟨rfl, h1⟩
                    obtain ⟨rfl, rfl⟩ := hτ
                    have hnb1 : nbInv.eval (updEnv env (.iter 0) (some ((k + 1 : Nat) : ℤ))) =
                        some ((cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ)) := by
                      unfold isNBlockTerm at hnbInv; split at hnbInv
                      · have hknx1 : 0 ≤ ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) := by positivity
                        have h2 : ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) < 1025 := by omega
                        have h3 : ((k + 1 : Nat) : ℤ) < 2 ^ 31 := by
                          by_cases hx0 : L.nctaid.x = 0
                          · omega
                          · nlinarith
                        simp only [SymTerm.eval, updEnv, env, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval,
                          ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
                        rw [toSigned_w32_of_bounds (show 0 ≤ (cid.x : ℤ) by omega) (by omega),
                            toSigned_w32_of_bounds (show 0 ≤ ((k + 1 : Nat) : ℤ) by omega) h3,
                            toSigned_w32_of_bounds (show 0 ≤ (L.nctaid.x : ℤ) by omega) (by omega),
                            Int.emod_eq_of_lt hknx1 (by omega),
                            toSigned_w32_of_bounds hknx1 (by omega),
                            Int.emod_eq_of_lt (by omega) (by omega)]
                      · cases hnbInv
                    rw [hnb1, Option.some.injEq] at hz; subst hz
                    split at hbod6998
                    · next nb heq_br =>
                      rw [heq_br]
                      have hnb_cur := hnb_ev nb hbod6998
                      change (SymTerm.eval envK nb).bind (fun a => (SymTerm.eval envK (.var (.sreg .nctaidX))).bind
                        (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
                      rw [hnb_cur, show SymTerm.eval envK (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) from hK_sr rfl]
                      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
                      have hknx1 : 0 ≤ ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) := by positivity
                      rw [toSigned_w32_of_bounds (by omega) (by omega),
                          toSigned_w32_of_bounds (by omega) (by omega),
                          show (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) + (L.nctaid.x : ℤ) =
                            (cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) by rw [hdist]; ring,
                          Int.emod_eq_of_lt (by omega) (by omega)]
                    · cases hbod6998
                  · have h1f : ((tyCode τ, idx) == (3, 6998)) = false := by
                      cases hb : ((tyCode τ, idx) == (3, 6998)) <;> simp_all
                    rw [h1f] at hlk; cases hlk)
            hm8
            hsteps
        refine ⟨?_, hmain.2.2⟩
        intro a ha
        have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
          intro b w haw
          rcases haw with ⟨rfl, hdq⟩ | ⟨rfl, hdkv⟩
          · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (hdq sz₀ s₀ i₀ hpre₀))
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hdisj ⊢
            rcases hdisj with h1 | h2
            · right; exact_mod_cast h1
            · left; exact_mod_cast h2
          · have hk := fun k (h : k < 4) => ha sz₀ s₀ i₀ hpre₀ ((b + 2 * k : ℕ) : ℤ) .w16 (Or.inl (hdkv sz₀ s₀ i₀ hpre₀ k h))
            have h0 := hk 0 (by decide)
            have h1 := hk 1 (by decide)
            have h2 := hk 2 (by decide)
            have h3 := hk 3 (by decide)
            have hw16 : Width.w16.bytes = 2 := rfl
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw16] at h0 h1 h2 h3
            rw [hw64]
            push_cast at h0 h1 h2 h3
            rcases h0 with h0 | h0
            · right; exact_mod_cast h0
            · rcases h1 with h1 | h1
              · exfalso; omega
              · rcases h2 with h2 | h2
                · exfalso; omega
                · rcases h3 with h3 | h3
                  · exfalso; omega
                  · left; exact_mod_cast (show (b : ℤ) + 8 ≤ (a : ℤ) by omega)
        exact hmain.2.1 a hfar (hnp a)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.«1eb1a555e6».Concrete
