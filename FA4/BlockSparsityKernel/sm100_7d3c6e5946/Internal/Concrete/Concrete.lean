import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity.BlockSparsityKernel.sm100.BlockSparsityKernel
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`BlockSparsityKernel` (`sm100`, `sm100_7d3c6e5946`), connecting the compiled PTX directly
(`stmt_of% ptx` → `SafeStmt` + `fpExecStmt` → `SGridStep*`) to
`(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`:

- Unconditional across ALL valid launches (all `B, H, Lq, Lk`), including launches where
  FlashAttention Issue #3195's shared-memory reduction race occurs: regardless of shared-memory
  read values or `vote.sync` results, `%r160` (`num_mask_blocks`) and `%r161` (`num_full_blocks`)
  increment by at most `1` per loop iteration (`0 ≤ %r160 ≤ k < cdiv(Lk, 128)` and
  `0 ≤ %r161 ≤ k < cdiv(Lk, 128)`), so every global store lands inside the spec's `OutputCell`
  region (`mask_block_cnt`, `full_block_cnt`, `mask_block_idx`, `full_block_idx`).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0
open CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity (BlockSparsityKernel_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `BlockSparsityKernel` (`sm100`, `sm100_7d3c6e5946`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0"

/-! ## 1. Single-`rfl` Concrete PTX Decomposition & Straight-Line Footprint Certificate -/

private def tR17 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.const 127)

private def tR20 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) tR17
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)) (.const 25))

private def tR5 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shr ⟨.s, .w32⟩) tR20 (.const 7))
    (.app3 .selp
      (.app2 (.pbin .and)
        (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
        (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))))
      (.const 4294967295) (.const 0))

private def tP7 : SymTerm :=
  .app2 (.setp .lt ⟨.s, .w32⟩) tR5 (.const 1)

private def tNegR5 : SymTerm :=
  .app1 (.iun .neg ⟨.s, .w32⟩) tR5

private def tCvtZ : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
private def tCvtY : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))
private def tCvtX : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX))

private def tRd4 : SymTerm :=
  .app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) tCvtX
    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 64 .w64)) tCvtZ
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 72 .w64)) tCvtY))

private def tRd6 : SymTerm :=
  .app3 (.madLo ⟨.s, .w64⟩) (.var (.param 168 .w64)) tCvtX
    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 152 .w64)) tCvtZ
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64)) tCvtY))

private def rBaseSeed : FpRegs :=
  [((tyCode B32, 2), .var (.sreg .tidX)),
   ((tyCode B64, 1), .var (.iter 101)),
   ((tyCode B64, 2), .var (.iter 102)),
   ((tyCode B64, 3), .var (.iter 103)),
   ((tyCode B64, 4), .var (.iter 104)),
   ((tyCode B64, 5), .var (.iter 105)),
   ((tyCode B64, 6), .var (.iter 106)),
   ((tyCode B64, 7), .var (.iter 107)),
   ((tyCode B64, 8), .var (.iter 108)),
   ((tyCode B64, 9), .var (.iter 109)),
   ((tyCode B64, 10), .var (.iter 110)),
   ((tyCode B64, 11), .var (.iter 111)),
   ((tyCode B64, 12), .var (.iter 112)),
   ((tyCode B64, 13), .var (.iter 113))]

private def rLoopSeed : FpRegs :=
  [((tyCode B32, 158), .var (.iter 0)),
   ((tyCode B32, 160), .var (.iter 1)),
   ((tyCode B32, 161), .var (.iter 2))] ++ rBaseSeed

private def keepKeys : List (Ty × Nat) :=
  [(B32, 2), (B32, 158), (B32, 160), (B32, 161),
   (B64, 1), (B64, 2), (B64, 3), (B64, 4), (B64, 5), (B64, 6), (B64, 7),
   (B64, 8), (B64, 9), (B64, 10), (B64, 11), (B64, 12), (B64, 13)]

private def expectedMaskAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 105))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 104))
        (.app1 (.cvt true .w32 true .w64 .w64) (.var (.iter 1))))
      (.const 2))

private def expectedFullAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 107))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 106))
        (.app1 (.cvt true .w32 true .w64 .w64) (.var (.iter 2))))
      (.const 2))

private def expectedTidGuard : SymTerm :=
  .app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 0))

private def expectedMaskCntAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 108))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.iter 109)) (.var (.iter 101))
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.iter 110)) (.var (.iter 102)) (.var (.iter 103))))
      (.const 2))

private def expectedFullCntAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.iter 111))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.iter 112)) (.var (.iter 101))
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.iter 113)) (.var (.iter 102)) (.var (.iter 103))))
      (.const 2))

private def expectedInc (v : Nat) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter v)) (.const 1)

private def expectedLatchPred : SymTerm :=
  .app2 (.setp .ne ⟨.b, .w32⟩) (expectedInc 0) (.const 0)

private def checkBaseMatchesPre0 (r : FpRegs) : Bool :=
  symTermEq (r.get .pred 7) tP7 &&
  symTermEq (r.get B32 2) (.var (.sreg .tidX)) &&
  symTermEq (r.get B64 1) tCvtZ &&
  symTermEq (r.get B64 2) tCvtY &&
  symTermEq (r.get B64 3) tCvtX &&
  symTermEq (r.get B64 4) tRd4 &&
  symTermEq (r.get B64 5) (.var (.param 40 .w64)) &&
  symTermEq (r.get B64 6) tRd6 &&
  symTermEq (r.get B64 7) (.var (.param 128 .w64)) &&
  symTermEq (r.get B64 8) (.var (.param 0 .w64)) &&
  symTermEq (r.get B64 9) (.var (.param 24 .w64)) &&
  symTermEq (r.get B64 10) (.var (.param 32 .w64)) &&
  symTermEq (r.get B64 11) (.var (.param 88 .w64)) &&
  symTermEq (r.get B64 12) (.var (.param 112 .w64)) &&
  symTermEq (r.get B64 13) (.var (.param 120 .w64))

private def checkPreservesBase (r : FpRegs) : Bool :=
  rBaseSeed.all fun kv => symTermEq (r.lookup kv.1 |>.getD .unknown) kv.2

private def checkNgBlock (s : Stmt) : Bool :=
  stmtIsFootprintNonGlobal s &&
  keepKeys.all fun k => !(stmtDsts s).contains k

private def checkBody : Stmt → Bool
  | .seq sPre0 (.seq (.ite c7 .skip (.seq sPre1 (.doWhile (.seq sBodyMain sLatch) c1119))) sEpi) =>
    (stmtAsyncDsts (.seq sPre0 (.seq (.ite c7 .skip (.seq sPre1 (.doWhile (.seq sBodyMain sLatch) c1119))) sEpi))).isEmpty &&
    !c7.neg && (c7.pred.idx == 7) &&
    !c1119.neg && (c1119.pred.idx == 1119) &&
    (match fpExecStmt [] [] [] [] sPre0 with
     | some o0 =>
       !o0.exited && o0.ops.isEmpty && o0.loops.isEmpty &&
       checkBaseMatchesPre0 o0.regs &&
       (match fpExecStmt [] [] o0.regs [] sPre1 with
        | some o1 =>
          !o1.exited && o1.ops.isEmpty && o1.loops.isEmpty &&
          checkBaseMatchesPre0 o1.regs &&
          symTermEq (o1.regs.get B32 158) tNegR5 &&
          symTermEq (o1.regs.get B32 160) (.const 0) &&
          symTermEq (o1.regs.get B32 161) (.const 0)
        | none => false)
     | none => false) &&
    (match sBodyMain with
     | .seq n1 (.seq n2 (.seq n3 (.seq n4 (.seq n5 (.seq n6 (.seq i1326
         (.ite _ .skip (.seq n7 (.ite _ (.seq i1340 (.ite _ .skip sFull)) sMask))))))))) =>
       checkNgBlock n1 && checkNgBlock n2 && checkNgBlock n3 && checkNgBlock n4 &&
       checkNgBlock n5 && checkNgBlock n6 && checkNgBlock i1326 && checkNgBlock n7 &&
       checkNgBlock i1340 &&
       (match fpExecStmt [] [] rLoopSeed [] sMask with
        | some om =>
          !om.exited && om.loops.isEmpty &&
          checkPreservesBase om.regs &&
          symTermEq (om.regs.get B32 158) (.var (.iter 0)) &&
          symTermEq (om.regs.get B32 160) (expectedInc 1) &&
          symTermEq (om.regs.get B32 161) (.var (.iter 2)) &&
          (match om.ops with
           | [.memStore _ [] addr .w32 1] => symTermEq addr expectedMaskAddr
           | _ => false)
        | none => false) &&
       (match fpExecStmt [] [] rLoopSeed [] sFull with
        | some ofu =>
          !ofu.exited && ofu.loops.isEmpty &&
          checkPreservesBase ofu.regs &&
          symTermEq (ofu.regs.get B32 158) (.var (.iter 0)) &&
          symTermEq (ofu.regs.get B32 160) (.var (.iter 1)) &&
          symTermEq (ofu.regs.get B32 161) (expectedInc 2) &&
          (match ofu.ops with
           | [.memStore _ [] addr .w32 1] => symTermEq addr expectedFullAddr
           | _ => false)
        | none => false)
     | _ => false) &&
    (match fpExecStmt [] [] rLoopSeed [] sLatch with
     | some ol =>
       !ol.exited && ol.ops.isEmpty && ol.loops.isEmpty &&
       checkPreservesBase ol.regs &&
       symTermEq (ol.regs.get B32 158) (expectedInc 0) &&
       symTermEq (ol.regs.get B32 160) (.var (.iter 1)) &&
       symTermEq (ol.regs.get B32 161) (.var (.iter 2)) &&
       symTermEq (ol.regs.get .pred 1119) expectedLatchPred
     | none => false) &&
    (match fpExecStmt [] [] rBaseSeed [] sEpi with
     | some oe =>
       oe.exited && oe.loops.isEmpty &&
       (match oe.ops with
        | [.memStore _ [g0] a0 .w32 1, .memStore _ [g1] a1 .w32 1] =>
          symTermEq g0 expectedTidGuard && symTermEq a0 expectedMaskCntAddr &&
          symTermEq g1 expectedTidGuard && symTermEq a1 expectedFullCntAddr
        | _ => false)
     | none => false)
  | _ => false

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` decomposition and straight-line footprint extraction over `body`. -/
private theorem checkBody_eq : checkBody body = true := by
  rfl

/-! ## 2. Spec Precondition Extraction & Output Cell Bridge -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Every output cell of `BlockSparsityKernel_spec` lowered at `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ b w

private theorem h_mcnt_s0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_cnt.stride[0]" := rfl
private theorem h_mcnt_s1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_cnt.stride[1]" := rfl
private theorem h_mcnt_s2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_cnt.stride[2]" := rfl
private theorem h_fcnt_s0_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.full_block_cnt.stride[0]" := rfl
private theorem h_fcnt_s1_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.full_block_cnt.stride[1]" := rfl
private theorem h_fcnt_s2_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.full_block_cnt.stride[2]" := rfl
private theorem h_midx_s0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_idx.stride[0]" := rfl
private theorem h_midx_s1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_idx.stride[1]" := rfl
private theorem h_midx_s2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_idx.stride[2]" := rfl
private theorem h_midx_s3_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.mask_block_idx.stride[3]" := rfl
private theorem h_fidx_s0_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.full_block_idx.stride[0]" := rfl
private theorem h_fidx_s1_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.full_block_idx.stride[1]" := rfl
private theorem h_fidx_s2_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.full_block_idx.stride[2]" := rfl
private theorem h_fidx_s3_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.full_block_idx.stride[3]" := rfl
private theorem h_midx_sh0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_idx.shape[0]" := rfl
private theorem h_midx_sh1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_idx.shape[1]" := rfl
private theorem h_midx_sh2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_idx.shape[2]" := rfl
private theorem h_midx_sh3_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.mask_block_idx.shape[3]" := rfl
private theorem h_tile0_str : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 0)).toString = "tile_mn[0]" := rfl
private theorem h_tile1_str : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 1)).toString = "tile_mn[1]" := rfl

private theorem h_bind_mcnt : binding "blocksparse_tensors.mask_block_cnt" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_mcnt_s0 : binding "blocksparse_tensors.mask_block_cnt.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 24 (.int .w64 true)) := rfl
private theorem h_bind_mcnt_s1 : binding "blocksparse_tensors.mask_block_cnt.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 32 (.int .w64 true)) := rfl
private theorem h_bind_mcnt_s2 : binding "blocksparse_tensors.mask_block_cnt.stride[2]" = some (.compileTime 1) := rfl
private theorem h_bind_fcnt : binding "blocksparse_tensors.full_block_cnt" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_fcnt_s0 : binding "blocksparse_tensors.full_block_cnt.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 24 (.int .w64 true)) := rfl
private theorem h_bind_fcnt_s1 : binding "blocksparse_tensors.full_block_cnt.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 32 (.int .w64 true)) := rfl
private theorem h_bind_fcnt_s2 : binding "blocksparse_tensors.full_block_cnt.stride[2]" = some (.compileTime 1) := rfl
private theorem h_bind_midx : binding "blocksparse_tensors.mask_block_idx" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_midx_s0 : binding "blocksparse_tensors.mask_block_idx.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 24 (.int .w64 true)) := rfl
private theorem h_bind_midx_s1 : binding "blocksparse_tensors.mask_block_idx.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 32 (.int .w64 true)) := rfl
private theorem h_bind_midx_s2 : binding "blocksparse_tensors.mask_block_idx.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 40 (.int .w64 true)) := rfl
private theorem h_bind_midx_s3 : binding "blocksparse_tensors.mask_block_idx.stride[3]" = some (.compileTime 1) := rfl
private theorem h_bind_fidx : binding "blocksparse_tensors.full_block_idx" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_fidx_s0 : binding "blocksparse_tensors.full_block_idx.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 24 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s1 : binding "blocksparse_tensors.full_block_idx.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 32 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s2 : binding "blocksparse_tensors.full_block_idx.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 40 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s3 : binding "blocksparse_tensors.full_block_idx.stride[3]" = some (.compileTime 1) := rfl
private theorem h_bind_midx_sh0 : binding "blocksparse_tensors.mask_block_idx.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh1 : binding "blocksparse_tensors.mask_block_idx.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 12 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh2 : binding "blocksparse_tensors.mask_block_idx.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 16 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh3 : binding "blocksparse_tensors.mask_block_idx.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 20 (.int .w32 true)) := rfl
private theorem h_bind_seqlen_q : binding "seqlen_q" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_4" 0 (.int .w32 true)) := rfl
private theorem h_bind_seqlen_k : binding "seqlen_k" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_5" 0 (.int .w32 true)) := rfl
private theorem h_bind_tile0 : binding "tile_mn[0]" = some (.compileTime 128) := rfl
private theorem h_bind_tile1 : binding "tile_mn[1]" = some (.compileTime 128) := rfl

private theorem param_facts_of_cellAt {L : Launch 𝕜} {off : Nat} {w : Width}
    (h : ∃ z, MemRead.cellAt? L.param off w = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ w.bits) :
    L.param.load off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  obtain ⟨z, hz, hz0, hzlt⟩ := h
  have hload : L.param.load off w = some (.int z) := by simp [MemRead.load, hz]
  have hint : MemRead.intAt? L.param off w = some z := by simp [MemRead.intAt?, hload]
  have heq : paramInt L off w = z := by simp [paramInt, hint]
  rw [heq]; exact ⟨hload, hint, hz0, hzlt⟩

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨128, 1, 1⟩
  htileM    : sz.tileM = 128
  htileN    : sz.tileN = 128
  hgx       : L.nctaid.x = Tensor.cdiv sz.Lq 128
  hgy       : L.nctaid.y = sz.H
  hgz       : L.nctaid.z = sz.B
  hload0    : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hint0     : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_b      : 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ 64
  hload24   : L.param.load 24 .w64 = some (.int (paramInt L 24 .w64))
  hint24    : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  h24_b     : 0 ≤ paramInt L 24 .w64 ∧ paramInt L 24 .w64 < 2 ^ 64
  hload32   : L.param.load 32 .w64 = some (.int (paramInt L 32 .w64))
  hint32    : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  h32_b     : 0 ≤ paramInt L 32 .w64 ∧ paramInt L 32 .w64 < 2 ^ 64
  hload40   : L.param.load 40 .w64 = some (.int (paramInt L 40 .w64))
  hint40    : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  h40_b     : 0 ≤ paramInt L 40 .w64 ∧ paramInt L 40 .w64 < 2 ^ 64
  hload64   : L.param.load 64 .w64 = some (.int (paramInt L 64 .w64))
  hint64    : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  h64_b     : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ 64
  hload72   : L.param.load 72 .w64 = some (.int (paramInt L 72 .w64))
  hint72    : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  h72_b     : 0 ≤ paramInt L 72 .w64 ∧ paramInt L 72 .w64 < 2 ^ 64
  hload80   : L.param.load 80 .w64 = some (.int (paramInt L 80 .w64))
  hint80    : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  h80_b     : 0 ≤ paramInt L 80 .w64 ∧ paramInt L 80 .w64 < 2 ^ 64
  hload88   : L.param.load 88 .w64 = some (.int (paramInt L 88 .w64))
  hint88    : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  h88_b     : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ 64
  hload112  : L.param.load 112 .w64 = some (.int (paramInt L 112 .w64))
  hint112   : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  h112_b    : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64
  hload120  : L.param.load 120 .w64 = some (.int (paramInt L 120 .w64))
  hint120   : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  h120_b    : 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ 64
  hload128  : L.param.load 128 .w64 = some (.int (paramInt L 128 .w64))
  hint128   : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_b    : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ 64
  hload152  : L.param.load 152 .w64 = some (.int (paramInt L 152 .w64))
  hint152   : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  h152_b    : 0 ≤ paramInt L 152 .w64 ∧ paramInt L 152 .w64 < 2 ^ 64
  hload160  : L.param.load 160 .w64 = some (.int (paramInt L 160 .w64))
  hint160   : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  h160_b    : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ 64
  hload168  : L.param.load 168 .w64 = some (.int (paramInt L 168 .w64))
  hint168   : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  h168_b    : 0 ≤ paramInt L 168 .w64 ∧ paramInt L 168 .w64 < 2 ^ 64
  hload176  : L.param.load 176 .w32 = some (.int (paramInt L 176 .w32))
  h176_b    : 0 ≤ paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ 32
  hload180  : L.param.load 180 .w32 = some (.int (paramInt L 180 .w32))
  h180_eq   : paramInt L 180 .w32 = (sz.Lk : ℤ)
  hLk_lt    : sz.Lk < 2 ^ 31

set_option maxHeartbeats 4000000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  obtain ⟨hntid, _, _, _, hps⟩ := hL
  have hp0   := param_facts_of_cellAt (off := 0) (w := .w64) (hps "blocksparse_tensors.mask_block_cnt" _ 0 (.pointer (.int .w32 true)) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp24  := param_facts_of_cellAt (off := 24) (w := .w64) (hps "blocksparse_tensors.mask_block_cnt.stride[0]" _ 24 (.int .w64 true) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp32  := param_facts_of_cellAt (off := 32) (w := .w64) (hps "blocksparse_tensors.mask_block_cnt.stride[1]" _ 32 (.int .w64 true) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp40  := param_facts_of_cellAt (off := 40) (w := .w64) (hps "blocksparse_tensors.mask_block_idx" _ 0 (.pointer (.int .w32 true)) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp48  := param_facts_of_cellAt (off := 48) (w := .w32) (hps "blocksparse_tensors.mask_block_idx.shape[0]" _ 8 (.int .w32 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w32 rfl)
  have hp52  := param_facts_of_cellAt (off := 52) (w := .w32) (hps "blocksparse_tensors.mask_block_idx.shape[1]" _ 12 (.int .w32 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w32 rfl)
  have hp56  := param_facts_of_cellAt (off := 56) (w := .w32) (hps "blocksparse_tensors.mask_block_idx.shape[2]" _ 16 (.int .w32 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w32 rfl)
  have hp64  := param_facts_of_cellAt (off := 64) (w := .w64) (hps "blocksparse_tensors.mask_block_idx.stride[0]" _ 24 (.int .w64 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp72  := param_facts_of_cellAt (off := 72) (w := .w64) (hps "blocksparse_tensors.mask_block_idx.stride[1]" _ 32 (.int .w64 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp80  := param_facts_of_cellAt (off := 80) (w := .w64) (hps "blocksparse_tensors.mask_block_idx.stride[2]" _ 40 (.int .w64 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp88  := param_facts_of_cellAt (off := 88) (w := .w64) (hps "blocksparse_tensors.full_block_cnt" _ 0 (.pointer (.int .w32 true)) rfl (params[2]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp112 := param_facts_of_cellAt (off := 112) (w := .w64) (hps "blocksparse_tensors.full_block_cnt.stride[0]" _ 24 (.int .w64 true) rfl (params[2]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp120 := param_facts_of_cellAt (off := 120) (w := .w64) (hps "blocksparse_tensors.full_block_cnt.stride[1]" _ 32 (.int .w64 true) rfl (params[2]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp128 := param_facts_of_cellAt (off := 128) (w := .w64) (hps "blocksparse_tensors.full_block_idx" _ 0 (.pointer (.int .w32 true)) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp152 := param_facts_of_cellAt (off := 152) (w := .w64) (hps "blocksparse_tensors.full_block_idx.stride[0]" _ 24 (.int .w64 true) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp160 := param_facts_of_cellAt (off := 160) (w := .w64) (hps "blocksparse_tensors.full_block_idx.stride[1]" _ 32 (.int .w64 true) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp168 := param_facts_of_cellAt (off := 168) (w := .w64) (hps "blocksparse_tensors.full_block_idx.stride[2]" _ 40 (.int .w64 true) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl)
  have hp176 := param_facts_of_cellAt (off := 176) (w := .w32) (hps "seqlen_q" _ 0 (.int .w32 true) rfl (params[4]'(by decide)) (List.getElem_mem _) rfl .w32 rfl)
  have hp180 := param_facts_of_cellAt (off := 180) (w := .w32) (hps "seqlen_k" _ 0 (.int .w32 true) rfl (params[5]'(by decide)) (List.getElem_mem _) rfl .w32 rfl)
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, BlockSparsityKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hB_in, hH_in, hLq_in, hLk_in, hTM_in, hTN_in, _, _, _, hSh2_in, _, hGrid_in, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, ↓reduceIte,
    h_midx_sh0_str, h_midx_sh1_str, h_midx_sh2_str, h_tile0_str, h_tile1_str,
    h_bind_midx_sh0, h_bind_midx_sh1, h_bind_midx_sh2, h_bind_seqlen_q, h_bind_seqlen_k,
    h_bind_tile0, h_bind_tile1, hp48.2.1, hp52.2.1, hp56.2.1, hp176.2.1, hp180.2.1] at hB_in hH_in hLq_in hLk_in hTM_in hTN_in hSh2_in hGrid_in
  have hTM : sz.tileM = 128 := by omega
  have hTN : sz.tileN = 128 := by omega
  have h180_signed : signedBits .w32 (paramInt L 180 .w32) = (sz.Lk : ℤ) := by omega
  have h180_eq : paramInt L 180 .w32 = (sz.Lk : ℤ) ∧ sz.Lk < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 180 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits hp180.2.2.1 hp180.2.2.2).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  have hLq_signed : signedBits .w32 (paramInt L 176 .w32) = (sz.Lq : ℤ) := by omega
  have hSh2_eq : signedBits .w32 (paramInt L 56 .w32) = (Tensor.cdiv sz.Lq 128 : ℤ) := by
    rw [hLq_signed] at hSh2_in
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hSh2_in
    unfold Tensor.cdiv
    omega
  have hgx : L.nctaid.x = Tensor.cdiv sz.Lq 128 := by
    have h1 := hGrid_in.1
    rw [hSh2_eq] at h1; omega
  have hgy : L.nctaid.y = sz.H := by
    have h1 := hGrid_in.2.1
    have hH : signedBits .w32 (paramInt L 52 .w32) = (sz.H : ℤ) := by omega
    rw [hH] at h1; omega
  have hgz : L.nctaid.z = sz.B := by
    have h1 := hGrid_in.2.2
    have hB : signedBits .w32 (paramInt L 48 .w32) = (sz.B : ℤ) := by omega
    rw [hB] at h1; omega
  exact ⟨hntid, hTM, hTN, hgx, hgy, hgz,
    hp0.1, hp0.2.1, hp0.2.2, hp24.1, hp24.2.1, hp24.2.2, hp32.1, hp32.2.1, hp32.2.2,
    hp40.1, hp40.2.1, hp40.2.2, hp64.1, hp64.2.1, hp64.2.2, hp72.1, hp72.2.1, hp72.2.2, hp80.1, hp80.2.1, hp80.2.2,
    hp88.1, hp88.2.1, hp88.2.2, hp112.1, hp112.2.1, hp112.2.2, hp120.1, hp120.2.1, hp120.2.2,
    hp128.1, hp128.2.1, hp128.2.2, hp152.1, hp152.2.1, hp152.2.2, hp160.1, hp160.2.1, hp160.2.2, hp168.1, hp168.2.1, hp168.2.2,
    hp176.1, hp176.2.2, hp180.1, h180_eq.1, h180_eq.2⟩

/-- Exact spec address of `mask_block_cnt[b, h, m]`. -/
private def maskCntAddrZ (L : Launch 𝕜) (b h m : ℕ) : ℤ :=
  paramInt L 0 .w64 +
    ((b : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
     (h : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (m : ℤ) * 1) * 4

/-- Exact spec address of `full_block_cnt[b, h, m]`. -/
private def fullCntAddrZ (L : Launch 𝕜) (b h m : ℕ) : ℤ :=
  paramInt L 88 .w64 +
    ((b : ℤ) * signedBits .w64 (paramInt L 112 .w64) +
     (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) + (m : ℤ) * 1) * 4

/-- Exact spec address of `mask_block_idx[b, h, m, r]`. -/
private def maskIdxAddrZ (L : Launch 𝕜) (b h m r : ℕ) : ℤ :=
  paramInt L 40 .w64 +
    ((b : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
     (h : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
     (m : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (r : ℤ) * 1) * 4

/-- Exact spec address of `full_block_idx[b, h, m, r]`. -/
private def fullIdxAddrZ (L : Launch 𝕜) (b h m r : ℕ) : ℤ :=
  paramInt L 128 .w64 +
    ((b : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
     (h : ℤ) * signedBits .w64 (paramInt L 160 .w64) +
     (m : ℤ) * signedBits .w64 (paramInt L 168 .w64) + (r : ℤ) * 1) * 4

private theorem outputCell_maskCnt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h m : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hm : m < Tensor.cdiv sz.Lq 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (maskCntAddrZ L b h m) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, BlockSparsityKernel_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ?_, .int .w32 true, ?_, rfl⟩
  · exact ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨m, F.htileM ▸ hm⟩, ()⟩
  · simp only [Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Layout.Expr.add_eq, Layout.Expr.mul_eq, Layout.Expr.natCast_eq, Layout.Expr.getElem_nat_eq]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte,
      h_mcnt_s0_str, h_mcnt_s1_str, h_mcnt_s2_str,
      h_bind_mcnt, h_bind_mcnt_s0, h_bind_mcnt_s1, h_bind_mcnt_s2,
      F.hint0, F.hint24, F.hint32]
    unfold maskCntAddrZ; simp [mul_one]

private theorem outputCell_fullCnt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h m : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hm : m < Tensor.cdiv sz.Lq 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (fullCntAddrZ L b h m) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, BlockSparsityKernel_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ?_, .int .w32 true, ?_, rfl⟩
  · exact ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨m, F.htileM ▸ hm⟩, ()⟩
  · simp only [Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Layout.Expr.add_eq, Layout.Expr.mul_eq, Layout.Expr.natCast_eq, Layout.Expr.getElem_nat_eq]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte,
      h_fcnt_s0_str, h_fcnt_s1_str, h_fcnt_s2_str,
      h_bind_fcnt, h_bind_fcnt_s0, h_bind_fcnt_s1, h_bind_fcnt_s2,
      F.hint88, F.hint112, F.hint120]
    unfold fullCntAddrZ; simp [mul_one]

private theorem outputCell_maskIdx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h m r : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hm : m < Tensor.cdiv sz.Lq 128) (hr : r < Tensor.cdiv sz.Lk 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (maskIdxAddrZ L b h m r) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, BlockSparsityKernel_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl, ?_, .int .w32 true, ?_, rfl⟩
  · exact ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨m, F.htileM ▸ hm⟩, ⟨r, F.htileN ▸ hr⟩, ()⟩
  · simp only [Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Layout.Expr.add_eq, Layout.Expr.mul_eq, Layout.Expr.natCast_eq, Layout.Expr.getElem_nat_eq]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte,
      h_midx_s0_str, h_midx_s1_str, h_midx_s2_str, h_midx_s3_str,
      h_bind_midx, h_bind_midx_s0, h_bind_midx_s1, h_bind_midx_s2, h_bind_midx_s3,
      F.hint40, F.hint64, F.hint72, F.hint80]
    unfold maskIdxAddrZ; simp [mul_one]

private theorem outputCell_fullIdx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h m r : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hm : m < Tensor.cdiv sz.Lq 128) (hr : r < Tensor.cdiv sz.Lk 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (fullIdxAddrZ L b h m r) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, BlockSparsityKernel_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, rfl, ?_, .int .w32 true, ?_, rfl⟩
  · exact ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨m, F.htileM ▸ hm⟩, ⟨r, F.htileN ▸ hr⟩, ()⟩
  · simp only [Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Layout.Expr.add_eq, Layout.Expr.mul_eq, Layout.Expr.natCast_eq, Layout.Expr.getElem_nat_eq]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte,
      h_fidx_s0_str, h_fidx_s1_str, h_fidx_s2_str, h_fidx_s3_str,
      h_bind_fidx, h_bind_fidx_s0, h_bind_fidx_s1, h_bind_fidx_s2, h_bind_fidx_s3,
      F.hint128, F.hint152, F.hint160, F.hint168]
    unfold fullIdxAddrZ; simp [mul_one]

/-! ## 3. Modular 64-Bit Address & 32-Bit Trip-Count Evaluation Helpers -/

private theorem toSigned_w64_mod (x : ℤ) : toSigned .w64 x % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ) := by
  unfold toSigned
  by_cases h : 2 ^ (Width.w64.bits - 1) ≤ x
  · simp only [h, ↓reduceIte]
    change (x - (2 ^ 64 : ℤ)) % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ)
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
  · simp only [h, ↓reduceIte]

private theorem signedBits_w64_mod (x : ℤ) (hx0 : 0 ≤ x) (hx : x < 2 ^ 64) :
    signedBits .w64 x % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ) := by
  unfold signedBits
  by_cases h : x < 2 ^ (Width.w64.bits - 1)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    change (x - (2 ^ 64 : ℤ)) % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ)
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]

private theorem add_mod_eq_of_modEq {m a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ % m = a₂ % m) (h2 : b₁ % m = b₂ % m) :
    (a₁ + b₁) % m = (a₂ + b₂) % m := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem mul_mod_eq_of_modEq {m a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ % m = a₂ % m) (h2 : b₁ % m = b₂ % m) :
    (a₁ * b₁) % m = (a₂ * b₂) % m := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem pair_beq_eq (a b c d : Nat) :
    ((a, b) == (c, d)) = (decide (a = c) && decide (b = d)) := by
  cases h1 : (a == c) <;> cases h2 : (b == d) <;>
    simp_all [BEq.beq, beq_iff_eq, beq_eq_false_iff_ne]

private theorem eval_mad3_row_mod {env : Var → Option ℤ} {s0 s1 s2 : ℤ} {b h m : ℕ}
    (hs0 : 0 ≤ s0 ∧ s0 < 2 ^ 64) (hs1 : 0 ≤ s1 ∧ s1 < 2 ^ 64) (hs2 : 0 ≤ s2 ∧ s2 < 2 ^ 64)
    (hb : b < 2 ^ 32) (hh : h < 2 ^ 32) (hm : m < 2 ^ 32)
    {off0 off1 off2 : Nat}
    (he0 : env (.param off0 .w64) = some s0)
    (he1 : env (.param off1 .w64) = some s1)
    (he2 : env (.param off2 .w64) = some s2)
    (hez : env (.sreg .ctaidZ) = some (b : ℤ))
    (hey : env (.sreg .ctaidY) = some (h : ℤ))
    (hex : env (.sreg .ctaidX) = some (m : ℤ)) :
    let t : SymTerm :=
      .app3 (.madLo ⟨.s, .w64⟩) (.var (.param off2 .w64)) tCvtX
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) tCvtZ
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) tCvtY))
    ∃ v : ℤ, t.eval env = some v ∧ 0 ≤ v ∧ v < 2 ^ 64 ∧
      v % (2 ^ 64 : ℤ) =
        ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 + (m : ℤ) * signedBits .w64 s2) % (2 ^ 64 : ℤ) := by
  intro t
  have hcz : tCvtZ.eval env = some (b : ℤ) := by
    simp only [tCvtZ, SymTerm.eval, hez, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits,
      Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega : (b : ℤ) < 2 ^ 32),
        Int.emod_eq_of_lt (by omega) (by omega : (b : ℤ) < 2 ^ 64),
        Int.emod_eq_of_lt (by omega) (by omega : (b : ℤ) < 2 ^ 64)]
  have hcy : tCvtY.eval env = some (h : ℤ) := by
    simp only [tCvtY, SymTerm.eval, hey, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits,
      Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega : (h : ℤ) < 2 ^ 32),
        Int.emod_eq_of_lt (by omega) (by omega : (h : ℤ) < 2 ^ 64),
        Int.emod_eq_of_lt (by omega) (by omega : (h : ℤ) < 2 ^ 64)]
  have hcx : tCvtX.eval env = some (m : ℤ) := by
    simp only [tCvtX, SymTerm.eval, hex, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits,
      Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega : (m : ℤ) < 2 ^ 32),
        Int.emod_eq_of_lt (by omega) (by omega : (m : ℤ) < 2 ^ 64),
        Int.emod_eq_of_lt (by omega) (by omega : (m : ℤ) < 2 ^ 64)]
  set v1 : ℤ := (toSigned .w64 s1 * toSigned .w64 (h : ℤ)) % (2 ^ 64 : ℤ)
  set v2 : ℤ := (s0 * (b : ℤ) + v1) % (2 ^ 64 : ℤ)
  set v3 : ℤ := (s2 * (m : ℤ) + v2) % (2 ^ 64 : ℤ)
  refine ⟨v3, ?_, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide), ?_⟩
  · simp only [t, SymTerm.eval, he0, he1, he2, hcz, hcy, hcx, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, Fn3.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte,
      Option.some.injEq]
    rfl
  · have hm_v1 : v1 % (2 ^ 64 : ℤ) = ((h : ℤ) * signedBits .w64 s1) % (2 ^ 64 : ℤ) := by
      rw [show v1 % (2 ^ 64 : ℤ) = (toSigned .w64 s1 * toSigned .w64 (h : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
      rw [mul_comm (h : ℤ)]
      exact mul_mod_eq_of_modEq ((toSigned_w64_mod s1).trans (signedBits_w64_mod s1 hs1.1 hs1.2).symm) (toSigned_w64_mod _)
    have hm_v2 : v2 % (2 ^ 64 : ℤ) = ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1) % (2 ^ 64 : ℤ) := by
      rw [show v2 % (2 ^ 64 : ℤ) = (s0 * (b : ℤ) + v1) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
      apply add_mod_eq_of_modEq
      · rw [mul_comm (b : ℤ)]
        exact mul_mod_eq_of_modEq (signedBits_w64_mod s0 hs0.1 hs0.2).symm rfl
      · exact hm_v1
    rw [show v3 % (2 ^ 64 : ℤ) = (s2 * (m : ℤ) + v2) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
    rw [add_comm ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1)]
    apply add_mod_eq_of_modEq
    · rw [mul_comm (m : ℤ)]
      exact mul_mod_eq_of_modEq (signedBits_w64_mod s2 hs2.1 hs2.2).symm rfl
    · exact hm_v2

/-- Evaluates `tR5` and `tP7` for ALL `Lk < 2^31`:
either `Lk + 127 < 2^31` (giving `tR5 = cdiv(Lk, 128)` and `tP7 = 1 ↔ Lk = 0`),
or `2^31 - 127 ≤ Lk < 2^31` (signed 32-bit wrap produces negative `tR5 < 1`, so `tP7 = 1` and the loop is skipped). -/
private theorem eval_tR5_tP7 {env : Var → Option ℤ} {Lk : ℕ}
    (hp180 : env (.param 180 .w32) = some (Lk : ℤ)) (hLk : Lk < 2 ^ 31) :
    ∃ r5 p7 : ℤ,
      tR5.eval env = some r5 ∧ tP7.eval env = some p7 ∧
      (p7 = 0 → Lk + 127 < 2 ^ 31 ∧ 1 ≤ Tensor.cdiv Lk 128 ∧ r5 = (Tensor.cdiv Lk 128 : ℤ)) := by
  have h17_ev : tR17.eval env = some (((Lk : ℤ) + 127) % (2 ^ 32 : ℤ)) := by
    have htsL : toSigned .w32 (Lk : ℤ) = (Lk : ℤ) := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hts127 : toSigned .w32 (127 : ℤ) = 127 := by decide
    simp only [tR17, SymTerm.eval, hp180, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, htsL, hts127]
  by_cases hov : Lk + 127 < 2 ^ 31
  · have h17_eq : ((Lk : ℤ) + 127) % (2 ^ 32 : ℤ) = (Lk : ℤ) + 127 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h17_eq] at h17_ev
    have hts17 : toSigned .w32 ((Lk : ℤ) + 127) = (Lk : ℤ) + 127 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hshr31 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)).eval env = some 0 := by
      simp only [SymTerm.eval, h17_ev, Option.bind_eq_bind, Option.bind_some,
        Fn2.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, hts17,
        show min (31 : ℤ).toNat 32 = 31 from rfl, Option.some.injEq]
      have : ((Lk : ℤ) + 127) / (2 ^ 31 : ℤ) = 0 := by omega
      rw [this]; rfl
    have hshr25 : (SymTerm.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)) (.const 25)).eval env = some 0 := by
      change ((SymTerm.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)).eval env).bind (fun a =>
        Fn2.eval (.shr ⟨.u, .w32⟩) a 25) = some 0
      rw [hshr31]; rfl
    have h20_ev : tR20.eval env = some ((Lk : ℤ) + 127) := by
      change (tR17.eval env).bind (fun a =>
        ((SymTerm.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)) (.const 25)).eval env).bind
          (Fn2.eval (.ibin .add ⟨.s, .w32⟩) a)) = _
      rw [h17_ev, hshr25]
      have hts0 : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
        ↓reduceIte, hts17, hts0, add_zero, Option.some.injEq]
      exact h17_eq
    have hshr7 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) tR20 (.const 7)).eval env = some (((Lk + 127) / 128 : ℕ) : ℤ) := by
      change (tR20.eval env).bind (fun a => Fn2.eval (.shr ⟨.s, .w32⟩) a 7) = _
      rw [h20_ev]
      simp only [Option.bind_some, Fn2.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, hts17,
        show min (7 : ℤ).toNat 32 = 7 from rfl, Option.some.injEq]
      have hdiv : ((Lk : ℤ) + 127) / (2 ^ 7 : ℤ) = (((Lk + 127) / 128 : ℕ) : ℤ) := by omega
      rw [hdiv, Int.emod_eq_of_lt (by omega) (by omega)]
    have hlt0 : (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0)).eval env = some 0 := by
      change (tR17.eval env).bind (fun a => Fn2.eval (.setp .lt ⟨.s, .w32⟩) a 0) = _
      rw [h17_ev]
      have hts0 : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp only [Option.bind_some, Fn2.eval, ITy.read, ↓reduceIte, hts17, hts0, Cmp.eval, Option.some.injEq]
      simp [show ¬ ((Lk : ℤ) + 127 < 0) by omega]
    have hand_some : ∃ b : ℤ, (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) tR17
        (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))).eval env = some b := by
      change ∃ b, (tR17.eval env).bind (fun a =>
        ((tR20.eval env).bind (fun c => Fn2.eval (.ibin .and ⟨.b, .w32⟩) c 4294967168)).bind
          (Fn2.eval (.setp .ne ⟨.b, .w32⟩) a)) = some b
      rw [h17_ev, h20_ev]
      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Option.map_some,
        show (Basic.b = Basic.s) = False from by decide, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hand_some
    have hr5_ev : tR5.eval env = some (((Lk + 127) / 128 : ℕ) : ℤ) := by
      have hpand : (SymTerm.app2 (.pbin .and)
          (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
          (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168)))).eval env = some 0 := by
        change ((SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0)).eval env).bind (fun a =>
          ((SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))).eval env).bind
            (Fn2.eval (.pbin .and) a)) = some 0
        rw [hlt0, hb]; simp [Fn2.eval]
      have hsel0 : (SymTerm.app3 .selp
          (.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))))
          (.const 4294967295) (.const 0)).eval env = some 0 := by
        change ((SymTerm.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168)))).eval env).bind
          (fun c => if c = 1 then some (4294967295 : ℤ) else some 0) = some 0
        rw [hpand]; rfl
      change ((SymTerm.app2 (.shr ⟨.s, .w32⟩) tR20 (.const 7)).eval env).bind (fun a =>
        ((SymTerm.app3 .selp _ (.const 4294967295) (.const 0)).eval env).bind
          (Fn2.eval (.ibin .add ⟨.s, .w32⟩) a)) = _
      rw [hshr7, hsel0]
      have htsQ : toSigned .w32 (((Lk + 127) / 128 : ℕ) : ℤ) = (((Lk + 127) / 128 : ℕ) : ℤ) := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have hts0 : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
        ↓reduceIte, htsQ, hts0, add_zero, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hp7_ev : tP7.eval env = some (if (Lk + 127) / 128 < 1 then 1 else 0) := by
      change (tR5.eval env).bind (fun a => Fn2.eval (.setp .lt ⟨.s, .w32⟩) a 1) = _
      rw [hr5_ev]
      have htsQ : toSigned .w32 (((Lk + 127) / 128 : ℕ) : ℤ) = (((Lk + 127) / 128 : ℕ) : ℤ) := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
      simp only [Option.bind_some, Fn2.eval, ITy.read, ↓reduceIte, htsQ, hts1, Cmp.eval, Option.some.injEq]
      by_cases h0 : (Lk + 127) / 128 < 1
      · simp [h0]; omega
      · simp [h0]; omega
    refine ⟨(((Lk + 127) / 128 : ℕ) : ℤ), if (Lk + 127) / 128 < 1 then 1 else 0, hr5_ev, hp7_ev, ?_⟩
    intro hp0
    have hge1 : 1 ≤ (Lk + 127) / 128 := by split_ifs at hp0 <;> omega
    have hcdiv : Tensor.cdiv Lk 128 = (Lk + 127) / 128 := by unfold Tensor.cdiv; omega
    exact ⟨hov, hcdiv ▸ hge1, by rw [hcdiv]⟩
  · -- Overflow case: `2^31 - 127 ≤ Lk < 2^31` → `tR5 <s 1` so `tP7 = 1` (loop skipped)
    have h17_eq : ((Lk : ℤ) + 127) % (2 ^ 32 : ℤ) = (Lk : ℤ) + 127 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h17_eq] at h17_ev
    have hts17 : toSigned .w32 ((Lk : ℤ) + 127) = (Lk : ℤ) + 127 - 2 ^ 32 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hshr31 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)).eval env = some (2 ^ 32 - 1) := by
      change (tR17.eval env).bind (fun a => Fn2.eval (.shr ⟨.s, .w32⟩) a 31) = _
      rw [h17_ev]
      simp only [Option.bind_some, Fn2.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, hts17,
        show min (31 : ℤ).toNat 32 = 31 from rfl, Option.some.injEq]
      have : ((Lk : ℤ) + 127 - 2 ^ 32) / (2 ^ 31 : ℤ) = -1 := by omega
      rw [this]; decide
    have hshr25 : (SymTerm.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)) (.const 25)).eval env = some 127 := by
      change ((SymTerm.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)).eval env).bind (fun a =>
        Fn2.eval (.shr ⟨.u, .w32⟩) a 25) = some 127
      rw [hshr31]; rfl
    have h20_ev : tR20.eval env = some ((Lk : ℤ) + 254) := by
      change (tR17.eval env).bind (fun a =>
        ((SymTerm.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tR17 (.const 31)) (.const 25)).eval env).bind
          (Fn2.eval (.ibin .add ⟨.s, .w32⟩) a)) = _
      rw [h17_ev, hshr25]
      have hts127 : toSigned .w32 (127 : ℤ) = 127 := by decide
      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
        ↓reduceIte, hts17, hts127, Option.some.injEq]
      have hsub : (Lk : ℤ) + 127 - 2 ^ 32 + 127 = ((Lk : ℤ) + 254) + (-1) * 2 ^ 32 := by ring
      rw [hsub, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hts20 : toSigned .w32 ((Lk : ℤ) + 254) = (Lk : ℤ) + 254 - 2 ^ 32 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    set qNeg : ℤ := ((Lk : ℤ) + 254 - 2 ^ 32) / (2 ^ 7 : ℤ)
    have hqNeg_range : -16777216 ≤ qNeg ∧ qNeg ≤ -16777215 := by dsimp [qNeg]; omega
    have hshr7 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) tR20 (.const 7)).eval env = some (qNeg % (2 ^ 32 : ℤ)) := by
      change (tR20.eval env).bind (fun a => Fn2.eval (.shr ⟨.s, .w32⟩) a 7) = _
      rw [h20_ev]
      simp only [Option.bind_some, Fn2.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, hts20,
        show min (7 : ℤ).toNat 32 = 7 from rfl, Option.some.injEq]
      rfl
    have hselp_val : ∃ s : ℤ, (s = 4294967295 ∨ s = 0) ∧
        (SymTerm.app3 .selp
          (.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))))
          (.const 4294967295) (.const 0)).eval env = some s := by
      have hp1 : ∃ b, (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0)).eval env = some b := by
        change ∃ b, (tR17.eval env).bind (fun a => Fn2.eval (.setp .lt ⟨.s, .w32⟩) a 0) = some b
        rw [h17_ev]; exact ⟨_, rfl⟩
      have hp2 : ∃ b, (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))).eval env = some b := by
        change ∃ b, (tR17.eval env).bind (fun a =>
          ((tR20.eval env).bind (fun c => Fn2.eval (.ibin .and ⟨.b, .w32⟩) c 4294967168)).bind
            (Fn2.eval (.setp .ne ⟨.b, .w32⟩) a)) = some b
        rw [h17_ev, h20_ev]
        simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Option.map_some,
          show (Basic.b = Basic.s) = False from by decide, ↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ := hp1; obtain ⟨b2, hb2⟩ := hp2
      have hpand : ∃ c, (SymTerm.app2 (.pbin .and)
          (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
          (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168)))).eval env = some c := by
        change ∃ c, ((SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0)).eval env).bind (fun a =>
          ((SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))).eval env).bind
            (Fn2.eval (.pbin .and) a)) = some c
        rw [hb1, hb2]; exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := hpand
      by_cases hc1 : c = 1
      · refine ⟨4294967295, Or.inl rfl, ?_⟩
        change ((SymTerm.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168)))).eval env).bind
          (fun c => if c = 1 then some (4294967295 : ℤ) else some 0) = some 4294967295
        rw [hc, hc1]; rfl
      · refine ⟨0, Or.inr rfl, ?_⟩
        change ((SymTerm.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168)))).eval env).bind
          (fun c => if c = 1 then some (4294967295 : ℤ) else some 0) = some 0
        rw [hc]; simp [hc1]
    obtain ⟨s, hs_cases, hs_ev⟩ := hselp_val
    have htsQ : toSigned .w32 (qNeg % (2 ^ 32 : ℤ)) = qNeg := by
      have hmod : qNeg % (2 ^ 32 : ℤ) = qNeg + 2 ^ 32 := by
        have heq : qNeg = (qNeg + 2 ^ 32) + (-1) * 2 ^ 32 := by ring
        conv_lhs => rw [heq]
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have htsS : toSigned .w32 s = if s = 0 then 0 else -1 := by
      rcases hs_cases with rfl | rfl <;> decide
    set r5s : ℤ := qNeg + (if s = 0 then 0 else -1)
    have hr5s_range : -16777217 ≤ r5s ∧ r5s ≤ -16777215 := by
      dsimp [r5s]; split_ifs <;> omega
    have hr5_ev : tR5.eval env = some (r5s % (2 ^ 32 : ℤ)) := by
      change ((SymTerm.app2 (.shr ⟨.s, .w32⟩) tR20 (.const 7)).eval env).bind (fun a =>
        ((SymTerm.app3 .selp
          (.app2 (.pbin .and)
            (.app2 (.setp .lt ⟨.s, .w32⟩) tR17 (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) tR17 (.app2 (.ibin .and ⟨.b, .w32⟩) tR20 (.const 4294967168))))
          (.const 4294967295) (.const 0)).eval env).bind (Fn2.eval (.ibin .add ⟨.s, .w32⟩) a)) = _
      rw [hshr7, hs_ev]
      simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, htsQ, htsS]
      rfl
    have htsR5 : toSigned .w32 (r5s % (2 ^ 32 : ℤ)) = r5s := by
      have hmod : r5s % (2 ^ 32 : ℤ) = r5s + 2 ^ 32 := by
        have heq : r5s = (r5s + 2 ^ 32) + (-1) * 2 ^ 32 := by ring
        conv_lhs => rw [heq]
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hp7_ev : tP7.eval env = some 1 := by
      have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
      simp only [tP7, SymTerm.eval, hr5_ev, Option.bind_eq_bind, Option.bind_some,
        Fn2.eval, ITy.read, ↓reduceIte, htsR5, hts1, Cmp.eval, Option.some.injEq]
      simp [show r5s < 1 by omega]
    exact ⟨r5s % (2 ^ 32 : ℤ), 1, hr5_ev, hp7_ev, fun h => by cases h⟩

private theorem regInv_nil (P : RegFile 𝕜 → Prop) : RegInv [] P := by
  intro rf rf' hag hP
  have heq : rf' = rf := by
    cases rf; cases rf'; congr 1
    · funext idx; exact hag .pred ⟨idx⟩ (by simp)
    · funext idx; exact hag (.bits .w8) ⟨idx⟩ (by simp)
    · funext idx; exact hag (.bits .w16) ⟨idx⟩ (by simp)
    · funext idx; exact hag (.bits .w32) ⟨idx⟩ (by simp)
    · funext idx; exact hag (.bits .w64) ⟨idx⟩ (by simp)
    · funext idx; exact hag (.bits .w128) ⟨idx⟩ (by simp)
  exact heq ▸ hP

private theorem checkPreservesBase_get {r : FpRegs} (h : checkPreservesBase r = true)
    {τ : Ty} {idx : Nat} {v : SymTerm} (hmem : ((tyCode τ, idx), v) ∈ rBaseSeed) :
    r.get τ idx = v := by
  have hall := List.all_eq_true.mp h ((tyCode τ, idx), v) hmem
  exact (symTermEq_iff _ _).mp hall

private theorem describes_of_checkPreservesBase {env : Var → Option ℤ} {r : FpRegs} {rf : RegFile 𝕜}
    (hpres : checkPreservesBase r = true)
    (hd : r.Describes env rf) :
    rBaseSeed.Describes env rf := by
  intro τ idx
  cases hlk : rBaseSeed.lookup (tyCode τ, idx) with
  | none =>
    simp only [FpRegs.get, hlk, Option.getD_none]
    exact Reads.unknown env τ _
  | some v =>
    have hmem : ((tyCode τ, idx), v) ∈ rBaseSeed := by
      revert hlk; generalize rBaseSeed = l
      induction l with
      | nil => intro h; cases h
      | cons kv rest ih =>
        intro h; simp only [List.lookup] at h
        cases hk : ((tyCode τ, idx) == kv.1) with
        | true =>
          rw [hk] at h; injection h with hveq
          rw [show ((tyCode τ, idx), v) = kv from Prod.ext (beq_iff_eq.mp hk) hveq.symm]
          exact List.mem_cons_self
        | false =>
          rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
    have hget : rBaseSeed.get τ idx = v := by simp [FpRegs.get, hlk]
    rw [hget, ← checkPreservesBase_get hpres hmem]
    exact hd τ idx

private theorem reads_congr_eval {env₁ env₂ : Var → Option ℤ} {τ : Ty} {t₁ t₂ : SymTerm} {v : Ty.Holds 𝕜 τ}
    (h1 : Reads env₁ τ t₁ v) (heq : t₂.eval env₂ = t₁.eval env₁) :
    Reads env₂ τ t₂ v := by
  cases τ with
  | pred => intro z hz; exact h1 z (heq ▸ hz)
  | bits w => intro z hz; exact h1 z (heq ▸ hz)

private theorem epiOps_eq {ops : List SymTmaOp}
    (h : (match ops with
      | [.memStore _ [g0] a0 .w32 1, .memStore _ [g1] a1 .w32 1] =>
        symTermEq g0 expectedTidGuard && symTermEq a0 expectedMaskCntAddr &&
        symTermEq g1 expectedTidGuard && symTermEq a1 expectedFullCntAddr
      | _ => false) = true) :
    ∃ s0 s1, ops = [.memStore s0 [expectedTidGuard] expectedMaskCntAddr .w32 1,
                    .memStore s1 [expectedTidGuard] expectedFullCntAddr .w32 1] := by
  cases ops with
  | nil => simp at h
  | cons o0 r1 =>
    cases r1 with
    | nil => simp at h
    | cons o1 r2 =>
      cases r2 with
      | cons _ _ => simp at h
      | nil =>
        cases o0 with
        | store _ _ _ _ _ | load _ _ _ _ => simp at h
        | memStore s0 g0s a0 w0 c0 =>
          cases g0s with
          | nil => simp at h
          | cons g0 g0r =>
            cases g0r with
            | cons _ _ => simp at h
            | nil =>
              cases w0 <;> try (simp at h)
              by_cases hc0 : c0 = 1
              · subst hc0
                cases o1 with
                | store _ _ _ _ _ | load _ _ _ _ => simp at h
                | memStore s1 g1s a1 w1 c1 =>
                  cases g1s with
                  | nil => simp at h
                  | cons g1 g1r =>
                    cases g1r with
                    | cons _ _ => simp at h
                    | nil =>
                      cases w1 <;> try (simp at h)
                      by_cases hc1 : c1 = 1
                      · subst hc1
                        simp only [Bool.and_eq_true] at h
                        rw [(symTermEq_iff _ _).mp h.1.1.1, (symTermEq_iff _ _).mp h.1.1.2,
                            (symTermEq_iff _ _).mp h.1.2, (symTermEq_iff _ _).mp h.2]
                        exact ⟨s0, s1, rfl⟩
                      · exfalso; split at h <;> simp_all
              · exfalso; split at h <;> simp_all

private theorem singleStoreOp_eq {ops : List SymTmaOp} {expected : SymTerm}
    (h : (match ops with
      | [.memStore _ [] addr .w32 1] => symTermEq addr expected
      | _ => false) = true) :
    ∃ s, ops = [.memStore s [] expected .w32 1] := by
  cases ops with
  | nil => simp at h
  | cons o0 r1 =>
    cases r1 with
    | cons _ _ => simp at h
    | nil =>
      cases o0 with
      | store _ _ _ _ _ | load _ _ _ _ => simp at h
      | memStore s gs addr w c =>
        cases gs with
        | cons _ _ => simp at h
        | nil =>
          cases w <;> try (simp at h)
          by_cases hc : c = 1
          · subst hc
            rw [(symTermEq_iff _ _).mp h]
            exact ⟨s, rfl⟩
          · exfalso; split at h <;> simp_all

/-! ## 4. Main Concrete `SGridStep*` Frame & Footprint Soundness Theorem -/

set_option maxHeartbeats 16000000 in
/-- End-to-end unconditional concrete multi-CTA `SGridStep*` frame and global-write footprint
soundness theorem for FlashAttention-4 `BlockSparsityKernel` (`sm100`, `sm100_7d3c6e5946`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 128}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hpre₀
  have hchk := checkBody_eq
  cases hbody : body with
  | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
  | seq sPre0 rest1 =>
    cases rest1 with
    | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
    | seq sMid sEpi =>
      cases sMid with
      | skip | instr _ | seq _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
      | ite c7 sThen sElse =>
        cases sThen with
        | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
        | skip =>
          cases sElse with
          | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
          | seq sPre1 sLoop =>
            cases sLoop with
            | skip | instr _ | seq _ _ | ite _ _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
            | doWhile sBody c1119 =>
              cases sBody with
              | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbody] at hchk; simp [checkBody] at hchk
              | seq sBodyMain sLatch =>
                rw [hbody] at hchk
                simp only [checkBody, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at hchk
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨had_nil, hc7_neg⟩, hc7_idx⟩, hc1119_neg⟩, hc1119_idx⟩, hPreChk⟩, hMainChk⟩, hLatchChk⟩, hEpiChk⟩ := hchk
                have had_eq : stmtAsyncDsts body = [] := by rw [hbody]; exact had_nil
                have hc7_eq : c7 = { pred := ⟨7⟩, neg := false } := by
                  cases c7 with | mk pr neg => cases pr; simp_all
                have hc1119_eq : c1119 = { pred := ⟨1119⟩, neg := false } := by
                  cases c1119 with | mk pr neg => cases pr; simp_all
                cases hfp0 : fpExecStmt [] [] [] [] sPre0 with
                | none => rw [hfp0] at hPreChk; simp at hPreChk
                | some o0 =>
                  rw [hfp0] at hPreChk
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hPreChk
                  obtain ⟨⟨⟨⟨ho0_nex, ho0_ops⟩, ho0_loops⟩, ho0_base⟩, hPre1Chk⟩ := hPreChk
                  cases hfp1 : fpExecStmt [] [] o0.regs [] sPre1 with
                  | none => rw [hfp1] at hPre1Chk; simp at hPre1Chk
                  | some o1 =>
                    rw [hfp1] at hPre1Chk
                    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hPre1Chk
                    obtain ⟨⟨⟨⟨⟨⟨ho1_nex, ho1_ops⟩, ho1_loops⟩, ho1_base⟩, ho1_r158⟩, ho1_r160⟩, ho1_r161⟩ := hPre1Chk
                    cases hfpl : fpExecStmt [] [] rLoopSeed [] sLatch with
                    | none => rw [hfpl] at hLatchChk; simp at hLatchChk
                    | some ol =>
                      rw [hfpl] at hLatchChk
                      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hLatchChk
                      obtain ⟨⟨⟨⟨⟨⟨⟨hol_nex, hol_ops⟩, hol_loops⟩, hol_base⟩, hol_r158⟩, hol_r160⟩, hol_r161⟩, hol_p1119⟩ := hLatchChk
                      cases hfpe : fpExecStmt [] [] rBaseSeed [] sEpi with
                      | none => rw [hfpe] at hEpiChk; simp at hEpiChk
                      | some oe =>
                        rw [hfpe] at hEpiChk
                        simp only [Bool.and_eq_true, List.isEmpty_iff] at hEpiChk
                        obtain ⟨⟨hoe_ex, hoe_loops⟩, hoe_ops⟩ := hEpiChk
                        obtain ⟨es0, es1, hoe_ops_eq⟩ := epiOps_eq hoe_ops
                        have hb32 : ∀ p ∈ ([] : List (Ty × Nat)), p.1 = B32 := fun _ h => by cases h
                        have hsafe : ∀ (c : Fin L.nctaid.size) (i : Fin 128),
                            SafeStmt (L.cta c.val) i.val (OutputCellOf L M₀) (fun _ _ => True) []
                              (fun _ => True) body (fun _ => True) := by
                          intro c i
                          rw [hbody]
                          set cid : Dim3 := L.nctaid.pos c.val
                          set cx : ℕ := cid.x
                          set cy : ℕ := cid.y
                          set cz : ℕ := cid.z
                          set tx : ℕ := i.val
                          have htid_lt : tx < 128 := i.isLt
                          have hxyz := dim3_pos_lt c.isLt
                          have hcx_lt : cx < Tensor.cdiv sz₀.Lq 128 := F₀.hgx ▸ hxyz.1
                          have hcy_lt : cy < sz₀.H := F₀.hgy ▸ hxyz.2.1
                          have hcz_lt : cz < sz₀.B := F₀.hgz ▸ hxyz.2.2
                          have hcx_32 : cx < 2 ^ 32 := Nat.lt_trans hxyz.1 (by have := hL.2.1; omega)
                          have hcy_32 : cy < 2 ^ 32 := Nat.lt_trans hxyz.2.1 (by have := hL.2.2.1; omega)
                          have hcz_32 : cz < 2 ^ 32 := Nat.lt_trans hxyz.2.2 (by have := hL.2.2.2.1; omega)
                          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
                          have hcta_ntid : (L.cta c.val).ntid = some ⟨128, 1, 1⟩ := by
                            unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
                          have hcta_ctaid : (L.cta c.val).ctaid = cid := by
                            unfold Launch.cta; simp [hcluster, Dim3.size, cid]
                          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
                            unfold Launch.cta; simp [hcluster, Dim3.size]
                          let env0 : Var → Option ℤ := fun v =>
                            match v with
                            | .sreg .tidX => some (tx : ℤ)
                            | .sreg .ctaidX => some (cx : ℤ)
                            | .sreg .ctaidY => some (cy : ℤ)
                            | .sreg .ctaidZ => some (cz : ℤ)
                            | .param 0 .w64 => some (paramInt L 0 .w64)
                            | .param 24 .w64 => some (paramInt L 24 .w64)
                            | .param 32 .w64 => some (paramInt L 32 .w64)
                            | .param 40 .w64 => some (paramInt L 40 .w64)
                            | .param 64 .w64 => some (paramInt L 64 .w64)
                            | .param 72 .w64 => some (paramInt L 72 .w64)
                            | .param 80 .w64 => some (paramInt L 80 .w64)
                            | .param 88 .w64 => some (paramInt L 88 .w64)
                            | .param 112 .w64 => some (paramInt L 112 .w64)
                            | .param 120 .w64 => some (paramInt L 120 .w64)
                            | .param 128 .w64 => some (paramInt L 128 .w64)
                            | .param 152 .w64 => some (paramInt L 152 .w64)
                            | .param 160 .w64 => some (paramInt L 160 .w64)
                            | .param 168 .w64 => some (paramInt L 168 .w64)
                            | .param 176 .w32 => some (paramInt L 176 .w32)
                            | .param 180 .w32 => some (paramInt L 180 .w32)
                            | _ => none
                          have hEnv0_ok : FpEnvOk (L.cta c.val) tx env0 := {
                            noInit := fun _ _ => rfl
                            sreg32 := fun sr _ v hv z hz => by
                              cases sr <;> simp [env0] at hz
                              · subst hz
                                simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                                rw [Nat.mod_eq_of_lt htid_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
                              · subst hz
                                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                                subst hv; exact ⟨rfl, by omega⟩
                              · subst hz
                                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                                subst hv; exact ⟨rfl, by omega⟩
                              · subst hz
                                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                                subst hv; exact ⟨rfl, by omega⟩
                            sreg64 := fun sr hw _ _ _ hz => by
                              cases sr <;> simp [env0, SReg.width] at hw hz
                            param := fun off w v hv z hz => by
                              rw [hcta_param] at hv
                              dsimp only [env0] at hz
                              split at hz
                              · rename_i heq; cases heq
                              · rename_i heq; cases heq
                              · rename_i heq; cases heq
                              · rename_i heq; cases heq
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload0] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h0_b.1 F₀.h0_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h0_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload24] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h24_b.1 F₀.h24_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h24_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload32] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h32_b.1 F₀.h32_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h32_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload40] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h40_b.1 F₀.h40_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h40_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload64] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h64_b.1 F₀.h64_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h64_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload72] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h72_b.1 F₀.h72_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h72_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload80] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h80_b.1 F₀.h80_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h80_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload88] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h88_b.1 F₀.h88_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h88_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload112] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h112_b.1 F₀.h112_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h112_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload120] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h120_b.1 F₀.h120_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h120_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload128] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h128_b.1 F₀.h128_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h128_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload152] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h152_b.1 F₀.h152_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h152_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload160] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h160_b.1 F₀.h160_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h160_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload168] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h168_b.1 F₀.h168_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h168_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload176] at hv; injection hv with hv; subst hv; refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h176_b.1 F₀.h176_b.2], by simp [Val.Fits, Width.bits]; exact F₀.h176_b⟩
                              · rename_i heq; cases heq; cases hz; rw [F₀.hload180] at hv; injection hv with hv; subst hv
                                have h0 : 0 ≤ paramInt L 180 .w32 := by have := F₀.h180_eq; omega
                                have hlt : paramInt L 180 .w32 < 2 ^ 32 := by have := F₀.h180_eq; have := F₀.hLk_lt; omega
                                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt h0 hlt], by simp [Val.Fits, Width.bits]; exact ⟨h0, hlt⟩⟩
                              · cases hz
                          }
                          obtain ⟨vRd4, hvRd4_ev, hvRd4_0, hvRd4_lt, hvRd4_mod⟩ :=
                            eval_mad3_row_mod (off0 := 64) (off1 := 72) (off2 := 80) F₀.h64_b F₀.h72_b F₀.h80_b hcz_32 hcy_32 hcx_32
                              (env := env0) rfl rfl rfl rfl rfl rfl
                          obtain ⟨vRd6, hvRd6_ev, hvRd6_0, hvRd6_lt, hvRd6_mod⟩ :=
                            eval_mad3_row_mod (off0 := 152) (off1 := 160) (off2 := 168) F₀.h152_b F₀.h160_b F₀.h168_b hcz_32 hcy_32 hcx_32
                              (env := env0) rfl rfl rfl rfl rfl rfl
                          obtain ⟨vR5, vP7, hvR5_ev, hvP7_ev, hvP7_zero⟩ :=
                            eval_tR5_tP7 (env := env0) (Lk := sz₀.Lk) (by simp [env0, F₀.h180_eq]) F₀.hLk_lt
                          let envBase : Var → Option ℤ := fun v =>
                            match v with
                            | .iter 101 => some (cz : ℤ)
                            | .iter 102 => some (cy : ℤ)
                            | .iter 103 => some (cx : ℤ)
                            | .iter 104 => some vRd4
                            | .iter 105 => some (paramInt L 40 .w64)
                            | .iter 106 => some vRd6
                            | .iter 107 => some (paramInt L 128 .w64)
                            | .iter 108 => some (paramInt L 0 .w64)
                            | .iter 109 => some (paramInt L 24 .w64)
                            | .iter 110 => some (paramInt L 32 .w64)
                            | .iter 111 => some (paramInt L 88 .w64)
                            | .iter 112 => some (paramInt L 112 .w64)
                            | .iter 113 => some (paramInt L 120 .w64)
                            | _ => env0 v
                          have hEnvBase_ok : FpEnvOk (L.cta c.val) tx envBase := {
                            noInit := fun _ _ => rfl
                            sreg32 := fun sr hw v hv z hz => hEnv0_ok.sreg32 sr hw v hv z hz
                            sreg64 := fun sr hw v hv z hz => hEnv0_ok.sreg64 sr hw v hv z hz
                            param := fun off w v hv z hz => hEnv0_ok.param off w v hv z hz
                          }
                          have hBaseOfPre : ∀ (r : FpRegs) (rf : RegFile 𝕜),
                              checkBaseMatchesPre0 r = true →
                              r.Describes env0 rf →
                              rBaseSeed.Describes envBase rf := by
                            intro r rf hcb hd τ idx
                            simp only [checkBaseMatchesPre0, Bool.and_eq_true] at hcb
                            have hcz_ev : tCvtZ.eval env0 = some (cz : ℤ) := by
                              simp only [tCvtZ, SymTerm.eval, env0, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
                              rw [Int.emod_eq_of_lt (by omega) (by omega : (cz : ℤ) < 2 ^ 32),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cz : ℤ) < 2 ^ 64),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cz : ℤ) < 2 ^ 64)]
                            have hcy_ev : tCvtY.eval env0 = some (cy : ℤ) := by
                              simp only [tCvtY, SymTerm.eval, env0, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
                              rw [Int.emod_eq_of_lt (by omega) (by omega : (cy : ℤ) < 2 ^ 32),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cy : ℤ) < 2 ^ 64),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cy : ℤ) < 2 ^ 64)]
                            have hcx_ev : tCvtX.eval env0 = some (cx : ℤ) := by
                              simp only [tCvtX, SymTerm.eval, env0, Option.bind_eq_bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
                              rw [Int.emod_eq_of_lt (by omega) (by omega : (cx : ℤ) < 2 ^ 32),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cx : ℤ) < 2 ^ 64),
                                  Int.emod_eq_of_lt (by omega) (by omega : (cx : ℤ) < 2 ^ 64)]
                            have htr : ∀ (τ' : Ty) (i' : Nat) (t1 t2 : SymTerm),
                                symTermEq (r.get τ' i') t1 = true → t2.eval envBase = t1.eval env0 →
                                Reads envBase τ' t2 (rf.get ⟨i'⟩) := fun τ' i' t1 t2 hteq hev =>
                              reads_congr_eval ((symTermEq_iff _ _).mp hteq ▸ hd τ' i') hev
                            cases τ with
                            | pred => exact Reads.unknown envBase .pred _
                            | bits w =>
                              cases w
                              · exact Reads.unknown envBase (.bits .w8) _
                              · exact Reads.unknown envBase (.bits .w16) _
                              · by_cases h2 : idx = 2
                                · subst h2
                                  exact htr B32 2 (.var (.sreg .tidX)) (.var (.sreg .tidX))
                                    hcb.1.1.1.1.1.1.1.1.1.1.1.1.1.2 rfl
                                · have hu : rBaseSeed.get B32 idx = .unknown := by
                                    simp [FpRegs.get, rBaseSeed, tyCode, List.lookup, pair_beq_eq, h2]
                                  rw [hu]; exact Reads.unknown envBase B32 _
                              · by_cases h1 : idx = 1; · subst h1; exact htr B64 1 tCvtZ (.var (.iter 101)) hcb.1.1.1.1.1.1.1.1.1.1.1.1.2 (by simp [SymTerm.eval, envBase, hcz_ev])
                                by_cases h2 : idx = 2; · subst h2; exact htr B64 2 tCvtY (.var (.iter 102)) hcb.1.1.1.1.1.1.1.1.1.1.1.2 (by simp [SymTerm.eval, envBase, hcy_ev])
                                by_cases h3 : idx = 3; · subst h3; exact htr B64 3 tCvtX (.var (.iter 103)) hcb.1.1.1.1.1.1.1.1.1.1.2 (by simp [SymTerm.eval, envBase, hcx_ev])
                                by_cases h4 : idx = 4; · subst h4; exact htr B64 4 tRd4 (.var (.iter 104)) hcb.1.1.1.1.1.1.1.1.1.2 (by simp only [SymTerm.eval, envBase, tRd4]; exact hvRd4_ev.symm)
                                by_cases h5 : idx = 5; · subst h5; exact htr B64 5 (.var (.param 40 .w64)) (.var (.iter 105)) hcb.1.1.1.1.1.1.1.1.2 rfl
                                by_cases h6 : idx = 6; · subst h6; exact htr B64 6 tRd6 (.var (.iter 106)) hcb.1.1.1.1.1.1.1.2 (by simp only [SymTerm.eval, envBase, tRd6]; exact hvRd6_ev.symm)
                                by_cases h7 : idx = 7; · subst h7; exact htr B64 7 (.var (.param 128 .w64)) (.var (.iter 107)) hcb.1.1.1.1.1.1.2 rfl
                                by_cases h8 : idx = 8; · subst h8; exact htr B64 8 (.var (.param 0 .w64)) (.var (.iter 108)) hcb.1.1.1.1.1.2 rfl
                                by_cases h9 : idx = 9; · subst h9; exact htr B64 9 (.var (.param 24 .w64)) (.var (.iter 109)) hcb.1.1.1.1.2 rfl
                                by_cases h10 : idx = 10; · subst h10; exact htr B64 10 (.var (.param 32 .w64)) (.var (.iter 110)) hcb.1.1.1.2 rfl
                                by_cases h11 : idx = 11; · subst h11; exact htr B64 11 (.var (.param 88 .w64)) (.var (.iter 111)) hcb.1.1.2 rfl
                                by_cases h12 : idx = 12; · subst h12; exact htr B64 12 (.var (.param 112 .w64)) (.var (.iter 112)) hcb.1.2 rfl
                                by_cases h13 : idx = 13; · subst h13; exact htr B64 13 (.var (.param 120 .w64)) (.var (.iter 113)) hcb.2 rfl
                                have hu : rBaseSeed.get B64 idx = .unknown := by
                                  simp [FpRegs.get, rBaseSeed, tyCode, List.lookup, pair_beq_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
                                rw [hu]; exact Reads.unknown envBase B64 _
                              · exact Reads.unknown envBase (.bits .w128) _
                          -- Step A: `sPre0`
                          have hSafePre0 : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                              (fun _ => True) sPre0 (fun rf => o0.regs.Describes env0 rf) := by
                            have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sPre0 hEnv0_ok (FpRegs.disjoint_nil _)
                              (fun p hp => by
                                have hmem : p ∈ stmtAsyncDsts body := by
                                  rw [hbody]; exact List.mem_append_left _ hp
                                rw [had_eq] at hmem; cases hmem)
                              hfp0
                              (fun op hop => by rw [ho0_ops] at hop; cases hop)
                              (fun vc hvc => by rw [ho0_loops] at hvc; cases hvc)
                            rw [ho0_nex] at h1
                            exact .conseq (regInv_nil _) (regInv_nil _)
                              (fun rf _ => ⟨pcHolds_nil env0, FpRegs.Describes.nil env0 rf⟩)
                              h1 (fun _ h => h.2)
                          -- Step B: `sEpi`
                          have hSafeEpi : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                              (fun rf => rBaseSeed.Describes envBase rf) sEpi (fun _ => True) := by
                            have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sEpi hEnvBase_ok
                              (fun _ _ _ => rfl)
                              (fun p hp => by
                                have hmem : p ∈ stmtAsyncDsts body := by
                                  rw [hbody]; exact List.mem_append_right _ (List.mem_append_right _ hp)
                                rw [had_eq] at hmem; cases hmem)
                              hfpe
                              (fun op hop => by
                                rw [hoe_ops_eq] at hop
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                                rcases hop with rfl | rfl
                                · intro _
                                  have hcell₀ := outputCell_maskCnt (M₀ := M₀) F₀ hcz_lt hcy_lt hcx_lt
                                  obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                                  have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                  have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                                  have hlo : 0 ≤ maskCntAddrZ L cz cy cx := hbounds.1
                                  have hhi : maskCntAddrZ L cz cy cx < 2 ^ 64 := by
                                    have := hbounds.2; simp only [Width.bytes] at this; omega
                                  have haddr_ev : expectedMaskCntAddr.eval envBase = some (maskCntAddrZ L cz cy cx) := by
                                    set m1 : ℤ := (paramInt L 32 .w64 * (cy : ℤ) + (cx : ℤ)) % (2 ^ 64 : ℤ)
                                    set m2 : ℤ := (paramInt L 24 .w64 * (cz : ℤ) + m1) % (2 ^ 64 : ℤ)
                                    set sh : ℤ := (m2 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
                                    have hm1 : m1 % (2 ^ 64 : ℤ) = ((cy : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cx : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                      rw [show m1 % (2 ^ 64 : ℤ) = (paramInt L 32 .w64 * (cy : ℤ) + (cx : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      apply add_mod_eq_of_modEq
                                      · rw [mul_comm (cy : ℤ)]
                                        exact mul_mod_eq_of_modEq (signedBits_w64_mod _ F₀.h32_b.1 F₀.h32_b.2).symm rfl
                                      · rw [mul_one]
                                    have hm2 : m2 % (2 ^ 64 : ℤ) = ((cz : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cx : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                      rw [show m2 % (2 ^ 64 : ℤ) = (paramInt L 24 .w64 * (cz : ℤ) + m1) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      rw [add_assoc]
                                      apply add_mod_eq_of_modEq
                                      · rw [mul_comm (cz : ℤ)]
                                        exact mul_mod_eq_of_modEq (signedBits_w64_mod _ F₀.h24_b.1 F₀.h24_b.2).symm rfl
                                      · exact hm1
                                    have hsh : sh % (2 ^ 64 : ℤ) = (((cz : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cx : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
                                      rw [show sh % (2 ^ 64 : ℤ) = (m2 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      exact mul_mod_eq_of_modEq hm2 rfl
                                    simp only [expectedMaskCntAddr, SymTerm.eval, envBase, Option.bind_eq_bind, Option.bind_some,
                                      Fn2.eval, Fn3.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                                      show (Basic.b = Basic.s) = False from by decide, ↓reduceIte,
                                      show min (2 : ℤ).toNat 64 = 2 from rfl, Option.some.injEq]
                                    have hfin : (toSigned .w64 (paramInt L 0 .w64) + toSigned .w64 sh) % (2 ^ 64 : ℤ) = maskCntAddrZ L cz cy cx % (2 ^ 64 : ℤ) := by
                                      unfold maskCntAddrZ
                                      exact add_mod_eq_of_modEq (toSigned_w64_mod _) ((toSigned_w64_mod sh).trans hsh)
                                    rw [hfin, Int.emod_eq_of_lt hlo hhi]
                                  refine ⟨by decide, maskCntAddrZ L cz cy cx, haddr_ev, fun j hj => ?_⟩
                                  have hj0 : j = 0 := by omega
                                  subst hj0; simp only [Nat.zero_mul, add_zero]
                                  intro sz' s' i' hpre'
                                  have F' := extract_concrete_pre hL hpre'
                                  have htoNat : ((maskCntAddrZ L cz cy cx).toNat : ℤ) = maskCntAddrZ L cz cy cx := Int.toNat_of_nonneg hlo
                                  rw [htoNat]
                                  exact outputCell_maskCnt F' (F'.hgz ▸ hxyz.2.2) (F'.hgy ▸ hxyz.2.1) (F'.hgx ▸ hxyz.1)
                                · intro _
                                  have hcell₀ := outputCell_fullCnt (M₀ := M₀) F₀ hcz_lt hcy_lt hcx_lt
                                  obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                                  have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                  have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                                  have hlo : 0 ≤ fullCntAddrZ L cz cy cx := hbounds.1
                                  have hhi : fullCntAddrZ L cz cy cx < 2 ^ 64 := by
                                    have := hbounds.2; simp only [Width.bytes] at this; omega
                                  have haddr_ev : expectedFullCntAddr.eval envBase = some (fullCntAddrZ L cz cy cx) := by
                                    set m1 : ℤ := (paramInt L 120 .w64 * (cy : ℤ) + (cx : ℤ)) % (2 ^ 64 : ℤ)
                                    set m2 : ℤ := (paramInt L 112 .w64 * (cz : ℤ) + m1) % (2 ^ 64 : ℤ)
                                    set sh : ℤ := (m2 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
                                    have hm1 : m1 % (2 ^ 64 : ℤ) = ((cy : ℤ) * signedBits .w64 (paramInt L 120 .w64) + (cx : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                      rw [show m1 % (2 ^ 64 : ℤ) = (paramInt L 120 .w64 * (cy : ℤ) + (cx : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      apply add_mod_eq_of_modEq
                                      · rw [mul_comm (cy : ℤ)]
                                        exact mul_mod_eq_of_modEq (signedBits_w64_mod _ F₀.h120_b.1 F₀.h120_b.2).symm rfl
                                      · rw [mul_one]
                                    have hm2 : m2 % (2 ^ 64 : ℤ) = ((cz : ℤ) * signedBits .w64 (paramInt L 112 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 120 .w64) + (cx : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                      rw [show m2 % (2 ^ 64 : ℤ) = (paramInt L 112 .w64 * (cz : ℤ) + m1) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      rw [add_assoc]
                                      apply add_mod_eq_of_modEq
                                      · rw [mul_comm (cz : ℤ)]
                                        exact mul_mod_eq_of_modEq (signedBits_w64_mod _ F₀.h112_b.1 F₀.h112_b.2).symm rfl
                                      · exact hm1
                                    have hsh : sh % (2 ^ 64 : ℤ) = (((cz : ℤ) * signedBits .w64 (paramInt L 112 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 120 .w64) + (cx : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
                                      rw [show sh % (2 ^ 64 : ℤ) = (m2 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                      exact mul_mod_eq_of_modEq hm2 rfl
                                    simp only [expectedFullCntAddr, SymTerm.eval, envBase, Option.bind_eq_bind, Option.bind_some,
                                      Fn2.eval, Fn3.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                                      show (Basic.b = Basic.s) = False from by decide, ↓reduceIte,
                                      show min (2 : ℤ).toNat 64 = 2 from rfl, Option.some.injEq]
                                    have hfin : (toSigned .w64 (paramInt L 88 .w64) + toSigned .w64 sh) % (2 ^ 64 : ℤ) = fullCntAddrZ L cz cy cx % (2 ^ 64 : ℤ) := by
                                      unfold fullCntAddrZ
                                      exact add_mod_eq_of_modEq (toSigned_w64_mod _) ((toSigned_w64_mod sh).trans hsh)
                                    rw [hfin, Int.emod_eq_of_lt hlo hhi]
                                  refine ⟨by decide, fullCntAddrZ L cz cy cx, haddr_ev, fun j hj => ?_⟩
                                  have hj0 : j = 0 := by omega
                                  subst hj0; simp only [Nat.zero_mul, add_zero]
                                  intro sz' s' i' hpre'
                                  have F' := extract_concrete_pre hL hpre'
                                  have htoNat : ((fullCntAddrZ L cz cy cx).toNat : ℤ) = fullCntAddrZ L cz cy cx := Int.toNat_of_nonneg hlo
                                  rw [htoNat]
                                  exact outputCell_fullCnt F' (F'.hgz ▸ hxyz.2.2) (F'.hgy ▸ hxyz.2.1) (F'.hgx ▸ hxyz.1))
                              (fun vc hvc => by rw [hoe_loops] at hvc; cases hvc)
                            rw [hoe_ex] at h1
                            exact .conseq (regInv_nil _) (regInv_nil _)
                              (fun rf h => ⟨pcHolds_nil envBase, h⟩) h1 (fun _ hf => False.elim hf)
                          -- Step C: `ite c7 .skip (seq sPre1 (doWhile (seq sBodyMain sLatch) c1119))`
                          have hSafeMid : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                              (fun rf => o0.regs.Describes env0 rf)
                              (.ite c7 .skip (.seq sPre1 (.doWhile (.seq sBodyMain sLatch) c1119)))
                              (fun rf => rBaseSeed.Describes envBase rf) := by
                            apply SafeStmt.ite (regInv_nil _)
                            · exact .conseq (regInv_nil _) (regInv_nil _)
                                (fun rf ⟨hd, _⟩ => hBaseOfPre o0.regs rf ho0_base hd)
                                (.skip (regInv_nil _)) (fun _ h => h)
                            · by_cases hp7_zero : vP7 = 0
                              · obtain ⟨hLk_nov, hN_pos, hR5_eq⟩ := hvP7_zero hp7_zero
                                set N : ℕ := Tensor.cdiv sz₀.Lk 128
                                have hN_lt24 : N < 2 ^ 24 := by dsimp [N, Tensor.cdiv]; omega
                                let envLoop (k c0 c1 : ℕ) : Var → Option ℤ := fun v =>
                                  match v with
                                  | .iter 0 => some ((2 ^ 32 - ((N - k : ℕ) : ℤ)) % (2 ^ 32 : ℤ))
                                  | .iter 1 => some (c0 : ℤ)
                                  | .iter 2 => some (c1 : ℤ)
                                  | _ => envBase v
                                have hEnvLoop_ok : ∀ k c0 c1, FpEnvOk (L.cta c.val) tx (envLoop k c0 c1) := fun k c0 c1 => {
                                  noInit := fun _ _ => rfl
                                  sreg32 := fun sr hw v hv z hz => hEnvBase_ok.sreg32 sr hw v hv z hz
                                  sreg64 := fun sr hw v hv z hz => hEnvBase_ok.sreg64 sr hw v hv z hz
                                  param := fun off w v hv z hz => hEnvBase_ok.param off w v hv z hz
                                }
                                let LoopInv : RegFile 𝕜 → Prop := fun rf =>
                                  ∃ k c0 c1 : ℕ, k < N ∧ c0 ≤ k ∧ c1 ≤ k ∧ rLoopSeed.Describes (envLoop k c0 c1) rf
                                let PostBody : RegFile 𝕜 → Prop := fun rf =>
                                  ∃ k c0 c1 : ℕ, k < N ∧ c0 ≤ k + 1 ∧ c1 ≤ k + 1 ∧ rLoopSeed.Describes (envLoop k c0 c1) rf
                                let PostLatch : RegFile 𝕜 → Prop := fun rf =>
                                  ∃ k c0 c1 : ℕ, k < N ∧ c0 ≤ k + 1 ∧ c1 ≤ k + 1 ∧
                                    rLoopSeed.Describes (envLoop (k + 1) c0 c1) rf ∧
                                    Reads (envLoop k c0 c1) .pred (.const (if k + 1 ≠ N then 1 else 0)) (rf.get ⟨1119⟩)
                                -- Helper: `rLoopSeed.Describes` from base preservation + 3 loop regs
                                have hLoopDescOf : ∀ {env₁ env₂ : Var → Option ℤ} {r : FpRegs} {rf : RegFile 𝕜},
                                    (∀ k c0 c1, env₂ = envLoop k c0 c1 → True) →
                                    rBaseSeed.Describes env₂ rf →
                                    Reads env₂ B32 (.var (.iter 0)) (rf.get ⟨158⟩) →
                                    Reads env₂ B32 (.var (.iter 1)) (rf.get ⟨160⟩) →
                                    Reads env₂ B32 (.var (.iter 2)) (rf.get ⟨161⟩) →
                                    rLoopSeed.Describes env₂ rf := by
                                  intro env₁ env₂ r rf _ hbase h158 h160 h161 τ idx
                                  cases τ with
                                  | pred => exact Reads.unknown env₂ .pred _
                                  | bits w =>
                                    cases w
                                    · exact Reads.unknown env₂ (.bits .w8) _
                                    · exact Reads.unknown env₂ (.bits .w16) _
                                    · by_cases hi158 : idx = 158; · subst hi158; exact h158
                                      by_cases hi160 : idx = 160; · subst hi160; exact h160
                                      by_cases hi161 : idx = 161; · subst hi161; exact h161
                                      have heq : rLoopSeed.get B32 idx = rBaseSeed.get B32 idx := by
                                        simp [FpRegs.get, rLoopSeed, tyCode, List.lookup, pair_beq_eq, hi158, hi160, hi161]
                                      rw [heq]; exact hbase B32 idx
                                    · have heq : rLoopSeed.get B64 idx = rBaseSeed.get B64 idx := by
                                        simp [FpRegs.get, rLoopSeed, tyCode, List.lookup, pair_beq_eq]
                                      rw [heq]; exact hbase B64 idx
                                    · exact Reads.unknown env₂ (.bits .w128) _
                                have hBaseSwitch : ∀ {k₁ c0₁ c1₁ k₂ c0₂ c1₂ : ℕ} {rf : RegFile 𝕜},
                                    rBaseSeed.Describes (envLoop k₁ c0₁ c1₁) rf →
                                    rBaseSeed.Describes (envLoop k₂ c0₂ c1₂) rf := by
                                  intro k₁ c0₁ c1₁ k₂ c0₂ c1₂ rf hd τ idx
                                  have heq : (rBaseSeed.get τ idx).eval (envLoop k₂ c0₂ c1₂) =
                                      (rBaseSeed.get τ idx).eval (envLoop k₁ c0₁ c1₁) := by
                                    cases hlk : rBaseSeed.lookup (tyCode τ, idx) with
                                    | none => simp [FpRegs.get, hlk, SymTerm.eval]
                                    | some t =>
                                      have hmem : ((tyCode τ, idx), t) ∈ rBaseSeed := by
                                        revert hlk; generalize rBaseSeed = l
                                        induction l with
                                        | nil => intro h; cases h
                                        | cons kv rest ih =>
                                          intro h; simp only [List.lookup] at h
                                          cases hk : ((tyCode τ, idx) == kv.1) with
                                          | true =>
                                            rw [hk] at h; injection h with hteq
                                            rw [show ((tyCode τ, idx), t) = kv from Prod.ext (beq_iff_eq.mp hk) hteq.symm]
                                            exact List.mem_cons_self
                                          | false => rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
                                      have hget : rBaseSeed.get τ idx = t := by simp [FpRegs.get, hlk]
                                      rw [hget]
                                      simp only [rBaseSeed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                                      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                                        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                                  exact reads_congr_eval (hd τ idx) heq
                                have hBaseToLoop : ∀ {k c0 c1 : ℕ} {rf : RegFile 𝕜},
                                    rBaseSeed.Describes envBase rf →
                                    rBaseSeed.Describes (envLoop k c0 c1) rf := by
                                  intro k c0 c1 rf hd τ idx
                                  have heq : (rBaseSeed.get τ idx).eval (envLoop k c0 c1) = (rBaseSeed.get τ idx).eval envBase := by
                                    cases hlk : rBaseSeed.lookup (tyCode τ, idx) with
                                    | none => simp [FpRegs.get, hlk, SymTerm.eval]
                                    | some t =>
                                      have hmem : ((tyCode τ, idx), t) ∈ rBaseSeed := by
                                        revert hlk; generalize rBaseSeed = l
                                        induction l with
                                        | nil => intro h; cases h
                                        | cons kv rest ih =>
                                          intro h; simp only [List.lookup] at h
                                          cases hk : ((tyCode τ, idx) == kv.1) with
                                          | true =>
                                            rw [hk] at h; injection h with hteq
                                            rw [show ((tyCode τ, idx), t) = kv from Prod.ext (beq_iff_eq.mp hk) hteq.symm]
                                            exact List.mem_cons_self
                                          | false => rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
                                      have hget : rBaseSeed.get τ idx = t := by simp [FpRegs.get, hlk]
                                      rw [hget]
                                      simp only [rBaseSeed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                                      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                                        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                                  exact reads_congr_eval (hd τ idx) heq
                                have hLoopToBase : ∀ {k c0 c1 : ℕ} {rf : RegFile 𝕜},
                                    rLoopSeed.Describes (envLoop k c0 c1) rf →
                                    rBaseSeed.Describes envBase rf := by
                                  intro k c0 c1 rf hd τ idx
                                  cases hlk : rBaseSeed.lookup (tyCode τ, idx) with
                                  | none =>
                                    simp only [FpRegs.get, hlk, Option.getD_none]
                                    exact Reads.unknown envBase τ _
                                  | some t =>
                                    have hmem : ((tyCode τ, idx), t) ∈ rBaseSeed := by
                                      revert hlk; generalize rBaseSeed = l
                                      induction l with
                                      | nil => intro h; cases h
                                      | cons kv rest ih =>
                                        intro h; simp only [List.lookup] at h
                                        cases hk : ((tyCode τ, idx) == kv.1) with
                                        | true =>
                                          rw [hk] at h; injection h with hteq
                                          rw [show ((tyCode τ, idx), t) = kv from Prod.ext (beq_iff_eq.mp hk) hteq.symm]
                                          exact List.mem_cons_self
                                        | false => rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
                                    have hget : rBaseSeed.get τ idx = t := by simp [FpRegs.get, hlk]
                                    have hgetL : rLoopSeed.get τ idx = t := by
                                      simp only [rBaseSeed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                                      rcases hmem with ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ |
                                        ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ | ⟨⟨h1a, h1b⟩, rfl⟩ <;>
                                        (simp only [FpRegs.get, rLoopSeed, rBaseSeed, List.cons_append, List.nil_append, List.lookup] at hlk ⊢;
                                         rw [h1a, h1b]; rfl)
                                    have hev : t.eval envBase = t.eval (envLoop k c0 c1) := by
                                      simp only [rBaseSeed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                                      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                                        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                                    rw [hget]
                                    exact reads_congr_eval (hgetL ▸ hd τ idx) hev
                                cases hbm : sBodyMain with
                                | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                | seq n1 bm1 =>
                                  cases bm1 with
                                  | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                  | seq n2 bm2 =>
                                    cases bm2 with
                                    | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                    | seq n3 bm3 =>
                                      cases bm3 with
                                      | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                      | seq n4 bm4 =>
                                        cases bm4 with
                                        | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                        | seq n5 bm5 =>
                                          cases bm5 with
                                          | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                          | seq n6 bm6 =>
                                            cases bm6 with
                                            | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                            | seq i1326 bm7 =>
                                              cases bm7 with
                                              | skip | instr _ | seq _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                              | ite c1114 s1114t s1114f =>
                                                cases s1114t with
                                                | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                | skip =>
                                                  cases s1114f with
                                                  | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                  | seq n7 bm8 =>
                                                    cases bm8 with
                                                    | skip | instr _ | seq _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                    | ite c1117 s1117t sMask =>
                                                      cases s1117t with
                                                      | skip | instr _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                      | seq i1340 bm9 =>
                                                        cases bm9 with
                                                        | skip | instr _ | seq _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                        | ite c1118 s1118t sFull =>
                                                          cases s1118t with
                                                          | instr _ | seq _ _ | ite _ _ _ | doWhile _ _ => rw [hbm] at hMainChk; simp at hMainChk
                                                          | skip =>
                                                            rw [hbm] at hMainChk
                                                            simp only [Bool.and_eq_true] at hMainChk
                                                            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩, hi1326⟩, hn7⟩, hi1340⟩, hMaskChk⟩, hFullChk⟩ := hMainChk
                                                            have hNgPres : ∀ (s : Stmt), checkNgBlock s = true →
                                                                (∀ p ∈ stmtAsyncDsts s, p ∈ ([] : List (Ty × Nat))) →
                                                                SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                  LoopInv s LoopInv := by
                                                              intro s hng hads
                                                              simp only [checkNgBlock, Bool.and_eq_true] at hng
                                                              apply SafeStmt.of_nonGlobal hb32 s hng.1 hads (regInv_nil _)
                                                              intro rf rf' hag ⟨k, c0, c1, hk, hc0, hc1, hd⟩
                                                              refine ⟨k, c0, c1, hk, hc0, hc1, fun τ idx => ?_⟩
                                                              cases hlk : rLoopSeed.lookup (tyCode τ, idx) with
                                                              | none =>
                                                                simp only [FpRegs.get, hlk, Option.getD_none]
                                                                exact Reads.unknown _ τ _
                                                              | some t =>
                                                                have hkin : (τ, idx) ∈ keepKeys := by
                                                                  cases τ with
                                                                  | pred => simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq] at hlk
                                                                  | bits w =>
                                                                    cases w
                                                                    · simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq] at hlk
                                                                    · simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq] at hlk
                                                                    · by_cases h158 : idx = 158; · subst h158; decide
                                                                      by_cases h160 : idx = 160; · subst h160; decide
                                                                      by_cases h161 : idx = 161; · subst h161; decide
                                                                      by_cases h2 : idx = 2; · subst h2; decide
                                                                      simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq, h158, h160, h161, h2] at hlk
                                                                    · by_cases h1 : idx = 1; · subst h1; decide
                                                                      by_cases h2 : idx = 2; · subst h2; decide
                                                                      by_cases h3 : idx = 3; · subst h3; decide
                                                                      by_cases h4 : idx = 4; · subst h4; decide
                                                                      by_cases h5 : idx = 5; · subst h5; decide
                                                                      by_cases h6 : idx = 6; · subst h6; decide
                                                                      by_cases h7 : idx = 7; · subst h7; decide
                                                                      by_cases h8 : idx = 8; · subst h8; decide
                                                                      by_cases h9 : idx = 9; · subst h9; decide
                                                                      by_cases h10 : idx = 10; · subst h10; decide
                                                                      by_cases h11 : idx = 11; · subst h11; decide
                                                                      by_cases h12 : idx = 12; · subst h12; decide
                                                                      by_cases h13 : idx = 13; · subst h13; decide
                                                                      simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at hlk
                                                                    · simp [rLoopSeed, rBaseSeed, tyCode, List.lookup, pair_beq_eq] at hlk
                                                                have hnot : (τ, idx) ∉ stmtDsts s := by
                                                                  intro hmem
                                                                  have hall := List.all_eq_true.mp hng.2 (τ, idx) hkin
                                                                  simp [hmem] at hall
                                                                rw [hag τ ⟨idx⟩ hnot]
                                                                exact hd τ idx
                                                            -- Prove `sMask` (`LoopInv → PostBody`)
                                                            have hSafeMask : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                LoopInv sMask PostBody := by
                                                              cases hfpm : fpExecStmt [] [] rLoopSeed [] sMask with
                                                              | none => rw [hfpm] at hMaskChk; simp at hMaskChk
                                                              | some om =>
                                                                rw [hfpm] at hMaskChk
                                                                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hMaskChk
                                                                obtain ⟨⟨⟨⟨⟨⟨hom_nex, hom_loops⟩, hom_base⟩, hom_r158⟩, hom_r160⟩, hom_r161⟩, hom_ops⟩ := hMaskChk
                                                                obtain ⟨ms, hom_ops_eq⟩ := singleStoreOp_eq hom_ops
                                                                have hEx : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                    (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1) ∧ rLoopSeed.Describes (envLoop x.1 x.2.1 x.2.2) rf)
                                                                    sMask
                                                                    (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1) ∧ PostBody rf) := by
                                                                  apply SafeStmt.existsPre
                                                                  rintro ⟨k, c0, c1⟩
                                                                  apply SafeStmt.purePre (regInv_nil _) (regInv_nil _)
                                                                  rintro ⟨hk, hc0, hc1⟩
                                                                  dsimp only at hk hc0 hc1
                                                                  have hc0_lt : c0 < N := by omega
                                                                  have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sMask (hEnvLoop_ok k c0 c1)
                                                                    (fun _ _ _ => rfl)
                                                                    (fun p hp => by
                                                                      have hmem : p ∈ stmtAsyncDsts body := by
                                                                        rw [hbody, hbm]
                                                                        simp only [stmtAsyncDsts, List.mem_append]; tauto
                                                                      rw [had_eq] at hmem; cases hmem)
                                                                    hfpm
                                                                    (fun op hop => by
                                                                      rw [hom_ops_eq, List.mem_singleton] at hop; subst hop
                                                                      intro _
                                                                      have hcell₀ := outputCell_maskIdx (M₀ := M₀) F₀ hcz_lt hcy_lt hcx_lt hc0_lt
                                                                      obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                                                                      have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                                                      have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                                                                      have hlo : 0 ≤ maskIdxAddrZ L cz cy cx c0 := hbounds.1
                                                                      have hhi : maskIdxAddrZ L cz cy cx c0 < 2 ^ 64 := by
                                                                        have := hbounds.2; simp only [Width.bytes] at this; omega
                                                                      have haddr_ev : expectedMaskAddr.eval (envLoop k c0 c1) = some (maskIdxAddrZ L cz cy cx c0) := by
                                                                        have hmodC0 : (c0 : ℤ) % (2 ^ 32 : ℤ) = (c0 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                                                                        have htsC0 : toSigned .w32 (c0 : ℤ) = (c0 : ℤ) := by
                                                                          unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                        have hcvtC0 : toSigned .w32 (c0 : ℤ) % (2 ^ 64 : ℤ) = (c0 : ℤ) := by
                                                                          rw [htsC0]; exact Int.emod_eq_of_lt (by omega) (by omega)
                                                                        have hmodC0_64 : (c0 : ℤ) % (2 ^ 64 : ℤ) = (c0 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                                                                        set s1 : ℤ := (toSigned .w64 vRd4 + toSigned .w64 (c0 : ℤ)) % (2 ^ 64 : ℤ)
                                                                        set sh : ℤ := (s1 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
                                                                        have hs1 : s1 % (2 ^ 64 : ℤ) = ((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (cx : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (c0 : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                                                          rw [show s1 % (2 ^ 64 : ℤ) = (toSigned .w64 vRd4 + toSigned .w64 (c0 : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                                                          rw [mul_one]
                                                                          exact add_mod_eq_of_modEq ((toSigned_w64_mod vRd4).trans hvRd4_mod) (toSigned_w64_mod _)
                                                                        have hsh : sh % (2 ^ 64 : ℤ) = (((cz : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (cx : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (c0 : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
                                                                          rw [show sh % (2 ^ 64 : ℤ) = (s1 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                                                          exact mul_mod_eq_of_modEq hs1 rfl
                                                                        simp only [expectedMaskAddr, SymTerm.eval, envLoop, envBase, Option.bind_eq_bind, Option.bind_some,
                                                                          Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                                                                          show (Basic.b = Basic.s) = False from by decide, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
                                                                          hmodC0, hcvtC0, hmodC0_64, show min (2 : ℤ).toNat 64 = 2 from rfl, Option.some.injEq]
                                                                        have hfin : (toSigned .w64 (paramInt L 40 .w64) + toSigned .w64 sh) % (2 ^ 64 : ℤ) = maskIdxAddrZ L cz cy cx c0 % (2 ^ 64 : ℤ) := by
                                                                          unfold maskIdxAddrZ
                                                                          exact add_mod_eq_of_modEq (toSigned_w64_mod _) ((toSigned_w64_mod sh).trans hsh)
                                                                        rw [hfin, Int.emod_eq_of_lt hlo hhi]
                                                                      refine ⟨by decide, maskIdxAddrZ L cz cy cx c0, haddr_ev, fun j hj => ?_⟩
                                                                      have hj0 : j = 0 := by omega
                                                                      subst hj0; simp only [Nat.zero_mul, add_zero]
                                                                      intro sz' s' i' hpre'
                                                                      have F' := extract_concrete_pre hL hpre'
                                                                      have hLkEq : sz'.Lk = sz₀.Lk := by
                                                                        have := F'.h180_eq.symm.trans F₀.h180_eq; omega
                                                                      have htoNat : ((maskIdxAddrZ L cz cy cx c0).toNat : ℤ) = maskIdxAddrZ L cz cy cx c0 := Int.toNat_of_nonneg hlo
                                                                      rw [htoNat]
                                                                      exact outputCell_maskIdx F' (F'.hgz ▸ hxyz.2.2) (F'.hgy ▸ hxyz.2.1) (F'.hgx ▸ hxyz.1) (hLkEq ▸ hc0_lt))
                                                                    (fun vc hvc => by rw [hom_loops] at hvc; cases hvc)
                                                                  rw [hom_nex] at h1
                                                                  refine .conseq (regInv_nil _) (regInv_nil _)
                                                                    (fun rf h => ⟨pcHolds_nil _, h⟩) h1 (fun rf ⟨_, hd⟩ => ?_)
                                                                  have hinc : (expectedInc 1).eval (envLoop k c0 c1) = some (((c0 + 1 : ℕ) : ℤ)) := by
                                                                    have htsC : toSigned .w32 (c0 : ℤ) = (c0 : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                    have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
                                                                    simp only [expectedInc, SymTerm.eval, envLoop, Option.bind_eq_bind, Option.bind_some,
                                                                      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, htsC, hts1, Option.some.injEq]
                                                                    have : (c0 : ℤ) + 1 = ((c0 + 1 : ℕ) : ℤ) := by omega
                                                                    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                                                                  have hr158 : Reads (envLoop k c0 c1) B32 (.var (.iter 0)) (rf.get ⟨158⟩) :=
                                                                    (symTermEq_iff _ _).mp hom_r158 ▸ hd B32 158
                                                                  have hr160 : Reads (envLoop k c0 c1) B32 (expectedInc 1) (rf.get ⟨160⟩) :=
                                                                    (symTermEq_iff _ _).mp hom_r160 ▸ hd B32 160
                                                                  have hr161 : Reads (envLoop k c0 c1) B32 (.var (.iter 2)) (rf.get ⟨161⟩) :=
                                                                    (symTermEq_iff _ _).mp hom_r161 ▸ hd B32 161
                                                                  refine ⟨k, c0 + 1, c1, hk, by omega, by omega,
                                                                    hLoopDescOf (env₁ := envLoop k c0 c1) (r := om.regs) (fun _ _ _ _ => trivial)
                                                                      (hBaseSwitch (describes_of_checkPreservesBase hom_base hd))
                                                                      (reads_congr_eval hr158 rfl)
                                                                      (reads_congr_eval hr160 (by simp only [SymTerm.eval, envLoop]; exact hinc.symm))
                                                                      (reads_congr_eval hr161 rfl)⟩
                                                                exact .conseq (regInv_nil _) (regInv_nil _)
                                                                  (fun rf ⟨k, c0, c1, hk, hc0, hc1, hd⟩ => ⟨(k, c0, c1), ⟨hk, hc0, hc1⟩, hd⟩)
                                                                  hEx (fun _ ⟨_, _, h⟩ => h)
                                                            -- Prove `sFull` (`LoopInv → PostBody`)
                                                            have hSafeFull : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                LoopInv sFull PostBody := by
                                                              cases hfpf : fpExecStmt [] [] rLoopSeed [] sFull with
                                                              | none => rw [hfpf] at hFullChk; simp at hFullChk
                                                              | some ofu =>
                                                                rw [hfpf] at hFullChk
                                                                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hFullChk
                                                                obtain ⟨⟨⟨⟨⟨⟨hofu_nex, hofu_loops⟩, hofu_base⟩, hofu_r158⟩, hofu_r160⟩, hofu_r161⟩, hofu_ops⟩ := hFullChk
                                                                obtain ⟨fs, hofu_ops_eq⟩ := singleStoreOp_eq hofu_ops
                                                                have hEx : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                    (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1) ∧ rLoopSeed.Describes (envLoop x.1 x.2.1 x.2.2) rf)
                                                                    sFull
                                                                    (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1) ∧ PostBody rf) := by
                                                                  apply SafeStmt.existsPre
                                                                  rintro ⟨k, c0, c1⟩
                                                                  apply SafeStmt.purePre (regInv_nil _) (regInv_nil _)
                                                                  rintro ⟨hk, hc0, hc1⟩
                                                                  dsimp only at hk hc0 hc1
                                                                  have hc1_lt : c1 < N := by omega
                                                                  have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sFull (hEnvLoop_ok k c0 c1)
                                                                    (fun _ _ _ => rfl)
                                                                    (fun p hp => by
                                                                      have hmem : p ∈ stmtAsyncDsts body := by
                                                                        rw [hbody, hbm]
                                                                        simp only [stmtAsyncDsts, List.mem_append]; tauto
                                                                      rw [had_eq] at hmem; cases hmem)
                                                                    hfpf
                                                                    (fun op hop => by
                                                                      rw [hofu_ops_eq, List.mem_singleton] at hop; subst hop
                                                                      intro _
                                                                      have hcell₀ := outputCell_fullIdx (M₀ := M₀) F₀ hcz_lt hcy_lt hcx_lt hc1_lt
                                                                      obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                                                                      have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                                                      have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                                                                      have hlo : 0 ≤ fullIdxAddrZ L cz cy cx c1 := hbounds.1
                                                                      have hhi : fullIdxAddrZ L cz cy cx c1 < 2 ^ 64 := by
                                                                        have := hbounds.2; simp only [Width.bytes] at this; omega
                                                                      have haddr_ev : expectedFullAddr.eval (envLoop k c0 c1) = some (fullIdxAddrZ L cz cy cx c1) := by
                                                                        have hmodC1 : (c1 : ℤ) % (2 ^ 32 : ℤ) = (c1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                                                                        have htsC1 : toSigned .w32 (c1 : ℤ) = (c1 : ℤ) := by
                                                                          unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                        have hcvtC1 : toSigned .w32 (c1 : ℤ) % (2 ^ 64 : ℤ) = (c1 : ℤ) := by
                                                                          rw [htsC1]; exact Int.emod_eq_of_lt (by omega) (by omega)
                                                                        have hmodC1_64 : (c1 : ℤ) % (2 ^ 64 : ℤ) = (c1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                                                                        set s1 : ℤ := (toSigned .w64 vRd6 + toSigned .w64 (c1 : ℤ)) % (2 ^ 64 : ℤ)
                                                                        set sh : ℤ := (s1 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
                                                                        have hs1 : s1 % (2 ^ 64 : ℤ) = ((cz : ℤ) * signedBits .w64 (paramInt L 152 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 160 .w64) + (cx : ℤ) * signedBits .w64 (paramInt L 168 .w64) + (c1 : ℤ) * 1) % (2 ^ 64 : ℤ) := by
                                                                          rw [show s1 % (2 ^ 64 : ℤ) = (toSigned .w64 vRd6 + toSigned .w64 (c1 : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                                                          rw [mul_one]
                                                                          exact add_mod_eq_of_modEq ((toSigned_w64_mod vRd6).trans hvRd6_mod) (toSigned_w64_mod _)
                                                                        have hsh : sh % (2 ^ 64 : ℤ) = (((cz : ℤ) * signedBits .w64 (paramInt L 152 .w64) + (cy : ℤ) * signedBits .w64 (paramInt L 160 .w64) + (cx : ℤ) * signedBits .w64 (paramInt L 168 .w64) + (c1 : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
                                                                          rw [show sh % (2 ^ 64 : ℤ) = (s1 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
                                                                          exact mul_mod_eq_of_modEq hs1 rfl
                                                                        simp only [expectedFullAddr, SymTerm.eval, envLoop, envBase, Option.bind_eq_bind, Option.bind_some,
                                                                          Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                                                                          show (Basic.b = Basic.s) = False from by decide, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
                                                                          hmodC1, hcvtC1, hmodC1_64, show min (2 : ℤ).toNat 64 = 2 from rfl, Option.some.injEq]
                                                                        have hfin : (toSigned .w64 (paramInt L 128 .w64) + toSigned .w64 sh) % (2 ^ 64 : ℤ) = fullIdxAddrZ L cz cy cx c1 % (2 ^ 64 : ℤ) := by
                                                                          unfold fullIdxAddrZ
                                                                          exact add_mod_eq_of_modEq (toSigned_w64_mod _) ((toSigned_w64_mod sh).trans hsh)
                                                                        rw [hfin, Int.emod_eq_of_lt hlo hhi]
                                                                      refine ⟨by decide, fullIdxAddrZ L cz cy cx c1, haddr_ev, fun j hj => ?_⟩
                                                                      have hj0 : j = 0 := by omega
                                                                      subst hj0; simp only [Nat.zero_mul, add_zero]
                                                                      intro sz' s' i' hpre'
                                                                      have F' := extract_concrete_pre hL hpre'
                                                                      have hLkEq : sz'.Lk = sz₀.Lk := by
                                                                        have := F'.h180_eq.symm.trans F₀.h180_eq; omega
                                                                      have htoNat : ((fullIdxAddrZ L cz cy cx c1).toNat : ℤ) = fullIdxAddrZ L cz cy cx c1 := Int.toNat_of_nonneg hlo
                                                                      rw [htoNat]
                                                                      exact outputCell_fullIdx F' (F'.hgz ▸ hxyz.2.2) (F'.hgy ▸ hxyz.2.1) (F'.hgx ▸ hxyz.1) (hLkEq ▸ hc1_lt))
                                                                    (fun vc hvc => by rw [hofu_loops] at hvc; cases hvc)
                                                                  rw [hofu_nex] at h1
                                                                  refine .conseq (regInv_nil _) (regInv_nil _)
                                                                    (fun rf h => ⟨pcHolds_nil _, h⟩) h1 (fun rf ⟨_, hd⟩ => ?_)
                                                                  have hinc : (expectedInc 2).eval (envLoop k c0 c1) = some (((c1 + 1 : ℕ) : ℤ)) := by
                                                                    have htsC : toSigned .w32 (c1 : ℤ) = (c1 : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                    have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
                                                                    simp only [expectedInc, SymTerm.eval, envLoop, Option.bind_eq_bind, Option.bind_some,
                                                                      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, htsC, hts1, Option.some.injEq]
                                                                    have : (c1 : ℤ) + 1 = ((c1 + 1 : ℕ) : ℤ) := by omega
                                                                    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                                                                  have hr158 : Reads (envLoop k c0 c1) B32 (.var (.iter 0)) (rf.get ⟨158⟩) :=
                                                                    (symTermEq_iff _ _).mp hofu_r158 ▸ hd B32 158
                                                                  have hr160 : Reads (envLoop k c0 c1) B32 (.var (.iter 1)) (rf.get ⟨160⟩) :=
                                                                    (symTermEq_iff _ _).mp hofu_r160 ▸ hd B32 160
                                                                  have hr161 : Reads (envLoop k c0 c1) B32 (expectedInc 2) (rf.get ⟨161⟩) :=
                                                                    (symTermEq_iff _ _).mp hofu_r161 ▸ hd B32 161
                                                                  refine ⟨k, c0, c1 + 1, hk, by omega, by omega,
                                                                    hLoopDescOf (env₁ := envLoop k c0 c1) (r := ofu.regs) (fun _ _ _ _ => trivial)
                                                                      (hBaseSwitch (describes_of_checkPreservesBase hofu_base hd))
                                                                      (reads_congr_eval hr158 rfl)
                                                                      (reads_congr_eval hr160 rfl)
                                                                      (reads_congr_eval hr161 (by simp only [SymTerm.eval, envLoop]; exact hinc.symm))⟩
                                                                exact .conseq (regInv_nil _) (regInv_nil _)
                                                                  (fun rf ⟨k, c0, c1, hk, hc0, hc1, hd⟩ => ⟨(k, c0, c1), ⟨hk, hc0, hc1⟩, hd⟩)
                                                                  hEx (fun _ ⟨_, _, h⟩ => h)
                                                            -- Compose `sBodyMain`: `LoopInv → PostBody`
                                                            have hSkipPB : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                LoopInv .skip PostBody :=
                                                              .conseq (regInv_nil _) (regInv_nil _) (fun _ h => h) (.skip (regInv_nil _))
                                                                (fun _ ⟨k, c0, c1, hk, hc0, hc1, hd⟩ => ⟨k, c0, c1, hk, by omega, by omega, hd⟩)
                                                            have hSafeMain : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                LoopInv sBodyMain PostBody := by
                                                              rw [hbm]
                                                              have had_sub : ∀ (s : Stmt), (∀ p ∈ stmtAsyncDsts s, p ∈ stmtAsyncDsts body) → ∀ p ∈ stmtAsyncDsts s, p ∈ ([] : List (Ty × Nat)) :=
                                                                fun s hs p hp => by have := hs p hp; rw [had_eq] at this; exact this
                                                              refine .seq (hNgPres n1 hn1 (had_sub n1 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres n2 hn2 (had_sub n2 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres n3 hn3 (had_sub n3 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres n4 hn4 (had_sub n4 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres n5 hn5 (had_sub n5 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres n6 hn6 (had_sub n6 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .seq (hNgPres i1326 hi1326 (had_sub i1326 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_
                                                              refine .ite (regInv_nil _)
                                                                (.conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1) hSkipPB (fun _ h => h)) ?_
                                                              refine .conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1)
                                                                (.seq (hNgPres n7 hn7 (had_sub n7 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_)
                                                                (fun _ h => h)
                                                              refine .ite (regInv_nil _) ?_
                                                                (.conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1) hSafeMask (fun _ h => h))
                                                              refine .conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1)
                                                                (.seq (hNgPres i1340 hi1340 (had_sub i1340 fun p hp => by rw [hbody, hbm]; simp only [stmtAsyncDsts, List.mem_append]; tauto)) ?_)
                                                                (fun _ h => h)
                                                              exact .ite (regInv_nil _)
                                                                (.conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1) hSkipPB (fun _ h => h))
                                                                (.conseq (regInv_nil _) (regInv_nil _) (fun _ h => h.1) hSafeFull (fun _ h => h))
                                                            -- Prove `sLatch`: `PostBody → PostLatch`
                                                            have hSafeLatch : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                PostBody sLatch PostLatch := by
                                                              have hEx : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                  (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 + 1 ∧ x.2.2 ≤ x.1 + 1) ∧ rLoopSeed.Describes (envLoop x.1 x.2.1 x.2.2) rf)
                                                                  sLatch
                                                                  (fun rf => ∃ x : ℕ × ℕ × ℕ, (x.1 < N ∧ x.2.1 ≤ x.1 + 1 ∧ x.2.2 ≤ x.1 + 1) ∧ PostLatch rf) := by
                                                                apply SafeStmt.existsPre
                                                                rintro ⟨k, c0, c1⟩
                                                                apply SafeStmt.purePre (regInv_nil _) (regInv_nil _)
                                                                rintro ⟨hk, hc0, hc1⟩
                                                                dsimp only at hk hc0 hc1
                                                                have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sLatch (hEnvLoop_ok k c0 c1)
                                                                  (fun _ _ _ => rfl)
                                                                  (fun p hp => by
                                                                    have hmem : p ∈ stmtAsyncDsts body := by
                                                                      rw [hbody]; simp only [stmtAsyncDsts, List.mem_append]; tauto
                                                                    rw [had_eq] at hmem; cases hmem)
                                                                  hfpl
                                                                  (fun op hop => by rw [hol_ops] at hop; cases hop)
                                                                  (fun vc hvc => by rw [hol_loops] at hvc; cases hvc)
                                                                rw [hol_nex] at h1
                                                                refine .conseq (regInv_nil _) (regInv_nil _)
                                                                  (fun rf h => ⟨pcHolds_nil _, h⟩) h1 (fun rf ⟨_, hd⟩ => ?_)
                                                                have hr158_next : (expectedInc 0).eval (envLoop k c0 c1) =
                                                                    some ((2 ^ 32 - ((N - (k + 1) : ℕ) : ℤ)) % (2 ^ 32 : ℤ)) := by
                                                                  have hcur : (2 ^ 32 - ((N - k : ℕ) : ℤ)) % (2 ^ 32 : ℤ) = 2 ^ 32 - ((N - k : ℕ) : ℤ) :=
                                                                    Int.emod_eq_of_lt (by omega) (by omega)
                                                                  have htsCur : toSigned .w32 ((2 ^ 32 - ((N - k : ℕ) : ℤ)) % (2 ^ 32 : ℤ)) = -((N - k : ℕ) : ℤ) := by
                                                                    rw [hcur]; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                  have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
                                                                  simp only [expectedInc, SymTerm.eval, envLoop, Option.bind_eq_bind, Option.bind_some,
                                                                    Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, htsCur, hts1, Option.some.injEq]
                                                                  have heq : -((N - k : ℕ) : ℤ) + 1 = (2 ^ 32 - ((N - (k + 1) : ℕ) : ℤ)) + (-1) * 2 ^ 32 := by omega
                                                                  rw [heq, Int.add_mul_emod_self_right]
                                                                have hp1119_ev : expectedLatchPred.eval (envLoop k c0 c1) = some (if k + 1 ≠ N then 1 else 0) := by
                                                                  simp only [expectedLatchPred, SymTerm.eval, Option.bind_eq_bind]
                                                                  change ((expectedInc 0).eval (envLoop k c0 c1)).bind (fun a =>
                                                                    Fn2.eval (.setp .ne ⟨.b, .w32⟩) a 0) = _
                                                                  rw [hr158_next]
                                                                  simp only [Option.bind_some, Fn2.eval, ITy.read,
                                                                    show (Basic.b = Basic.s) = False from by decide, ↓reduceIte, Cmp.eval, Option.some.injEq]
                                                                  by_cases hkn : k + 1 = N
                                                                  · have : N - (k + 1) = 0 := by omega
                                                                    simp [hkn, this]
                                                                  · have hnz : (2 ^ 32 - ((N - (k + 1) : ℕ) : ℤ)) % (2 ^ 32 : ℤ) ≠ 0 := by
                                                                      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
                                                                    simp only [hkn, ne_eq, not_false_eq_true, ↓reduceIte, hnz]; rfl
                                                                have hr158 : Reads (envLoop k c0 c1) B32 (expectedInc 0) (rf.get ⟨158⟩) :=
                                                                  (symTermEq_iff _ _).mp hol_r158 ▸ hd B32 158
                                                                have hr160 : Reads (envLoop k c0 c1) B32 (.var (.iter 1)) (rf.get ⟨160⟩) :=
                                                                  (symTermEq_iff _ _).mp hol_r160 ▸ hd B32 160
                                                                have hr161 : Reads (envLoop k c0 c1) B32 (.var (.iter 2)) (rf.get ⟨161⟩) :=
                                                                  (symTermEq_iff _ _).mp hol_r161 ▸ hd B32 161
                                                                have hp1119 : Reads (envLoop k c0 c1) .pred expectedLatchPred (rf.get ⟨1119⟩) :=
                                                                  (symTermEq_iff _ _).mp hol_p1119 ▸ hd .pred 1119
                                                                refine ⟨k, c0, c1, hk, hc0, hc1,
                                                                  hLoopDescOf (env₁ := envLoop k c0 c1) (r := ol.regs) (fun _ _ _ _ => trivial)
                                                                    (hBaseSwitch (describes_of_checkPreservesBase hol_base hd))
                                                                    (reads_congr_eval hr158 (by simp only [SymTerm.eval, envLoop]; exact hr158_next.symm))
                                                                    (reads_congr_eval hr160 rfl)
                                                                    (reads_congr_eval hr161 rfl),
                                                                  reads_congr_eval hp1119 (by simp only [SymTerm.eval]; exact hp1119_ev.symm)⟩
                                                              exact .conseq (regInv_nil _) (regInv_nil _)
                                                                (fun rf ⟨k, c0, c1, hk, hc0, hc1, hd⟩ => ⟨(k, c0, c1), ⟨hk, hc0, hc1⟩, hd⟩)
                                                                hEx (fun _ ⟨_, _, h⟩ => h)
                                                            -- Prove `sPre1`: `o0.regs.Describes env0 → LoopInv`
                                                            have hSafePre1 : SafeStmt (L.cta c.val) tx (OutputCellOf L M₀) (fun _ _ => True) []
                                                                (fun rf => o0.regs.Describes env0 rf ∧ c7.holds rf = false)
                                                                sPre1 LoopInv := by
                                                              have h1 := fpExecStmt_sound (AW := OutputCellOf L M₀) (AR := fun _ _ => True) hb32 sPre1 hEnv0_ok
                                                                (fun _ _ _ => rfl)
                                                                (fun p hp => by
                                                                  have hmem : p ∈ stmtAsyncDsts body := by
                                                                    rw [hbody]; simp only [stmtAsyncDsts, List.mem_append]; tauto
                                                                  rw [had_eq] at hmem; cases hmem)
                                                                hfp1
                                                                (fun op hop => by rw [ho1_ops] at hop; cases hop)
                                                                (fun vc hvc => by rw [ho1_loops] at hvc; cases hvc)
                                                              rw [ho1_nex] at h1
                                                              refine .conseq (regInv_nil _) (regInv_nil _)
                                                                (fun rf ⟨hd, _⟩ => ⟨pcHolds_nil env0, hd⟩) h1 (fun rf ⟨_, hd⟩ => ?_)
                                                              have hneg : tNegR5.eval env0 = some ((2 ^ 32 - (N : ℤ)) % (2 ^ 32 : ℤ)) := by
                                                                simp only [tNegR5, SymTerm.eval, hvR5_ev, hR5_eq, Option.bind_eq_bind, Option.bind_some,
                                                                  Fn1.evalIn, Fn1.eval, Width.bits, Option.some.injEq]
                                                                have : -(N : ℤ) = (2 ^ 32 - (N : ℤ)) + (-1) * 2 ^ 32 := by ring
                                                                rw [this, Int.add_mul_emod_self_right]
                                                              have h160_0 : Reads env0 B32 (SymTerm.const 0) (rf.get ⟨160⟩) :=
                                                                (symTermEq_iff _ _).mp ho1_r160 ▸ hd B32 160
                                                              have h161_0 : Reads env0 B32 (SymTerm.const 0) (rf.get ⟨161⟩) :=
                                                                (symTermEq_iff _ _).mp ho1_r161 ▸ hd B32 161
                                                              refine ⟨0, 0, 0, hN_pos, le_refl 0, le_refl 0,
                                                                hLoopDescOf (env₁ := env0) (r := o1.regs) (fun _ _ _ _ => trivial)
                                                                  (hBaseToLoop (hBaseOfPre o1.regs rf ho1_base hd))
                                                                  (reads_congr_eval ((symTermEq_iff _ _).mp ho1_r158 ▸ hd B32 158) (by simp [SymTerm.eval, envLoop, hneg]))
                                                                  (reads_congr_eval h160_0 rfl)
                                                                  (reads_congr_eval h161_0 rfl)⟩
                                                            -- Assemble `sPre1 ; doWhile (sBodyMain ; sLatch) c1119`
                                                            refine .seq hSafePre1 ?_
                                                            refine .doWhile (regInv_nil _) (regInv_nil _) (regInv_nil _) (regInv_nil _)
                                                              (fun _ h => h) (.seq (hbm ▸ hSafeMain) hSafeLatch) ?_ ?_
                                                            · intro rf ⟨k, c0, c1, hk, hc0, hc1, hd, hp⟩ hc
                                                              rw [hc1119_eq] at hc
                                                              simp only [Guard.holds, Bool.false_eq_true, ↓reduceIte] at hc
                                                              simp only [Reads, SymTerm.eval] at hp
                                                              have hkn : k + 1 ≠ N := by
                                                                by_contra heq
                                                                simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hp
                                                                have h0 := hp 0 rfl
                                                                have hb1119 : (rf.get (⟨1119⟩ : Reg .pred) : Bool) = true := by simpa using hc
                                                                rw [hb1119] at h0; simp at h0
                                                              exact ⟨k + 1, c0, c1, by omega, hc0, hc1, hd⟩
                                                            · intro rf ⟨k, c0, c1, _, _, _, hd, _⟩ _
                                                              exact hLoopToBase hd
                              · -- Impossible branch: `vP7 ≠ 0` yet `c7.holds rf = false`
                                refine .conseq (regInv_nil _) (regInv_nil _) (fun rf ⟨hd, hc⟩ => ?_)
                                  (SafeStmt.of_false (regInv_nil _) _)
                                  (fun _ h => h)
                                rw [hc7_eq] at hc
                                simp only [Guard.holds, Bool.false_eq_true, ↓reduceIte] at hc
                                simp only [checkBaseMatchesPre0, Bool.and_eq_true] at ho0_base
                                have hR := (symTermEq_iff _ _).mp ho0_base.1.1.1.1.1.1.1.1.1.1.1.1.1.1 ▸ hd .pred 7
                                simp only [Reads, hvP7_ev] at hR
                                have hv := hR vP7 rfl
                                have hb7 : (rf.get (⟨7⟩ : Reg .pred) : Bool) = false := by simpa using hc
                                rw [hb7] at hv; simp at hv
                                exact hp7_zero hv
                          exact .seq hSafePre0 (.seq hSafeMid hSafeEpi)
                        -- Lift `SafeStmt` to `SGridStep*` frame & `AsyncOpAllowed`
                        have hexOut : ∃ a₀ : Addr,
                            (∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
                            (∀ b w d, OutputCellOf L M₀ b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes) := by
                          refine ⟨2 ^ 64 + 16, ?_, ?_⟩
                          · intro b w haw
                            obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
                            have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                            have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
                            left
                            have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
                            exact Nat.le_trans hle (by decide)
                          · intro b w d haw _ _ _
                            obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
                            have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                            have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
                            have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
                            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))
                        refine ⟨?_, ?_⟩
                        · intro a hfar
                          have hfarAW : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
                            intro b w haw
                            have h := hfar sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
                            dsimp only [Addr] at *
                            rcases h with h | h
                            · right; exact_mod_cast h
                            · left; exact_mod_cast h
                          have hnp := hNoPair a hfar
                          have hinv0 : FrameMemInv M₀ (OutputCellOf L M₀) a M₀ := by
                            refine ⟨hm8, hfarAW, ?_, rfl⟩
                            intro b w _ d _ _ _
                            by_cases ha : a = b + w.bytes
                            · right
                              intro base d' lo hi hbase hlt
                              exact hnp base d' lo hi
                                (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos))
                                (ha ▸ hlt)
                            · exact Or.inl ha
                          have hres := sgrid_footprint_and_frame_sound hb32 hinv0 hsafe g hsteps
                          simp only [CellFnMem.of]
                          exact hres.mem.rd_eq
                        · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
                          have hinv0 : FrameMemInv M₀ (OutputCellOf L M₀) a₀ M₀ :=
                            ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩
                          have hres := sgrid_footprint_and_frame_sound hb32 hinv0 hsafe g hsteps
                          rw [had_nil]
                          exact hres.inflight

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Concrete
