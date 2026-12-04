import FA3.FlashAttnBwdPostprocessConvertdQ.sm90_62eda604ba.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `FlashAttnBwdPostprocessConvertdQ`
(`62eda604ba`, `kBlockM=128`, `MmaShapeN=128`, `dQ_swapAB=0`, `kHeadDim=128`, `sm90`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN7cutlass13device_kernelIN5flash32FlashAttnBwdPostprocessConvertdQIN4cute5tupleIJNS3_1CILi128EEES6_EEENS_10bfloat16_tEfNS_4arch4Sm90ELi256ENS3_8TiledMMAINS3_8MMA_AtomIJNS3_4SM904GMMA28MMA_64x128x16_F32BF16BF16_RSILNSE_5MajorE0ELSG_1ELNSE_7ScaleInE1ELSH_1EEEEEENS3_6LayoutINS4_IJNS5_ILi2EEENS5_ILi1EEESM_EEENS4_IJSM_NS5_ILi0EEESO_EEEEENS4_IJNS3_10UnderscoreESR_SR_EEEEELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel
  (FlashAttnBwdPostprocessConvertdQ_spec FlashAttnBwdPostprocessConvertdQ_In FlashAttnBwdPostprocessConvertdQ_State)

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4)
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t3) (SymTerm.const 4)
private def t5 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t3)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t2)
private def t7 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.var (Var.param 48 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t4)) (t5))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t6))
private def t8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
private def t10 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t7) (t8)) (t9))
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
private def t12 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t11) (SymTerm.const 4294967280))) (SymTerm.const 3)
private def t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t12) (SymTerm.var (Var.param 52 (Width.w32)))
private def t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 4)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t7) (t8)) (SymTerm.const 128)
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t14) (t15))))
private def t17 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)
private def t18 : SymTerm := SymTerm.app1 (Fn1.pnot) (t17)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t18)
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t21 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ))))
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t20)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t12))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t21))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t14))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128))
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t25 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t26 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t27 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.const 128)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t26) (t28)
private def t30 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
private def t32 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4))
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
private def t37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 0)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 0)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t24) (SymTerm.const 8)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t31)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 8)
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 0)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 16)) (t15))))
private def t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t18)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 16)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t26)) (t28)
private def t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 32)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t46) (SymTerm.const 8)
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 32)) (t15))))
private def t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t18)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 32)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t26)) (t28)
private def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 64)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 8)
private def t56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 48)) (t15))))
private def t57 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (t18)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 48)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t26)) (t28)
private def t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 96)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 8)
private def t62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 64)) (t15))))
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t18)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 64)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t26)) (t28)
private def t66 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 128)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t64) (SymTerm.const 8)
private def t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 80)) (t15))))
private def t69 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t18)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 80)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (t26)) (t28)
private def t72 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 160)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t70) (SymTerm.const 8)
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 96)) (t15))))
private def t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t18)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 96)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t26)) (t28)
private def t78 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 192)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 8)
private def t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 112)) (t15))))
private def t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t18)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 112)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 112) (t26)) (t28)
private def t84 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 224)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)
private def t86 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t17)
private def t87 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))) (t87)) (SymTerm.const 0)
private def t89 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t88) (SymTerm.const 256)
private def t90 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 2)) (SymTerm.const 0)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 32)) (SymTerm.const 8)
private def t92 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 0)
private def t93 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 15))) (SymTerm.const 16))
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))) (t87)) (SymTerm.const 0)
private def t95 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t94) (SymTerm.const 256)
private def t96 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t94) (SymTerm.const 15))) (SymTerm.const 16))
private def t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t17)
private def t98 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 1)
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t17)
private def t100 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 2)
private def t101 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (t17)
private def t102 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 3)
private def t103 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t17)
private def t104 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 4)
private def t105 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t17)
private def t106 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 5)
private def t107 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t17)
private def t108 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 6)
private def t109 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t17)
private def t110 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 7)
private def t111 : SymTerm := SymTerm.app1 (Fn1.pnot) (t1)
private def t112 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (t111)
private def t113 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (t18)
private def t114 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 7))
private def t116 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (t17)

private theorem summary_eq : summary =
  { ntid := 256
    params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64), (8, Width.w32), (12, Width.w32), (16, Width.w32), (56, Width.w32), (60, Width.w32)]
    writes := [
  { site := 390
    guard := t19
    addr := t24
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t37, t39] },
  { site := 390
    guard := t19
    addr := t40
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t37, t43] },
  { site := 401
    guard := t45
    addr := t46
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t39] },
  { site := 401
    guard := t45
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t43] },
  { site := 412
    guard := t51
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t54, t39] },
  { site := 412
    guard := t51
    addr := t55
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t54, t43] },
  { site := 423
    guard := t57
    addr := t58
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t60, t39] },
  { site := 423
    guard := t57
    addr := t61
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t60, t43] },
  { site := 434
    guard := t63
    addr := t64
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t66, t39] },
  { site := 434
    guard := t63
    addr := t67
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t66, t43] },
  { site := 445
    guard := t69
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t72, t39] },
  { site := 445
    guard := t69
    addr := t73
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t72, t43] },
  { site := 456
    guard := t75
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t78, t39] },
  { site := 456
    guard := t75
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t78, t43] },
  { site := 467
    guard := t81
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t84, t39] },
  { site := 467
    guard := t81
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t84, t43] },
  { site := 390
    guard := t86
    addr := t24
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t92, t93] },
  { site := 390
    guard := t86
    addr := t40
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t92, t96] },
  { site := 401
    guard := t97
    addr := t46
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t98, t93] },
  { site := 401
    guard := t97
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t98, t96] },
  { site := 412
    guard := t99
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t100, t93] },
  { site := 412
    guard := t99
    addr := t55
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t100, t96] },
  { site := 423
    guard := t101
    addr := t58
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t102, t93] },
  { site := 423
    guard := t101
    addr := t61
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t102, t96] },
  { site := 434
    guard := t103
    addr := t64
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t104, t93] },
  { site := 434
    guard := t103
    addr := t67
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t104, t96] },
  { site := 445
    guard := t105
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t106, t93] },
  { site := 445
    guard := t105
    addr := t73
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t106, t96] },
  { site := 456
    guard := t107
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t108, t93] },
  { site := 456
    guard := t107
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t108, t96] },
  { site := 467
    guard := t109
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t110, t93] },
  { site := 467
    guard := t109
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t110, t96] }
  ]
    reads := [
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (t18)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t113
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 33
    guard := t113
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 29
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t114) (t18)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 64
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (t18)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 14)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t20))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t21))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16384, tripsHold := SymTerm.const 1, site := 64, entry := SymTerm.const 1 }
    lift := .elems ({ view := 0, indices := [t25, t30, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 128)) (SymTerm.const 4)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 8192)) (SymTerm.const 2)) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 16384))) (SymTerm.const 128)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 512)) (SymTerm.const 16)) (SymTerm.const 8))] }) 1
    cells := [] },
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (t17)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t116
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 33
    guard := t116
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 29
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t114) (t17)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 256 := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## 1b. Basic `EnvAgrees`, Modular Arithmetic, and `evalInt` Helpers -/

private structure EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  tid : env .tid = some (.int t)
  ctaidX : env (.sreg .ctaidX) = some (.int cid.x)
  ctaidY : env (.sreg .ctaidY) = some (.int cid.y)
  ctaidZ : env (.sreg .ctaidZ) = some (.int cid.z)
  param : ∀ o w, env (.param o w) = MemRead.load L.param o w

private structure EnvAgreesIter (L : Launch 𝕜) (cid : Dim3) (t iter : Nat) (env : Var → Option (Val 𝕜))
    extends EnvAgrees L cid t env where
  iter0 : env (.iter 0) = some (.int iter)

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t none 0) where
  tid := rfl
  ctaidX := rfl
  ctaidY := rfl
  ctaidZ := rfl
  param _ _ := rfl

private theorem envAgreesIter_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t iter : Nat) (l : LoopSummary)
    (hd : l.depth = 0) :
    EnvAgreesIter L cid t iter (cutIterEnv cuts L cid t (some l) iter) where
  tid := by simp [cutIterEnv, LoopSummary.envAt, hd, cutThreadEnv, withCutVal, threadEnv]
  ctaidX := by simp [cutIterEnv, LoopSummary.envAt, hd, cutThreadEnv, withCutVal, threadEnv]
  ctaidY := by simp [cutIterEnv, LoopSummary.envAt, hd, cutThreadEnv, withCutVal, threadEnv]
  ctaidZ := by simp [cutIterEnv, LoopSummary.envAt, hd, cutThreadEnv, withCutVal, threadEnv]
  param o w := by simp [cutIterEnv, LoopSummary.envAt, hd, cutThreadEnv, withCutVal, threadEnv]
  iter0 := by simp [cutIterEnv, LoopSummary.envAt, hd]

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜)
    {o : Nat} {w : Width} {z : ℤ} (hl : MemRead.load L.param o w = some (.int z)) :
    evalInt env M₀ (.var (.param o w)) = some z := by
  rw [evalInt, SymTerm.evalVal, he.param, hl]

private theorem load_of_intAt? {M₀ : Mem 𝕜} {a : ℕ} {w : Width} {z : ℤ}
    (h : MemRead.intAt? M₀ a w = some z) : MemRead.load M₀ a w = some (.int z) := by
  unfold MemRead.intAt? at h
  cases hl : MemRead.load M₀ a w with
  | none => simp [hl] at h
  | some v => cases v <;> simp [hl] at h; subst h; rfl

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem signedBits_of_lt_half {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    signedBits .w32 x = x := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

private theorem signedBits_w32_lt_half {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32)
    (hs0 : 0 ≤ signedBits .w32 x) : x < 2 ^ 31 ∧ signedBits .w32 x = x := by
  unfold signedBits at hs0 ⊢
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hs0 ⊢
  split_ifs at hs0 ⊢ <;> omega

private theorem signedBits_w64_emod (z : ℤ) : signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := by
  rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_mul_l (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem emod_mul_r (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mod64_dq_off (sh sb y z col : ℤ) :
    ((sh * y % 2 ^ 64 + col) % 2 ^ 64 + sb * z % 2 ^ 64) % 2 ^ 64 =
      (signedBits .w64 sh * y + col + signedBits .w64 sb * z) % 2 ^ 64 := by
  have h1 : (sh * y) % 2 ^ 64 = (signedBits .w64 sh * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sh, ← Int.mul_emod]
  have h2 : (sb * z) % 2 ^ 64 = (signedBits .w64 sb * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sb, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]

private theorem mod64_dq_addr (ptr sr sh sb row y z col : ℤ) :
    (ptr + (((signedBits .w64 sh * y + col + signedBits .w64 sb * z) % 2 ^ 64 + row * sr % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64) % 2 ^ 64 =
      (ptr + row * signedBits .w64 sr * 2 + (y * signedBits .w64 sh + col + z * signedBits .w64 sb + 0) * 2) % 2 ^ 64 := by
  have hr : (row * sr) % 2 ^ 64 = (row * signedBits .w64 sr) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sr, ← Int.mul_emod]
  rw [hr]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem mod64_tma_addr (ptr s1 s2 y z tileOff iter : ℤ) :
    ((ptr + (((tileOff + s1 * y % 2 ^ 64) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 + iter * 4 % 2 ^ 64) % 2 ^ 64 =
      (ptr + (tileOff + iter + y * signedBits .w64 s1 + z * signedBits .w64 s2) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem dq_addr_mod8 {p sr sh sb row y z col k : ℤ}
    (hp : p % 16 = 0) (hsr : sr % 8 = 0) (hsh : sh % 8 = 0) (hsb : sb % 8 = 0) (hc : col % 4 = 0) :
    ((p + (z * sb + row * sr + y * sh + (col + k)) * 2) - k * 2) % 8 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qr, rfl⟩ : 8 ∣ sr := Int.dvd_of_emod_eq_zero hsr
  obtain ⟨qh, rfl⟩ : 8 ∣ sh := Int.dvd_of_emod_eq_zero hsh
  obtain ⟨qb, rfl⟩ : 8 ∣ sb := Int.dvd_of_emod_eq_zero hsb
  obtain ⟨qc, rfl⟩ : 4 ∣ col := Int.dvd_of_emod_eq_zero hc
  have heq : (16 * qp + (z * (8 * qb) + row * (8 * qr) + y * (8 * qh) + (4 * qc + k)) * 2) - k * 2 =
      8 * (2 * qp + 2 * z * qb + 2 * row * qr + 2 * y * qh + qc) := by ring
  rw [heq, Int.mul_emod_right]

private theorem evalInt_selp {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c a b : SymTerm} {cv : ℤ} (hc : evalInt env M₀ c = some cv) :
    evalInt env M₀ (.app3 .selp c a b) = if cv = 1 then evalInt env M₀ a else evalInt env M₀ b := by
  unfold evalInt
  rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, Option.bind_some]
  by_cases h : cv = 1 <;> simp [h]

private theorem evalInt_initCell {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w : Width} {a : SymTerm} {p z : ℤ}
    (ha : evalInt env M₀ a = some p) (hp0 : 0 ≤ p)
    (hload : MemRead.load M₀ p.toNat w = some (.int z)) :
    evalInt env M₀ (.app1 (.initCell w) a) = some z := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_initCell, hp0, ↓reduceIte, hload]

private theorem evalInt_add32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some]

private theorem evalInt_sub32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt_add32 ha hb]; congr 1; omega

private theorem evalInt_sub32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x - y) (hhi : x - y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some (x - y) := by
  rw [evalInt_sub32 ha hb]; congr 1; omega

private theorem evalInt_mulLo32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x * y) (hhi : x * y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_mulHi_s32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .mulHi ⟨.s, .w32⟩) a b) = some ((x * y) / 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  have hy' : ¬ (2 ^ (32 - 1) ≤ y) := by omega
  simp only [hx', hy', ↓reduceIte]
  have hq0 : 0 ≤ x * y / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hx0 hy0) (by positivity)
  have hmul : x * y < 2 ^ 64 := by nlinarith
  have hqlt : x * y / 2 ^ 32 < 2 ^ 32 := by omega
  exact Int.emod_eq_of_lt hq0 hqlt

private theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) (hc : evalInt env M₀ c = some z) :
    evalInt env M₀ (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some ((x * y + z) % 2 ^ 32) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some]

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) (hc : evalInt env M₀ c = some z)
    (hlo : 0 ≤ x * y + z) (hhi : x * y + z < 2 ^ 31) :
    evalInt env M₀ (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  rw [evalInt_madLo32 ha hb hc]; congr 1; omega

private theorem evalInt_mulWide_s32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, ITy.read, Width.dbl, Width.bits, toSigned, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hmul : 0 ≤ x * y ∧ x * y < 2 ^ 64 := ⟨by nlinarith, by nlinarith⟩
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  have hy' : ¬ (2 ^ (32 - 1) ≤ y) := by omega
  simp only [hx', hy', ↓reduceIte]
  exact Int.emod_eq_of_lt hmul.1 hmul.2

private theorem toSigned_w32_of_range {x : ℤ} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  simp only [toSigned, Width.bits, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

private theorem evalInt_min_s32_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some (x % 2 ^ 32)) (hb : evalInt env M₀ b = some y)
    (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .min ⟨.s, .w32⟩) a b) = some ((min x y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_range hx0 hx1, toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_ge_s32_signed {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some (y % 2 ^ 32))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte, decide_eq_true_eq, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_range hy0 hy1, toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_le_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .le ⟨.s, .w32⟩) a b) = some (if x ≤ y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte, decide_eq_true_eq, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte, decide_eq_true_eq, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_s32_ne {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) a b) = some (if x ≠ y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, ↓reduceIte, decide_eq_true_eq, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_s64_eq0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, toSigned, Width.bits, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

private theorem evalInt_setp_s64_ne0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w64⟩) a (.const 0)) = some (if x ≠ 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, toSigned, Width.bits, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

private theorem evalInt_cvt_s32_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some x := by
  rw [evalInt_cvt_s32_s64 ha]
  congr 1; simp only [toSigned, Width.bits]; rw [show x % 2 ^ 32 = x by omega]; split_ifs <;> omega

private theorem evalInt_cvt_s32_s64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, toSigned, ↓reduceIte, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_mulLo64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x * y) (hhi : x * y < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some (x * y) := by
  rw [evalInt_mulLo64 ha hb]; congr 1; omega

private theorem evalInt_add64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x + y) (hhi : x + y < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some (x + y) := by
  rw [evalInt_add64 ha hb]; congr 1; omega

private theorem evalInt_sub64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x - y) (hhi : x - y < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_div_s32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hd0 : 0 < d) (hdlt : d < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 31 ≤ x) := by omega
  have hd' : ¬ (2 ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d ≤ x := Int.ediv_le_self d hx0
  omega

private theorem evalInt_rem_s32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hd0 : 0 < d) (hdlt : d < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, reduceCtorEq, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 31 ≤ x) := by omega
  have hd' : ¬ (2 ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < d := Int.emod_lt_of_pos x hd0
  omega

private theorem evalInt_div_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 < y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits,
    show y ≠ 0 by omega, false_and, or_self, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / y := Int.ediv_nonneg hx0 (by omega)
  have hql : x / y ≤ x := Int.ediv_le_self y hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_rem_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 < y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits,
    show y ≠ 0 by omega, false_and, or_self, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
  have hrl : x % y < y := Int.emod_lt_of_pos x hy0
  exact Int.emod_eq_of_lt hr0 (by omega)

private theorem evalInt_zbin_emod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℤ} (ha : evalInt env M₀ a = some x) (hd : d ≠ 0) :
    evalInt env M₀ (.app2 (.zbin .emod .int) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, hd]

private theorem evalInt_shr_s32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, toSigned, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  simp only [hx', ↓reduceIte]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_shr_u32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_shr_u64_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 64)
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_shl32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shl ⟨bas, .w32⟩) a (.const kz)) = some ((x * 2 ^ k) % 2 ^ 32) := by
  subst hkz; exact evalInt_shl32 (bas := bas) (k := k) hk ha

private theorem evalInt_shl64_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 64)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) :
    evalInt env M₀ (.app2 (.shl ⟨bas, .w64⟩) a (.const kz)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hkz; exact evalInt_shl64 (bas := bas) (k := k) hk ha

private theorem evalInt_and64_u {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x m : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hm0 : 0 ≤ m) (hmlt : m < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxlt, Int.emod_eq_of_lt hm0 hmlt]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or64_u {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxlt, Int.emod_eq_of_lt hy0 hylt]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem nat_or_disjoint_nibbles (c r : ℕ) (hc : c < 16) (hr : r < 16) :
    (c ||| r * 16) = r * 16 + c := by
  have h : ∀ a b : Fin 16, (a.val ||| b.val * 16) = b.val * 16 + a.val := by decide
  exact h ⟨c, hc⟩ ⟨r, hr⟩

private theorem evalInt_bitpack_dq_tid {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {aRow aCol : SymTerm} {r c : ℕ}
    (hRow : evalInt env M₀ aRow = some ((r : ℤ) * 2))
    (hCol : evalInt env M₀ aCol = some ((c : ℤ) * 16))
    (hrlt : r < 1024) (hclt : c < 16) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩)
            (.app2 (.ibin .and ⟨.u, .w64⟩)
              (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) (.const 15))
            (.const 0)))
        (.app2 (.shl ⟨.u, .w64⟩)
          (.app2 (.ibin .and ⟨.u, .w64⟩)
            (.app2 (.shr ⟨.u, .w64⟩) aRow (.const 1)) (.const 15))
          (.const 4)))
      (.const 0)) = some (((r % 16) * 16 + c : ℕ) : ℤ) := by
  have hc_shr : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) = some (c : ℤ) := by
    rw [evalInt_shr_u64_lit 4 4 rfl (by decide) hCol (by omega) (by omega)]; congr 1; omega
  have hc_and : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) (.const 15)) = some (c : ℤ) := by
    rw [evalInt_and64_u hc_shr (by omega) (by omega) (by decide) (by decide)]
    congr 1; have h15 : (15 : ℤ).toNat = 2 ^ 4 - 1 := by decide
    rw [Int.toNat_natCast, h15, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hc_shl : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩)
      (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) (.const 15)) (.const 0)) = some (c : ℤ) := by
    rw [evalInt_shl64_lit (bas := .u) 0 0 rfl (by decide) hc_and]; congr 1; omega
  have hc_or0 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
      (.app2 (.shl ⟨.u, .w64⟩)
        (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) (.const 15)) (.const 0))) = some (c : ℤ) := by
    rw [evalInt_or64_u (evalInt_const env M₀ 0) hc_shl (by decide) (by decide) (by omega) (by omega)]
    congr 1; simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or]
  have hr_shr : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) aRow (.const 1)) = some (r : ℤ) := by
    rw [evalInt_shr_u64_lit 1 1 rfl (by decide) hRow (by omega) (by omega)]; congr 1; omega
  have hr_and : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aRow (.const 1)) (.const 15)) = some ((r % 16 : ℕ) : ℤ) := by
    rw [evalInt_and64_u hr_shr (by omega) (by omega) (by decide) (by decide)]
    congr 1; have h15 : (15 : ℤ).toNat = 2 ^ 4 - 1 := by decide
    rw [Int.toNat_natCast, h15, Nat.and_two_pow_sub_one_eq_mod]
  have hr_shl : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩)
      (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aRow (.const 1)) (.const 15)) (.const 4)) = some (((r % 16) * 16 : ℕ) : ℤ) := by
    rw [evalInt_shl64_lit (bas := .u) 4 4 rfl (by decide) hr_and]; congr 1; omega
  have hor1 : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩)
          (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aCol (.const 4)) (.const 15)) (.const 0)))
      (.app2 (.shl ⟨.u, .w64⟩)
        (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) aRow (.const 1)) (.const 15)) (.const 4))) =
      some (((r % 16) * 16 + c : ℕ) : ℤ) := by
    rw [evalInt_or64_u hc_or0 hr_shl (by omega) (by omega) (by omega) (by omega)]
    congr 1; simp only [Int.toNat_natCast]; exact_mod_cast nat_or_disjoint_nibbles c (r % 16) hclt (by omega)
  rw [evalInt_or64_u hor1 (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)]
  congr 1; simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero]

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M₀ a = some (if P then 1 else 0)) :
    evalInt env M₀ (.app1 .pnot a) = some (if ¬ P then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_pnot, Fn1.eval, Option.map_some]
  congr 1; split_ifs <;> simp_all

private theorem evalInt_pbin_or_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M₀ a = some (if P then 1 else 0))
    (hb : evalInt env M₀ b = some (if Q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .or) a b) = some (if P ∨ Q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem evalInt_pbin_and_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M₀ a = some (if P then 1 else 0))
    (hb : evalInt env M₀ b = some (if Q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem holdsIn_iff_evalInt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : SymTerm} {z : ℤ} (h : evalInt env M₀ c = some z) :
    HoldsIn env M₀ c ↔ z = 1 := by
  simp [HoldsIn, evalVal_of_evalInt h]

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

private theorem intParam_of_mem_or_none {L : Launch 𝕜}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (off : Nat) (w : Width) (hmem : (off, w) ∈ summary.params) :
    (MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
     MemRead.intAt? L.param off w = some (paramInt L off w) ∧
     0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits) ∨
    MemRead.intAt? L.param off w = none := by
  obtain ⟨_, _, _, _, _, hLP⟩ := hL
  rcases hLP (off, w) hmem with ⟨hf, h0, hlt⟩ | ⟨_, fmt, x, hnum⟩
  · exact Or.inl ⟨load_param_of_fits hf, intAt?_param hf, h0, hlt⟩
  · exact Or.inr (by simp [MemRead.intAt?, hnum])

private theorem wgmma_roundtrip_aux (b0 b1 b2 b3 b4 b5 b6 : ℤ)
    (hb0 : 0 ≤ b0 ∧ b0 < 2) (hb1 : 0 ≤ b1 ∧ b1 < 2) (hb2 : 0 ≤ b2 ∧ b2 < 4)
    (hb3 : 0 ≤ b3 ∧ b3 < 8) (hb4 : 0 ≤ b4 ∧ b4 < 4) (hb5 : 0 ≤ b5 ∧ b5 < 16) (hb6 : 0 ≤ b6 ∧ b6 < 2) :
    let r : ℤ := b1 * 8 + b3 + b4 * 16 + b6 * 64
    let d : ℤ := b0 + b2 * 2 + b5 * 8
    0 ≤ r ∧ r < 128 ∧ 0 ≤ d ∧ d < 128 ∧
    r % 64 / 16 * 128 + r % 8 * 16 + d % 128 % 8 / 2 * 4 + r % 16 / 8 * 2 + d % 128 % 2 +
      d % 128 / 8 * 512 + (r / 64 + 2 * (d / 128)) * 8192 =
      b0 + b1 * 2 + b2 * 4 + b3 * 16 + b4 * 128 + b5 * 512 + b6 * 8192 := by
  dsimp only
  have h1 : (b1 * 8 + b3 + b4 * 16 + b6 * 64) % 64 = b1 * 8 + b3 + b4 * 16 := by omega
  have h2 : (b1 * 8 + b3 + b4 * 16 + b6 * 64) / 64 = b6 := by omega
  have h3 : (b1 * 8 + b3 + b4 * 16) / 16 = b4 := by omega
  have h4 : (b1 * 8 + b3 + b4 * 16 + b6 * 64) % 8 = b3 := by omega
  have h5 : (b1 * 8 + b3 + b4 * 16 + b6 * 64) % 16 / 8 = b1 := by omega
  have h6 : (b0 + b2 * 2 + b5 * 8) / 128 = 0 := by omega
  have h7 : (b0 + b2 * 2 + b5 * 8) % 128 = b0 + b2 * 2 + b5 * 8 := by omega
  have h8 : (b0 + b2 * 2 + b5 * 8) / 8 = b5 := by omega
  have h9 : (b0 + b2 * 2 + b5 * 8) % 8 = b0 + b2 * 2 := by omega
  have h10 : (b0 + b2 * 2 + b5 * 8) % 2 = b0 := by omega
  have h11 : (b0 + b2 * 2) / 2 = b2 := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; ring

private theorem wgmma_roundtrip (k : ℤ) (hk0 : 0 ≤ k) (hk1 : k < 16384) :
    let r : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 8192 % 2 * 64
    let d : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 16 * 8
    0 ≤ r ∧ r < 128 ∧ 0 ≤ d ∧ d < 128 ∧
    r % 64 / 16 * 128 + r % 8 * 16 + d % 128 % 8 / 2 * 4 + r % 16 / 8 * 2 + d % 128 % 2 +
      d % 128 / 8 * 512 + (r / 64 + 2 * (d / 128)) * 8192 = k := by
  have hq0 : k = 2 * (k / 2) + k % 2 := by omega
  have hq1 : k / 2 = 2 * (k / 4) + k / 2 % 2 := by
    rw [show (4 : ℤ) = 2 * 2 by decide, ← Int.ediv_ediv_of_nonneg (by decide)]; omega
  have hq2 : k / 4 = 4 * (k / 16) + k / 4 % 4 := by
    rw [show (16 : ℤ) = 4 * 4 by decide, ← Int.ediv_ediv_of_nonneg (by decide)]; omega
  have hq3 : k / 16 = 8 * (k / 128) + k / 16 % 8 := by
    rw [show (128 : ℤ) = 16 * 8 by decide, ← Int.ediv_ediv_of_nonneg (by decide)]; omega
  have hq4 : k / 128 = 4 * (k / 512) + k / 128 % 4 := by
    rw [show (512 : ℤ) = 128 * 4 by decide, ← Int.ediv_ediv_of_nonneg (by decide)]; omega
  have hq5 : k / 512 = 16 * (k / 8192) + k / 512 % 16 := by
    rw [show (8192 : ℤ) = 512 * 16 by decide, ← Int.ediv_ediv_of_nonneg (by decide)]; omega
  have hq6 : k / 8192 = k / 8192 % 2 := by
    have h0 : 0 ≤ k / 8192 := Int.ediv_nonneg hk0 (by decide)
    have h1 : k / 8192 < 2 := by omega
    exact (Int.emod_eq_of_lt h0 h1).symm
  have hk_eq : k % 2 + k / 2 % 2 * 2 + k / 4 % 4 * 4 + k / 16 % 8 * 16 +
      k / 128 % 4 * 128 + k / 512 % 16 * 512 + k / 8192 % 2 * 8192 = k := by linarith
  have haux := wgmma_roundtrip_aux (k % 2) (k / 2 % 2) (k / 4 % 4) (k / 16 % 8) (k / 128 % 4) (k / 512 % 16) (k / 8192 % 2)
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  dsimp only at haux ⊢
  rw [hk_eq] at haux
  exact haux

/-! ## 1c. `launch_fits_of_cuda`, `view_forms`, `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"cu_seqlens", _, 96, (.pointer (.int .w32 true)), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"seqused", _, 104, (.pointer (.int .w32 true)), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[0]", _, 48, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum", _, 0, (.pointer (.float .fp32)), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[1]", _, 24, (.int .w64 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[2]", _, 32, (.int .w64 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[1]", _, 52, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ", _, 40, (.pointer (.float .bf16)), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[2]", _, 72, (.int .w64 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[3]", _, 80, (.int .w64 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.stride[0]", _, 64, (.int .w64 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.shape[0]", _, 8, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.shape[1]", _, 12, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.shape[2]", _, 16, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[2]", _, 56, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQ.shape[3]", _, 60, (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl
    exact ⟨rfl, by simp [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Tolerance.MetByEqual, Tolerance.elementMetByEqual, Option.all]; norm_num⟩

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q) : Prop where
  hgx : (L.nctaid.x : ℤ) = ((sz.L : ℤ) + 127) / 128
  hgy : L.nctaid.y = sz.H
  hgz : L.nctaid.z = sz.B
  hL_lt : (sz.L : ℤ) < 2 ^ 31
  hD_pos : 0 < sz.D
  hD_le : sz.D ≤ 128
  hD_mod8 : sz.D % 8 = 0
  hB_lt : (sz.B : ℤ) < 2 ^ 31
  hH_lt : (sz.H : ℤ) < 2 ^ 31
  hD_eq : paramInt L 52 .w32 = (sz.D : ℤ)
  hH_eq : paramInt L 56 .w32 = (sz.H : ℤ)
  hsh0_nonneg : 0 < sz.B → 0 ≤ signedBits .w32 (paramInt L 48 .w32)
  hsh0_novar : paramInt L 96 .w64 = 0 → paramInt L 48 .w32 = (sz.L : ℤ) ∧ (sz.L : ℤ) < 2 ^ 24
  hsh0_var_bound : 0 < sz.B → paramInt L 96 .w64 ≠ 0 → signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 < 2 ^ 24
  hdqa_sh0_eq : 0 < sz.B → signedBits .w32 (paramInt L 8 .w32) =
    ((if paramInt L 96 .w64 ≠ 0 then signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 else (sz.L : ℤ)) + 127) / 128 * 16384
  hdqa_sh0_lt : signedBits .w32 (paramInt L 8 .w32) < 2 ^ 31
  hdqa_sh1_eq : signedBits .w32 (paramInt L 12 .w32) = (sz.H : ℤ)
  hdqa_sh2_eq : signedBits .w32 (paramInt L 16 .w32) = if paramInt L 96 .w64 ≠ 0 then 1 else (sz.B : ℤ)
  hsdqa1_eq : signedBits .w64 (paramInt L 24 .w64) = signedBits .w32 (paramInt L 8 .w32)
  hsdqa2_eq : signedBits .w64 (paramInt L 32 .w64) =
    if paramInt L 96 .w64 ≠ 0 then 0 else signedBits .w32 (paramInt L 8 .w32) * (sz.H : ℤ)
  hptrdQ_align : paramInt L 40 .w64 % 16 = 0
  hsdQ0_mod8 : signedBits .w64 (paramInt L 64 .w64) % 8 = 0
  hsdQ2_mod8 : signedBits .w64 (paramInt L 72 .w64) % 8 = 0
  hsdQ3_mod8 : signedBits .w64 (paramInt L 80 .w64) % 8 = 0
  hcu_align : paramInt L 96 .w64 ≠ 0 → paramInt L 96 .w64 % 4 = 0 ∧ paramInt L 96 .w64 + ((sz.B : ℤ) + 1) * 4 ≤ 2 ^ 64
  hsu_align : paramInt L 104 .w64 ≠ 0 → paramInt L 104 .w64 % 4 = 0 ∧ paramInt L 104 .w64 + (sz.B : ℤ) * 4 ≤ 2 ^ 64
  hcu_val : ∀ b : Fin sz.B, paramInt L 96 .w64 ≠ 0 →
    ∃ c0 c1 : ℤ,
      MemRead.load M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int c0) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 ∧
      MemRead.load M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int c1) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 ∧
      0 ≤ c0 ∧ c0 ≤ c1 ∧ c1 ≤ signedBits .w32 (paramInt L 48 .w32) ∧ c1 < 2 ^ 24
  hsu_val : ∀ b : Fin sz.B, paramInt L 104 .w64 ≠ 0 →
    ∃ sq : ℤ,
      MemRead.load M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int sq) ∧
      MemRead.intAt? M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 = some sq ∧
      sq = (sz.seqlen_q b : ℤ) ∧ 0 ≤ sq ∧ sq ≤ (sz.L : ℤ) ∧
      (paramInt L 96 .w64 ≠ 0 → ∀ c0 c1 : ℤ,
        MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 →
        MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 →
        sq ≤ c1 - c0)
  hseq_ub : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) ≤ (sz.L : ℤ)
  hseq_novar : ∀ b : Fin sz.B, paramInt L 104 .w64 = 0 → paramInt L 96 .w64 = 0 → (sz.seqlen_q b : ℤ) = (sz.L : ℤ)
  hseq_var : ∀ b : Fin sz.B, paramInt L 104 .w64 = 0 → paramInt L 96 .w64 ≠ 0 →
    ∀ c0 c1 : ℤ,
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 →
      MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 →
      (sz.seqlen_q b : ℤ) = c1 - c0
  hload_0   : MemRead.load L.param 0   .w64 = some (.int (paramInt L 0   .w64))
  hint_0    : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hint_8    : MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32)
  hint_12   : MemRead.intAt? L.param 12 .w32 = some (paramInt L 12 .w32)
  hint_16   : MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32)
  hload_24  : MemRead.load L.param 24  .w64 = some (.int (paramInt L 24  .w64))
  hint_24   : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hload_32  : MemRead.load L.param 32  .w64 = some (.int (paramInt L 32  .w64))
  hint_32   : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hload_40  : MemRead.load L.param 40  .w64 = some (.int (paramInt L 40  .w64))
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hload_48  : MemRead.load L.param 48  .w32 = some (.int (paramInt L 48  .w32))
  hint_48   : MemRead.intAt? L.param 48 .w32 = some (paramInt L 48 .w32)
  hload_52  : MemRead.load L.param 52  .w32 = some (.int (paramInt L 52  .w32))
  hint_52   : MemRead.intAt? L.param 52 .w32 = some (paramInt L 52 .w32)
  hint_56   : MemRead.intAt? L.param 56 .w32 = some (paramInt L 56 .w32)
  hload_64  : MemRead.load L.param 64  .w64 = some (.int (paramInt L 64  .w64))
  hint_64   : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hload_72  : MemRead.load L.param 72  .w64 = some (.int (paramInt L 72  .w64))
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hload_80  : MemRead.load L.param 80  .w64 = some (.int (paramInt L 80  .w64))
  hint_80   : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hload_96  : MemRead.load L.param 96  .w64 = some (.int (paramInt L 96  .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hp96      : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ 64
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hp104     : 0 ≤ paramInt L 104 .w64 ∧ paramInt L 104 .w64 < 2 ^ 64

set_option maxHeartbeats 12000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {i : FlashAttnBwdPostprocessConvertdQ_In 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz s := by
  have p0   := hL.intParam_facts (off := 0)   (w := .w64) (by decide) (by decide)
  have p24  := hL.intParam_facts (off := 24)  (w := .w64) (by decide) (by decide)
  have p32  := hL.intParam_facts (off := 32)  (w := .w64) (by decide) (by decide)
  have p40  := hL.intParam_facts (off := 40)  (w := .w64) (by decide) (by decide)
  have p48  := hL.intParam_facts (off := 48)  (w := .w32) (by decide) (by decide)
  have p52  := hL.intParam_facts (off := 52)  (w := .w32) (by decide) (by decide)
  have p64  := hL.intParam_facts (off := 64)  (w := .w64) (by decide) (by decide)
  have p72  := hL.intParam_facts (off := 72)  (w := .w64) (by decide) (by decide)
  have p80  := hL.intParam_facts (off := 80)  (w := .w64) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w64) (by decide) (by decide)
  have p104 := hL.intParam_facts (off := 104) (w := .w64) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPostprocessConvertdQ_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_align, h_d_pos, h_d_le, h_str_align, _, h_contig, h_sdqa,
    h_sh_dqa, h_cu_ub, h_su_cu, h_cu_al, h_su_al, h_cu_mono, h_seq_leL, h_novar_L, h_L_lt,
    _, h_seqlen, _, h_H, h_D, h_grid, _⟩
  have p56 : MemRead.load L.param 56 .w32 = some (.int (paramInt L 56 .w32)) ∧ MemRead.intAt? L.param 56 .w32 = some (paramInt L 56 .w32) ∧ 0 ≤ paramInt L 56 .w32 ∧ paramInt L 56 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 56 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, hnone] at h_H
  have p8 : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32)) ∧ MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32) ∧ 0 ≤ paramInt L 8 .w32 ∧ paramInt L 8 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 8 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p48.2.1, p96.2.1, hnone] at h_sh_dqa
  have p12 : MemRead.load L.param 12 .w32 = some (.int (paramInt L 12 .w32)) ∧ MemRead.intAt? L.param 12 .w32 = some (paramInt L 12 .w32) ∧ 0 ≤ paramInt L 12 .w32 ∧ paramInt L 12 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 12 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p48.2.1, p52.2.1, p56.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hnone] at h_contig
  have p16 : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32)) ∧ MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32) ∧ 0 ≤ paramInt L 16 .w32 ∧ paramInt L 16 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 16 .w32 (by decide) with h | hnone
    · exact h
    · by_cases hcu : paramInt L 96 .w64 = 0 <;>
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p12.2.1, p48.2.1, p52.2.1, p56.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hnone] at h_contig
  have p60 : MemRead.load L.param 60 .w32 = some (.int (paramInt L 60 .w32)) ∧ MemRead.intAt? L.param 60 .w32 = some (paramInt L 60 .w32) ∧ 0 ≤ paramInt L 60 .w32 ∧ paramInt L 60 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 60 .w32 (by decide) with h | hnone
    · exact h
    · by_cases hcu : paramInt L 96 .w64 = 0 <;>
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p12.2.1, p16.2.1, p48.2.1, p52.2.1, p56.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hnone] at h_contig
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
    p0.2.1, p8.2.1, p12.2.1, p16.2.1, p24.2.1, p32.2.1, p40.2.1, p48.2.1, p52.2.1, p56.2.1, p60.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, p104.2.1] at h_align h_d_pos h_d_le h_str_align h_L_lt h_H h_D h_grid
  have hH_s := signedBits_eq_of_nonneg p56.2.2.1 p56.2.2.2 (Nat.cast_nonneg sz.H) h_H
  have hD_s := signedBits_eq_of_nonneg p52.2.2.1 p52.2.2.2 (Nat.cast_nonneg sz.D) h_D
  have hsH : signedBits .w32 (paramInt L 56 .w32) = (sz.H : ℤ) := h_H
  have hsD : signedBits .w32 (paramInt L 52 .w32) = (sz.D : ℤ) := h_D
  simp only [hsH, hsD] at h_align h_d_pos h_d_le
  have h8_lt31 : signedBits .w32 (paramInt L 8 .w32) < 2 ^ 31 := by
    have hp := p8.2.2; unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hp ⊢; split_ifs <;> omega
  have h16_lt31 : signedBits .w32 (paramInt L 16 .w32) < 2 ^ 31 := by
    have hp := p16.2.2; unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hp ⊢; split_ifs <;> omega
  have htdiv_gx : ((sz.L : ℤ) + 128 - 1).tdiv 128 = ((sz.L : ℤ) + 127) / 128 := by
    rw [show (sz.L : ℤ) + 128 - 1 = (sz.L : ℤ) + 127 by omega]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp only [htdiv_gx] at h_grid
  have hdqa_sh1_eq : signedBits .w32 (paramInt L 12 .w32) = (sz.H : ℤ) := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p12.2.1, p16.2.1, p48.2.1, p52.2.1, p56.2.1, p60.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hsH, hsD] at h_contig
      exact h_contig.2.2.2.1
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p12.2.1, p16.2.1, p48.2.1, p52.2.1, p56.2.1, p60.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hsH, hsD] at h_contig
      exact h_contig.2.2.1
  have hdqa_sh2_eq : signedBits .w32 (paramInt L 16 .w32) = if paramInt L 96 .w64 ≠ 0 then 1 else (sz.B : ℤ) := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p12.2.1, p16.2.1, p48.2.1, p52.2.1, p56.2.1, p60.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hsH, hsD] at h_contig
      exact h_contig.2.2.2.2.1
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p12.2.1, p16.2.1, p48.2.1, p52.2.1, p56.2.1, p60.2.1, p64.2.1, p72.2.1, p80.2.1, p96.2.1, hcu, hsH, hsD] at h_contig
      exact h_contig.2.2.2.1
  have hsdqa1_eq : signedBits .w64 (paramInt L 24 .w64) = signedBits .w32 (paramInt L 8 .w32) := by
    by_cases hcu : paramInt L 96 .w64 = 0 <;>
      (lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p8.2.1, p12.2.1, p24.2.1, p32.2.1, p96.2.1, hcu] at h_sdqa; exact h_sdqa.1)
  have hsdqa2_eq : signedBits .w64 (paramInt L 32 .w64) = if paramInt L 96 .w64 ≠ 0 then 0 else signedBits .w32 (paramInt L 8 .w32) * (sz.H : ℤ) := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p8.2.1, p12.2.1, p24.2.1, p32.2.1, p96.2.1, hcu, hdqa_sh1_eq] at h_sdqa
      exact h_sdqa.2
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        p8.2.1, p12.2.1, p24.2.1, p32.2.1, p96.2.1, hcu] at h_sdqa
      exact h_sdqa.2
  have h_sh_dqa_v : paramInt L 96 .w64 ≠ 0 →
      signedBits .w32 (paramInt L 8 .w32) = (signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 128 - 1).tdiv 128 * 128 * 128 := by
    intro hcu
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p8.2.1, p48.2.1, p96.2.1, hcu] at h_sh_dqa
    exact h_sh_dqa
  have h_sh_dqa_nv : paramInt L 96 .w64 = 0 →
      signedBits .w32 (paramInt L 8 .w32) = (signedBits .w32 (paramInt L 48 .w32) + 128 - 1).tdiv 128 * 128 * 128 := by
    intro hcu
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p8.2.1, p48.2.1, p96.2.1, hcu] at h_sh_dqa
    exact h_sh_dqa
  have h_novar_L' : paramInt L 96 .w64 = 0 → (sz.L : ℤ) = signedBits .w32 (paramInt L 48 .w32) := by
    intro hcu
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p48.2.1, p96.2.1, hcu] at h_novar_L
    exact h_novar_L
  -- Extract cu_seqlens[b], cu_seqlens[b+1], and seqused[b] per batch item
  have hcu_val : ∀ b : Fin sz.B, paramInt L 96 .w64 ≠ 0 →
      ∃ c0 c1 : ℤ,
        MemRead.load M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int c0) ∧
        MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 ∧
        MemRead.load M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int c1) ∧
        MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 ∧
        0 ≤ c0 ∧ c0 ≤ c1 ∧ c1 ≤ signedBits .w32 (paramInt L 48 .w32) ∧ c1 < 2 ^ 24 := by
    intro b hcu_nz
    have hm_b := h_cu_mono ⟨b, ⟨⟩⟩
    have hub_b := h_cu_ub ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p48.2.1, p96.2.1, p104.2.1, hcu_nz, Nat.cast_add, Nat.cast_one] at hm_b hub_b
    have hnn0 : ¬ (paramInt L 96 .w64 + (b : ℤ) * 4 < 0) := by have := p96.2.2.1; omega
    have hnn1 : ¬ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4 < 0) := by have := p96.2.2.1; omega
    simp only [hnn0, hnn1, ↓reduceIte] at hm_b hub_b
    cases h0 : MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 with
    | none => simp [h0] at hm_b
    | some c0 =>
      cases h1 : MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 with
      | none => simp [h1] at hub_b
      | some c1 =>
        simp only [h1, Option.bind_some, Option.map_some] at hub_b
        lowered_simp [] at hub_b
        have hm_l : 0 ≤ signedBits .w32 c0 ∧ signedBits .w32 c0 ≤ signedBits .w32 c1 := by
          by_cases hsu : paramInt L 104 .w64 = 0
          · simp only [h0, h1, hsu, ↓reduceIte, Option.bind_some, Option.map_some] at hm_b
            lowered_simp [] at hm_b; exact hm_b
          · have hnn_su : ¬ (paramInt L 104 .w64 + (b : ℤ) * 4 < 0) := by have := p104.2.2.1; omega
            simp only [h0, h1, hsu, hnn_su, ↓reduceIte, Option.bind_some, Option.map_some] at hm_b
            cases hsu0 : MemRead.intAt? M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 with
            | none => simp [hsu0] at hm_b; split_ifs at hm_b <;> simp at hm_b
            | some sq =>
              simp only [hsu0, Option.bind_some, Option.map_some] at hm_b
              lowered_simp [] at hm_b; exact ⟨hm_b.1, hm_b.2.1⟩
        have hl0 := load_of_intAt? h0
        have hl1 := load_of_intAt? h1
        have hf0 := hM _ _ _ hl0; simp only [Width.bits, Int.reducePow] at hf0
        have hf1 := hM _ _ _ hl1; simp only [Width.bits, Int.reducePow] at hf1
        have hs0 := signedBits_w32_lt_half hf0.1 hf0.2 hm_l.1
        have hs1 := signedBits_w32_lt_half hf1.1 hf1.2 (by omega)
        rw [hs0.2, hs1.2] at hm_l
        rw [hs1.2] at hub_b
        have hsh0_nn : 0 ≤ signedBits .w32 (paramInt L 48 .w32) := by omega
        have hsh_eq : signedBits .w32 (paramInt L 8 .w32) =
            (signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 127) / 128 * 16384 := by
          have hs := h_sh_dqa_v hcu_nz
          rw [show signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 128 - 1 =
              signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 127 by omega,
              Int.tdiv_eq_ediv_of_nonneg (by omega)] at hs
          linarith
        exact ⟨c0, c1, hl0, rfl, hl1, rfl, by omega, by omega, by omega, by omega⟩
  have hsh0_nonneg : 0 < sz.B → 0 ≤ signedBits .w32 (paramInt L 48 .w32) := by
    intro hB_pos
    by_cases hcu : paramInt L 96 .w64 = 0
    · have := h_novar_L' hcu; omega
    · obtain ⟨_, c1, _, _, _, _, hc0, hc01, hc1, _⟩ := hcu_val ⟨0, hB_pos⟩ hcu; omega
  have hsh0_var_bound : 0 < sz.B → paramInt L 96 .w64 ≠ 0 → signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 < 2 ^ 24 := by
    intro hB_pos hcu
    have hnn := hsh0_nonneg hB_pos
    have hs := h_sh_dqa_v hcu
    rw [show signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 128 - 1 =
        signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 127 by omega,
        Int.tdiv_eq_ediv_of_nonneg (by omega)] at hs
    omega
  have hsh0_novar : paramInt L 96 .w64 = 0 → paramInt L 48 .w32 = (sz.L : ℤ) ∧ (sz.L : ℤ) < 2 ^ 24 := by
    intro hcu
    have hnv := h_novar_L' hcu
    have hs := h_sh_dqa_nv hcu
    have h48 := signedBits_eq_of_nonneg p48.2.2.1 p48.2.2.2 (Nat.cast_nonneg sz.L) hnv.symm
    rw [← hnv, show (sz.L : ℤ) + 128 - 1 = (sz.L : ℤ) + 127 by omega,
        Int.tdiv_eq_ediv_of_nonneg (by omega)] at hs
    exact ⟨h48.2, by omega⟩
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by
    by_cases hB0 : sz.B = 0
    · omega
    · by_cases hcu : paramInt L 96 .w64 = 0
      · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte] at hdqa_sh2_eq; omega
      · have := hsh0_var_bound (by omega) hcu; omega
  have hdqa_sh0_eq : 0 < sz.B → signedBits .w32 (paramInt L 8 .w32) =
      ((if paramInt L 96 .w64 ≠ 0 then signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 else (sz.L : ℤ)) + 127) / 128 * 16384 := by
    intro hB_pos
    have hnn := hsh0_nonneg hB_pos
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]
      have hnv := h_novar_L' hcu
      have hs := h_sh_dqa_nv hcu
      rw [← hnv, show (sz.L : ℤ) + 128 - 1 = (sz.L : ℤ) + 127 by omega, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hs
      linarith
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]
      have hs := h_sh_dqa_v hcu
      rw [show signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 128 - 1 =
          signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 + 127 by omega, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hs
      linarith
  have hsu_val : ∀ b : Fin sz.B, paramInt L 104 .w64 ≠ 0 →
      ∃ sq : ℤ,
        MemRead.load M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int sq) ∧
        MemRead.intAt? M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 = some sq ∧
        sq = (sz.seqlen_q b : ℤ) ∧ 0 ≤ sq ∧ sq ≤ (sz.L : ℤ) ∧
        (paramInt L 96 .w64 ≠ 0 → ∀ c0 c1 : ℤ,
          MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 →
          MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 →
          sq ≤ c1 - c0) := by
    intro b hsu_nz
    have hsq := h_seqlen ⟨b, ⟨⟩⟩
    have hleL := h_seq_leL ⟨b, ⟨⟩⟩
    have hsc := h_su_cu ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p48.2.1, p96.2.1, p104.2.1, hsu_nz, Nat.cast_add, Nat.cast_one] at hsq hleL hsc
    have hnn : ¬ (paramInt L 104 .w64 + (b : ℤ) * 4 < 0) := by have := p104.2.2.1; omega
    simp only [hnn, ↓reduceIte] at hsq hleL hsc
    cases h0 : MemRead.intAt? M₀ (paramInt L 104 .w64 + (b : ℤ) * 4).toNat .w32 with
    | none => simp [h0] at hsq
    | some sq =>
      simp only [h0, Option.bind_some, Option.map_some] at hsq hleL hsc
      lowered_simp [] at hsq hleL
      have hl0 := load_of_intAt? h0
      have hf0 := hM _ _ _ hl0
      have hs0 := signedBits_eq_of_nonneg hf0.1 hf0.2 (Nat.cast_nonneg (sz.seqlen_q b)) hsq.2
      rw [hsq.2] at hleL hsc
      refine ⟨sq, hl0, rfl, hs0.2, by omega, by omega, ?_⟩
      intro hcu_nz c0 c1 hc0 hc1
      have hnn0 : ¬ (paramInt L 96 .w64 + (b : ℤ) * 4 < 0) := by have := p96.2.2.1; omega
      have hnn1 : ¬ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4 < 0) := by have := p96.2.2.1; omega
      simp only [hcu_nz, hnn0, hnn1, hc0, hc1, ↓reduceIte, Option.bind_some, Option.map_some] at hsc
      lowered_simp [] at hsc
      obtain ⟨c0', c1', _, hc0', _, hc1', hc0_nn, hc01, _, hc1_lt⟩ := hcu_val b hcu_nz
      have heq0 : c0 = c0' := Option.some.inj (hc0.symm.trans hc0')
      have heq1 : c1 = c1' := Option.some.inj (hc1.symm.trans hc1')
      have hsc0 : signedBits .w32 c0 = c0 := signedBits_of_lt_half (by omega) (by omega)
      have hsc1 : signedBits .w32 c1 = c1 := signedBits_of_lt_half (by omega) (by omega)
      rw [hsc0, hsc1] at hsc; omega
  have hseq_ub : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) ≤ (sz.L : ℤ) := by
    intro b
    have hsq := h_seqlen ⟨b, ⟨⟩⟩
    have hleL := h_seq_leL ⟨b, ⟨⟩⟩
    by_cases hsu : paramInt L 104 .w64 = 0
    · by_cases hcu : paramInt L 96 .w64 = 0
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          p48.2.1, p96.2.1, p104.2.1, hsu, hcu] at hsq hleL
        omega
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          p48.2.1, p96.2.1, p104.2.1, hsu, hcu, Nat.cast_add, Nat.cast_one] at hsq hleL
        obtain ⟨c0, c1, _, hc0, _, hc1, _, _, _, _⟩ := hcu_val b hcu
        have hnn0 : ¬ (paramInt L 96 .w64 + (b : ℤ) * 4 < 0) := by have := p96.2.2.1; omega
        have hnn1 : ¬ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4 < 0) := by have := p96.2.2.1; omega
        simp only [hnn0, hnn1, hc0, hc1, ↓reduceIte, Option.bind_some, Option.map_some] at hsq hleL
        lowered_simp [] at hsq hleL; omega
    · obtain ⟨sq, _, _, heq, _, hle, _⟩ := hsu_val b hsu; omega
  have hseq_novar : ∀ b : Fin sz.B, paramInt L 104 .w64 = 0 → paramInt L 96 .w64 = 0 → (sz.seqlen_q b : ℤ) = (sz.L : ℤ) := by
    intro b hsu hcu
    have hsq := h_seqlen ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p48.2.1, p96.2.1, p104.2.1, hsu, hcu] at hsq
    have h48 := hsh0_novar hcu
    rw [h48.1, signedBits_of_lt_half (by omega) (by omega)] at hsq; omega
  have hseq_var : ∀ b : Fin sz.B, paramInt L 104 .w64 = 0 → paramInt L 96 .w64 ≠ 0 →
      ∀ c0 c1 : ℤ,
        MemRead.intAt? M₀ (paramInt L 96 .w64 + (b : ℤ) * 4).toNat .w32 = some c0 →
        MemRead.intAt? M₀ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some c1 →
        (sz.seqlen_q b : ℤ) = c1 - c0 := by
    intro b hsu hcu c0 c1 hc0 hc1
    have hsq := h_seqlen ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
      p48.2.1, p96.2.1, p104.2.1, hsu, hcu, Nat.cast_add, Nat.cast_one] at hsq
    have hnn0 : ¬ (paramInt L 96 .w64 + (b : ℤ) * 4 < 0) := by have := p96.2.2.1; omega
    have hnn1 : ¬ (paramInt L 96 .w64 + ((b : ℤ) + 1) * 4 < 0) := by have := p96.2.2.1; omega
    simp only [hnn0, hnn1, hc0, hc1, ↓reduceIte, Option.bind_some, Option.map_some] at hsq
    lowered_simp [] at hsq
    obtain ⟨c0', c1', _, hc0', _, hc1', hc0_nn, hc01, _, hc1_lt⟩ := hcu_val b hcu
    have heq0 : c0 = c0' := Option.some.inj (hc0.symm.trans hc0')
    have heq1 : c1 = c1' := Option.some.inj (hc1.symm.trans hc1')
    have hsc0 : signedBits .w32 c0 = c0 := signedBits_of_lt_half (by omega) (by omega)
    have hsc1 : signedBits .w32 c1 = c1 := signedBits_of_lt_half (by omega) (by omega)
    rw [hsc0, hsc1] at hsq; omega
  exact
    { hgx := by omega
      hgy := by omega
      hgz := by omega
      hL_lt := by omega
      hD_pos := by omega
      hD_le := by omega
      hD_mod8 := by have := Int.emod_eq_zero_of_dvd h_align.2; omega
      hB_lt := hB_lt
      hH_lt := by have := hH_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
      hD_eq := hD_s.2
      hH_eq := hH_s.2
      hsh0_nonneg := hsh0_nonneg
      hsh0_novar := hsh0_novar
      hsh0_var_bound := hsh0_var_bound
      hdqa_sh0_eq := hdqa_sh0_eq
      hdqa_sh0_lt := h8_lt31
      hdqa_sh1_eq := hdqa_sh1_eq
      hdqa_sh2_eq := hdqa_sh2_eq
      hsdqa1_eq := hsdqa1_eq
      hsdqa2_eq := hsdqa2_eq
      hptrdQ_align := Int.emod_eq_zero_of_dvd h_align.1
      hsdQ0_mod8 := Int.emod_eq_zero_of_dvd h_str_align.1
      hsdQ2_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.1
      hsdQ3_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.2
      hcu_align := by
        intro hcu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          p96.2.1, hcu] at h_cu_al
        exact ⟨Int.emod_eq_zero_of_dvd h_cu_al.1, by omega⟩
      hsu_align := by
        intro hsu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          p104.2.1, hsu] at h_su_al
        exact ⟨Int.emod_eq_zero_of_dvd h_su_al.1, by omega⟩
      hcu_val := hcu_val
      hsu_val := hsu_val
      hseq_ub := hseq_ub
      hseq_novar := hseq_novar
      hseq_var := hseq_var
      hload_0 := p0.1, hint_0 := p0.2.1
      hint_8 := p8.2.1, hint_12 := p12.2.1, hint_16 := p16.2.1
      hload_24 := p24.1, hint_24 := p24.2.1
      hload_32 := p32.1, hint_32 := p32.2.1
      hload_40 := p40.1, hint_40 := p40.2.1
      hload_48 := p48.1, hint_48 := p48.2.1
      hload_52 := p52.1, hint_52 := p52.2.1
      hint_56 := p56.2.1
      hload_64 := p64.1, hint_64 := p64.2.1
      hload_72 := p72.1, hint_72 := p72.2.1
      hload_80 := p80.1, hint_80 := p80.2.1
      hload_96 := p96.1, hint_96 := p96.2.1, hp96 := p96.2.2
      hload_104 := p104.1, hint_104 := p104.2.1, hp104 := p104.2.2 }

/-! ## 2. Common Thread-Term Evaluation (`seqlen_q`, `cu_seqlens`, `dQ` base address) -/

private structure CommonCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q)
    (F : PreFacts L M₀ sz s)
    (cid : Dim3) (t : Nat) (hcz : cid.z < L.nctaid.z) (cuOff : ℤ)
    (env : Var → Option (Val 𝕜)) : Prop where
  ht1 : evalInt env M₀ t1 = some (if paramInt L 96 .w64 = 0 then 1 else 0)
  hcu_ne : evalInt env M₀ t9 = some (if paramInt L 96 .w64 ≠ 0 then 1 else 0)
  ht7 : evalInt env M₀ t7 = some (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ)
  hcta_ok : evalInt env M₀ t10 = some (if paramInt L 96 .w64 ≠ 0 → (cid.x : ℤ) * 128 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) then 1 else 0)
  hcol_ge : evalInt env M₀ t13 = some (if (sz.D : ℤ) ≤ ((t % 16 : ℕ) : ℤ) * 8 then 1 else 0)
  hrow_tid : evalInt env M₀ t14 = some ((t / 16 : ℕ) : ℤ)
  hrem_min : evalInt env M₀ t15 = some ((min ((sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) - (cid.x : ℤ) * 128) 128) % 2 ^ 32)
  htid_ne : evalInt env M₀ t17 = some (if t ≠ 0 then 1 else 0)
  htid_eq : evalInt env M₀ t18 = some (if t = 0 then 1 else 0)
  hcy64 : evalInt env M₀ t20 = some (cid.y : ℤ)
  hcz_sel64 : evalInt env M₀ t21 = some (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ))
  hbase_off : evalInt env M₀ t22 = some ((signedBits .w64 (paramInt L 72 .w64) * (cid.y : ℤ) + ((t % 16 : ℕ) : ℤ) * 8 + signedBits .w64 (paramInt L 80 .w64) * (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ))) % 2 ^ 64)
  hrow64 : evalInt env M₀ t23 = some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0))
  hcz_u : evalInt env M₀ t25 = some (cid.z : ℤ)
  hrtid_u : evalInt env M₀ t26 = some ((t / 16 : ℕ) : ℤ)
  hcx_u : evalInt env M₀ t27 = some (cid.x : ℤ)
  hcx_bm_u : evalInt env M₀ t28 = some ((cid.x : ℤ) * 128)
  hcy_u : evalInt env M₀ t30 = some (cid.y : ℤ)
  hcol_0 : evalInt env M₀ t31 = some (((t % 16 : ℕ) : ℤ) * 8 + 0)
  hcol_1 : evalInt env M₀ t41 = some (((t % 16 : ℕ) : ℤ) * 8 + 4)

private theorem eval_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    {cuOff : ℤ}
    (hcuOff : paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24) :
    CommonCtx L M₀ sz s F cid t hcz cuOff env := by
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by exact_mod_cast hcz_lt_nat
  have hL_lt := F.hL_lt
  have hcx_bm_lt : (cid.x : ℤ) * 128 < (sz.L : ℤ) := by have := F.hgx; omega
  have hB_lt := F.hB_lt
  have hH_lt := F.hH_lt
  have hD_le := F.hD_le
  have hseq_ub := F.hseq_ub ⟨cid.z, hcz_lt_nat⟩
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by rw [evalInt, SymTerm.evalVal, he.tid]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidY]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidZ]
  have hp96 := evalInt_env_param he M₀ F.hload_96
  have hp104 := evalInt_env_param he M₀ F.hload_104
  have hp52 : evalInt env M₀ (.var (.param 52 .w32)) = some (sz.D : ℤ) := by rw [← F.hD_eq]; exact evalInt_env_param he M₀ F.hload_52
  have ht0 : evalInt env M₀ t0 = some (if paramInt L 104 .w64 = 0 then 1 else 0) := by
    unfold t0; exact evalInt_setp_s64_eq0 hp104 F.hp104.1 F.hp104.2
  have ht1 : evalInt env M₀ t1 = some (if paramInt L 96 .w64 = 0 then 1 else 0) := by
    unfold t1; exact evalInt_setp_s64_eq0 hp96 F.hp96.1 F.hp96.2
  have hcu_ne : evalInt env M₀ t9 = some (if paramInt L 96 .w64 ≠ 0 then 1 else 0) := by
    unfold t9; exact evalInt_setp_s64_ne0 hp96 F.hp96.1 F.hp96.2
  have ht2 : evalInt env M₀ t2 = some ((cid.z : ℤ) * 4) := by
    unfold t2; exact evalInt_mulWide_s32_exact hcz_ev (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
  have ht7 : evalInt env M₀ t7 = some (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) := by
    unfold t7
    rw [evalInt_selp ht0]
    by_cases hsu : paramInt L 104 .w64 = 0
    · simp only [hsu, ↓reduceIte]
      rw [evalInt_selp ht1]
      by_cases hcu : paramInt L 96 .w64 = 0
      · simp only [hcu, ↓reduceIte]
        rw [evalInt_env_param he M₀ F.hload_48, (F.hsh0_novar hcu).1, F.hseq_novar ⟨cid.z, hcz_lt_nat⟩ hsu hcu]
      · simp only [hcu, ↓reduceIte, show ((0 : ℤ) = 1) ↔ False by decide]
        obtain ⟨c0, c1, hl0, hi0, hl1, hi1, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu
        have hal := F.hcu_align hcu
        have ht3 : evalInt env M₀ t3 = some (paramInt L 96 .w64 + (cid.z : ℤ) * 4) := by
          unfold t3; rw [evalInt_add64 hp96 ht2]; congr 1; exact Int.emod_eq_of_lt (by have := F.hp96.1; omega) (by omega)
        have ht4 : evalInt env M₀ t4 = some (paramInt L 96 .w64 + ((cid.z : ℤ) + 1) * 4) := by
          unfold t4; rw [evalInt_add64 ht3 (evalInt_const env M₀ 4)]; congr 1
          rw [show paramInt L 96 .w64 + (cid.z : ℤ) * 4 + 4 = paramInt L 96 .w64 + ((cid.z : ℤ) + 1) * 4 by ring]
          exact Int.emod_eq_of_lt (by have := F.hp96.1; omega) (by omega)
        have ht5 : evalInt env M₀ t5 = some c0 := by unfold t5; exact evalInt_initCell ht3 (by have := F.hp96.1; omega) hl0
        have hc1_ev := evalInt_initCell ht4 (by have := F.hp96.1; omega) hl1
        rw [evalInt_sub32_exact (bas := .s) hc1_ev ht5 (by omega) (by omega)]
        congr 1; exact (F.hseq_var ⟨cid.z, hcz_lt_nat⟩ hsu hcu c0 c1 hi0 hi1).symm
    · simp only [hsu, ↓reduceIte, show ((0 : ℤ) = 1) ↔ False by decide]
      obtain ⟨sq, hl, _, hsq_eq, _, _, _⟩ := F.hsu_val ⟨cid.z, hcz_lt_nat⟩ hsu
      have hal := F.hsu_align hsu
      have ht6 : evalInt env M₀ t6 = some (paramInt L 104 .w64 + (cid.z : ℤ) * 4) := by
        unfold t6; rw [evalInt_add64 hp104 ht2]; congr 1; exact Int.emod_eq_of_lt (by have := F.hp104.1; omega) (by omega)
      rw [evalInt_initCell ht6 (by have := F.hp104.1; omega) hl, hsq_eq]
  have ht9 := hcu_ne
  have ht8 : evalInt env M₀ t8 = some ((cid.x : ℤ) * 128) := by
    unfold t8; rw [evalInt_shl32_lit 7 7 rfl (by decide) hcx_ev]; congr 1; omega
  have ht10 : evalInt env M₀ t10 = some (if paramInt L 96 .w64 ≠ 0 → (cid.x : ℤ) * 128 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) then 1 else 0) := by
    unfold t10
    have hle := evalInt_setp_le_s32 ht7 ht8 (by omega) (by omega) (by omega) (by omega)
    have hand := evalInt_pbin_and_ite hle ht9
    rw [evalInt_pnot_ite hand]; congr 1; split_ifs <;> omega
  have hsub_rem : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t7 t8) = some (((sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) - (cid.x : ℤ) * 128) % 2 ^ 32) :=
    evalInt_sub32 (bas := .s) ht7 ht8
  have ht15 : evalInt env M₀ t15 = some ((min ((sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) - (cid.x : ℤ) * 128) 128) % 2 ^ 32) := by
    unfold t15
    exact evalInt_min_s32_signed hsub_rem (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)
  have hcta_ok := ht10
  have hrem_min := ht15
  have htid_adj : evalInt env M₀ t11 = some (t : ℤ) := by
    unfold t11
    have h1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) = some 0 := by
      rw [evalInt_shr_s32_lit 31 31 rfl (by decide) htid_ev (by omega) (by omega)]; congr 1; omega
    have h2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 28)) = some 0 := by
      rw [evalInt_shr_u32_lit 28 28 rfl (by decide) h1 (by decide) (by decide)]; rfl
    rw [evalInt_add32_exact (bas := .s) htid_ev h2 (by omega) (by omega)]; congr 1; try omega
  have hcol32 : evalInt env M₀ t12 = some (((t % 16 : ℕ) : ℤ) * 8) := by
    unfold t12
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t11 (.const 4294967280)) = some (((t / 16 : ℕ) * 16 : ℕ) : ℤ) := by
      rw [evalInt_and32_b htid_adj (by omega) (by omega) (by decide) (by decide)]
      congr 1; have hm : (4294967280 : ℤ).toNat = 2 ^ 32 - 2 ^ 4 := by decide
      rw [Int.toNat_natCast, hm, nat_and_two_pow_sub_two_pow t 32 4 (by decide)]
      have hlt : t / 2 ^ 4 < 2 ^ (32 - 4) := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) t11 (.const 4294967280))) = some ((t % 16 : ℕ) : ℤ) := by
      rw [evalInt_sub32_exact (bas := .s) htid_ev hand (by omega) (by omega)]; congr 1; omega
    rw [evalInt_shl32_lit 3 3 rfl (by decide) hsub]; congr 1; omega
  have hcol_ge : evalInt env M₀ t13 = some (if (sz.D : ℤ) ≤ ((t % 16 : ℕ) : ℤ) * 8 then 1 else 0) := by
    unfold t13; exact evalInt_setp_s32_ge hcol32 hp52 (by omega) (by omega) (by omega) (by omega)
  have hrow_tid : evalInt env M₀ t14 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t14; rw [evalInt_shr_s32_lit 4 4 rfl (by decide) htid_adj (by omega) (by omega)]; congr 1; try omega
  have htid_ne : evalInt env M₀ t17 = some (if t ≠ 0 then 1 else 0) := by
    unfold t17; rw [evalInt_setp_s32_ne htid_ev (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)]; congr 1; split_ifs <;> omega
  have htid_eq : evalInt env M₀ t18 = some (if t = 0 then 1 else 0) := by
    unfold t18; rw [evalInt_pnot_ite htid_ne]; congr 1; split_ifs <;> omega
  have hcy64 : evalInt env M₀ t20 = some (cid.y : ℤ) := by
    unfold t20; exact evalInt_cvt_s32_s64_exact hcy_ev (by omega) (by omega)
  have hcz_sel64 : evalInt env M₀ t21 = some (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) := by
    unfold t21; rw [evalInt_selp hcu_ne]
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]; exact evalInt_cvt_s32_s64_exact hcz_ev (by omega) (by omega)
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  have hbase_off : evalInt env M₀ t22 = some ((signedBits .w64 (paramInt L 72 .w64) * (cid.y : ℤ) + ((t % 16 : ℕ) : ℤ) * 8 + signedBits .w64 (paramInt L 80 .w64) * (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ))) % 2 ^ 64) := by
    unfold t22
    have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_72) hcy64
    have hc64 := evalInt_cvt_s32_s64_exact hcol32 (by omega) (by omega)
    have ha1 := evalInt_add64 (bas := .s) hm1 hc64
    have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_80) hcz_sel64
    rw [evalInt_add64 (bas := .s) ha1 hm2]
    congr 1; exact mod64_dq_off (paramInt L 72 .w64) (paramInt L 80 .w64) (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have hrow64 : evalInt env M₀ t23 = some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0)) := by
    unfold t23
    have hcu_sel : evalInt env M₀ (.app3 .selp t1 (.const 0) (.app1 (.cvt true .w32 true .w64 .w64) t5)) =
        some (if paramInt L 96 .w64 ≠ 0 then cuOff else 0) := by
      rw [evalInt_selp ht1]
      by_cases hcu : paramInt L 96 .w64 = 0
      · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
      · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]
        have ⟨hl0, _, hc0_nn, hc0_lt⟩ := hcuOff hcu
        have hal := F.hcu_align hcu
        have ht3 : evalInt env M₀ t3 = some (paramInt L 96 .w64 + (cid.z : ℤ) * 4) := by
          unfold t3; rw [evalInt_add64 hp96 ht2]; congr 1; exact Int.emod_eq_of_lt (by have := F.hp96.1; omega) (by omega)
        have ht5 : evalInt env M₀ t5 = some cuOff := by unfold t5; exact evalInt_initCell ht3 (by have := F.hp96.1; omega) hl0
        exact evalInt_cvt_s32_s64_exact ht5 (by omega) (by omega)
    have hcu_b : 0 ≤ (if paramInt L 96 .w64 ≠ 0 then cuOff else 0) ∧ (if paramInt L 96 .w64 ≠ 0 then cuOff else 0) < 2 ^ 24 := by
      by_cases hcu : paramInt L 96 .w64 = 0
      · simp [hcu]
      · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]; have := hcuOff hcu; omega
    have hrt64 := evalInt_cvt_s32_s64_exact hrow_tid (by omega) (by omega)
    have ha1 := evalInt_add64_exact (bas := .s) hcu_sel hrt64 (by omega) (by omega)
    have hcx_mw := evalInt_mulWide_s32_exact hcx_ev (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_mw (by omega) (by omega)]; congr 1; omega
  have hcz_u : evalInt env M₀ t25 = some (cid.z : ℤ) := by
    unfold t25; exact evalInt_cvt_s32_u64_exact hcz_ev (by omega) (by omega)
  have hrtid_u : evalInt env M₀ t26 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t26
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t / 16 : ℕ) : ℤ) := by
      rw [evalInt_div_s32_exact htid_ev (by omega) (by omega) (by decide) (by decide)]; congr 1; try omega
    exact evalInt_cvt_s32_u64_exact hd (by omega) (by omega)
  have hcx_u : evalInt env M₀ t27 = some (cid.x : ℤ) := by
    unfold t27; exact evalInt_cvt_s32_u64_exact hcx_ev (by omega) (by omega)
  have hcx_bm_u : evalInt env M₀ t28 = some ((cid.x : ℤ) * 128) := by
    unfold t28; exact evalInt_mulLo64_exact (bas := .s) hcx_u (evalInt_const env M₀ 128) (by omega) (by omega)
  have hcy_u : evalInt env M₀ t30 = some (cid.y : ℤ) := by
    unfold t30; exact evalInt_cvt_s32_u64_exact hcy_ev (by omega) (by omega)
  have hcol_0 : evalInt env M₀ t31 = some (((t % 16 : ℕ) : ℤ) * 8 + 0) := by
    unfold t31
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t % 16 : ℕ) : ℤ) := by
      rw [evalInt_rem_s32_exact htid_ev (by omega) (by omega) (by decide) (by decide)]; congr 1; try omega
    have hru := evalInt_cvt_s32_u64_exact hr (by omega) (by omega)
    rw [evalInt_mulLo64_exact (bas := .s) hru (evalInt_const env M₀ 8) (by omega) (by omega)]; congr 1; try omega
  have hcol_1 : evalInt env M₀ t41 = some (((t % 16 : ℕ) : ℤ) * 8 + 4) := by
    unfold t41; rw [evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4) hcol_0 (by omega) (by omega)]; congr 1; omega
  exact {
    ht1 := ht1, hcu_ne := hcu_ne, ht7 := ht7, hcta_ok := hcta_ok, hcol_ge := hcol_ge,
    hrow_tid := hrow_tid, hrem_min := hrem_min, htid_ne := htid_ne, htid_eq := htid_eq,
    hcy64 := hcy64, hcz_sel64 := hcz_sel64, hbase_off := hbase_off, hrow64 := hrow64,
    hcz_u := hcz_u, hrtid_u := hrtid_u, hcx_u := hcx_u, hcx_bm_u := hcx_bm_u,
    hcy_u := hcy_u, hcol_0 := hcol_0, hcol_1 := hcol_1 }

/-! ## 3. Shared `dQ` Write Context & Landing Helper -/

private structure WriteCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q)
    (F : PreFacts L M₀ sz s) (cid : Dim3) (t : Nat) (hcz : cid.z < L.nctaid.z) (cuOff : ℤ)
    (env : Var → Option (Val 𝕜)) : Prop where
  hcz_u : evalInt env M₀ t25 = some (cid.z : ℤ)
  hcy_u : evalInt env M₀ t30 = some (cid.y : ℤ)
  hcol_0 : evalInt env M₀ t31 = some (((t % 16 : ℕ) : ℤ) * 8 + 0)
  hcol_1 : evalInt env M₀ t41 = some (((t % 16 : ℕ) : ℤ) * 8 + 4)
  hrow_0 : evalInt env M₀ t29 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ))
  hg0_0 : HoldsIn env M₀ t19 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_0 : HoldsIn env M₀ t86 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_0_0 : evalInt env M₀ t24 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_0_1 : evalInt env M₀ t40 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_1 : evalInt env M₀ t47 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)
  hg0_1 : HoldsIn env M₀ t45 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_1 : HoldsIn env M₀ t97 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_1_0 : evalInt env M₀ t46 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_1_1 : evalInt env M₀ t49 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_2 : evalInt env M₀ t53 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)
  hg0_2 : HoldsIn env M₀ t51 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_2 : HoldsIn env M₀ t99 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_2_0 : evalInt env M₀ t52 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_2_1 : evalInt env M₀ t55 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_3 : evalInt env M₀ t59 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)
  hg0_3 : HoldsIn env M₀ t57 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_3 : HoldsIn env M₀ t101 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_3_0 : evalInt env M₀ t58 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_3_1 : evalInt env M₀ t61 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_4 : evalInt env M₀ t65 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)
  hg0_4 : HoldsIn env M₀ t63 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_4 : HoldsIn env M₀ t103 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_4_0 : evalInt env M₀ t64 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_4_1 : evalInt env M₀ t67 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_5 : evalInt env M₀ t71 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)
  hg0_5 : HoldsIn env M₀ t69 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_5 : HoldsIn env M₀ t105 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_5_0 : evalInt env M₀ t70 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_5_1 : evalInt env M₀ t73 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_6 : evalInt env M₀ t77 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)
  hg0_6 : HoldsIn env M₀ t75 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_6 : HoldsIn env M₀ t107 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_6_0 : evalInt env M₀ t76 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_6_1 : evalInt env M₀ t79 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)
  hrow_7 : evalInt env M₀ t83 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)
  hg0_7 : HoldsIn env M₀ t81 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0
  hgn_7 : HoldsIn env M₀ t109 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112 < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0
  ha_7_0 : evalInt env M₀ t82 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64)
  ha_7_1 : evalInt env M₀ t85 = some ((paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)) * signedBits .w64 (paramInt L 64 .w64) * 2 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64)

set_option maxHeartbeats 12000000 in
private theorem eval_write_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    {cuOff : ℤ}
    (hcuOff : paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24) :
    WriteCtx L M₀ sz s F cid t hcz cuOff env := by
  have C := eval_common F he hcx hcy hcz ht hcuOff
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have hL_lt := F.hL_lt
  have hcx_bm_lt : (cid.x : ℤ) * 128 < (sz.L : ℤ) := by have := F.hgx; omega
  have hseq_ub := F.hseq_ub ⟨cid.z, hcz_lt_nat⟩
  have hcu_b : 0 ≤ (if paramInt L 96 .w64 ≠ 0 then cuOff else 0) ∧ (if paramInt L 96 .w64 ≠ 0 then cuOff else 0) < 2 ^ 24 := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp [hcu]
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]; have := hcuOff hcu; omega
  have hcz_u := C.hcz_u; have hcy_u := C.hcy_u; have hcol_0 := C.hcol_0; have hcol_1 := C.hcol_1
  have hrtid_u := C.hrtid_u; have hcx_bm_u := C.hcx_bm_u
  have hcta_ok := C.hcta_ok; have hcol_ge := C.hcol_ge; have hrow_tid := C.hrow_tid; have hrem_min := C.hrem_min
  have htid_ne := C.htid_ne; have htid_eq := C.htid_eq; have hbase_off := C.hbase_off; have hrow64 := C.hrow64
  have hrow_0 : evalInt env M₀ t29 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ)) := by
    unfold t29; rw [evalInt_add64_exact (bas := .s) hrtid_u hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_0 : evalInt env M₀ t16 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t16
    have hge := evalInt_setp_ge_s32_signed hrow_tid hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_0 : HoldsIn env M₀ t19 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t19; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_0 htid_eq)]; split_ifs <;> omega
  have hgn_0 : HoldsIn env M₀ t86 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t86; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_0 htid_ne)]; split_ifs <;> omega
  have ha_0_0 : evalInt env M₀ t24 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t24
    have hm := evalInt_mulLo64 (bas := .s) hrow64 (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_0_1 : evalInt env M₀ t40 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t40
    rw [evalInt_add64 (bas := .b) ha_0_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_1 : evalInt env M₀ t47 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16) := by
    unfold t47
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 16) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_1 : evalInt env M₀ t44 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t44
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 16) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_1 : HoldsIn env M₀ t45 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t45; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_1 htid_eq)]; split_ifs <;> omega
  have hgn_1 : HoldsIn env M₀ t97 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t97; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_1 htid_ne)]; split_ifs <;> omega
  have ha_1_0 : evalInt env M₀ t46 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t46
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 16) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 16)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_1_1 : evalInt env M₀ t49 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t49
    rw [evalInt_add64 (bas := .b) ha_1_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_2 : evalInt env M₀ t53 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32) := by
    unfold t53
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 32) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_2 : evalInt env M₀ t50 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t50
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 32) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_2 : HoldsIn env M₀ t51 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t51; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_2 htid_eq)]; split_ifs <;> omega
  have hgn_2 : HoldsIn env M₀ t99 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t99; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_2 htid_ne)]; split_ifs <;> omega
  have ha_2_0 : evalInt env M₀ t52 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t52
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 32) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 32)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_2_1 : evalInt env M₀ t55 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t55
    rw [evalInt_add64 (bas := .b) ha_2_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_3 : evalInt env M₀ t59 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48) := by
    unfold t59
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 48) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_3 : evalInt env M₀ t56 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t56
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 48) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_3 : HoldsIn env M₀ t57 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t57; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_3 htid_eq)]; split_ifs <;> omega
  have hgn_3 : HoldsIn env M₀ t101 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t101; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_3 htid_ne)]; split_ifs <;> omega
  have ha_3_0 : evalInt env M₀ t58 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t58
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 48) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 48)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_3_1 : evalInt env M₀ t61 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t61
    rw [evalInt_add64 (bas := .b) ha_3_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_4 : evalInt env M₀ t65 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64) := by
    unfold t65
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 64) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_4 : evalInt env M₀ t62 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t62
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 64) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_4 : HoldsIn env M₀ t63 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t63; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_4 htid_eq)]; split_ifs <;> omega
  have hgn_4 : HoldsIn env M₀ t103 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t103; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_4 htid_ne)]; split_ifs <;> omega
  have ha_4_0 : evalInt env M₀ t64 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t64
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 64) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 64)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_4_1 : evalInt env M₀ t67 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t67
    rw [evalInt_add64 (bas := .b) ha_4_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_5 : evalInt env M₀ t71 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80) := by
    unfold t71
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 80) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_5 : evalInt env M₀ t68 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t68
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 80) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_5 : HoldsIn env M₀ t69 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t69; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_5 htid_eq)]; split_ifs <;> omega
  have hgn_5 : HoldsIn env M₀ t105 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t105; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_5 htid_ne)]; split_ifs <;> omega
  have ha_5_0 : evalInt env M₀ t70 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t70
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 80) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 80)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_5_1 : evalInt env M₀ t73 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t73
    rw [evalInt_add64 (bas := .b) ha_5_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_6 : evalInt env M₀ t77 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96) := by
    unfold t77
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 96) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_6 : evalInt env M₀ t74 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t74
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 96) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_6 : HoldsIn env M₀ t75 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t75; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_6 htid_eq)]; split_ifs <;> omega
  have hgn_6 : HoldsIn env M₀ t107 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t107; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_6 htid_ne)]; split_ifs <;> omega
  have ha_6_0 : evalInt env M₀ t76 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t76
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 96) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 96)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_6_1 : evalInt env M₀ t79 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t79
    rw [evalInt_add64 (bas := .b) ha_6_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  have hrow_7 : evalInt env M₀ t83 = some ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112) := by
    unfold t83
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 112) hrtid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hbg_7 : evalInt env M₀ t80 = some (if (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) then 1 else 0) := by
    unfold t80
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 112) (by omega) (by omega)
    have hge := evalInt_setp_ge_s32_signed ha hrem_min (by omega) (by omega) (by omega) (by omega)
    have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hcol_ge hge)
    rw [evalInt_pbin_and_ite hcta_ok hnot]; congr 1; split_ifs <;> omega
  have hg0_7 : HoldsIn env M₀ t81 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t = 0 := by
    unfold t81; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_7 htid_eq)]; split_ifs <;> omega
  have hgn_7 : HoldsIn env M₀ t109 ↔ (cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ) ∧ t ≠ 0 := by
    unfold t109; rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hbg_7 htid_ne)]; split_ifs <;> omega
  have ha_7_0 : evalInt env M₀ t82 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 0) * 2) % 2 ^ 64) := by
    unfold t82
    have hr := evalInt_add64_exact (bas := .s) hrow64 (evalInt_const env M₀ 112) (by omega) (by omega)
    have hr' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t23 (.const 112)) =
        some ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)) := by
      rw [hr]; congr 1; omega
    have hm := evalInt_mulLo64 (bas := .s) hr' (evalInt_env_param he M₀ F.hload_64)
    have ha := evalInt_add64 (bas := .s) hbase_off hm
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hsh]
    congr 1; rw [show (2 ^ 1 : ℤ) = 2 by decide]
    exact mod64_dq_addr (paramInt L 40 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112))
      (cid.y : ℤ) (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) (((t % 16 : ℕ) : ℤ) * 8)
  have ha_7_1 : evalInt env M₀ t85 = some ((paramInt L 40 .w64 +
      ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
      (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + 4) * 2) % 2 ^ 64) := by
    unfold t85
    rw [evalInt_add64 (bas := .b) ha_7_0 (evalInt_const env M₀ 8), emod_add_l]
    congr 1; ring
  exact {
    hcz_u := hcz_u
    hcy_u := hcy_u
    hcol_0 := hcol_0
    hcol_1 := hcol_1
    hrow_0 := hrow_0
    hg0_0 := hg0_0
    hgn_0 := hgn_0
    ha_0_0 := ha_0_0
    ha_0_1 := ha_0_1
    hrow_1 := hrow_1
    hg0_1 := hg0_1
    hgn_1 := hgn_1
    ha_1_0 := ha_1_0
    ha_1_1 := ha_1_1
    hrow_2 := hrow_2
    hg0_2 := hg0_2
    hgn_2 := hgn_2
    ha_2_0 := ha_2_0
    ha_2_1 := ha_2_1
    hrow_3 := hrow_3
    hg0_3 := hg0_3
    hgn_3 := hgn_3
    ha_3_0 := ha_3_0
    ha_3_1 := ha_3_1
    hrow_4 := hrow_4
    hg0_4 := hg0_4
    hgn_4 := hgn_4
    ha_4_0 := ha_4_0
    ha_4_1 := ha_4_1
    hrow_5 := hrow_5
    hg0_5 := hg0_5
    hgn_5 := hgn_5
    ha_5_0 := ha_5_0
    ha_5_1 := ha_5_1
    hrow_6 := hrow_6
    hg0_6 := hg0_6
    hgn_6 := hgn_6
    ha_6_0 := ha_6_0
    ha_6_1 := ha_6_1
    hrow_7 := hrow_7
    hg0_7 := hg0_7
    hgn_7 := hgn_7
    ha_7_0 := ha_7_0
    ha_7_1 := ha_7_1 }

private theorem dq_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {cuts : CutVal} {cid : Dim3} {t : Nat}
    (F : PreFacts L M₀ sz s)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    {cuOff : ℤ}
    (hcuOff : paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24)
    (rowOff colOff : ℤ) (hrow0 : 0 ≤ rowOff)
    (hrow_lt : (cid.x : ℤ) * 128 + (t / 16 : ℕ) + rowOff < (sz.seqlen_q ⟨cid.z, by rw [← F.hgz]; exact hcz⟩ : ℤ))
    (hcol_lt : ((t % 16 : ℕ) : ℤ) * 8 < (sz.D : ℤ))
    (hcol_off : colOff = 0 ∨ colOff = 4)
    (elem : ViewElem) (addr : SymTerm) (helem_view : elem.view = 0)
    (hidx_ev : elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + rowOff), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + colOff)])
    (haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀ addr =
      some ((paramInt L 40 .w64 +
        ((if paramInt L 96 .w64 ≠ 0 then cuOff else 0) + ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + rowOff)) * signedBits .w64 (paramInt L 64 .w64) * 2 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 +
        (if paramInt L 96 .w64 ≠ 0 then 0 else (cid.z : ℤ)) * signedBits .w64 (paramInt L 80 .w64) + colOff) * 2) % 2 ^ 64)) :
    ∃ view, layout.outputs[elem.view]? = some view ∧ ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t none 0) M₀ addr = some start ∧ 0 < 4 ∧
      (widthOfBytes 8).isSome ∧
      ((∀ k < 4, view.shape.InShape (bumpLast idx k) ∧
        ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 8 ∧
            start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (4 = 1 ∨ (p - k * w_t.bytes) % 8 = 0)) ∨
       (view.hasBuffer binding params L ∧
        ∀ k < 4, ¬ view.shape.InShape (bumpLast idx k) ∧
          ∃ p w_t, view.BufferCell params binding L p w_t ∧
          4 * w_t.bytes = 8 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (4 = 1 ∨ (p - k * w_t.bytes) % 8 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome (FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q)
            (FlashAttnBwdPostprocessConvertdQ_In 𝕜 sz.B sz.H sz.D sz.seqlen_q) Unit)), layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [helem_view]
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by exact_mod_cast hcz_lt_nat
  have hD_m8 := F.hD_mod8
  refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
  intro k hk
  refine ⟨by
    lowered_simp [bumpLast]
    refine ⟨by omega, by omega, ?_⟩
    have hfin : (⟨(cid.z : ℤ).toNat, by omega⟩ : Fin sz.B) = ⟨cid.z, hcz_lt_nat⟩ := by ext; simp
    rw [hfin]
    rcases hcol_off with rfl | rfl <;> omega, fun e he_idx => ?_⟩
  rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
  change [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
    [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + rowOff), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + colOff) + (k : ℤ)] at he_idx
  simp only [List.cons.injEq, and_true] at he_idx
  rcases he_idx with ⟨hbf, hif, hhf, hdf⟩
  have hbf_nat : (b_f : ℕ) = cid.z := by omega
  refine ⟨paramInt L 40 .w64 + ((if paramInt L 96 .w64 ≠ 0 then cuOff * signedBits .w64 (paramInt L 64 .w64) else (b_f : ℤ) * signedBits .w64 (paramInt L 80 .w64)) +
    (i_f : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (h_f : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (d_f : ℤ)) * 2,
    .float .bf16, .w16, ?_, rfl, by decide, ?_, Or.inr ?_⟩
  · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
    by_cases hcu : paramInt L 96 .w64 = 0
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        F.hint_40, F.hint_64, F.hint_72, F.hint_80, F.hint_96, hcu]
    · obtain ⟨_, hi0, hc0_nn, hc0_lt⟩ := hcuOff hcu
      have hnn : ¬ (paramInt L 96 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hp96.1; omega
      have hi0' : MemRead.intAt? M₀ (paramInt L 96 .w64 + (b_f : ℤ) * 4).toNat .w32 = some cuOff := by rw [hbf]; exact hi0
      have hsc0 : signedBits .w32 cuOff = cuOff := signedBits_of_lt_half (by omega) (by omega)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
        F.hint_40, F.hint_64, F.hint_72, F.hint_80, F.hint_96, hcu, hnn, hi0', hsc0]
  · rw [hbf, hif, hhf, hdf]; simp only [Width.bytes, Nat.cast_ofNat]; congr 1
    by_cases hcu : paramInt L 96 .w64 = 0 <;> simp only [hcu, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  · rw [hdf]; simp only [Width.bytes, Nat.cast_ofNat]
    by_cases hcu : paramInt L 96 .w64 = 0
    · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte]
      exact dq_addr_mod8 F.hptrdQ_align F.hsdQ0_mod8 F.hsdQ2_mod8 F.hsdQ3_mod8 (by rcases hcol_off with rfl | rfl <;> omega)
    · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte]
      have hrewrite :
          paramInt L 40 .w64 + (cuOff * signedBits .w64 (paramInt L 64 .w64) + (i_f : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
            (h_f : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((((t % 16 : ℕ) : ℤ) * 8 + colOff) + (k : ℤ))) * 2 - (k : ℤ) * 2 =
          paramInt L 40 .w64 + (0 * signedBits .w64 (paramInt L 80 .w64) + (cuOff + (i_f : ℤ)) * signedBits .w64 (paramInt L 64 .w64) +
            (h_f : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((((t % 16 : ℕ) : ℤ) * 8 + colOff) + (k : ℤ))) * 2 - (k : ℤ) * 2 := by ring
      rw [hrewrite]
      exact dq_addr_mod8 F.hptrdQ_align F.hsdQ0_mod8 F.hsdQ2_mod8 F.hsdQ3_mod8 (by rcases hcol_off with rfl | rfl <;> omega)

/-! ## 4. TMA Bulk Read (`dQaccum`, input view 0) Landing Proof -/

private theorem mdQaccum_bufferDims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    (F : PreFacts L M₀ sz s) :
    bufferDims binding params L "mdQaccum" =
      some [(signedBits .w32 (paramInt L 8 .w32), 1),
            (signedBits .w32 (paramInt L 12 .w32), signedBits .w64 (paramInt L 24 .w64)),
            (signedBits .w32 (paramInt L 16 .w32), signedBits .w64 (paramInt L 32 .w64))] := by
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil]
  have hs0 : srcVar binding params L "mdQaccum.shape[0]" = some (.int (signedBits .w32 (paramInt L 8 .w32))) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_8]
  have hs1 : srcVar binding params L "mdQaccum.shape[1]" = some (.int (signedBits .w32 (paramInt L 12 .w32))) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_12]
  have hs2 : srcVar binding params L "mdQaccum.shape[2]" = some (.int (signedBits .w32 (paramInt L 16 .w32))) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_16]
  have hst0 : srcVar binding params L "mdQaccum.stride[0]" = some (.int 1) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding]
  have hst1 : srcVar binding params L "mdQaccum.stride[1]" = some (.int (signedBits .w64 (paramInt L 24 .w64))) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_24]
  have hst2 : srcVar binding params L "mdQaccum.stride[2]" = some (.int (signedBits .w64 (paramInt L 32 .w64))) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_32]
  simp [show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, hs0, hs1, hs2, hst0, hst1, hst2, SrcValue.toInt]

set_option maxHeartbeats 12000000 in
private theorem tma_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {i : FlashAttnBwdPostprocessConvertdQ_In 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (F : PreFacts L M₀ sz s)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (hiter : iter < 16384)
    {l : LoopSummary} (hl : l.depth = 0)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some l) iter) M₀ (.app2 (.pbin .and) t10 t18))
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ (view : TensorLayout (FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q ×
        FlashAttnBwdPostprocessConvertdQ_In 𝕜 sz.B sz.H sz.D sz.seqlen_q)),
      layout.inputs[0]? = some view ∧
      ∃ (f_layout : Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ∃ idx, ViewElem.indicesAt { view := 0, indices := [t25, t30, (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))), (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8)))] }
          (cutIterEnv cuts L cid t (some l) iter) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t (some l) iter) M₀
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 14)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t20))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t21))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))) = some start ∧ 0 < 1 ∧
      ∀ (j : ℕ), j < 1 → ((view.hasBuffer binding params L ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64) ∨
        view.shape.InShape (bumpLast idx j)) ∧
      ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
        ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - (j : ℤ) * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
            ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  let env := cutIterEnv cuts L cid t (some l) iter
  have he : EnvAgreesIter L cid t iter env := envAgreesIter_cutIterEnv cuts L cid t iter l hl
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by exact_mod_cast hcz_lt_nat
  have hL_lt := F.hL_lt
  have hgx := F.hgx
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidZ]
  have h_mdqa_var : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 0 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, params, binding, F.hint_0]
  have h_bufDims := mdQaccum_bufferDims F
  have h_cu_ex : ∃ cuOff : ℤ, paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24 := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · exact ⟨0, fun h => absurd hcu h⟩
    · obtain ⟨c0, _, hl0, hi0, _, _, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu
      exact ⟨c0, fun _ => ⟨hl0, hi0, hc0_nn, by omega⟩⟩
  obtain ⟨cuOff, hcuOff⟩ := h_cu_ex
  have C := eval_common F he.toEnvAgrees hcx hcy hcz ht hcuOff
  have hgd' : (paramInt L 96 .w64 ≠ 0 → (cid.x : ℤ) * 128 < (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ)) ∧ t = 0 := by
    have hand := evalInt_pbin_and_ite C.hcta_ok C.htid_eq
    rw [holdsIn_iff_evalInt hand] at hgd; split_ifs at hgd <;> omega
  have hcz_u := C.hcz_u; have hcy_u := C.hcy_u; have hcx_u := C.hcx_u
  have ht1 := C.ht1; have hcy64 := C.hcy64; have hcz_sel64 := C.hcz_sel64
  have h_it0 : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    rw [evalInt, SymTerm.evalVal, he.iter0]
  have hd2 := evalInt_div_s64 (d := 2) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd2r2 := evalInt_rem_s64 (d := 2) hd2 (by omega) (by omega) (by decide) (by decide)
  have hr_a := evalInt_mulLo64_exact (bas := .s) hd2r2 (evalInt_const env M₀ 8) (by omega) (by omega)
  have hd16 := evalInt_div_s64 (d := 16) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hr_b := evalInt_rem_s64 (d := 8) hd16 (by omega) (by omega) (by decide) (by decide)
  have hr_ab := evalInt_add64_exact (bas := .s) hr_a hr_b (by omega) (by omega)
  have hd128 := evalInt_div_s64 (d := 128) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd128r4 := evalInt_rem_s64 (d := 4) hd128 (by omega) (by omega) (by decide) (by decide)
  have hr_c := evalInt_mulLo64_exact (bas := .s) hd128r4 (evalInt_const env M₀ 16) (by omega) (by omega)
  have hr_abc := evalInt_add64_exact (bas := .s) hr_ab hr_c (by omega) (by omega)
  have hd8192 := evalInt_div_s64 (d := 8192) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd8192r2 := evalInt_rem_s64 (d := 2) hd8192 (by omega) (by omega) (by decide) (by decide)
  have hr_c2 := evalInt_mulLo64_exact (bas := .s) hd8192r2 (evalInt_const env M₀ 64) (by omega) (by omega)
  have hr_abcd := evalInt_add64_exact (bas := .s) hr_abc hr_c2 (by omega) (by omega)
  have hdN := evalInt_div_s64 (d := 16384) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hcx_add := evalInt_add64_exact (bas := .s) hcx_u hdN (by omega) (by omega)
  have hr_d := evalInt_mulLo64_exact (bas := .s) hcx_add (evalInt_const env M₀ 128) (by omega) (by omega)
  have hrow_ev : evalInt env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))) =
      some ((cid.x : ℤ) * 128 + ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64)) := by
    rw [evalInt_add64_exact (bas := .s) hr_abcd hr_d (by omega) (by omega)]; congr 1; omega
  have h_d0 := evalInt_rem_s64 (d := 2) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd4 := evalInt_div_s64 (d := 4) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd4r4 := evalInt_rem_s64 (d := 4) hd4 (by omega) (by omega) (by decide) (by decide)
  have h_d1 := evalInt_mulLo64_exact (bas := .s) hd4r4 (evalInt_const env M₀ 2) (by omega) (by omega)
  have h_d01 := evalInt_add64_exact (bas := .s) h_d0 h_d1 (by omega) (by omega)
  have hd512 := evalInt_div_s64 (d := 512) h_it0 (by omega) (by omega) (by decide) (by decide)
  have hd512r16 := evalInt_rem_s64 (d := 16) hd512 (by omega) (by omega) (by decide) (by decide)
  have h_d2 := evalInt_mulLo64_exact (bas := .s) hd512r16 (evalInt_const env M₀ 8) (by omega) (by omega)
  have hcol_ev : evalInt env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8))) =
      some ((iter : ℤ) % 2 + (iter : ℤ) / 4 % 4 * 2 + (iter : ℤ) / 512 % 16 * 8) := by
    exact evalInt_add64_exact (bas := .s) h_d01 h_d2 (by omega) (by omega)
  have h_it4 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.iter 0)) (.const 4)) = some (((iter : ℤ) * 4) % 2 ^ 64) :=
    evalInt_mulLo64 (bas := .u) h_it0 (evalInt_const env M₀ 4)
  by_cases hcu0 : paramInt L 96 .w64 = 0
  · -- Non-varlen case (`cu_seqlens = 0`)
    have hL24 := (F.hsh0_novar hcu0).2
    have hcx_lt_nm : (cid.x : ℤ) < ((sz.L : ℤ) + 127) / 128 := by have := F.hgx; omega
    have hdqa0 := F.hdqa_sh0_eq (by omega)
    simp only [hcu0, ne_eq, not_true_eq_false, ↓reduceIte] at hdqa0 hcz_sel64
    have hsh0_lt := F.hdqa_sh0_lt
    have hcx_te32 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)) = some ((cid.x : ℤ) * 16384) := by
      rw [evalInt_shl32_lit 14 14 rfl (by decide) hcx_ev]; congr 1; omega
    have hcx_te64 := evalInt_cvt_s32_s64_exact hcx_te32 (by omega) (by omega)
    have hrow_ev' := hrow_ev
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t30, (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))), (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8)))] }
        (cutIterEnv cuts L cid t (some l) iter) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 128 + ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64), ((iter : ℤ) % 2 + (iter : ℤ) / 4 % 4 * 2 + (iter : ℤ) / 512 % 16 * 8)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ t25 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ t30 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))) = _ from hrow_ev',
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8))) = _ from hcol_ev]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 14)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t20))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t21))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))) =
        some ((paramInt L 0 .w64 + ((cid.x : ℤ) * 16384 + (iter : ℤ) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 32 .w64)) * 4) % 2 ^ 64) := by
      have hsel0 : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) = some 0 := by rw [evalInt_selp ht1]; simp [hcu0]; rfl
      have hs0 := evalInt_add64_exact (bas := .s) hsel0 hcx_te64 (by omega) (by omega)
      rw [Int.zero_add] at hs0
      have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_24) hcy64
      have hs1 := evalInt_add64 (bas := .s) hs0 hm1
      have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_32) hcz_sel64
      have hs2 := evalInt_add64 (bas := .s) hs1 hm2
      have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hs2
      have hbase := evalInt_add64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_0) hsh
      rw [evalInt_add64 (bas := .u) hbase h_it4]
      congr 1; rw [show (2 ^ 2 : ℤ) = 4 by decide]
      exact mod64_tma_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 16384) (iter : ℤ)
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    constructor
    · left
      refine ⟨by simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, h_bufDims, binding], paramInt L 0 .w64 + ((cid.x : ℤ) * 16384 + (iter : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 32 .w64)) * 4, .w32, ?_, by decide, by simp⟩
      left
      refine ⟨"mdQaccum", rfl, paramInt L 0 .w64, .float .fp32, h_mdqa_var, rfl, _, h_bufDims,
        [(cid.x : ℤ) * 16384 + (iter : ℤ), (cid.y : ℤ), (cid.z : ℤ)], ?_, ?_⟩
      · refine List.Forall₂.cons ⟨by omega, by omega⟩ (List.Forall₂.cons ⟨by omega, by rw [F.hdqa_sh1_eq]; omega⟩ (List.Forall₂.cons ⟨by omega, by rw [F.hdqa_sh2_eq]; simp [hcu0]; omega⟩ List.Forall₂.nil))
      · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
    · intro e he_idx
      rcases e with ⟨b_f, h_f, i_f, d_f, ⟨⟩⟩
      change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] =
        [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 128 + ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64), ((iter : ℤ) % 2 + (iter : ℤ) / 4 % 4 * 2 + (iter : ℤ) / 512 % 16 * 8) + (0 : ℕ)] at he_idx
      simp only [List.cons.injEq, and_true, Nat.cast_zero, add_zero] at he_idx
      rcases he_idx with ⟨hbf, hhf, hif, hdf⟩
      refine ⟨paramInt L 0 .w64 + ((cid.x : ℤ) * 16384 + (iter : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 32 .w64)) * 4,
        .float .fp32, .w32, ?_, rfl, by decide, by simp, Or.inl rfl⟩
      · dsimp only [MemSpec.of, memSpec]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          F.hint_0, F.hint_24, F.hint_32, F.hint_96, hcu0]
        refine congrArg (fun x => paramInt L 0 .w64 + x * 4) ?_
        have hwm := wgmma_roundtrip (iter : ℤ) (by omega) (by omega)
        dsimp only at hwm
        have h0 : 0 ≤ (i_f : ℤ) := Int.natCast_nonneg _
        have h1 : 0 ≤ (d_f : ℤ) := Int.natCast_nonneg _
        have hi_div : (i_f : ℤ) / 128 = (cid.x : ℤ) := by
          rw [hif, Int.add_comm, Int.add_mul_ediv_right _ _ (by decide : (128 : ℤ) ≠ 0), Int.ediv_eq_zero_of_lt hwm.1 hwm.2.1, zero_add]
        have hi_mod : (i_f : ℤ) % 128 = ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64) := by
          rw [hif, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hwm.1 hwm.2.1]
        rw [hbf, hhf]
        simp only [Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg, h0, h1,
          show Int.tdiv 64 64 = 1 by decide, show Int.tdiv 128 64 = 2 by decide,
          show Int.tdiv 8192 2 = 4096 by decide, show Int.tdiv 16384 2 = 8192 by decide,
          show Int.tdiv 10240 2 = 5120 by decide, one_mul,
          Int.emod_nonneg _ (by decide : (128 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (80 : ℤ) ≠ 0),
          Int.emod_nonneg _ (by decide : (64 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (16 : ℤ) ≠ 0),
          Int.emod_nonneg _ (by decide : (8 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (2 : ℤ) ≠ 0)]
        generalize (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) = py
        generalize (cid.z : ℤ) * signedBits .w64 (paramInt L 32 .w64) = pz
        rw [← hi_mod, ← hdf] at hwm
        rw [hi_div]; linarith [hwm.2.2.2.2]
  · -- Varlen case (`cu_seqlens ≠ 0`)
    obtain ⟨c0, c1, hl0, hi0, hl1, hi1, hc0_nn, hc01, hc1_le, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu0
    have hsq_le_diff : (sz.seqlen_q ⟨cid.z, hcz_lt_nat⟩ : ℤ) ≤ c1 - c0 := by
      by_cases hsu : paramInt L 104 .w64 = 0
      · rw [F.hseq_var ⟨cid.z, hcz_lt_nat⟩ hsu hcu0 c0 c1 hi0 hi1]
      · obtain ⟨sq, _, _, hsq_eq, _, _, hle_diff⟩ := F.hsu_val ⟨cid.z, hcz_lt_nat⟩ hsu
        rw [← hsq_eq]; exact hle_diff hcu0 c0 c1 hi0 hi1
    have hcx_bm_lt_diff : (cid.x : ℤ) * 128 < c1 - c0 := lt_of_lt_of_le (hgd'.1 hcu0) hsq_le_diff
    have hvar_b := F.hsh0_var_bound (by omega) hcu0
    have hdqa0 := F.hdqa_sh0_eq (by omega)
    simp only [hcu0, ne_eq, not_false_eq_true, ↓reduceIte] at hdqa0 hcz_sel64
    have hsh0_lt := F.hdqa_sh0_lt
    have hal := F.hcu_align hcu0
    have ht2 : evalInt env M₀ t2 = some ((cid.z : ℤ) * 4) := by
      unfold t2; exact evalInt_mulWide_s32_exact hcz_ev (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
    have ht3 : evalInt env M₀ t3 = some (paramInt L 96 .w64 + (cid.z : ℤ) * 4) := by
      unfold t3; rw [evalInt_add64 (evalInt_env_param he.toEnvAgrees M₀ F.hload_96) ht2]; congr 1
      exact Int.emod_eq_of_lt (by have := F.hp96.1; omega) (by omega)
    have ht5 : evalInt env M₀ t5 = some c0 := by
      unfold t5; exact evalInt_initCell ht3 (by have := F.hp96.1; omega) hl0
    have hcz7 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidZ)) (.const 7)) = some ((cid.z : ℤ) * 128) := by
      rw [evalInt_shl32_lit 7 7 rfl (by decide) hcz_ev]; congr 1; omega
    have ht115 : evalInt env M₀ t115 = some (c0 + (cid.z : ℤ) * 128) := by
      unfold t115; exact evalInt_add32_exact (bas := .s) ht5 hcz7 (by omega) (by omega)
    have hsh1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t115 (.const 31)) = some 0 := by
      rw [evalInt_shr_s32_lit 31 31 rfl (by decide) ht115 (by omega) (by omega)]; congr 1; omega
    have hsh2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t115 (.const 31)) (.const 25)) = some 0 := by
      rw [evalInt_shr_u32_lit 25 25 rfl (by decide) hsh1 (by decide) (by decide)]; rfl
    have hadd0 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t115
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t115 (.const 31)) (.const 25))) = some (c0 + (cid.z : ℤ) * 128) := by
      rw [evalInt_add32_exact (bas := .s) ht115 hsh2 (by omega) (by omega)]; congr 1; try omega
    have hsh7 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) t115
          (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t115 (.const 31)) (.const 25))) (.const 7)) =
        some ((c0 + (cid.z : ℤ) * 128) * 128) := by
      rw [evalInt_shl32_lit 7 7 rfl (by decide) hadd0]; congr 1; omega
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
        (.app2 (.shl ⟨.b, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) t115
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t115 (.const 31)) (.const 25))) (.const 7))
        (.const 4294950912)) = some ((c0 + (cid.z : ℤ) * 128) / 128 * 16384) := by
      rw [evalInt_and32_b hsh7 (by omega) (by omega) (by decide) (by decide)]
      congr 1
      have hm : (4294950912 : ℤ).toNat = 2 ^ 32 - 2 ^ 14 := by decide
      rw [hm, nat_and_two_pow_sub_two_pow _ 32 14 (by decide)]
      have hlt32 : ((c0 + (cid.z : ℤ) * 128) * 128).toNat / 2 ^ 14 < 2 ^ (32 - 14) := by omega
      rw [Nat.mod_eq_of_lt hlt32]; omega
    have hvar_off := evalInt_cvt_s32_s64_exact hand (by omega) (by omega)
    have hcx_te32 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)) = some ((cid.x : ℤ) * 16384) := by
      rw [evalInt_shl32_lit 14 14 rfl (by decide) hcx_ev]; congr 1; omega
    have hcx_te64 := evalInt_cvt_s32_s64_exact hcx_te32 (by omega) (by omega)
    have hrow_ev' := hrow_ev
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t30, (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))), (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8)))] }
        (cutIterEnv cuts L cid t (some l) iter) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 128 + ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64), ((iter : ℤ) % 2 + (iter : ℤ) / 4 % 4 * 2 + (iter : ℤ) / 512 % 16 * 8)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ t25 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ t30 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2)) (.const 2)) (.const 8))
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16)) (.const 8)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 128)) (.const 4)) (.const 16)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 8192)) (.const 2)) (.const 64)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t27 (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 16384))) (.const 128))) = _ from hrow_ev',
        show evalInt (cutIterEnv cuts L cid t (some l) iter) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) (.var (.iter 0)) (.const 2))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.s, .w64⟩) (.var (.iter 0)) (.const 512)) (.const 16)) (.const 8))) = _ from hcol_ev]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 14)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t20))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t21))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))) =
        some ((paramInt L 0 .w64 + (((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 + (iter : ℤ) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          0 * signedBits .w64 (paramInt L 32 .w64)) * 4) % 2 ^ 64) := by
      have hsel_v : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) = some ((c0 + (cid.z : ℤ) * 128) / 128 * 16384) := by
        rw [evalInt_selp ht1]; simp only [hcu0, ↓reduceIte, show ((0 : ℤ) = 1) ↔ False by decide]; exact hvar_off
      have hs0 := evalInt_add64_exact (bas := .s) hsel_v hcx_te64 (by omega) (by omega)
      rw [show (c0 + (cid.z : ℤ) * 128) / 128 * 16384 + (cid.x : ℤ) * 16384 =
          ((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 by ring] at hs0
      have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_24) hcy64
      have hs1 := evalInt_add64 (bas := .s) hs0 hm1
      have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_32) hcz_sel64
      have hs2 := evalInt_add64 (bas := .s) hs1 hm2
      have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hs2
      have hbase := evalInt_add64 (bas := .s) (evalInt_env_param he.toEnvAgrees M₀ F.hload_0) hsh
      rw [evalInt_add64 (bas := .u) hbase h_it4]
      congr 1; rw [show (2 ^ 2 : ℤ) = 4 by decide]
      exact mod64_tma_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (cid.y : ℤ) 0 (((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384) (iter : ℤ)
    have htile_lt : ((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 + (iter : ℤ) < signedBits .w32 (paramInt L 8 .w32) := by
      have hstep : ((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ) + 1) * 128 ≤ signedBits .w32 (paramInt L 48 .w32) + (sz.B : ℤ) * 128 := by omega
      omega
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    constructor
    · left
      refine ⟨by simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, h_bufDims, binding], paramInt L 0 .w64 + (((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 + (iter : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) + 0 * signedBits .w64 (paramInt L 32 .w64)) * 4, .w32, ?_, by decide, by simp⟩
      left
      refine ⟨"mdQaccum", rfl, paramInt L 0 .w64, .float .fp32, h_mdqa_var, rfl, _, h_bufDims,
        [((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 + (iter : ℤ), (cid.y : ℤ), 0], ?_, ?_⟩
      · refine List.Forall₂.cons ⟨by omega, htile_lt⟩ (List.Forall₂.cons ⟨by omega, by rw [F.hdqa_sh1_eq]; omega⟩ (List.Forall₂.cons ⟨by omega, by rw [F.hdqa_sh2_eq]; simp [hcu0]⟩ List.Forall₂.nil))
      · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
    · intro e he_idx
      rcases e with ⟨b_f, h_f, i_f, d_f, ⟨⟩⟩
      change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] =
        [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 128 + ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64), ((iter : ℤ) % 2 + (iter : ℤ) / 4 % 4 * 2 + (iter : ℤ) / 512 % 16 * 8) + (0 : ℕ)] at he_idx
      simp only [List.cons.injEq, and_true, Nat.cast_zero, add_zero] at he_idx
      rcases he_idx with ⟨hbf, hhf, hif, hdf⟩
      have hnn : ¬ (paramInt L 96 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hp96.1; omega
      have hi0' : MemRead.intAt? M₀ (paramInt L 96 .w64 + (b_f : ℤ) * 4).toNat .w32 = some c0 := by rw [hbf]; exact hi0
      have hsc0 : signedBits .w32 c0 = c0 := signedBits_of_lt_half (by omega) (by omega)
      refine ⟨paramInt L 0 .w64 + (((c0 + (cid.z : ℤ) * 128) / 128 + (cid.x : ℤ)) * 16384 + (iter : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) + 0 * signedBits .w64 (paramInt L 32 .w64)) * 4,
        .float .fp32, .w32, ?_, rfl, by decide, by simp, Or.inl rfl⟩
      · dsimp only [MemSpec.of, memSpec]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding,
          F.hint_0, F.hint_24, F.hint_32, F.hint_96, hcu0, hnn, hi0', hsc0]
        refine congrArg (fun x => paramInt L 0 .w64 + x * 4) ?_
        have hwm := wgmma_roundtrip (iter : ℤ) (by omega) (by omega)
        dsimp only at hwm
        have h0 : 0 ≤ (i_f : ℤ) := Int.natCast_nonneg _
        have h1 : 0 ≤ (d_f : ℤ) := Int.natCast_nonneg _
        have hi_div : (i_f : ℤ) / 128 = (cid.x : ℤ) := by
          rw [hif, Int.add_comm, Int.add_mul_ediv_right _ _ (by decide : (128 : ℤ) ≠ 0), Int.ediv_eq_zero_of_lt hwm.1 hwm.2.1, zero_add]
        have hi_mod : (i_f : ℤ) % 128 = ((iter : ℤ) / 2 % 2 * 8 + (iter : ℤ) / 16 % 8 + (iter : ℤ) / 128 % 4 * 16 + (iter : ℤ) / 8192 % 2 * 64) := by
          rw [hif, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hwm.1 hwm.2.1]
        rw [hbf, hhf]
        have h2 : 0 ≤ c0 + (cid.z : ℤ) * 128 := by omega
        simp only [Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg, h0, h1, h2, zero_mul, add_zero,
          show Int.tdiv 64 64 = 1 by decide, show Int.tdiv 128 64 = 2 by decide,
          show Int.tdiv 8192 2 = 4096 by decide, show Int.tdiv 16384 2 = 8192 by decide,
          show Int.tdiv 10240 2 = 5120 by decide, one_mul,
          Int.emod_nonneg _ (by decide : (128 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (80 : ℤ) ≠ 0),
          Int.emod_nonneg _ (by decide : (64 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (16 : ℤ) ≠ 0),
          Int.emod_nonneg _ (by decide : (8 : ℤ) ≠ 0), Int.emod_nonneg _ (by decide : (2 : ℤ) ≠ 0)]
        generalize (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) = py
        rw [← hi_mod, ← hdf] at hwm
        rw [hi_div]; linarith [hwm.2.2.2.2]

/-! ## 5. `CutsHold`, `ReadEventsLand`, `WritesLand`, `OneWriter`, `OutputPlaces`, `ElementsWritten` -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ r hr
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · -- site 64: TMA bulk load of dQaccum (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    refine ⟨fun h => h, fun iter hiter hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hlt⟩ := hiter
    have hnn : n = 16384 := (by injection hn : 16384 = n).symm
    subst hnn
    exact tma_read_lands (i := i) F hcx hcy hcz ht (by omega) rfl hgd hlay
  · trivial
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 12000000 in
theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ w hw cid t hgrid
  have F := launch_pre_facts hL hM hpre
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have h_cu_ex : ∃ cuOff : ℤ, paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24 := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · exact ⟨0, fun h => absurd hcu h⟩
    · obtain ⟨c0, _, hl0, hi0, _, _, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu
      exact ⟨c0, fun _ => ⟨hl0, hi0, hc0_nn, by omega⟩⟩
  obtain ⟨cuOff, hcuOff⟩ := h_cu_ex
  have W := eval_write_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht hcuOff
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- write 0: phase=0 chunk=0 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 0 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_0_0
  · -- write 1: phase=0 chunk=0 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 0 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_0_1
  · -- write 2: phase=0 chunk=1 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 16 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_1_0
  · -- write 3: phase=0 chunk=1 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 16 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_1_1
  · -- write 4: phase=0 chunk=2 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 32 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_2_0
  · -- write 5: phase=0 chunk=2 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 32 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_2_1
  · -- write 6: phase=0 chunk=3 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 48 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_3_0
  · -- write 7: phase=0 chunk=3 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 48 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_3_1
  · -- write 8: phase=0 chunk=4 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 64 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_4_0
  · -- write 9: phase=0 chunk=4 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 64 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_4_1
  · -- write 10: phase=0 chunk=5 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 80 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_5_0
  · -- write 11: phase=0 chunk=5 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 80 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_5_1
  · -- write 12: phase=0 chunk=6 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 96 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_6_0
  · -- write 13: phase=0 chunk=6 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 96 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_6_1
  · -- write 14: phase=0 chunk=7 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 112 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_7_0
  · -- write 15: phase=0 chunk=7 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 112 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_7_1
  · -- write 16: phase=1 chunk=0 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 0 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_0_0
  · -- write 17: phase=1 chunk=0 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 0 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_0_1
  · -- write 18: phase=1 chunk=1 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 16 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_1_0
  · -- write 19: phase=1 chunk=1 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 16 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_1_1
  · -- write 20: phase=1 chunk=2 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 32 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_2_0
  · -- write 21: phase=1 chunk=2 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 32 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_2_1
  · -- write 22: phase=1 chunk=3 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 48 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_3_0
  · -- write 23: phase=1 chunk=3 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 48 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_3_1
  · -- write 24: phase=1 chunk=4 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 64 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_4_0
  · -- write 25: phase=1 chunk=4 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 64 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_4_1
  · -- write 26: phase=1 chunk=5 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 80 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_5_0
  · -- write 27: phase=1 chunk=5 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 80 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_5_1
  · -- write 28: phase=1 chunk=6 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 96 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_6_0
  · -- write 29: phase=1 chunk=6 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 96 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_6_1
  · -- write 30: phase=1 chunk=7 half=0
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 112 0 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_7_0
  · -- write 31: phase=1 chunk=7 half=1
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    exact dq_write_lands F hlay hcx hcy hcz ht hcuOff 112 4 (by omega) hrow_lt hcol_lt (by decide) _ _ rfl hidx_ev W.ha_7_1

set_option maxHeartbeats 12000000 in
private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q)
      (i : FlashAttnBwdPostprocessConvertdQ_In 𝕜 sz.B sz.H sz.D sz.seqlen_q) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hM _ hpre _ layout hlay o ho cid t iter hgrid hiter hgd idx hwidx
  have F := launch_pre_facts hL hM hpre
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by exact_mod_cast hcz_lt_nat
  have h_cu_ex : ∃ cuOff : ℤ, paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24 := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · exact ⟨0, fun h => absurd hcu h⟩
    · obtain ⟨c0, _, hl0, hi0, _, _, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu
      exact ⟨c0, fun _ => ⟨hl0, hi0, hc0_nn, by omega⟩⟩
  obtain ⟨cuOff, hcuOff⟩ := h_cu_ex
  have W := eval_write_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht hcuOff
  have hfin : (⟨(cid.z : ℤ).toNat, by omega⟩ : Fin sz.B) = ⟨cid.z, hcz_lt_nat⟩ := by ext; simp
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hg0_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_5.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_6.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega
  · cases hiter
    have ⟨hrow_lt, hcol_lt, _⟩ := W.hgn_7.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    have hD_m8 := F.hD_mod8
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; refine ⟨by omega, by omega, ?_⟩; rw [hfin]; omega

private theorem dq_idx_mod4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPostprocessConvertdQ_State 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (F : PreFacts L M₀ sz s) (hgrid : InGrid L summary.ntid cid t)
    {w : WriteEventSummary} (hw : w ∈ summary.writes)
    (hiter : LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter)
    {idx : List ℤ} (hidx : w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx) :
    ∃ a b c d, idx = [a, b, c, d] ∧ d % 4 = 0 := by
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
  have hcz_lt_nat : cid.z < sz.B := by rw [← F.hgz]; exact hcz
  have h_cu_ex : ∃ cuOff : ℤ, paramInt L 96 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
      MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
      0 ≤ cuOff ∧ cuOff < 2 ^ 24 := by
    by_cases hcu : paramInt L 96 .w64 = 0
    · exact ⟨0, fun h => absurd hcu h⟩
    · obtain ⟨c0, _, hl0, hi0, _, _, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val ⟨cid.z, hcz_lt_nat⟩ hcu
      exact ⟨c0, fun _ => ⟨hl0, hi0, hc0_nn, by omega⟩⟩
  obtain ⟨cuOff, hcuOff⟩ := h_cu_ex
  have W := eval_write_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht hcuOff
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t29, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t29 = _ from by simpa using W.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t47, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t47 = _ from by simpa using W.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t53, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t53 = _ from by simpa using W.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t59, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t59 = _ from by simpa using W.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t65, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t65 = _ from by simpa using W.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t71, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t71 = _ from by simpa using W.hrow_5,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 80), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t77, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t77 = _ from by simpa using W.hrow_6,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 96), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t31] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t31 = _ from W.hcol_0]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0), rfl, by omega⟩
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t25, t83, t30, t41] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t25 = _ from W.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t83 = _ from by simpa using W.hrow_7,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from W.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t41 = _ from W.hcol_1]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), ((cid.x : ℤ) * 128 + (t / 16 : ℕ) + 112), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4), rfl, by omega⟩

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.oneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜))
    (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hM _ hpre _ layout _ o _ _ cid cid' t t' iter₁ iter₂
    hgrid₁ hgrid₂ hiter₁ hiter₂ _ _ idx₁ hidx₁ _ idx₂ hidx₂ _ k₁ hk₁ k₂ hk₂ hbump
  have hsp : ∀ w ∈ summary.writes, w.span = 4 ∧ w.bytes = 8 := by
    intro w hw; rw [summary_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have h1 := hsp _ (List.getElem_mem h₁)
  have h2 := hsp _ (List.getElem_mem h₂)
  have F := launch_pre_facts hL hM hpre
  obtain ⟨a₁, b₁, c₁, d₁, rfl, hd₁⟩ := dq_idx_mod4 F hgrid₁ (List.getElem_mem h₁) hiter₁ hidx₁
  obtain ⟨a₂, b₂, c₂, d₂, rfl, hd₂⟩ := dq_idx_mod4 F hgrid₂ (List.getElem_mem h₂) hiter₂ hidx₂
  simp only [bumpLast, List.cons.injEq, and_true] at hbump
  rcases hbump with ⟨ha, hb, hc, hd⟩
  have hk12 : k₁ = k₂ ∧ d₁ = d₂ := by omega
  exact ⟨by simp [ha, hb, hc, hk12.2], by omega, by omega⟩

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.outputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

private theorem writerAt_zxy {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {w : WriteEventSummary} {xs : List ℤ} {cid : Dim3} {tid : Nat}
    {tz tx ty tt : SymTerm}
    (hwl : w.loop = none)
    (hwcta : w.writerCta = [(.sreg .ctaidZ, tz), (.sreg .ctaidX, tx), (.sreg .ctaidY, ty)])
    (hwth : w.writerThread = tt)
    (hz : evalInt (withCutVal cuts (atIndices (launchEnv L) xs)) M₀ tz = some (cid.z : ℤ))
    (hx : evalInt (withCutVal cuts (atIndices (launchEnv L) xs)) M₀ tx = some (cid.x : ℤ))
    (hy : evalInt (withCutVal cuts (atIndices (launchEnv L) xs)) M₀ ty = some (cid.y : ℤ))
    (ht : evalInt (withCutVal cuts (atIndices (launchEnv L) xs)) M₀ tt = some (tid : ℤ)) :
    w.writerAt L M₀ cuts xs = some (cid, tid, 0) := by
  rw [WriteEventSummary.writerAt, hwl, hwcta, hwth]
  have hlx : List.lookup (Var.sreg .ctaidX) [(.sreg .ctaidZ, tz), (.sreg .ctaidX, tx), (.sreg .ctaidY, ty)] = some tx := rfl
  have hly : List.lookup (Var.sreg .ctaidY) [(.sreg .ctaidZ, tz), (.sreg .ctaidX, tx), (.sreg .ctaidY, ty)] = some ty := rfl
  have hlz : List.lookup (Var.sreg .ctaidZ) [(.sreg .ctaidZ, tz), (.sreg .ctaidX, tx), (.sreg .ctaidY, ty)] = some tz := rfl
  simp only [hlx, hly, hlz, hx, hy, hz, ht, Option.map_some, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]
  rfl

set_option maxHeartbeats 12000000 in
theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  match k with
  | k' + 1 =>
    have hnone := hview.symm.trans (List.getElem?_eq_none (by show 1 ≤ k' + 1; omega))
    cases hnone
  | 0 =>
    change some _ = some view at hview; injection hview with hv; subst hv
    have F := launch_pre_facts hL hM hpre
    rcases idx with ⟨b, i_f, h, d_f, ⟨⟩⟩
    have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hL_lt := F.hL_lt; have hD_le := F.hD_le
    have hseq_ub := F.hseq_ub b
    have hb_lt : (b : ℤ) < 2 ^ 31 := by have := b.isLt; omega
    have hh_lt : (h : ℤ) < 2 ^ 31 := by have := h.isLt; omega
    have hi_lt : (i_f : ℤ) < (sz.seqlen_q b : ℤ) := by exact_mod_cast i_f.isLt
    have hd_lt : (d_f : ℤ) < (sz.D : ℤ) := by exact_mod_cast d_f.isLt
    let c : ℕ := ((i_f : ℕ) % 128) / 16
    let half : ℕ := ((d_f : ℕ) % 8) / 4
    let cid : Dim3 := ⟨(i_f : ℕ) / 128, (h : ℕ), (b : ℕ)⟩
    let tid : ℕ := (((i_f : ℕ) % 128) % 16) * 16 + (d_f : ℕ) / 8
    have hc_lt : c < 8 := by dsimp only [c]; omega
    have hhalf_lt : half < 2 := by dsimp only [half]; omega
    have hgrid : InGrid L summary.ntid cid tid := by
      refine ⟨by have := F.hgx; dsimp only [cid]; omega,
              by rw [F.hgy]; exact h.isLt,
              by rw [F.hgz]; exact b.isLt,
              by rw [summary_ntid]; dsimp only [tid]; omega⟩
    have h_cu_ex : ∃ cuOff : ℤ, paramInt L 96 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some (.int cuOff) ∧
        MemRead.intAt? M₀ (paramInt L 96 .w64 + (cid.z : ℤ) * 4).toNat .w32 = some cuOff ∧
        0 ≤ cuOff ∧ cuOff < 2 ^ 24 := by
      by_cases hcu : paramInt L 96 .w64 = 0
      · exact ⟨0, fun h => absurd hcu h⟩
      · obtain ⟨c0, _, hl0, hi0, _, _, hc0_nn, hc01, _, hc1_lt⟩ := F.hcu_val b hcu
        exact ⟨c0, fun _ => ⟨hl0, hi0, hc0_nn, by omega⟩⟩
    obtain ⟨cuOff, hcuOff⟩ := h_cu_ex
    have W := eval_write_ctx F (envAgrees_cutIterEnv cuts L cid tid) hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2) hcuOff
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)])
    have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
    have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (i_f : ℤ) := rfl
    have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (h : ℤ) := rfl
    have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (d_f : ℤ) := rfl
    have hp96_w : evalInt wenv M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      rw [evalInt, SymTerm.evalVal]; simp [wenv, withCutVal, atIndices, launchEnv, threadEnv, F.hload_96]
    have ht1_w : evalInt wenv M₀ t1 = some (if paramInt L 96 .w64 = 0 then 1 else 0) := by
      unfold t1; exact evalInt_setp_s64_eq0 hp96_w F.hp96.1 F.hp96.2
    have hwz : evalInt wenv M₀ t32 = some (cid.z : ℤ) := by
      unfold t32; rw [evalInt_selp ht1_w]
      by_cases hcu : paramInt L 96 .w64 = 0
      · simp only [hcu, ↓reduceIte]
        have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const wenv M₀ 2) (by omega) (by omega)
        rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 2) (by omega) (by omega) (by decide) (by decide)]
        congr 1; dsimp only [cid]; omega
      · simp only [hcu, ↓reduceIte, show ((0 : ℤ) = 1) ↔ False by decide]
        have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const wenv M₀ 4) (by omega) (by omega)
        rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
        congr 1; dsimp only [cid]; omega
    have hw_i2 : evalInt wenv M₀ t33 = some ((i_f : ℤ) * 2) := by
      unfold t33; exact evalInt_mulLo64_exact (bas := .s) ho1 (evalInt_const wenv M₀ 2) (by omega) (by omega)
    have hwx : evalInt wenv M₀ t34 = some (cid.x : ℤ) := by
      unfold t34
      rw [evalInt_div_u64_exact hw_i2 (evalInt_const wenv M₀ 256) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [cid]; omega
    have hwy : evalInt wenv M₀ t35 = some (cid.y : ℤ) := by
      unfold t35
      have hm := evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const wenv M₀ 2) (by omega) (by omega)
      rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 2) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [cid]; omega
    have hw_irem : evalInt wenv M₀ t36 = some ((((i_f : ℕ) % 128 : ℕ) : ℤ) * 2) := by
      unfold t36
      rw [evalInt_rem_u64_exact hw_i2 (evalInt_const wenv M₀ 256) (by omega) (by omega) (by decide) (by decide)]
      congr 1; omega
    have hw_d2_raw : evalInt wenv M₀ t38 = some (((d_f : ℤ) - (d_f : ℤ) % 4) * 2) := by
      unfold t38
      have hm1 := evalInt_mulLo64_exact (bas := .s) ho3 (evalInt_const wenv M₀ 2) (by omega) (by omega)
      have hmod := evalInt_zbin_emod ho3 (by decide : (4 : ℤ) ≠ 0)
      have hm2 := evalInt_mulLo64 (bas := .s) hmod (evalInt_const wenv M₀ (-2))
      rw [evalInt_add64 (bas := .s) hm1 hm2]
      congr 1
      simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
      have heq : (d_f : ℤ) * 2 + (d_f : ℤ) % 4 * -2 = ((d_f : ℤ) - (d_f : ℤ) % 4) * 2 := by ring
      rw [heq]; omega
    have hw_d2 : half = 0 → evalInt wenv M₀ t38 = some (((d_f : ℕ) / 8 : ℕ) * 16) := by
      intro h0; rw [hw_d2_raw]; congr 1; dsimp only [half] at h0; omega
    have hw_d2m8 : half = 1 → evalInt wenv M₀ t42 = some (((d_f : ℕ) / 8 : ℕ) * 16) := by
      intro h1; unfold t42
      rw [evalInt_sub64_exact (bas := .u) hw_d2_raw (evalInt_const wenv M₀ 8) (by dsimp only [half] at h1; omega) (by omega)]
      congr 1; dsimp only [half] at h1; omega
    have hfin_b : (⟨cid.z, by rw [← F.hgz]; exact hgrid.2.2.1⟩ : Fin sz.B) = b := by ext; rfl
    rw [summary_eq]
    by_cases ht0 : tid = 0
    · match hch : 2 * c + half with
    | 0 =>
      have hgd := (W.hg0_0).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.head _, rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_0, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ)), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 1 =>
      have hgd := (W.hg0_0).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_0, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ)), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 2 =>
      have hgd := (W.hg0_1).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_1, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 16), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 3 =>
      have hgd := (W.hg0_1).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_1, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 16), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 4 =>
      have hgd := (W.hg0_2).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_2, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 32), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 5 =>
      have hgd := (W.hg0_2).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_2, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 32), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 6 =>
      have hgd := (W.hg0_3).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_3, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 48), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 7 =>
      have hgd := (W.hg0_3).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_3, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 48), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 8 =>
      have hgd := (W.hg0_4).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_4, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 64), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 9 =>
      have hgd := (W.hg0_4).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_4, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 64), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 10 =>
      have hgd := (W.hg0_5).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_5, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 80), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 11 =>
      have hgd := (W.hg0_5).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_5, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 80), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 12 =>
      have hgd := (W.hg0_6).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_6, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 96), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 13 =>
      have hgd := (W.hg0_6).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_6, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 96), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 14 =>
      have hgd := (W.hg0_7).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_7, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 112), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 15 =>
      have hgd := (W.hg0_7).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy (by rw [ht0]; rfl), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_7, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 112), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
      | k' + 16 => omega
    · match hch : 2 * c + half with
    | 0 =>
      have hgd := (W.hgn_0).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_0, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ)), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 1 =>
      have hgd := (W.hgn_0).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_0, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ)), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 2 =>
      have hgd := (W.hgn_1).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_1, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 16), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 3 =>
      have hgd := (W.hgn_1).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_1, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 16), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 4 =>
      have hgd := (W.hgn_2).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_2, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 32), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 5 =>
      have hgd := (W.hgn_2).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_2, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 32), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 6 =>
      have hgd := (W.hgn_3).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_3, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 48), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 7 =>
      have hgd := (W.hgn_3).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_3, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 48), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 8 =>
      have hgd := (W.hgn_4).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_4, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 64), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 9 =>
      have hgd := (W.hgn_4).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_4, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 64), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 10 =>
      have hgd := (W.hgn_5).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_5, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 80), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 11 =>
      have hgd := (W.hgn_5).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_5, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 80), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 12 =>
      have hgd := (W.hgn_6).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_6, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 96), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 13 =>
      have hgd := (W.hgn_6).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_6, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 96), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 14 =>
      have hgd := (W.hgn_7).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t88 = some (tid : ℤ) := by
        unfold t88 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_7, W.hcy_u, W.hcol_0,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 112), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 0) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
    | 15 =>
      have hgd := (W.hgn_7).mpr ⟨by rw [hfin_b]; dsimp only [cid, tid]; omega, by dsimp only [tid]; omega, ht0⟩
      have hwt : evalInt wenv M₀ t94 = some (tid : ℤ) := by
        unfold t94 t87
        exact evalInt_bitpack_dq_tid (r := (i_f : ℕ) % 128) (c := (d_f : ℕ) / 8) hw_irem (hw_d2m8 (by dsimp only [c, half] at hch; omega)) (by omega) (by omega)
      refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))), rfl, cid, tid, 0,
        writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, W.hcz_u, W.hrow_7, W.hcy_u, W.hcol_1,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      change some [(b : ℤ), ((cid.x : ℤ) * 128 + (tid / 16 : ℕ) + 112), (h : ℤ),
        (((tid % 16 : ℕ) : ℤ) * 8 + 4) + ↑(((d_f : ℤ) % 4).toNat)] = some [(b : ℤ), (i_f : ℤ), (h : ℤ), (d_f : ℤ)]
      congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> (dsimp only [cid, tid]; omega)
      | k' + 16 => omega

theorem all_structural : summary.AllStructural (memSpec (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => writes_land L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => read_events_land L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => elements_written k hk L M₀ sz s i cuts

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written
#print axioms all_structural

end FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Structural
