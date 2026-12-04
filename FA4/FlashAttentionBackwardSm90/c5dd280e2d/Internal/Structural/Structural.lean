import FA4.FlashAttentionBackwardSm90.c5dd280e2d.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for FA-4
`FlashAttentionBackwardSm90` (sm90, `c5dd280e2d`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90
  (FlashAttentionBackwardSm90_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 1717986919)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 5)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 31))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 4294967295)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 80)))) (SymTerm.const 1) (SymTerm.const 0))
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 1))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w32 }) (t4) (SymTerm.const 0)
private def t6 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t6) (SymTerm.const 0)
private def t8 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 3)
private def t9 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (t5)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (t8))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t6) (SymTerm.const 1))))
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t11 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 976 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 1000 (Width.w64))) (t10) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 1008 (Width.w64))) (t11))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 10240)) (SymTerm.const 4))
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 4)
private def t14 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))
private def t15 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.const 1)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 1)
private def t18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t15)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t16))) (SymTerm.const 4294967295))
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 80)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 2)) (SymTerm.const 4)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 8)) (SymTerm.const 64)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 8)) (SymTerm.const 2)) (SymTerm.const 16)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 8)) (SymTerm.const 2048)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 64)) (SymTerm.const 16)) (SymTerm.const 512)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 64)) (SymTerm.const 20480)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 80)) (SymTerm.const 40960)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 16)) (SymTerm.const 8)) (SymTerm.const 8)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (t23)) (t24)) (t25)) (t26)) (t27)) (t28)) (t29)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 40960)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 4)
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 5120) (SymTerm.var (Var.boxElem))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-20480)) (t22)) (t23)) (t24)) (t25)) (t26)) (t27)) (t28)) (t29)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 40960)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 4)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 128)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)) (t40)
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0)
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.var (Var.tmapDim 768 1)))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 128)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t44) (SymTerm.const 1))
private def t46 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.const 0)
private def t47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.var (Var.tmapDim 768 2)))
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t44) (SymTerm.const 1)) (SymTerm.const 1))
private def t49 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t48) (SymTerm.const 0)
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t48) (SymTerm.var (Var.tmapDim 768 3)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 768 0)))) (t43)) (t47)) (t50)
private def t52 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t37)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 2)
private def t54 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t41)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 768 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t56 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t45)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 768 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t58 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t48)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 768 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 768)) (t53)) (t55)) (t57)) (t59)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 1)
private def t62 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 128)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 2))) (SymTerm.const 1)
private def t65 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 3))
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 128)
private def t67 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 0)) (SymTerm.const 127)) (SymTerm.const 6)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 0))) (t67)) (SymTerm.const 0)
private def t69 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 8192)
private def t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t68) (SymTerm.const 64)) (SymTerm.const 128)))
private def t71 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t68) (SymTerm.const 64)))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 64) (t37)
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t72) (SymTerm.const 0)
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 768 0)))) (t43)) (t47)) (t50)
private def t75 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t72)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 2)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 768)) (t76)) (t55)) (t57)) (t59)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 64)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 0))) (t67)) (SymTerm.const 0)
private def t80 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t79) (SymTerm.const 8192)
private def t81 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 64)) (SymTerm.const 128)))
private def t82 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 64)))
private def t83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.var (Var.tmapDim 640 1)))
private def t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.var (Var.tmapDim 640 2)))
private def t85 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t48) (SymTerm.var (Var.tmapDim 640 3)))
private def t86 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 640 0)))) (t83)) (t84)) (t85)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 640 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 640 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 640 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 640)) (t53)) (t87)) (t88)) (t89)
private def t91 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 640 0)))) (t83)) (t84)) (t85)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 640)) (t76)) (t87)) (t88)) (t89)
private def t93 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (t8)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 128)) (SymTerm.const 1))) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 0))
private def t94 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t6) (SymTerm.const 4))) (t93))
private def t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t7)) (t5)
private def t96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 928 (Width.w64))) (t11) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 920 (Width.w64))) (t10))) (SymTerm.const 2)
private def t97 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 968 (Width.w64))) (t11) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 960 (Width.w64))) (t10))) (SymTerm.const 2)
private def t98 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 2))
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (t95)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 320)
private def t101 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (t2)) (SymTerm.const 1))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 18446744073709551615) (t101)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t102) (SymTerm.const 1)
private def t104 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t101) (SymTerm.const 18446744073709551615)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t102) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t102))) (SymTerm.const 2147483647))
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 80))) (SymTerm.var (Var.boxElem))
private def t106 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.var (Var.tmapDim 256 1)))
private def t107 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.var (Var.tmapDim 256 2)))
private def t108 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t48) (SymTerm.var (Var.tmapDim 256 3)))
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t112 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t40)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 128))
private def t114 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t52)
private def t116 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 128 0)))
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 80)
private def t118 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t117) (SymTerm.const 0)
private def t119 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 128 1)))
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 80)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.const 1))
private def t122 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t121) (SymTerm.const 0)
private def t123 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t122) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t121) (SymTerm.var (Var.tmapDim 128 2)))
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.const 1)) (SymTerm.const 1))
private def t125 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t124) (SymTerm.const 0)
private def t126 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t125) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t124) (SymTerm.var (Var.tmapDim 128 3)))
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 128)) (t53)
private def t128 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t117)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 1)) (SymTerm.const 2)) (SymTerm.const 2)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (t129)
private def t131 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t121)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t131) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t133 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t124)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t133) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t135 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 128 0)))
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 128)) (t76)
private def t137 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.var (Var.tmapDim 384 1)))
private def t138 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.var (Var.tmapDim 384 2)))
private def t139 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t48) (SymTerm.var (Var.tmapDim 384 3)))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t143 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 512 0)))
private def t144 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 512 1)))
private def t145 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t122) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t121) (SymTerm.var (Var.tmapDim 512 2)))
private def t146 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t125) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t124) (SymTerm.var (Var.tmapDim 512 3)))
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 512)) (t53)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 1)) (SymTerm.const 2)) (SymTerm.const 2)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (t148)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t131) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t133) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t152 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 512 0)))
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 512)) (t76)
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 80)) (SymTerm.const 80)) (t117)
private def t155 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t154) (SymTerm.const 0)
private def t156 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t155) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t154) (SymTerm.var (Var.tmapDim 128 1)))
private def t157 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t154)
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t157) (t129)
private def t159 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))) (SymTerm.const 80))) (t128)
private def t160 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t155) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t154) (SymTerm.var (Var.tmapDim 512 1)))
private def t161 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t157) (t148)

private theorem summary_eq : summary =
  { ntid := 384
    params := [(896, Width.w64), (928, Width.w64), (920, Width.w64), (936, Width.w64), (968, Width.w64), (960, Width.w64), (0, Width.w32), (976, Width.w64), (1000, Width.w64), (1008, Width.w64)]
    writes := [
  { site := 326
    guard := t9
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t12) (t13)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 512)) (SymTerm.const 10)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 10240))) (SymTerm.const 80)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)) (SymTerm.const 4)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 5120)) (SymTerm.const 2)) (SymTerm.const 64))] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 316, entry := t3 }
    boxElems := some 5120
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t19), (Var.sreg (SReg.ctaidZ), t20)]
    writerThread := SymTerm.const 32
    writerInst := [(Var.boxElem, t32), (Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 40960))]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 5120), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 4))] },
  { site := 333
    guard := t9
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 20480)) (t13)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 512)) (SymTerm.const 10)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 10240))) (SymTerm.const 80)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 128)) (SymTerm.const 4)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.const 5120)) (SymTerm.const 2)) (SymTerm.const 64))] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 316, entry := t3 }
    boxElems := some 5120
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t19), (Var.sreg (SReg.ctaidZ), t20)]
    writerThread := SymTerm.const 32
    writerInst := [(Var.boxElem, t36), (Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 40960))]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 5120), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 4))] },
  { site := 1250
    guard := t51
    addr := t60
    bytes := 2
    span := 1
    elem := { view := 2, indices := [t58, t54, t56, t52] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t68)]
    writerDomain := [t69, t70, t71] },
  { site := 1252
    guard := t74
    addr := t77
    bytes := 2
    span := 1
    elem := { view := 2, indices := [t58, t54, t56, t75] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t79)]
    writerDomain := [t80, t81, t82] },
  { site := 1277
    guard := t86
    addr := t90
    bytes := 2
    span := 1
    elem := { view := 1, indices := [t58, t54, t56, t52] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t68)]
    writerDomain := [t69, t70, t71] },
  { site := 1279
    guard := t91
    addr := t92
    bytes := 2
    span := 1
    elem := { view := 1, indices := [t58, t54, t56, t75] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t79)]
    writerDomain := [t80, t81, t82] },
  { site := 1250
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t51)
    addr := t60
    bytes := 2
    span := 1
    elem := { view := 2, indices := [t58, t54, t56, t52] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t68)]
    writerDomain := [t69, t70, t71] },
  { site := 1252
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t74)
    addr := t77
    bytes := 2
    span := 1
    elem := { view := 2, indices := [t58, t54, t56, t75] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t79)]
    writerDomain := [t80, t81, t82] },
  { site := 1277
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t86)
    addr := t90
    bytes := 2
    span := 1
    elem := { view := 1, indices := [t58, t54, t56, t52] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t68)]
    writerDomain := [t69, t70, t71] },
  { site := 1279
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t91)
    addr := t92
    bytes := 2
    span := 1
    elem := { view := 1, indices := [t58, t54, t56, t75] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t79)]
    writerDomain := [t80, t81, t82] }
  ]
    reads := [
  { site := 145
    guard := t95
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 896 (Width.w64))) (t96)) (t13)
    bytes := 4
    loop := none
    boxElems := some 80
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.boxElem)] }) 1
    cells := [] },
  { site := 196
    guard := t95
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 936 (Width.w64))) (t97)) (t13)
    bytes := 4
    loop := none
    boxElems := some 80
    lift := .elems ({ view := 11, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.boxElem)] }) 1
    cells := [] },
  { site := 247
    guard := t99
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t96) (SymTerm.var (Var.param 896 (Width.w64)))) (SymTerm.const 320)) (t100)) (t13)
    bytes := 4
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 80
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), t105] }) 1
    cells := [] },
  { site := 280
    guard := t99
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.var (Var.param 936 (Width.w64)))) (SymTerm.const 320)) (t100)) (t13)
    bytes := 4
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 80
    lift := .elems ({ view := 11, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), t105] }) 1
    cells := [] },
  { site := 110
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 256 0)))) (t106)) (t107)) (t108)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 256)) (t53)) (t109)) (t110)) (t111)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t112, t113, t114, t52] }) 1
    cells := [] },
  { site := 117
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 256 0)))) (t106)) (t107)) (t108)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 256)) (t76)) (t109)) (t110)) (t111)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t112, t113, t114, t115] }) 1
    cells := [] },
  { site := 124
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t116) (t119)) (t123)) (t126)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t127) (t130)) (t132)) (t134)
    bytes := 2
    loop := none
    boxElems := some 5120
    lift := .elems ({ view := 0, indices := [t112, t128, t114, t52] }) 1
    cells := [] },
  { site := 132
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t135) (t119)) (t123)) (t126)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t136) (t130)) (t132)) (t134)
    bytes := 2
    loop := none
    boxElems := some 5120
    lift := .elems ({ view := 0, indices := [t112, t128, t114, t115] }) 1
    cells := [] },
  { site := 162
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.var (Var.tmapDim 384 0)))) (t137)) (t138)) (t139)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 384)) (t53)) (t140)) (t141)) (t142)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t112, t113, t114, t52] }) 1
    cells := [] },
  { site := 169
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.var (Var.tmapDim 384 0)))) (t137)) (t138)) (t139)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 384)) (t76)) (t140)) (t141)) (t142)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t112, t113, t114, t115] }) 1
    cells := [] },
  { site := 176
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t143) (t144)) (t145)) (t146)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t147) (t149)) (t150)) (t151)
    bytes := 2
    loop := none
    boxElems := some 5120
    lift := .elems ({ view := 9, indices := [t112, t128, t114, t52] }) 1
    cells := [] },
  { site := 184
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t152) (t144)) (t145)) (t146)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t153) (t149)) (t150)) (t151)
    bytes := 2
    loop := none
    boxElems := some 5120
    lift := .elems ({ view := 9, indices := [t112, t128, t114, t115] }) 1
    cells := [] },
  { site := 229
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t116) (t156)) (t123)) (t126))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t127) (t158)) (t132)) (t134)
    bytes := 2
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 5120
    lift := .elems ({ view := 0, indices := [t112, t159, t114, t52] }) 1
    cells := [] },
  { site := 236
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t135) (t156)) (t123)) (t126))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t136) (t158)) (t132)) (t134)
    bytes := 2
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 5120
    lift := .elems ({ view := 0, indices := [t112, t159, t114, t115] }) 1
    cells := [] },
  { site := 264
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t143) (t160)) (t145)) (t146))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t147) (t161)) (t150)) (t151)
    bytes := 2
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 5120
    lift := .elems ({ view := 9, indices := [t112, t159, t114, t52] }) 1
    cells := [] },
  { site := 271
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t152) (t160)) (t145)) (t146))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t153) (t161)) (t150)) (t151)
    bytes := 2
    loop := some { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }
    boxElems := some 5120
    lift := .elems ({ view := 9, indices := [t112, t159, t114, t115] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 384 := by rw [summary_eq]

private def loop0 : LoopSummary :=
  { depth := 0, trips := t17, tripsHold := t18, site := 316, entry := t3 }

private def loop1 : LoopSummary :=
  { depth := 0, trips := t103, tripsHold := t104, site := 210, entry := t98 }

/-! ## 2. CuTe Binding & `Layout.Expr.toString` Reduction Lemmas -/

private abbrev p0Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_0"
private abbrev p1Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_1"
private abbrev p2Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_2"
private abbrev p3Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_3"
private abbrev p4Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_4"
private abbrev p5Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_5"
private abbrev p6Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_6"
private abbrev p7Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_7"
private abbrev p8Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_8"
private abbrev p9Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_9"
private abbrev p10Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_10"
private abbrev p11Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_11"
private abbrev p12Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_12"
private abbrev p13Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_13"
private abbrev p14Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_14"

private theorem h_mQ_sh0_str : ((Layout.Expr.var "mQ.shape").get (.lit 0)).toString = "mQ.shape[0]" := rfl
private theorem h_mQ_sh1_str : ((Layout.Expr.var "mQ.shape").get (.lit 1)).toString = "mQ.shape[1]" := rfl
private theorem h_mQ_sh2_str : ((Layout.Expr.var "mQ.shape").get (.lit 2)).toString = "mQ.shape[2]" := rfl
private theorem h_mQ_sh3_str : ((Layout.Expr.var "mQ.shape").get (.lit 3)).toString = "mQ.shape[3]" := rfl
private theorem h_mQ_st0_str : ((Layout.Expr.var "mQ.stride").get (.lit 0)).toString = "mQ.stride[0]" := rfl
private theorem h_mQ_st1_str : ((Layout.Expr.var "mQ.stride").get (.lit 1)).toString = "mQ.stride[1]" := rfl
private theorem h_mQ_st2_str : ((Layout.Expr.var "mQ.stride").get (.lit 2)).toString = "mQ.stride[2]" := rfl
private theorem h_mQ_st3_str : ((Layout.Expr.var "mQ.stride").get (.lit 3)).toString = "mQ.stride[3]" := rfl
private theorem h_mQ_ex0_str : ((Layout.Expr.var "mQ.extent").get (.lit 0)).toString = "mQ.extent[0]" := rfl
private theorem h_mQ_ex1_str : ((Layout.Expr.var "mQ.extent").get (.lit 1)).toString = "mQ.extent[1]" := rfl
private theorem h_mQ_ex2_str : ((Layout.Expr.var "mQ.extent").get (.lit 2)).toString = "mQ.extent[2]" := rfl
private theorem h_mQ_ex3_str : ((Layout.Expr.var "mQ.extent").get (.lit 3)).toString = "mQ.extent[3]" := rfl

private theorem h_mK_sh0_str : ((Layout.Expr.var "mK.shape").get (.lit 0)).toString = "mK.shape[0]" := rfl
private theorem h_mK_sh1_str : ((Layout.Expr.var "mK.shape").get (.lit 1)).toString = "mK.shape[1]" := rfl
private theorem h_mK_sh2_str : ((Layout.Expr.var "mK.shape").get (.lit 2)).toString = "mK.shape[2]" := rfl
private theorem h_mK_sh3_str : ((Layout.Expr.var "mK.shape").get (.lit 3)).toString = "mK.shape[3]" := rfl
private theorem h_mK_st0_str : ((Layout.Expr.var "mK.stride").get (.lit 0)).toString = "mK.stride[0]" := rfl
private theorem h_mK_st1_str : ((Layout.Expr.var "mK.stride").get (.lit 1)).toString = "mK.stride[1]" := rfl
private theorem h_mK_st2_str : ((Layout.Expr.var "mK.stride").get (.lit 2)).toString = "mK.stride[2]" := rfl
private theorem h_mK_st3_str : ((Layout.Expr.var "mK.stride").get (.lit 3)).toString = "mK.stride[3]" := rfl
private theorem h_mK_ex0_str : ((Layout.Expr.var "mK.extent").get (.lit 0)).toString = "mK.extent[0]" := rfl
private theorem h_mK_ex1_str : ((Layout.Expr.var "mK.extent").get (.lit 1)).toString = "mK.extent[1]" := rfl
private theorem h_mK_ex2_str : ((Layout.Expr.var "mK.extent").get (.lit 2)).toString = "mK.extent[2]" := rfl
private theorem h_mK_ex3_str : ((Layout.Expr.var "mK.extent").get (.lit 3)).toString = "mK.extent[3]" := rfl

private theorem h_mV_sh0_str : ((Layout.Expr.var "mV.shape").get (.lit 0)).toString = "mV.shape[0]" := rfl
private theorem h_mV_sh1_str : ((Layout.Expr.var "mV.shape").get (.lit 1)).toString = "mV.shape[1]" := rfl
private theorem h_mV_sh2_str : ((Layout.Expr.var "mV.shape").get (.lit 2)).toString = "mV.shape[2]" := rfl
private theorem h_mV_sh3_str : ((Layout.Expr.var "mV.shape").get (.lit 3)).toString = "mV.shape[3]" := rfl
private theorem h_mV_st0_str : ((Layout.Expr.var "mV.stride").get (.lit 0)).toString = "mV.stride[0]" := rfl
private theorem h_mV_st1_str : ((Layout.Expr.var "mV.stride").get (.lit 1)).toString = "mV.stride[1]" := rfl
private theorem h_mV_st2_str : ((Layout.Expr.var "mV.stride").get (.lit 2)).toString = "mV.stride[2]" := rfl
private theorem h_mV_st3_str : ((Layout.Expr.var "mV.stride").get (.lit 3)).toString = "mV.stride[3]" := rfl
private theorem h_mV_ex0_str : ((Layout.Expr.var "mV.extent").get (.lit 0)).toString = "mV.extent[0]" := rfl
private theorem h_mV_ex1_str : ((Layout.Expr.var "mV.extent").get (.lit 1)).toString = "mV.extent[1]" := rfl
private theorem h_mV_ex2_str : ((Layout.Expr.var "mV.extent").get (.lit 2)).toString = "mV.extent[2]" := rfl
private theorem h_mV_ex3_str : ((Layout.Expr.var "mV.extent").get (.lit 3)).toString = "mV.extent[3]" := rfl

private theorem h_mdO_sh0_str : ((Layout.Expr.var "mdO.shape").get (.lit 0)).toString = "mdO.shape[0]" := rfl
private theorem h_mdO_sh1_str : ((Layout.Expr.var "mdO.shape").get (.lit 1)).toString = "mdO.shape[1]" := rfl
private theorem h_mdO_sh2_str : ((Layout.Expr.var "mdO.shape").get (.lit 2)).toString = "mdO.shape[2]" := rfl
private theorem h_mdO_sh3_str : ((Layout.Expr.var "mdO.shape").get (.lit 3)).toString = "mdO.shape[3]" := rfl
private theorem h_mdO_st0_str : ((Layout.Expr.var "mdO.stride").get (.lit 0)).toString = "mdO.stride[0]" := rfl
private theorem h_mdO_st1_str : ((Layout.Expr.var "mdO.stride").get (.lit 1)).toString = "mdO.stride[1]" := rfl
private theorem h_mdO_st2_str : ((Layout.Expr.var "mdO.stride").get (.lit 2)).toString = "mdO.stride[2]" := rfl
private theorem h_mdO_st3_str : ((Layout.Expr.var "mdO.stride").get (.lit 3)).toString = "mdO.stride[3]" := rfl
private theorem h_mdO_ex0_str : ((Layout.Expr.var "mdO.extent").get (.lit 0)).toString = "mdO.extent[0]" := rfl
private theorem h_mdO_ex1_str : ((Layout.Expr.var "mdO.extent").get (.lit 1)).toString = "mdO.extent[1]" := rfl
private theorem h_mdO_ex2_str : ((Layout.Expr.var "mdO.extent").get (.lit 2)).toString = "mdO.extent[2]" := rfl
private theorem h_mdO_ex3_str : ((Layout.Expr.var "mdO.extent").get (.lit 3)).toString = "mdO.extent[3]" := rfl

private theorem h_mdK_sh0_str : ((Layout.Expr.var "mdK.shape").get (.lit 0)).toString = "mdK.shape[0]" := rfl
private theorem h_mdK_sh1_str : ((Layout.Expr.var "mdK.shape").get (.lit 1)).toString = "mdK.shape[1]" := rfl
private theorem h_mdK_sh2_str : ((Layout.Expr.var "mdK.shape").get (.lit 2)).toString = "mdK.shape[2]" := rfl
private theorem h_mdK_sh3_str : ((Layout.Expr.var "mdK.shape").get (.lit 3)).toString = "mdK.shape[3]" := rfl
private theorem h_mdK_st0_str : ((Layout.Expr.var "mdK.stride").get (.lit 0)).toString = "mdK.stride[0]" := rfl
private theorem h_mdK_st1_str : ((Layout.Expr.var "mdK.stride").get (.lit 1)).toString = "mdK.stride[1]" := rfl
private theorem h_mdK_st2_str : ((Layout.Expr.var "mdK.stride").get (.lit 2)).toString = "mdK.stride[2]" := rfl
private theorem h_mdK_st3_str : ((Layout.Expr.var "mdK.stride").get (.lit 3)).toString = "mdK.stride[3]" := rfl
private theorem h_mdK_ex0_str : ((Layout.Expr.var "mdK.extent").get (.lit 0)).toString = "mdK.extent[0]" := rfl
private theorem h_mdK_ex1_str : ((Layout.Expr.var "mdK.extent").get (.lit 1)).toString = "mdK.extent[1]" := rfl
private theorem h_mdK_ex2_str : ((Layout.Expr.var "mdK.extent").get (.lit 2)).toString = "mdK.extent[2]" := rfl
private theorem h_mdK_ex3_str : ((Layout.Expr.var "mdK.extent").get (.lit 3)).toString = "mdK.extent[3]" := rfl

private theorem h_mdV_sh0_str : ((Layout.Expr.var "mdV.shape").get (.lit 0)).toString = "mdV.shape[0]" := rfl
private theorem h_mdV_sh1_str : ((Layout.Expr.var "mdV.shape").get (.lit 1)).toString = "mdV.shape[1]" := rfl
private theorem h_mdV_sh2_str : ((Layout.Expr.var "mdV.shape").get (.lit 2)).toString = "mdV.shape[2]" := rfl
private theorem h_mdV_sh3_str : ((Layout.Expr.var "mdV.shape").get (.lit 3)).toString = "mdV.shape[3]" := rfl
private theorem h_mdV_st0_str : ((Layout.Expr.var "mdV.stride").get (.lit 0)).toString = "mdV.stride[0]" := rfl
private theorem h_mdV_st1_str : ((Layout.Expr.var "mdV.stride").get (.lit 1)).toString = "mdV.stride[1]" := rfl
private theorem h_mdV_st2_str : ((Layout.Expr.var "mdV.stride").get (.lit 2)).toString = "mdV.stride[2]" := rfl
private theorem h_mdV_st3_str : ((Layout.Expr.var "mdV.stride").get (.lit 3)).toString = "mdV.stride[3]" := rfl
private theorem h_mdV_ex0_str : ((Layout.Expr.var "mdV.extent").get (.lit 0)).toString = "mdV.extent[0]" := rfl
private theorem h_mdV_ex1_str : ((Layout.Expr.var "mdV.extent").get (.lit 1)).toString = "mdV.extent[1]" := rfl
private theorem h_mdV_ex2_str : ((Layout.Expr.var "mdV.extent").get (.lit 2)).toString = "mdV.extent[2]" := rfl
private theorem h_mdV_ex3_str : ((Layout.Expr.var "mdV.extent").get (.lit 3)).toString = "mdV.extent[3]" := rfl

private theorem h_mLSE_sh0_str : ((Layout.Expr.var "mLSE.shape").get (.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_mLSE_sh1_str : ((Layout.Expr.var "mLSE.shape").get (.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_mLSE_sh2_str : ((Layout.Expr.var "mLSE.shape").get (.lit 2)).toString = "mLSE.shape[2]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_mdP_sh0_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 0)).toString = "mdPsum.shape[0]" := rfl
private theorem h_mdP_sh1_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 1)).toString = "mdPsum.shape[1]" := rfl
private theorem h_mdP_sh2_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 2)).toString = "mdPsum.shape[2]" := rfl
private theorem h_mdP_st0_str : ((Layout.Expr.var "mdPsum.stride").get (.lit 0)).toString = "mdPsum.stride[0]" := rfl
private theorem h_mdP_st1_str : ((Layout.Expr.var "mdPsum.stride").get (.lit 1)).toString = "mdPsum.stride[1]" := rfl
private theorem h_mdP_st2_str : ((Layout.Expr.var "mdPsum.stride").get (.lit 2)).toString = "mdPsum.stride[2]" := rfl

private theorem h_mdQa_sh0_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 0)).toString = "mdQaccum.shape[0]" := rfl
private theorem h_mdQa_sh1_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 1)).toString = "mdQaccum.shape[1]" := rfl
private theorem h_mdQa_sh2_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 2)).toString = "mdQaccum.shape[2]" := rfl
private theorem h_mdQa_st0_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 0)).toString = "mdQaccum.stride[0]" := rfl
private theorem h_mdQa_st1_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 1)).toString = "mdQaccum.stride[1]" := rfl
private theorem h_mdQa_st2_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 2)).toString = "mdQaccum.stride[2]" := rfl

private theorem h_mQ_sh0_val  : binding "mQ.shape[0]"  = some (.param p0Name 0  (.int .w32 true)) := rfl
private theorem h_mQ_sh1_val  : binding "mQ.shape[1]"  = some (.param p0Name 4  (.int .w32 true)) := rfl
private theorem h_mQ_sh2_val  : binding "mQ.shape[2]"  = some (.param p0Name 8  (.int .w32 true)) := rfl
private theorem h_mQ_sh3_val  : binding "mQ.shape[3]"  = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mQ_ex0_val  : binding "mQ.extent[0]" = some (.param p0Name 4  (.int .w32 true)) := rfl
private theorem h_mQ_ex1_val  : binding "mQ.extent[1]" = some (.param p0Name 0  (.int .w32 true)) := rfl
private theorem h_mQ_ex2_val  : binding "mQ.extent[2]" = some (.param p0Name 8  (.int .w32 true)) := rfl
private theorem h_mQ_ex3_val  : binding "mQ.extent[3]" = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mQ_st0_val  : binding "mQ.stride[0]" = some (.tensorMap p6Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mQ_st1_val  : binding "mQ.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mQ_st2_val  : binding "mQ.stride[2]" = some (.tensorMap p6Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mQ_st3_val  : binding "mQ.stride[3]" = some (.tensorMap p6Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mK_sh0_val  : binding "mK.shape[0]"  = some (.param p1Name 0  (.int .w32 true)) := rfl
private theorem h_mK_sh1_val  : binding "mK.shape[1]"  = some (.param p1Name 4  (.int .w32 true)) := rfl
private theorem h_mK_sh2_val  : binding "mK.shape[2]"  = some (.param p1Name 8  (.int .w32 true)) := rfl
private theorem h_mK_sh3_val  : binding "mK.shape[3]"  = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mK_ex0_val  : binding "mK.extent[0]" = some (.param p1Name 4  (.int .w32 true)) := rfl
private theorem h_mK_ex1_val  : binding "mK.extent[1]" = some (.param p1Name 0  (.int .w32 true)) := rfl
private theorem h_mK_ex2_val  : binding "mK.extent[2]" = some (.param p1Name 8  (.int .w32 true)) := rfl
private theorem h_mK_ex3_val  : binding "mK.extent[3]" = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mK_st0_val  : binding "mK.stride[0]" = some (.tensorMap p7Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mK_st1_val  : binding "mK.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mK_st2_val  : binding "mK.stride[2]" = some (.tensorMap p7Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mK_st3_val  : binding "mK.stride[3]" = some (.tensorMap p7Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mV_sh0_val  : binding "mV.shape[0]"  = some (.param p2Name 0  (.int .w32 true)) := rfl
private theorem h_mV_sh1_val  : binding "mV.shape[1]"  = some (.param p2Name 4  (.int .w32 true)) := rfl
private theorem h_mV_sh2_val  : binding "mV.shape[2]"  = some (.param p2Name 8  (.int .w32 true)) := rfl
private theorem h_mV_sh3_val  : binding "mV.shape[3]"  = some (.param p2Name 12 (.int .w32 true)) := rfl
private theorem h_mV_ex0_val  : binding "mV.extent[0]" = some (.param p2Name 4  (.int .w32 true)) := rfl
private theorem h_mV_ex1_val  : binding "mV.extent[1]" = some (.param p2Name 0  (.int .w32 true)) := rfl
private theorem h_mV_ex2_val  : binding "mV.extent[2]" = some (.param p2Name 8  (.int .w32 true)) := rfl
private theorem h_mV_ex3_val  : binding "mV.extent[3]" = some (.param p2Name 12 (.int .w32 true)) := rfl
private theorem h_mV_st0_val  : binding "mV.stride[0]" = some (.tensorMap p8Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mV_st1_val  : binding "mV.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mV_st2_val  : binding "mV.stride[2]" = some (.tensorMap p8Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mV_st3_val  : binding "mV.stride[3]" = some (.tensorMap p8Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mdO_sh0_val : binding "mdO.shape[0]"  = some (.param p3Name 0  (.int .w32 true)) := rfl
private theorem h_mdO_sh1_val : binding "mdO.shape[1]"  = some (.param p3Name 4  (.int .w32 true)) := rfl
private theorem h_mdO_sh2_val : binding "mdO.shape[2]"  = some (.param p3Name 8  (.int .w32 true)) := rfl
private theorem h_mdO_sh3_val : binding "mdO.shape[3]"  = some (.param p3Name 12 (.int .w32 true)) := rfl
private theorem h_mdO_ex0_val : binding "mdO.extent[0]" = some (.param p3Name 4  (.int .w32 true)) := rfl
private theorem h_mdO_ex1_val : binding "mdO.extent[1]" = some (.param p3Name 0  (.int .w32 true)) := rfl
private theorem h_mdO_ex2_val : binding "mdO.extent[2]" = some (.param p3Name 8  (.int .w32 true)) := rfl
private theorem h_mdO_ex3_val : binding "mdO.extent[3]" = some (.param p3Name 12 (.int .w32 true)) := rfl
private theorem h_mdO_st0_val : binding "mdO.stride[0]" = some (.tensorMap p9Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mdO_st1_val : binding "mdO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdO_st2_val : binding "mdO.stride[2]" = some (.tensorMap p9Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mdO_st3_val : binding "mdO.stride[3]" = some (.tensorMap p9Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mdK_sh0_val : binding "mdK.shape[0]"  = some (.param p4Name 0  (.int .w32 true)) := rfl
private theorem h_mdK_sh1_val : binding "mdK.shape[1]"  = some (.param p4Name 4  (.int .w32 true)) := rfl
private theorem h_mdK_sh2_val : binding "mdK.shape[2]"  = some (.param p4Name 8  (.int .w32 true)) := rfl
private theorem h_mdK_sh3_val : binding "mdK.shape[3]"  = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mdK_ex0_val : binding "mdK.extent[0]" = some (.param p4Name 4  (.int .w32 true)) := rfl
private theorem h_mdK_ex1_val : binding "mdK.extent[1]" = some (.param p4Name 0  (.int .w32 true)) := rfl
private theorem h_mdK_ex2_val : binding "mdK.extent[2]" = some (.param p4Name 8  (.int .w32 true)) := rfl
private theorem h_mdK_ex3_val : binding "mdK.extent[3]" = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mdK_st0_val : binding "mdK.stride[0]" = some (.tensorMap p10Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mdK_st1_val : binding "mdK.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdK_st2_val : binding "mdK.stride[2]" = some (.tensorMap p10Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mdK_st3_val : binding "mdK.stride[3]" = some (.tensorMap p10Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mdV_sh0_val : binding "mdV.shape[0]"  = some (.param p5Name 0  (.int .w32 true)) := rfl
private theorem h_mdV_sh1_val : binding "mdV.shape[1]"  = some (.param p5Name 4  (.int .w32 true)) := rfl
private theorem h_mdV_sh2_val : binding "mdV.shape[2]"  = some (.param p5Name 8  (.int .w32 true)) := rfl
private theorem h_mdV_sh3_val : binding "mdV.shape[3]"  = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdV_ex0_val : binding "mdV.extent[0]" = some (.param p5Name 4  (.int .w32 true)) := rfl
private theorem h_mdV_ex1_val : binding "mdV.extent[1]" = some (.param p5Name 0  (.int .w32 true)) := rfl
private theorem h_mdV_ex2_val : binding "mdV.extent[2]" = some (.param p5Name 8  (.int .w32 true)) := rfl
private theorem h_mdV_ex3_val : binding "mdV.extent[3]" = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdV_st0_val : binding "mdV.stride[0]" = some (.tensorMap p11Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mdV_st1_val : binding "mdV.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdV_st2_val : binding "mdV.stride[2]" = some (.tensorMap p11Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mdV_st3_val : binding "mdV.stride[3]" = some (.tensorMap p11Name 0 (.stride 2 2) (.int .w64 true)) := rfl

private theorem h_mLSE_sh0_val : binding "mLSE.shape[0]"  = some (.param p12Name 8  (.int .w32 true)) := rfl
private theorem h_mLSE_sh1_val : binding "mLSE.shape[1]"  = some (.param p12Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE_sh2_val : binding "mLSE.shape[2]"  = some (.param p12Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE_st0_val : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE_st1_val : binding "mLSE.stride[1]" = some (.param p12Name 24 (.int .w64 true)) := rfl
private theorem h_mLSE_st2_val : binding "mLSE.stride[2]" = some (.param p12Name 32 (.int .w64 true)) := rfl

private theorem h_mdP_sh0_val  : binding "mdPsum.shape[0]"  = some (.param p13Name 8  (.int .w32 true)) := rfl
private theorem h_mdP_sh1_val  : binding "mdPsum.shape[1]"  = some (.param p13Name 12 (.int .w32 true)) := rfl
private theorem h_mdP_sh2_val  : binding "mdPsum.shape[2]"  = some (.param p13Name 16 (.int .w32 true)) := rfl
private theorem h_mdP_st0_val  : binding "mdPsum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mdP_st1_val  : binding "mdPsum.stride[1]" = some (.param p13Name 24 (.int .w64 true)) := rfl
private theorem h_mdP_st2_val  : binding "mdPsum.stride[2]" = some (.param p13Name 32 (.int .w64 true)) := rfl

private theorem h_mdQa_sh0_val : binding "mdQaccum.shape[0]"  = some (.param p14Name 8  (.int .w32 true)) := rfl
private theorem h_mdQa_sh1_val : binding "mdQaccum.shape[1]"  = some (.param p14Name 12 (.int .w32 true)) := rfl
private theorem h_mdQa_sh2_val : binding "mdQaccum.shape[2]"  = some (.param p14Name 16 (.int .w32 true)) := rfl
private theorem h_mdQa_st0_val : binding "mdQaccum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mdQa_st1_val : binding "mdQaccum.stride[1]" = some (.param p14Name 24 (.int .w64 true)) := rfl
private theorem h_mdQa_st2_val : binding "mdQaccum.stride[2]" = some (.param p14Name 32 (.int .w64 true)) := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 3. `LaunchFits`, `ViewForms`, `CutsHold`, & `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let fp0  : Param := params[0]'(by decide)
  let fp12 : Param := params[12]'(by decide)
  let fp13 : Param := params[13]'(by decide)
  let fp14 : Param := params[14]'(by decide)
  have hfp0  : fp0  ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hfp12 : fp12 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hfp13 : fp13 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hfp14 : fp14 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mLSE", _, 0, .pointer (.float .fp32), fp12, rfl, hfp12, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[2]", _, 32, .int .w64 true, fp12, rfl, hfp12, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[1]", _, 24, .int .w64 true, fp12, rfl, hfp12, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdPsum", _, 0, .pointer (.float .fp32), fp13, rfl, hfp13, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdPsum.stride[2]", _, 32, .int .w64 true, fp13, rfl, hfp13, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdPsum.stride[1]", _, 24, .int .w64 true, fp13, rfl, hfp13, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mQ.shape[0]", _, 0, .int .w32 true, fp0, rfl, hfp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum", _, 0, .pointer (.float .fp32), fp14, rfl, hfp14, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[1]", _, 24, .int .w64 true, fp14, rfl, hfp14, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mdQaccum.stride[2]", _, 32, .int .w64 true, fp14, rfl, hfp14, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    {srcName ptxName : String} {fieldOff : Nat} {ty : SrcType} {fp : Param} {w : Width}
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hw : ty.ptxWidth = some w)
    (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (fp.offset + fieldOff) w = some (.int (paramInt L (fp.offset + fieldOff) w)) ∧
      MemRead.intAt? L.param (fp.offset + fieldOff) w = some (paramInt L (fp.offset + fieldOff) w) ∧
      0 ≤ paramInt L (fp.offset + fieldOff) w ∧ paramInt L (fp.offset + fieldOff) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hw
    have hload : MemRead.load L.param (fp.offset + fieldOff) w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param (fp.offset + fieldOff) w = some z := by
      simp [MemRead.intAt?, hload]
    have hp : paramInt L (fp.offset + fieldOff) w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hp]
    exact ⟨hload, hint, h0, hlt⟩

private theorem of_ite_not_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_one_zero {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.real x) ∧ x = c) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_eq_signed32 {x y : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (hy0 : 0 ≤ y) (hy32 : y < 2 ^ 32) (h : signedBits .w32 x = signedBits .w32 y) : x = y := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_pos {x : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : 0 < signedBits .w32 x) : 0 < x ∧ x < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private def Tma4Info (L : Launch 𝕜) (off d0 d1 d2 d3 : ℕ) : Prop :=
  ∃ m : TensorMap, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.dims = [d0, d1, d2, d3] ∧
    m.wellFormed = true ∧ m.base < 2 ^ 64 ∧
    ∃ s0 s1 s2 : ℕ, m.strides = [s0, s1, s2] ∧
      s0 % 16 = 0 ∧ s0 < 2 ^ 40 ∧ s1 % 16 = 0 ∧ s1 < 2 ^ 40 ∧ s2 % 16 = 0 ∧ s2 < 2 ^ 40

private def preSq (L : Launch 𝕜) : ℕ := (paramInt L 0 .w32).toNat
private def preSk (L : Launch 𝕜) : ℕ := (paramInt L 16 .w32).toNat

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hsq_pos    : 0 < preSq L
  hsq_lt     : preSq L < 2 ^ 31
  hsk_pos    : 0 < preSk L
  hsk_lt     : preSk L < 2 ^ 31
  hD         : sz.D = 128
  hDv        : sz.Dv = 128
  hHk_pos    : 0 < sz.Hk
  hHk_lt     : sz.Hk < 2 ^ 31
  hG         : sz.G = 1
  hB_lt      : sz.B < 2 ^ 31
  hseq_q     : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L
  hseq_k     : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L
  hnb_bound  : ((preSq L + 79) / 80) * 10240 < 2 ^ 31
  hgx        : L.nctaid.x = (preSk L + 127) / 128
  hgy        : L.nctaid.y = sz.Hk
  hgz        : L.nctaid.z = sz.B
  hload_0    : MemRead.load L.param 0 .w32 = some (.int (preSq L : ℤ))
  hload_896  : MemRead.load L.param 896 .w64 = some (.int (paramInt L 896 .w64))
  hint_896   : MemRead.intAt? L.param 896 .w64 = some (paramInt L 896 .w64)
  hint_904   : MemRead.intAt? L.param 904 .w32 = some ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ)
  hint_908   : MemRead.intAt? L.param 908 .w32 = some (sz.Hk : ℤ)
  hint_912   : MemRead.intAt? L.param 912 .w32 = some (sz.B : ℤ)
  hload_920  : MemRead.load L.param 920 .w64 = some (.int (paramInt L 920 .w64))
  hint_920   : MemRead.intAt? L.param 920 .w64 = some (paramInt L 920 .w64)
  hload_928  : MemRead.load L.param 928 .w64 = some (.int (paramInt L 928 .w64))
  hint_928   : MemRead.intAt? L.param 928 .w64 = some (paramInt L 928 .w64)
  hload_936  : MemRead.load L.param 936 .w64 = some (.int (paramInt L 936 .w64))
  hint_936   : MemRead.intAt? L.param 936 .w64 = some (paramInt L 936 .w64)
  hint_944   : MemRead.intAt? L.param 944 .w32 = some ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ)
  hint_948   : MemRead.intAt? L.param 948 .w32 = some (sz.Hk : ℤ)
  hint_952   : MemRead.intAt? L.param 952 .w32 = some (sz.B : ℤ)
  hload_960  : MemRead.load L.param 960 .w64 = some (.int (paramInt L 960 .w64))
  hint_960   : MemRead.intAt? L.param 960 .w64 = some (paramInt L 960 .w64)
  hload_968  : MemRead.load L.param 968 .w64 = some (.int (paramInt L 968 .w64))
  hint_968   : MemRead.intAt? L.param 968 .w64 = some (paramInt L 968 .w64)
  hload_976  : MemRead.load L.param 976 .w64 = some (.int (paramInt L 976 .w64))
  hint_976   : MemRead.intAt? L.param 976 .w64 = some (paramInt L 976 .w64)
  hint_984   : MemRead.intAt? L.param 984 .w32 = some ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ)
  hint_988   : MemRead.intAt? L.param 988 .w32 = some (sz.Hk : ℤ)
  hint_992   : MemRead.intAt? L.param 992 .w32 = some (sz.B : ℤ)
  hload_1000 : MemRead.load L.param 1000 .w64 = some (.int (paramInt L 1000 .w64))
  hint_1000  : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  hload_1008 : MemRead.load L.param 1008 .w64 = some (.int (paramInt L 1008 .w64))
  hint_1008  : MemRead.intAt? L.param 1008 .w64 = some (paramInt L 1008 .w64)
  hmQ        : 0 < sz.B → Tma4Info L 128 128 (preSq L) sz.Hk sz.B
  hmK        : 0 < sz.B → Tma4Info L 256 128 (preSk L) sz.Hk sz.B
  hmV        : 0 < sz.B → Tma4Info L 384 128 (preSk L) sz.Hk sz.B
  hmdO       : 0 < sz.B → Tma4Info L 512 128 (preSq L) sz.Hk sz.B
  hmdK       : 0 < sz.B → Tma4Info L 640 128 (preSk L) sz.Hk sz.B
  hmdV       : 0 < sz.B → Tma4Info L 768 128 (preSk L) sz.Hk sz.B
  hobuf      : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀

private theorem tma4_of_mapLaid {L : Launch 𝕜} {off d0 d1 d2 d3 : ℕ}
    (hT : TmaMapsFit L) {m : TensorMap}
    (hm_eq : L.tmaps off = some m)
    (helem : (SrcType.float .bf16).ptxWidth = some m.elem)
    (hext : [some (d0 : ℤ), some (d1 : ℤ), some (d2 : ℤ), some (d3 : ℤ)] = m.dims.map (fun x => some (x : ℤ))) :
    Tma4Info L off d0 d1 d2 d3 := by
  have helem' : m.elem = .w16 := by
    change some Width.w16 = some m.elem at helem
    exact (Option.some.inj helem).symm
  have hdims : m.dims = [d0, d1, d2, d3] := by
    cases hd0 : m.dims with
    | nil => simp [hd0] at hext
    | cons a0 r0 =>
      cases r0 with
      | nil => simp [hd0] at hext
      | cons a1 r1 =>
        cases r1 with
        | nil => simp [hd0] at hext
        | cons a2 r2 =>
          cases r2 with
          | nil => simp [hd0] at hext
          | cons a3 r3 =>
            cases r3 with
            | nil =>
              simp only [hd0, List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq,
                Nat.cast_inj, and_true] at hext
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hext
              rfl
            | cons _ _ => simp [hd0] at hext
  have hmw := hT off m hm_eq
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  have hstr : ∃ s0 s1 s2 : ℕ, m.strides = [s0, s1, s2] ∧
      s0 % 16 = 0 ∧ s0 < 2 ^ 40 ∧ s1 % 16 = 0 ∧ s1 < 2 ^ 40 ∧ s2 % 16 = 0 ∧ s2 < 2 ^ 40 := by
    cases hs : m.strides with
    | nil => simp [hs] at hslen
    | cons s0 rs0 =>
      cases rs0 with
      | nil => simp [hs] at hslen
      | cons s1 rs1 =>
        cases rs1 with
        | nil => simp [hs] at hslen
        | cons s2 rs2 =>
          cases rs2 with
          | nil =>
            have h0 := hsf s0 (by simp [hs])
            have h1 := hsf s1 (by simp [hs])
            have h2 := hsf s2 (by simp [hs])
            exact ⟨s0, s1, s2, rfl, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
          | cons _ _ => simp [hs] at hslen
  exact ⟨m, hm_eq, helem', hdims, hmw.1, hmw.2.1, hstr⟩

private theorem cuda_param_off {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (srcName ptxName : String) (fieldOff off : Nat) (ty : SrcType) (fp : Param) (w : Width)
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hoff : fp.offset + fieldOff = off)
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  subst hoff
  exact cuda_param_facts hC hbind hfp hnm hw hnf

private theorem of_ite_bool_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, one_ne_zero] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_not_zero_one {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.real x) ∧ x = c) :
    P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte, not_true_eq_false] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_not_zero_val {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (r.bind fun a => (SrcValue.toInt a).bind fun z =>
            some (SrcValue.int (𝕜 := 𝕜) (if ¬z = 0 then 1 else 0))) = some (.int 1) ∨
         ∃ x, (r.bind fun a => (SrcValue.toInt a).bind fun z =>
            some (SrcValue.int (𝕜 := 𝕜) (if ¬z = 0 then 1 else 0))) = some (.real x) ∧ x = c) :
    ∃ z, r = some (.int z) ∧ z ≠ 0 ∨ ∃ p t, r = some (.pointer p t) ∧ p ≠ 0 := by
  cases hr : r with
  | none =>
    simp [hr] at h
  | some v =>
    cases v with
    | int z =>
      simp [hr, SrcValue.toInt] at h
      by_cases hz : z = 0
      · subst hz; simp at h
      · exact ⟨z, Or.inl ⟨rfl, hz⟩⟩
    | pointer p t =>
      simp [hr, SrcValue.toInt] at h
      by_cases hp : p = 0
      · subst hp; simp at h
      · exact ⟨p, Or.inr ⟨p, t, rfl, hp⟩⟩
    | real _ => simp [hr, SrcValue.toInt] at h
    | str _ => simp [hr, SrcValue.toInt] at h

private structure BasicPreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hsq_pos   : 0 < preSq L
  hsq_lt    : preSq L < 2 ^ 31
  hsk_pos   : 0 < preSk L
  hsk_lt    : preSk L < 2 ^ 31
  hsq_eq    : paramInt L 0 .w32 = (preSq L : ℤ)
  hsk_eq    : paramInt L 16 .w32 = (preSk L : ℤ)
  hD        : sz.D = 128
  hDv       : sz.Dv = 128
  hHk_pos   : 0 < sz.Hk
  hHk_lt    : sz.Hk < 2 ^ 31
  hG        : sz.G = 1
  hB_lt     : sz.B < 2 ^ 31
  hQ1_eq    : paramInt L 4 .w32 = 128
  hQ2_eq    : paramInt L 8 .w32 = (sz.Hk : ℤ)
  hQ3_eq    : paramInt L 12 .w32 = (sz.B : ℤ)
  hK2_eq    : paramInt L 24 .w32 = (sz.Hk : ℤ)
  hV1_eq    : paramInt L 36 .w32 = 128
  hseq_q    : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L
  hseq_k    : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (preSq L : ℤ))
  hint_0    : MemRead.intAt? L.param 0 .w32 = some (preSq L : ℤ)
  hint_4    : MemRead.intAt? L.param 4 .w32 = some 128
  hint_8    : MemRead.intAt? L.param 8 .w32 = some (sz.Hk : ℤ)
  hint_12   : MemRead.intAt? L.param 12 .w32 = some (sz.B : ℤ)
  hint_16   : MemRead.intAt? L.param 16 .w32 = some (preSk L : ℤ)
  hint_24   : MemRead.intAt? L.param 24 .w32 = some (sz.Hk : ℤ)
  hint_36   : MemRead.intAt? L.param 36 .w32 = some 128

private theorem extract_basic_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    BasicPreFacts L sz := by
  have f0  := cuda_param_off hC "mQ.shape[0]" p0Name 0  0  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f4  := cuda_param_off hC "mQ.shape[1]" p0Name 4  4  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f8  := cuda_param_off hC "mQ.shape[2]" p0Name 8  8  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f12 := cuda_param_off hC "mQ.shape[3]" p0Name 12 12 (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f16 := cuda_param_off hC "mK.shape[0]" p1Name 0  16 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f24 := cuda_param_off hC "mK.shape[2]" p1Name 8  24 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f36 := cuda_param_off hC "mV.shape[1]" p2Name 4  36 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f0 f4 f8 f12 f16 f24 f36
  have hExtracted := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, hSeqQ, hSeqK, _, _, _, _, _, _, _, _, _, hQH, hPos, _, hHdim, _,
      _, _, _, _, hB, hHk, hG, hD, hDv, _, _, _⟩
    exact And.intro hSeqQ (And.intro hSeqK (And.intro hQH (And.intro hPos (And.intro hHdim
      (And.intro hB (And.intro hHk (And.intro hG (And.intro hD hDv))))))))
  clear hpre
  rcases hExtracted with ⟨hSeqQ, hSeqK, hQH, hPos, hHdim, hB, hHk, hG, hD, hDv⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name, p2Name,
    h_mQ_sh0_str, h_mQ_sh1_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mK_sh0_str, h_mK_sh2_str, h_mV_sh1_str,
    h_mQ_sh0_val, h_mQ_sh1_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mK_sh0_val, h_mK_sh2_val, h_mV_sh1_val,
    f0.2.1, f4.2.1, f8.2.1, f12.2.1, f16.2.1, f24.2.1, f36.2.1] at hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv
  obtain ⟨hPos0, hPos1⟩ := of_ite_bool_zero hPos
  have hPos1' := of_ite_not_zero_one hPos1
  have hPos_q := signed32_pos f0.2.2.1 f0.2.2.2 hPos0
  have hPos_k := signed32_pos f16.2.2.1 f16.2.2.2 hPos1'
  have hsq_cast : (preSq L : ℤ) = paramInt L 0 .w32 := by
    dsimp [preSq]; exact Int.toNat_of_nonneg (by omega)
  have hsk_cast : (preSk L : ℤ) = paramInt L 16 .w32 := by
    dsimp [preSk]; exact Int.toNat_of_nonneg (by omega)
  have hsq_pos : 0 < preSq L := by omega
  have hsq_lt  : preSq L < 2 ^ 31 := by omega
  have hsk_pos : 0 < preSk L := by omega
  have hsk_lt  : preSk L < 2 ^ 31 := by omega
  have hB_eq  : paramInt L 12 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 :=
    signed32_eq_nat f12.2.2.1 f12.2.2.2 hB.2
  have hHk_eq : paramInt L 24 .w32 = (sz.Hk : ℤ) ∧ sz.Hk < 2 ^ 31 :=
    signed32_eq_nat f24.2.2.1 f24.2.2.2 hHk.2
  have hD_eq  : paramInt L 4 .w32 = (sz.D : ℤ) ∧ sz.D < 2 ^ 31 :=
    signed32_eq_nat f4.2.2.1 f4.2.2.2 hD.2
  have hDv_eq : paramInt L 36 .w32 = (sz.Dv : ℤ) ∧ sz.Dv < 2 ^ 31 :=
    signed32_eq_nat f36.2.2.1 f36.2.2.2 hDv.2
  have hQH' := of_ite_one_zero hQH
  have hQ2_eq : paramInt L 8 .w32 = (sz.Hk : ℤ) :=
    (signed32_eq_signed32 f8.2.2.1 f8.2.2.2 f24.2.2.1 f24.2.2.2 hQH').trans hHk_eq.1
  have hHk_pos : 0 < sz.Hk := by
    by_contra h0
    have hHk0 : sz.Hk = 0 := by omega
    rw [hQ2_eq, hHk_eq.1, hHk0] at hG
    simp [signedBits] at hG
  have hG_eq : sz.G = 1 := by
    have hHk_lt := hHk_eq.2
    have hHk_val := hHk_eq.1
    rw [hQ2_eq, hHk_val] at hG
    have hs : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) :=
      signedBits_w32_of_lt (by clear hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv; omega)
    rw [hs] at hG
    have hne : (sz.Hk : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hHk_pos)
    simp only [hne, ↓reduceIte, Int.tdiv_self hne, Option.some.injEq, SrcValue.int.injEq,
      Option.bind_some, SrcValue.toInt] at hG
    rcases hG with ⟨_, hG⟩ | ⟨_, _, hG, _⟩
    · exact (Int.ofNat.inj hG).symm
    · cases hG
  obtain ⟨hD128_raw, hDv128_raw⟩ := of_ite_not_zero hHdim
  have hDv128_eq := of_ite_one_zero hDv128_raw
  have hD_128 : sz.D = 128 := by
    rw [hD_eq.1, signedBits_w32_of_lt (by omega)] at hD128_raw; omega
  have hDv_128 : sz.Dv = 128 := by
    rw [hDv_eq.1, signedBits_w32_of_lt (by omega)] at hDv128_eq; omega
  have hseq_q : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L := fun b => by
    have hb := (hSeqQ b).2
    rw [signedBits_w32_of_lt (by omega), ← hsq_cast] at hb; omega
  have hseq_k : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L := fun b => by
    have hb := (hSeqK b).2
    rw [signedBits_w32_of_lt (by omega), ← hsk_cast] at hb; omega
  have hload_0 := f0.1; rw [← hsq_cast] at hload_0
  have hint_0  := f0.2.1; rw [← hsq_cast] at hint_0
  have hint_4  := f4.2.1; rw [hD_eq.1, hD_128] at hint_4
  have hint_8  := f8.2.1; rw [hQ2_eq] at hint_8
  have hint_12 := f12.2.1; rw [hB_eq.1] at hint_12
  have hint_16 := f16.2.1; rw [← hsk_cast] at hint_16
  have hint_24 := f24.2.1; rw [hHk_eq.1] at hint_24
  have hint_36 := f36.2.1; rw [hDv_eq.1, hDv_128] at hint_36
  exact ⟨hsq_pos, hsq_lt, hsk_pos, hsk_lt, hsq_cast.symm, hsk_cast.symm,
    hD_128, hDv_128, hHk_pos, hHk_eq.2, hG_eq, hB_eq.2,
    by rw [hD_eq.1, hD_128]; rfl, hQ2_eq, hB_eq.1, hHk_eq.1, by rw [hDv_eq.1, hDv_128]; rfl,
    hseq_q, hseq_k, hload_0, hint_0, hint_4, hint_8, hint_12, hint_16, hint_24, hint_36⟩

private structure ShapePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hint_20 : MemRead.intAt? L.param 20 .w32 = some 128
  hint_28 : MemRead.intAt? L.param 28 .w32 = some (sz.B : ℤ)
  hint_32 : MemRead.intAt? L.param 32 .w32 = some (preSk L : ℤ)
  hint_40 : MemRead.intAt? L.param 40 .w32 = some (sz.Hk : ℤ)
  hint_44 : MemRead.intAt? L.param 44 .w32 = some (sz.B : ℤ)
  hint_48 : MemRead.intAt? L.param 48 .w32 = some (preSq L : ℤ)
  hint_52 : MemRead.intAt? L.param 52 .w32 = some 128
  hint_56 : MemRead.intAt? L.param 56 .w32 = some (sz.Hk : ℤ)
  hint_60 : MemRead.intAt? L.param 60 .w32 = some (sz.B : ℤ)
  hint_64 : MemRead.intAt? L.param 64 .w32 = some (preSk L : ℤ)
  hint_68 : MemRead.intAt? L.param 68 .w32 = some 128
  hint_72 : MemRead.intAt? L.param 72 .w32 = some (sz.Hk : ℤ)
  hint_76 : MemRead.intAt? L.param 76 .w32 = some (sz.B : ℤ)
  hint_80 : MemRead.intAt? L.param 80 .w32 = some (preSk L : ℤ)
  hint_84 : MemRead.intAt? L.param 84 .w32 = some 128
  hint_88 : MemRead.intAt? L.param 88 .w32 = some (sz.Hk : ℤ)
  hint_92 : MemRead.intAt? L.param 92 .w32 = some (sz.B : ℤ)
  hgx     : L.nctaid.x = (preSk L + 127) / 128
  hgy     : L.nctaid.y = sz.Hk
  hgz     : L.nctaid.z = sz.B

private theorem extract_shape_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (B : BasicPreFacts L sz)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ShapePreFacts L sz := by
  have f20 := cuda_param_off hC "mK.shape[1]"  p1Name 4  20 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f28 := cuda_param_off hC "mK.shape[3]"  p1Name 12 28 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f32 := cuda_param_off hC "mV.shape[0]"  p2Name 0  32 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f40 := cuda_param_off hC "mV.shape[2]"  p2Name 8  40 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f44 := cuda_param_off hC "mV.shape[3]"  p2Name 12 44 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f48 := cuda_param_off hC "mdO.shape[0]" p3Name 0  48 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f52 := cuda_param_off hC "mdO.shape[1]" p3Name 4  52 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f56 := cuda_param_off hC "mdO.shape[2]" p3Name 8  56 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f60 := cuda_param_off hC "mdO.shape[3]" p3Name 12 60 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f64 := cuda_param_off hC "mdK.shape[0]" p4Name 0  64 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f68 := cuda_param_off hC "mdK.shape[1]" p4Name 4  68 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f72 := cuda_param_off hC "mdK.shape[2]" p4Name 8  72 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f76 := cuda_param_off hC "mdK.shape[3]" p4Name 12 76 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f80 := cuda_param_off hC "mdV.shape[0]" p5Name 0  80 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f84 := cuda_param_off hC "mdV.shape[1]" p5Name 4  84 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f88 := cuda_param_off hC "mdV.shape[2]" p5Name 8  88 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f92 := cuda_param_off hC "mdV.shape[3]" p5Name 12 92 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f20 f28 f32 f40 f44 f48 f52 f56 f60 f64 f68 f72 f76 f80 f84 f88 f92
  have hExtracted := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSh, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hGrid⟩
    exact And.intro hSh hGrid
  clear hpre
  rcases hExtracted with ⟨hSh, hGrid⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0Name, p1Name, p2Name, p3Name, p4Name, p5Name,
    h_mQ_sh0_str, h_mQ_sh1_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mK_sh0_str, h_mK_sh1_str, h_mK_sh2_str, h_mK_sh3_str,
    h_mV_sh0_str, h_mV_sh1_str, h_mV_sh2_str, h_mV_sh3_str,
    h_mdO_sh0_str, h_mdO_sh1_str, h_mdO_sh2_str, h_mdO_sh3_str,
    h_mdK_sh0_str, h_mdK_sh1_str, h_mdK_sh2_str, h_mdK_sh3_str,
    h_mdV_sh0_str, h_mdV_sh1_str, h_mdV_sh2_str, h_mdV_sh3_str,
    h_mQ_sh0_val, h_mQ_sh1_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mK_sh0_val, h_mK_sh1_val, h_mK_sh2_val, h_mK_sh3_val,
    h_mV_sh0_val, h_mV_sh1_val, h_mV_sh2_val, h_mV_sh3_val,
    h_mdO_sh0_val, h_mdO_sh1_val, h_mdO_sh2_val, h_mdO_sh3_val,
    h_mdK_sh0_val, h_mdK_sh1_val, h_mdK_sh2_val, h_mdK_sh3_val,
    h_mdV_sh0_val, h_mdV_sh1_val, h_mdV_sh2_val, h_mdV_sh3_val,
    B.hint_0, B.hint_4, B.hint_8, B.hint_12, B.hint_16, B.hint_24, B.hint_36,
    f20.2.1, f28.2.1, f32.2.1, f40.2.1, f44.2.1, f48.2.1, f52.2.1, f56.2.1, f60.2.1,
    f64.2.1, f68.2.1, f72.2.1, f76.2.1, f80.2.1, f84.2.1, f88.2.1, f92.2.1] at hSh hGrid
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hSh hGrid
  obtain ⟨hS_dO0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dO1, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dO2, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_K1,  hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_V0,  hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_V2,  hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK1, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK2, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV1, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV2, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dO3, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_V3,  hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK3, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV3, hSh⟩ := of_ite_not_zero hSh
  have hS_K3 := of_ite_one_zero hSh
  clear hSh
  have hsq_s : signedBits .w32 (preSq L : ℤ) = (preSq L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsq_lt)
  have hsk_s : signedBits .w32 (preSk L : ℤ) = (preSk L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsk_lt)
  have hHk_s : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hHk_lt)
  have hB_s  : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hB_lt)
  have h128_s : signedBits .w32 128 = 128 := by decide
  rw [hsq_s] at hS_dO0; rw [h128_s] at hS_dO1 hS_K1 hS_dV1
  rw [hHk_s] at hS_dO2 hS_V2 hS_dK2 hS_dV2
  rw [hsk_s] at hS_V0 hS_dK0 hS_dV0
  rw [hB_s] at hS_dO3 hS_K3
  have e48 := (signed32_eq_nat f48.2.2.1 f48.2.2.2 hS_dO0).1
  have e52 := (signed32_eq_nat f52.2.2.1 f52.2.2.2 hS_dO1).1
  have e56 := (signed32_eq_nat f56.2.2.1 f56.2.2.2 hS_dO2).1
  have e20 := (signed32_eq_nat f20.2.2.1 f20.2.2.2 hS_K1).1
  have e32 := (signed32_eq_nat f32.2.2.1 f32.2.2.2 hS_V0).1
  have e40 := (signed32_eq_nat f40.2.2.1 f40.2.2.2 hS_V2).1
  have e64 := (signed32_eq_nat f64.2.2.1 f64.2.2.2 hS_dK0).1
  have e68 := (signed32_eq_signed32 f68.2.2.1 f68.2.2.2 f20.2.2.1 f20.2.2.2 hS_dK1).trans e20
  have e72 := (signed32_eq_nat f72.2.2.1 f72.2.2.2 hS_dK2).1
  have e80 := (signed32_eq_nat f80.2.2.1 f80.2.2.2 hS_dV0).1
  have e84 := (signed32_eq_nat f84.2.2.1 f84.2.2.2 hS_dV1).1
  have e88 := (signed32_eq_nat f88.2.2.1 f88.2.2.2 hS_dV2).1
  have e60 := (signed32_eq_nat f60.2.2.1 f60.2.2.2 hS_dO3).1
  have e28 := (signed32_eq_nat f28.2.2.1 f28.2.2.2 hS_K3).1
  have e44 := (signed32_eq_signed32 f44.2.2.1 f44.2.2.2 f28.2.2.1 f28.2.2.2 hS_V3).trans e28
  have e76 := (signed32_eq_signed32 f76.2.2.1 f76.2.2.2 f28.2.2.1 f28.2.2.2 hS_dK3).trans e28
  have e92 := (signed32_eq_signed32 f92.2.2.1 f92.2.2.2 f28.2.2.1 f28.2.2.2 hS_dV3).trans e28
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  rw [hsk_s] at hGx; rw [hHk_s] at hGy
  have hgx : L.nctaid.x = (preSk L + 127) / 128 := by
    have htdiv : ((preSk L : ℤ) + 128 - 1).tdiv 128 = (((preSk L + 127) / 128 : ℕ) : ℤ) := by
      have h1 : (preSk L : ℤ) + 128 - 1 = ((preSk L + 127 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
      rfl
    rw [htdiv] at hGx
    exact Int.ofNat.inj hGx
  have hgy : L.nctaid.y = sz.Hk := Int.ofNat.inj hGy
  have hgz : L.nctaid.z = sz.B := by
    rw [e28, hB_s] at hGz
    exact Int.ofNat.inj hGz
  have h20 := f20.2.1; rw [e20] at h20
  have h28 := f28.2.1; rw [e28] at h28
  have h32 := f32.2.1; rw [e32] at h32
  have h40 := f40.2.1; rw [e40] at h40
  have h44 := f44.2.1; rw [e44] at h44
  have h48 := f48.2.1; rw [e48] at h48
  have h52 := f52.2.1; rw [e52] at h52
  have h56 := f56.2.1; rw [e56] at h56
  have h60 := f60.2.1; rw [e60] at h60
  have h64 := f64.2.1; rw [e64] at h64
  have h68 := f68.2.1; rw [e68] at h68
  have h72 := f72.2.1; rw [e72] at h72
  have h76 := f76.2.1; rw [e76] at h76
  have h80 := f80.2.1; rw [e80] at h80
  have h84 := f84.2.1; rw [e84] at h84
  have h88 := f88.2.1; rw [e88] at h88
  have h92 := f92.2.1; rw [e92] at h92
  exact ⟨h20, h28, h32, h40, h44, h48, h52, h56, h60, h64, h68, h72, h76, h80, h84, h88, h92, hgx, hgy, hgz⟩

private theorem extract_lse_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (B : BasicPreFacts L sz)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ((preSq L + 79) / 80) * 10240 < 2 ^ 31 ∧
    MemRead.intAt? L.param 904 .w32 = some ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ) ∧
    MemRead.intAt? L.param 908 .w32 = some (sz.Hk : ℤ) ∧
    MemRead.intAt? L.param 912 .w32 = some (sz.B : ℤ) ∧
    MemRead.intAt? L.param 944 .w32 = some ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ) ∧
    MemRead.intAt? L.param 948 .w32 = some (sz.Hk : ℤ) ∧
    MemRead.intAt? L.param 952 .w32 = some (sz.B : ℤ) ∧
    MemRead.intAt? L.param 984 .w32 = some ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ) ∧
    MemRead.intAt? L.param 988 .w32 = some (sz.Hk : ℤ) ∧
    MemRead.intAt? L.param 992 .w32 = some (sz.B : ℤ) := by
  have f896  := cuda_param_off hC "mLSE"             p12Name 0  896  (.pointer (.float .fp32)) (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f904  := cuda_param_off hC "mLSE.shape[0]"    p12Name 8  904  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f908  := cuda_param_off hC "mLSE.shape[1]"    p12Name 12 908  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f912  := cuda_param_off hC "mLSE.shape[2]"    p12Name 16 912  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f920  := cuda_param_off hC "mLSE.stride[1]"   p12Name 24 920  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f928  := cuda_param_off hC "mLSE.stride[2]"   p12Name 32 928  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f936  := cuda_param_off hC "mdPsum"           p13Name 0  936  (.pointer (.float .fp32)) (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f944  := cuda_param_off hC "mdPsum.shape[0]"  p13Name 8  944  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f948  := cuda_param_off hC "mdPsum.shape[1]"  p13Name 12 948  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f952  := cuda_param_off hC "mdPsum.shape[2]"  p13Name 16 952  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f960  := cuda_param_off hC "mdPsum.stride[1]" p13Name 24 960  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f968  := cuda_param_off hC "mdPsum.stride[2]" p13Name 32 968  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f976  := cuda_param_off hC "mdQaccum"         p14Name 0  976  (.pointer (.float .fp32)) (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f984  := cuda_param_off hC "mdQaccum.shape[0]"  p14Name 8  984  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f988  := cuda_param_off hC "mdQaccum.shape[1]"  p14Name 12 988  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f992  := cuda_param_off hC "mdQaccum.shape[2]"  p14Name 16 992  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1000 := cuda_param_off hC "mdQaccum.stride[1]" p14Name 24 1000 (.int .w64 true)        (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1008 := cuda_param_off hC "mdQaccum.stride[2]" p14Name 32 1008 (.int .w64 true)        (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f896 f904 f908 f912 f920 f928 f936 f944 f948 f952 f960 f968 f976 f984 f988 f992 f1000 f1008
  have hLseSh := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLseSh, _⟩
    exact hLseSh
  clear hpre
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0Name, p12Name, p13Name, p14Name,
    h_mQ_sh0_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mLSE_sh0_str, h_mLSE_sh1_str, h_mLSE_sh2_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_mdP_sh0_str, h_mdP_sh1_str, h_mdP_sh2_str, h_mdP_st1_str, h_mdP_st2_str,
    h_mdQa_sh0_str, h_mdQa_sh1_str, h_mdQa_sh2_str, h_mdQa_st1_str, h_mdQa_st2_str,
    h_mQ_sh0_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mLSE_sh0_val, h_mLSE_sh1_val, h_mLSE_sh2_val, h_mLSE_st1_val, h_mLSE_st2_val,
    h_mdP_sh0_val, h_mdP_sh1_val, h_mdP_sh2_val, h_mdP_st1_val, h_mdP_st2_val,
    h_mdQa_sh0_val, h_mdQa_sh1_val, h_mdQa_sh2_val, h_mdQa_st1_val, h_mdQa_st2_val,
    B.hint_0, B.hint_8, B.hint_12,
    f896.2.1, f904.2.1, f908.2.1, f912.2.1, f920.2.1, f928.2.1,
    f936.2.1, f944.2.1, f948.2.1, f952.2.1, f960.2.1, f968.2.1,
    f976.2.1, f984.2.1, f988.2.1, f992.2.1, f1000.2.1, f1008.2.1] at hLseSh
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hLseSh
  obtain ⟨hL0, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hL1, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hL2, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hP2, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA2, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hP0, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hP1, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA1, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA0, _⟩ := of_ite_not_zero hLseSh
  clear hLseSh
  have hsq_s : signedBits .w32 (preSq L : ℤ) = (preSq L : ℤ) := signedBits_w32_of_lt (by have := B.hsq_lt; omega)
  have hHk_s : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by have := B.hHk_lt; omega)
  have hB_s  : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by have := B.hB_lt; omega)
  rw [hsq_s] at hL0
  have htdiv80 : ((preSq L : ℤ) + 80 - 1).tdiv 80 * 80 = (((preSq L + 79) / 80 * 80 : ℕ) : ℤ) := by
    have h1 : (preSq L : ℤ) + 80 - 1 = ((preSq L + 79 : ℕ) : ℤ) := by omega
    rw [h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    push_cast; rfl
  rw [htdiv80] at hL0
  rw [hHk_s] at hL1 hP1 hA1
  rw [hB_s] at hL2 hP2 hA2
  have e904 := signed32_eq_nat f904.2.2.1 f904.2.2.2 hL0
  have e908 := signed32_eq_nat f908.2.2.1 f908.2.2.2 hL1
  have e912 := signed32_eq_nat f912.2.2.1 f912.2.2.2 hL2
  have e952 := signed32_eq_nat f952.2.2.1 f952.2.2.2 hP2
  have e992 := signed32_eq_nat f992.2.2.1 f992.2.2.2 hA2
  rw [hL0] at hP0 hA0
  have e944 := signed32_eq_nat f944.2.2.1 f944.2.2.2 hP0
  have e948 := signed32_eq_nat f948.2.2.1 f948.2.2.2 hP1
  have e988 := signed32_eq_nat f988.2.2.1 f988.2.2.2 hA1
  have hA0' : signedBits .w32 (paramInt L 984 .w32) = (((preSq L + 79) / 80 * 10240 : ℕ) : ℤ) := by
    rw [hA0]; push_cast; ring
  have e984 := signed32_eq_nat f984.2.2.1 f984.2.2.2 hA0'
  have h904 := f904.2.1; rw [e904.1] at h904
  have h908 := f908.2.1; rw [e908.1] at h908
  have h912 := f912.2.1; rw [e912.1] at h912
  have h944 := f944.2.1; rw [e944.1] at h944
  have h948 := f948.2.1; rw [e948.1] at h948
  have h952 := f952.2.1; rw [e952.1] at h952
  have h984 := f984.2.1; rw [e984.1] at h984
  have h988 := f988.2.1; rw [e988.1] at h988
  have h992 := f992.2.1; rw [e992.1] at h992
  exact ⟨e984.2, h904, h908, h912, h944, h948, h952, h984, h988, h992⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have B := extract_basic_facts hC hpre
  have S := extract_shape_facts hC B hpre
  obtain ⟨hnb_bound, hint_904, hint_908, hint_912, hint_944, hint_948, hint_952, hint_984, hint_988, hint_992⟩ :=
    extract_lse_facts hC B hpre
  have f896  := cuda_param_off hC "mLSE"               p12Name 0  896  (.pointer (.float .fp32)) (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f920  := cuda_param_off hC "mLSE.stride[1]"     p12Name 24 920  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f928  := cuda_param_off hC "mLSE.stride[2]"     p12Name 32 928  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f936  := cuda_param_off hC "mdPsum"             p13Name 0  936  (.pointer (.float .fp32)) (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f960  := cuda_param_off hC "mdPsum.stride[1]"   p13Name 24 960  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f968  := cuda_param_off hC "mdPsum.stride[2]"   p13Name 32 968  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f976  := cuda_param_off hC "mdQaccum"           p14Name 0  976  (.pointer (.float .fp32)) (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1000 := cuda_param_off hC "mdQaccum.stride[1]" p14Name 24 1000 (.int .w64 true)          (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1008 := cuda_param_off hC "mdQaccum.stride[2]" p14Name 32 1008 (.int .w64 true)          (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  -- Extract TensorMapsLaid and OutputBuffersPlaced from S.pre
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, hobuf⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [FlashAttentionBackwardSm90_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  have hMaps := by
    rcases ht_in with ⟨hmq, hmk, hmv, _, _, _, _, _, _, hmdo, _⟩
    rcases ht_out with ⟨_, hmdk, hmdv⟩
    exact And.intro hmq (And.intro hmk (And.intro hmv (And.intro hmdo (And.intro hmdk hmdv))))
  clear ht_in ht_out htmaps hall
  rcases hMaps with ⟨h_mQ_map, h_mK_map, h_mV_map, h_mdO_map, h_mdK_map, h_mdV_map⟩
  have hsq_s  : signedBits .w32 (preSq L : ℤ) = (preSq L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsq_lt)
  have hsk_s  : signedBits .w32 (preSk L : ℤ) = (preSk L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsk_lt)
  have hHk_s  : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hHk_lt)
  have hB_s   : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hB_lt)
  have h128_s : signedBits .w32 128 = 128 := by decide
  have hmQ : 0 < sz.B → Tma4Info L 128 128 (preSq L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mQ_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_q]; exact B.hsq_pos⟩, ⟨0, by rw [B.hG, mul_one]; exact B.hHk_pos⟩,
        ⟨0, by rw [B.hD]; decide⟩, ⟨⟩⟩
      "mQ" rfl p6Name 0 (.float .bf16) rfl (params[6]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name,
      h_mQ_ex0_str, h_mQ_ex1_str, h_mQ_ex2_str, h_mQ_ex3_str,
      h_mQ_ex0_val, h_mQ_ex1_val, h_mQ_ex2_val, h_mQ_ex3_val,
      B.hint_0, B.hint_4, B.hint_8, B.hint_12, h128_s, hsq_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmK : 0 < sz.B → Tma4Info L 256 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mK_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hD]; decide⟩, ⟨⟩⟩
      "mK" rfl p7Name 0 (.float .bf16) rfl (params[7]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p1Name,
      h_mK_ex0_str, h_mK_ex1_str, h_mK_ex2_str, h_mK_ex3_str,
      h_mK_ex0_val, h_mK_ex1_val, h_mK_ex2_val, h_mK_ex3_val,
      B.hint_16, S.hint_20, B.hint_24, S.hint_28, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmV : 0 < sz.B → Tma4Info L 384 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mV_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hDv]; decide⟩, ⟨⟩⟩
      "mV" rfl p8Name 0 (.float .bf16) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name,
      h_mV_ex0_str, h_mV_ex1_str, h_mV_ex2_str, h_mV_ex3_str,
      h_mV_ex0_val, h_mV_ex1_val, h_mV_ex2_val, h_mV_ex3_val,
      S.hint_32, B.hint_36, S.hint_40, S.hint_44, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmdO : 0 < sz.B → Tma4Info L 512 128 (preSq L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mdO_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_q]; exact B.hsq_pos⟩, ⟨0, by rw [B.hG, mul_one]; exact B.hHk_pos⟩,
        ⟨0, by rw [B.hDv]; decide⟩, ⟨⟩⟩
      "mdO" rfl p9Name 0 (.float .bf16) rfl (params[9]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p3Name,
      h_mdO_ex0_str, h_mdO_ex1_str, h_mdO_ex2_str, h_mdO_ex3_str,
      h_mdO_ex0_val, h_mdO_ex1_val, h_mdO_ex2_val, h_mdO_ex3_val,
      S.hint_48, S.hint_52, S.hint_56, S.hint_60, h128_s, hsq_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmdK : 0 < sz.B → Tma4Info L 640 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mdK_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hD]; decide⟩, ⟨⟩⟩
      "mdK" rfl p10Name 0 (.float .bf16) rfl (params[10]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name,
      h_mdK_ex0_str, h_mdK_ex1_str, h_mdK_ex2_str, h_mdK_ex3_str,
      h_mdK_ex0_val, h_mdK_ex1_val, h_mdK_ex2_val, h_mdK_ex3_val,
      S.hint_64, S.hint_68, S.hint_72, S.hint_76, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmdV : 0 < sz.B → Tma4Info L 768 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mdV_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hDv]; decide⟩, ⟨⟩⟩
      "mdV" rfl p11Name 0 (.float .bf16) rfl (params[11]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name,
      h_mdV_ex0_str, h_mdV_ex1_str, h_mdV_ex2_str, h_mdV_ex3_str,
      h_mdV_ex0_val, h_mdV_ex1_val, h_mdV_ex2_val, h_mdV_ex3_val,
      S.hint_80, S.hint_84, S.hint_88, S.hint_92, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  exact ⟨B.hsq_pos, B.hsq_lt, B.hsk_pos, B.hsk_lt, B.hD, B.hDv, B.hHk_pos, B.hHk_lt, B.hG, B.hB_lt,
    B.hseq_q, B.hseq_k, hnb_bound, S.hgx, S.hgy, S.hgz, B.hload_0,
    f896.1, f896.2.1, hint_904, hint_908, hint_912, f920.1, f920.2.1, f928.1, f928.2.1,
    f936.1, f936.2.1, hint_944, hint_948, hint_952, f960.1, f960.2.1, f968.1, f968.2.1,
    f976.1, f976.2.1, hint_984, hint_988, hint_992, f1000.1, f1000.2.1, f1008.1, f1008.2.1,
    hmQ, hmK, hmV, hmdO, hmdK, hmdV, hobuf⟩

/-! ## 4. `evalInt`, Loop, Buffer, Bijection, & 4D TMA Helpers -/

private theorem holdsIn_pbin_and_elim {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) :
    HoldsIn env M a ∧ HoldsIn env M b := by
  dsimp only [HoldsIn, SymTerm.evalVal] at h ⊢
  cases ha : a.evalVal env M with
  | none => simp [ha] at h
  | some va =>
    cases hb : b.evalVal env M with
    | none => simp [ha, hb] at h
    | some vb =>
      simp only [Option.bind_eq_bind, ha, hb, Option.bind_some] at h
      cases va with
      | num _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set, Thread.next,
          Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd, BEq.beq] at h
      | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set, Thread.next,
          Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd, BEq.beq] at h
      | int x =>
        cases vb with
        | num _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set, Thread.next,
            Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd, BEq.beq] at h
        | pair _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Thread.set, Thread.next,
            Scratch.thread, Scratch.regs, Scratch.r, RegFile.set, RegFile.get, upd, BEq.beq] at h
        | int y =>
          rw [fn2_evalVal_pbin] at h
          simp only [Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
          split_ifs at h with hxy
          · simp only [Bool.and_eq_true, beq_iff_eq] at hxy
            exact ⟨by rw [hxy.1], by rw [hxy.2]⟩
          · omega

private theorem evalInt_of_holdsIn {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (h : HoldsIn env M a) : evalInt env M a = some 1 := by
  dsimp only [HoldsIn, evalInt] at h ⊢
  rw [h]

private theorem evalInt_mulHi_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x c : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31)
    (hc0 : 0 ≤ c) (hcl : c < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .mulHi ⟨.s, .w32⟩) a (.const c)) = some (x * c / 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some,
    Option.some.injEq]
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]
  have hp0 : 0 ≤ x * c := mul_nonneg hx0 hc0
  have hplt : x * c < 2 ^ 62 := by nlinarith
  have hq0 : 0 ≤ x * c / 2 ^ 32 := Int.ediv_nonneg hp0 (by decide)
  have hqlt : x * c / 2 ^ 32 < 2 ^ 32 := by omega
  exact Int.emod_eq_of_lt hq0 hqlt

private theorem evalInt_shr32_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 32) (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) = some (x / 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt (by omega)]
  have hq0 : 0 ≤ x / (2 : ℤ) ^ k := Int.ediv_nonneg hx0 (by positivity)
  have hqlt : x / (2 : ℤ) ^ k < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hqlt

private theorem evalInt_neg_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.iun .neg ⟨.s, .w32⟩) a) = some ((-x) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Width.bits, Option.map_some]

private theorem evalInt_cvt_s32_u64_of_lt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) a) = some x := by
  rw [evalInt_cvt_s32_s64 ha, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_box_ctaidX {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat} :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
  cases be <;> cases l? <;> rfl

private theorem evalInt_box_ctaidY {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat} :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
  cases be <;> cases l? <;> rfl

private theorem evalInt_box_ctaidZ {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat} :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
  cases be <;> cases l? <;> rfl

private theorem evalInt_box_boxElem {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter n box : Nat} :
    evalInt (cutIterBoxEnv cuts L cid t l? iter (some n) box) M (.var .boxElem) = some (box : ℤ) := rfl

private theorem evalInt_box_iter0 {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l : LoopSummary} (hd : l.depth = 0) {iter : Nat} {be : Option Nat} {box : Nat} :
    evalInt (cutIterBoxEnv cuts L cid t (some l) iter be box) M (.var (.iter 0)) = some (iter : ℤ) := by
  cases be <;> simp [cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, hd, evalInt, SymTerm.evalVal]

private theorem evalInt_box_param {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat}
    {off : Nat} {w : Width} {z : ℤ} (h : MemRead.load L.param off w = some (.int z)) :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.param off w)) = some z := by
  cases be <;> cases l? <;>
    simp [cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv,
      evalInt, SymTerm.evalVal, h]

private theorem evalInt_thread_param {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {off : Nat} {w : Width} {z : ℤ}
    (h : MemRead.load L.param off w = some (.int z)) :
    evalInt (cutThreadEnv cuts L cid t) M (.var (.param off w)) = some z := by
  simp [cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, h]

private theorem evalInt_box_tmapBase {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat}
    {off : Nat} {m : TensorMap} (hm : L.tmaps off = some m) :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.tmapBase off)) = some (m.base : ℤ) := by
  cases be <;> cases l? <;>
    simp [cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv,
      evalInt, SymTerm.evalVal, hm]

private theorem evalInt_box_tmapDim {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat}
    {off k d : Nat} {m : TensorMap} (hm : L.tmaps off = some m) (hd : m.dims[k]? = some d) :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.tmapDim off k)) = some (d : ℤ) := by
  cases be <;> cases l? <;>
    simp [cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv,
      evalInt, SymTerm.evalVal, hm, hd]

private theorem evalInt_box_tmapStride {cuts : CutVal} {L : Launch 𝕜} {M : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat}
    {off k s : Nat} {m : TensorMap} (hm : L.tmaps off = some m) (hs : m.strides[k - 1]? = some s) :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M (.var (.tmapStride off k)) = some (s : ℤ) := by
  cases be <;> cases l? <;>
    simp [cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv,
      evalInt, SymTerm.evalVal, hm, hs]

private theorem magic_div80 (sq : ℕ) (hsq : sq < 2 ^ 31) :
    ((sq : ℤ) * 1717986919 / 2 ^ 32) / 2 ^ 5 = ((sq / 80 : ℕ) : ℤ) := by
  have hdecomp : (sq : ℤ) = 80 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ) := by omega
  have hq : (sq / 80 : ℕ) < 26843546 := by omega
  have hr : (sq % 80 : ℕ) < 80 := Nat.mod_lt sq (by decide)
  have h1 : ((sq : ℤ) * 1717986919 / 2 ^ 32) / 2 ^ 5 = (sq : ℤ) * 1717986919 / 2 ^ 37 := by omega
  rw [h1, hdecomp]
  have h2 : (80 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ)) * 1717986919 =
      ((sq / 80 : ℕ) : ℤ) * 2 ^ 37 + (48 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ) * 1717986919) := by
    ring
  rw [h2]; omega

private theorem eval_nb_and_loops {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {sq : ℕ}
    (hsq_pos : 0 < sq) (hsq_lt : sq < 2 ^ 31) (hnb_bound : ((sq + 79) / 80) * 10240 < 2 ^ 31)
    (hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (sq : ℤ)) :
    let nb : ℕ := (sq + 79) / 80
    evalInt env M₀ t2 = some (nb : ℤ) ∧
    evalInt env M₀ t3 = some 1 ∧
    HoldsIn env M₀ t3 ∧
    evalInt env M₀ t17 = some (nb : ℤ) ∧
    HoldsIn env M₀ t18 ∧
    evalInt env M₀ t98 = some (if 2 ≤ nb then 1 else 0) ∧
    (2 ≤ nb → evalInt env M₀ t103 = some ((nb - 1 : ℕ) : ℤ) ∧ HoldsIn env M₀ t104) := by
  intro nb
  have hnb_pos : 1 ≤ nb := by dsimp [nb]; omega
  have hnb_lt : nb < 2 ^ 20 := by dsimp [nb] at hnb_bound ⊢; omega
  have ht0 : evalInt env M₀ t0 = some ((sq : ℤ) * 1717986919 / 2 ^ 32) := by
    dsimp only [t0]
    exact evalInt_mulHi_s32 hp0 (by omega) (by omega) (by decide) (by decide)
  have ht0_nn : 0 ≤ (sq : ℤ) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg (by omega) (by decide)
  have ht0_lt : (sq : ℤ) * 1717986919 / 2 ^ 32 < 2 ^ 31 := by
    have : (sq : ℤ) * 1717986919 < 2 ^ 31 * 2 ^ 32 := by nlinarith
    omega
  have hshr5 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 5)) = some ((sq / 80 : ℕ) : ℤ) := by
    rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr32_s (by decide) ht0 ht0_nn ht0_lt, magic_div80 sq hsq_lt]
  have hshr31 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t0 (.const 31)) = some 0 := by
    rw [show (31 : ℤ) = (31 : ℕ) from rfl, evalInt_shr32_u (by decide) ht0, Option.some.injEq]
    have : (sq : ℤ) * 1717986919 / 2 ^ 32 / 2 ^ 31 = 0 := by omega
    rw [this]; rfl
  have ht1 : evalInt env M₀ t1 = some ((sq / 80 : ℕ) : ℤ) := by
    dsimp only [t1]
    rw [evalInt_add32 hshr5 hshr31, Option.some.injEq]
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295)) = some 1 := by
    rw [evalInt_setp_s hp0 (evalInt_const _ _ _), toSigned_w32_of_lt (by omega)]
    have hm1 : toSigned .w32 4294967295 = -1 := by decide
    rw [hm1]; simp [Cmp.eval]; omega
  have hmul80 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)) = some (((sq / 80) * 80 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 ht1 (evalInt_const _ _ _), Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hne : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))) = some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [evalInt_setp_b hp0 hmul80, Option.some.injEq]
    simp only [Cmp.eval, bne_iff_ne, ne_eq, decide_eq_true_eq]
    split_ifs with h1 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hand : evalInt env M₀ (.app2 (.pbin .and)
      (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
      (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32)) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)))) =
      some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [evalInt_pbin_and hgt hne]
    by_cases h : sq % 80 ≠ 0 <;> simp [h]
  have hselp : evalInt env M₀ (.app3 .selp
      (.app2 (.pbin .and)
        (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
        (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32)) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))))
      (.const 1) (.const 0)) = some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [evalInt_selp hand (evalInt_const _ _ _) (evalInt_const _ _ _)]
    by_cases h : sq % 80 ≠ 0 <;> simp [h]
  have ht2 : evalInt env M₀ t2 = some (nb : ℤ) := by
    dsimp only [t2]
    rw [evalInt_add32 ht1 hselp, Option.some.injEq]
    have hnb_eq : ((sq / 80 : ℕ) : ℤ) + (if sq % 80 ≠ 0 then 1 else 0) = (nb : ℤ) := by
      dsimp [nb]; split_ifs <;> omega
    rw [hnb_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht3 : evalInt env M₀ t3 = some 1 := by
    dsimp only [t3]
    have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t2 (.const 1)) = some 0 := by
      rw [evalInt_setp_s ht2 (evalInt_const _ _ _), toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]
      split_ifs <;> omega
    rw [evalInt_pnot hlt1]; rfl
  have ht3_h : HoldsIn env M₀ t3 := (holdsIn_iff_evalInt ht3).mpr rfl
  have ht15 : evalInt env M₀ t15 = some (nb : ℤ) := by
    dsimp only [t15]; exact evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
  have ht16 : evalInt env M₀ t16 = some ((nb - 1 : ℕ) : ℤ) := by
    dsimp only [t16]
    rw [evalInt_sub64 ht15 (evalInt_const _ _ _), Option.some.injEq]
    have : (nb : ℤ) - 1 = ((nb - 1 : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht17 : evalInt env M₀ t17 = some (nb : ℤ) := by
    dsimp only [t17]
    rw [evalInt_add64 ht16 (evalInt_const _ _ _), Option.some.injEq]
    have : ((nb - 1 : ℕ) : ℤ) + 1 = (nb : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht18 : HoldsIn env M₀ t18 := by
    dsimp only [t18]
    have hc1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t15) = some 1 := by
      rw [evalInt_setp_s (evalInt_const _ _ _) ht15, toSigned_w64_of_lt (by decide), toSigned_w64_of_lt (by omega)]
      simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t16 (.const 1)) = some 0 := by
      rw [evalInt_rem_s64 ht16 (by omega) (by omega) (by decide) (by decide)]; simp
    have hc2 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t16 (.const 1)) (.const 0)) = some 1 := by
      rw [evalInt_setp_s hrem (evalInt_const _ _ _)]; decide
    have h12 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t15)
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t16 (.const 1)) (.const 0))) = some 1 := by
      rw [evalInt_pbin_and hc1 hc2]; decide
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t16) = some ((nb - 1 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 (evalInt_const _ _ _) ht16, Option.some.injEq]
      rw [one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t16)) = some (nb : ℤ) := by
      rw [evalInt_add64 (evalInt_const _ _ _) hmul, Option.some.injEq]
      have : 1 + ((nb - 1 : ℕ) : ℤ) = (nb : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    have hc3 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t16))
        (.const 4294967295)) = some 1 := by
      rw [evalInt_setp_s hadd (evalInt_const _ _ _), toSigned_w64_of_lt (by omega), toSigned_w64_of_lt (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
    exact (holdsIn_pbin_and_iff h12 hc3).mpr ⟨rfl, rfl⟩
  have ht98 : evalInt env M₀ t98 = some (if 2 ≤ nb then 1 else 0) := by
    dsimp only [t98]
    have hlt2 : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t2 (.const 2)) = some (if nb < 2 then 1 else 0) := by
      rw [evalInt_setp_s ht2 (evalInt_const _ _ _), toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]
      by_cases h : nb < 2
      · simp [h, show (nb : ℤ) < 2 by omega]
      · simp [h, show ¬ ((nb : ℤ) < 2) by omega]
    rw [evalInt_pnot hlt2, Option.some.injEq]; split_ifs <;> omega
  have hloop1 : 2 ≤ nb → evalInt env M₀ t103 = some ((nb - 1 : ℕ) : ℤ) ∧ HoldsIn env M₀ t104 := by
    intro h2
    have hneg : evalInt env M₀ (.app1 (.iun .neg ⟨.s, .w32⟩) t2) = some (2 ^ 32 - (nb : ℤ)) := by
      rw [evalInt_neg_s32 ht2, Option.some.injEq]; omega
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app1 (.iun .neg ⟨.s, .w32⟩) t2) (.const 1)) = some (2 ^ 32 + 1 - (nb : ℤ)) := by
      rw [evalInt_add32 hneg (evalInt_const _ _ _), Option.some.injEq]; omega
    have ht101 : evalInt env M₀ t101 = some (2 ^ 64 + 1 - (nb : ℤ)) := by
      dsimp only [t101]
      rw [evalInt_cvt_s32_s64 hadd1, Option.some.injEq]
      have hmod32 : (2 ^ 32 + 1 - (nb : ℤ)) % 2 ^ 32 = 2 ^ 32 + 1 - (nb : ℤ) := by omega
      have hts : toSigned .w32 (2 ^ 32 + 1 - (nb : ℤ)) = 1 - (nb : ℤ) := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      rw [hmod32, hts]; omega
    have ht102 : evalInt env M₀ t102 = some ((nb - 2 : ℕ) : ℤ) := by
      dsimp only [t102]
      rw [evalInt_sub64 (evalInt_const _ _ _) ht101, Option.some.injEq]; omega
    have ht103 : evalInt env M₀ t103 = some ((nb - 1 : ℕ) : ℤ) := by
      dsimp only [t103]
      rw [evalInt_add64 ht102 (evalInt_const _ _ _), Option.some.injEq]; omega
    have ht104 : HoldsIn env M₀ t104 := by
      dsimp only [t104]
      have hts101 : toSigned .w64 (2 ^ 64 + 1 - (nb : ℤ)) = 1 - (nb : ℤ) := by
        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have htsm1 : toSigned .w64 18446744073709551615 = -1 := by decide
      have hc1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) t101 (.const 18446744073709551615)) = some 1 := by
        rw [evalInt_setp_s ht101 (evalInt_const _ _ _), hts101, htsm1]
        simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
      have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t102 (.const 1)) = some 0 := by
        rw [evalInt_rem_s64 ht102 (by omega) (by omega) (by decide) (by decide)]; simp
      have hc2 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
          (.app2 (.ibin .rem ⟨.s, .w64⟩) t102 (.const 1)) (.const 0)) = some 1 := by
        rw [evalInt_setp_s hrem (evalInt_const _ _ _)]; decide
      have h12 : evalInt env M₀ (.app2 (.pbin .and)
          (.app2 (.setp .le ⟨.s, .w64⟩) t101 (.const 18446744073709551615))
          (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t102 (.const 1)) (.const 0))) = some 1 := by
        rw [evalInt_pbin_and hc1 hc2]; decide
      have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t102) = some ((nb - 2 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 (evalInt_const _ _ _) ht102, Option.some.injEq]
        rw [one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
      have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t101
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t102)) = some 18446744073709551615 := by
        rw [evalInt_add64 ht101 hmul, Option.some.injEq]; omega
      have hc3 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) t101 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t102))
          (.const 2147483647)) = some 1 := by
        rw [evalInt_setp_s hadd (evalInt_const _ _ _), htsm1, toSigned_w64_of_lt (by decide)]; decide
      exact (holdsIn_pbin_and_iff h12 hc3).mpr ⟨rfl, rfl⟩
    exact ⟨ht103, ht104⟩
  exact ⟨ht2, ht3, ht3_h, ht17, ht18, ht98, hloop1⟩

/-! ### 4b. `mdQaccum` Mixed-Radix Tile Bijection & Buffer Facts (`mdQaccum`, `mLSE`, `mdPsum`) -/

private def mdQaccumTileFlat (i d : ℕ) : ℕ :=
  i / 80 * (80 * 128) +
  (d / 64 * (80 * 64) + i % 80 / 8 * 512 + d % 64 / 16 * 128 + d % 8 * 16 +
   i % 80 % 8 / 2 * 4 + d % 16 / 8 * 2 + i % 80 % 2)

private def mdQaccumRowOfFlat (iter r0 : ℕ) : ℕ :=
  r0 % 2 + ((r0 / 4) % 4) * 2 + ((r0 / 512) % 10) * 8 + iter * 80

private def mdQaccumColOfFlat (r0 : ℕ) : ℕ :=
  ((r0 / 2) % 2) * 8 + (r0 / 16) % 8 + ((r0 / 128) % 4) * 16 + ((r0 / 5120) % 2) * 64

private theorem mdQaccum_sm90_digits (iter b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 4) (hb3 : b3 < 8)
    (hb4 : b4 < 4) (hb5 : b5 < 10) (hb6 : b6 < 2) :
    let rowV := b0 + b2 * 2 + b5 * 8 + iter * 80
    let colV := b1 * 8 + b3 + b4 * 16 + b6 * 64
    mdQaccumTileFlat rowV colV =
      iter * 10240 + (b0 + 2 * b1 + 4 * b2 + 16 * b3 + 128 * b4 + 512 * b5 + 5120 * b6) := by
  intro rowV colV
  unfold mdQaccumTileFlat
  have h1 : rowV / 80 = iter := by dsimp [rowV]; omega
  have h2 : rowV % 80 = b0 + b2 * 2 + b5 * 8 := by dsimp [rowV]; omega
  have h3 : rowV % 80 / 8 = b5 := by rw [h2]; omega
  have h4 : rowV % 80 % 8 / 2 = b2 := by rw [h2]; omega
  have h5 : rowV % 80 % 2 = b0 := by rw [h2]; omega
  have h6 : colV / 64 = b6 := by dsimp [colV]; omega
  have h7 : colV % 64 / 16 = b4 := by dsimp [colV]; omega
  have h8 : colV % 16 / 8 = b1 := by dsimp [colV]; omega
  have h9 : colV % 8 = b3 := by dsimp [colV]; omega
  rw [h1, h3, h4, h5, h6, h7, h8, h9]; ring

private theorem mdQaccum_sm90_r0_decomp (r0 : ℕ) (hr0 : r0 < 10240) :
    r0 % 2 + 2 * ((r0 / 2) % 2) + 4 * ((r0 / 4) % 4) + 16 * ((r0 / 16) % 8) +
      128 * ((r0 / 128) % 4) + 512 * ((r0 / 512) % 10) + 5120 * ((r0 / 5120) % 2) = r0 := by
  have e1 : r0 = r0 % 2 + 2 * (r0 / 2) := by omega
  have e2 : r0 / 2 = (r0 / 2) % 2 + 2 * (r0 / 4) := by omega
  have e3 : r0 / 4 = (r0 / 4) % 4 + 4 * (r0 / 16) := by omega
  have e4 : r0 / 16 = (r0 / 16) % 8 + 8 * (r0 / 128) := by omega
  have e5 : r0 / 128 = (r0 / 128) % 4 + 4 * (r0 / 512) := by omega
  have e6 : r0 / 512 = (r0 / 512) % 10 + 10 * (r0 / 5120) := by omega
  have e7 : r0 / 5120 = (r0 / 5120) % 2 := by omega
  omega

private theorem mdQaccum_sm90_bijection (iter r0 : ℕ) (hr0 : r0 < 10240) :
    mdQaccumTileFlat (mdQaccumRowOfFlat iter r0) (mdQaccumColOfFlat r0) = iter * 10240 + r0 := by
  have h := mdQaccum_sm90_digits iter (r0 % 2) ((r0 / 2) % 2) ((r0 / 4) % 4)
    ((r0 / 16) % 8) ((r0 / 128) % 4) ((r0 / 512) % 10) ((r0 / 5120) % 2)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))
  rw [mdQaccum_sm90_r0_decomp r0 hr0] at h
  exact h

private theorem mdQaccum_r0_proj {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (ha0 : a0 < 2) (ha1 : a1 < 2) (ha2 : a2 < 4) (ha3 : a3 < 8)
    (ha4 : a4 < 4) (ha5 : a5 < 10) (ha6 : a6 < 2) :
    let r := a6 * (80 * 64) + a5 * 512 + a4 * 128 + a3 * 16 + a2 * 4 + a1 * 2 + a0
    r < 10240 ∧ r % 2 = a0 ∧ (r / 4) % 4 = a2 ∧ (r / 512) % 10 = a5 := by
  intro r
  refine ⟨by dsimp [r]; omega, ?_, ?_, ?_⟩
  · have h : r = a0 + (a6 * 2560 + a5 * 256 + a4 * 64 + a3 * 8 + a2 * 2 + a1) * 2 := by dsimp [r]; ring
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha0]
  · have h1 : r = (a1 * 2 + a0) + (a6 * 1280 + a5 * 128 + a4 * 32 + a3 * 4 + a2) * 4 := by dsimp [r]; ring
    rw [h1, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : a6 * 1280 + a5 * 128 + a4 * 32 + a3 * 4 + a2 = a2 + (a6 * 320 + a5 * 32 + a4 * 8 + a3) * 4 := by ring
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha2]
  · have h1 : r = (a4 * 128 + a3 * 16 + a2 * 4 + a1 * 2 + a0) + (a6 * 10 + a5) * 512 := by dsimp [r]; ring
    rw [h1, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), zero_add,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha5]

private theorem mdQaccum_tileFlat_lt_and_row {nb i d : ℕ} (hi : i < nb * 80) (hd : d < 128) :
    mdQaccumTileFlat i d < nb * 10240 ∧
    mdQaccumRowOfFlat (mdQaccumTileFlat i d / 10240) (mdQaccumTileFlat i d % 10240) = i := by
  unfold mdQaccumTileFlat mdQaccumRowOfFlat
  have ⟨hr0'_lt, hb0, hb2, hb5⟩ := mdQaccum_r0_proj
    (a0 := i % 80 % 2) (a1 := d % 16 / 8) (a2 := i % 80 % 8 / 2)
    (a3 := d % 8) (a4 := d % 64 / 16) (a5 := i % 80 / 8) (a6 := d / 64)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set r0' := d / 64 * (80 * 64) + i % 80 / 8 * 512 + d % 64 / 16 * 128 + d % 8 * 16 +
    i % 80 % 8 / 2 * 4 + d % 16 / 8 * 2 + i % 80 % 2
  have hmul : i / 80 * (80 * 128) + r0' = r0' + (i / 80) * 10240 := by omega
  have hdiv : (i / 80 * (80 * 128) + r0') / 10240 = i / 80 := by
    rw [hmul, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hr0'_lt, zero_add]
  have hmod : (i / 80 * (80 * 128) + r0') % 10240 = r0' := by
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0'_lt]
  have hlt : i / 80 * (80 * 128) + r0' < nb * 10240 := by
    have hq : i / 80 + 1 ≤ nb := by omega
    have hmul_le : (i / 80 + 1) * 10240 ≤ nb * 10240 := Nat.mul_le_mul_right 10240 hq
    omega
  refine ⟨hlt, ?_⟩
  rw [hdiv, hmod, hb0, hb2, hb5]; omega

private def mdQaccumRowTerm (v : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
    (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 2))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 4))
            (SymTerm.const 4))
          (SymTerm.const 2)))
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 512))
          (SymTerm.const 10))
        (SymTerm.const 8)))
    (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) t14
        (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 10240)))
      (SymTerm.const 80))

private def mdQaccumColTerm (v : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
    (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 2))
            (SymTerm.const 2))
          (SymTerm.const 8))
        (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 16))
          (SymTerm.const 8)))
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 128))
          (SymTerm.const 4))
        (SymTerm.const 16)))
    (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) v (SymTerm.const 5120))
        (SymTerm.const 2))
      (SymTerm.const 64))

private theorem eval_mdQaccum_row_col {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : SymTerm}
    {iter r0 : ℕ} (hiter_lt : iter < 2 ^ 20) (hr0_lt : r0 < 10240)
    (hiter : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ))
    (hv : evalInt env M₀ v = some (r0 : ℤ)) :
    evalInt env M₀ (mdQaccumRowTerm v) = some (mdQaccumRowOfFlat iter r0 : ℤ) ∧
    evalInt env M₀ (mdQaccumColTerm v) = some (mdQaccumColOfFlat r0 : ℤ) := by
  have ht14 : evalInt env M₀ t14 = some (iter : ℤ) := by
    dsimp only [t14]; exact evalInt_cvt_u32_u64 hiter (by omega) (by omega)
  constructor
  · have hd4     := evalInt_div_s64 (d := 4) hv (by omega) (by omega) (by decide) (by decide)
    have hd512   := evalInt_div_s64 (d := 512) hv (by omega) (by omega) (by decide) (by decide)
    have hd10240 := evalInt_div_s64 (d := 10240) hv (by omega) (by omega) (by decide) (by decide)
    have hr2     := evalInt_rem_s64 (d := 2) hv (by omega) (by omega) (by decide) (by decide)
    have hr4     := evalInt_rem_s64 (d := 4) hd4 (by omega) (by omega) (by decide) (by decide)
    have hr10    := evalInt_rem_s64 (d := 10) hd512 (by omega) (by omega) (by decide) (by decide)
    have hm2  := evalInt_mulLo64 (bas := .s) hr4 (evalInt_const _ _ 2)
    have hm8  := evalInt_mulLo64 (bas := .s) hr10 (evalInt_const _ _ 8)
    have hit' := evalInt_add64 (bas := .s) ht14 hd10240
    have hm80 := evalInt_mulLo64 (bas := .s) hit' (evalInt_const _ _ 80)
    have ha1  := evalInt_add64 (bas := .s) hr2 hm2
    have ha2  := evalInt_add64 (bas := .s) ha1 hm8
    have ha3  := evalInt_add64 (bas := .s) ha2 hm80
    rw [mdQaccumRowTerm, ha3, Option.some.injEq]
    have hd10240_0 : (r0 : ℤ) / 10240 = 0 := by omega
    have hit_mod : (iter : ℤ) % 2 ^ 64 = (iter : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hd10240_0, add_zero, hit_mod]
    have he1 : (r0 : ℤ) % 2 = (r0 % 2 : ℕ) := by omega
    have he2 : ((r0 : ℤ) / 4) % 4 = ((r0 / 4) % 4 : ℕ) := by omega
    have he3 : ((r0 : ℤ) / 512) % 10 = ((r0 / 512) % 10 : ℕ) := by omega
    rw [he1, he2, he3]
    have hmul2 : (((r0 / 4) % 4 : ℕ) : ℤ) * 2 % 2 ^ 64 = (((r0 / 4) % 4 * 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul8 : (((r0 / 512) % 10 : ℕ) : ℤ) * 8 % 2 ^ 64 = (((r0 / 512) % 10 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul80 : (iter : ℤ) * 80 % 2 ^ 64 = ((iter * 80 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmul2, hmul8, hmul80]
    have hadd1 : (((r0 % 2 : ℕ) : ℤ) + (((r0 / 4) % 4 * 2 : ℕ) : ℤ)) % 2 ^ 64 =
        ((r0 % 2 + (r0 / 4) % 4 * 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hadd1]
    have hadd2 : (((r0 % 2 + (r0 / 4) % 4 * 2 : ℕ) : ℤ) + (((r0 / 512) % 10 * 8 : ℕ) : ℤ)) % 2 ^ 64 =
        ((r0 % 2 + (r0 / 4) % 4 * 2 + (r0 / 512) % 10 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hadd2]
    dsimp [mdQaccumRowOfFlat]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · have hd2    := evalInt_div_s64 (d := 2) hv (by omega) (by omega) (by decide) (by decide)
    have hd16   := evalInt_div_s64 (d := 16) hv (by omega) (by omega) (by decide) (by decide)
    have hd128  := evalInt_div_s64 (d := 128) hv (by omega) (by omega) (by decide) (by decide)
    have hd5120 := evalInt_div_s64 (d := 5120) hv (by omega) (by omega) (by decide) (by decide)
    have hr2    := evalInt_rem_s64 (d := 2) hd2 (by omega) (by omega) (by decide) (by decide)
    have hr8    := evalInt_rem_s64 (d := 8) hd16 (by omega) (by omega) (by decide) (by decide)
    have hr4    := evalInt_rem_s64 (d := 4) hd128 (by omega) (by omega) (by decide) (by decide)
    have hr2'   := evalInt_rem_s64 (d := 2) hd5120 (by omega) (by omega) (by decide) (by decide)
    have hm8  := evalInt_mulLo64 (bas := .s) hr2 (evalInt_const _ _ 8)
    have hm16 := evalInt_mulLo64 (bas := .s) hr4 (evalInt_const _ _ 16)
    have hm64 := evalInt_mulLo64 (bas := .s) hr2' (evalInt_const _ _ 64)
    have ha1  := evalInt_add64 (bas := .s) hm8 hr8
    have ha2  := evalInt_add64 (bas := .s) ha1 hm16
    have ha3  := evalInt_add64 (bas := .s) ha2 hm64
    rw [mdQaccumColTerm, ha3, Option.some.injEq]
    have he1 : ((r0 : ℤ) / 2) % 2 = ((r0 / 2) % 2 : ℕ) := by omega
    have he2 : ((r0 : ℤ) / 16) % 8 = ((r0 / 16) % 8 : ℕ) := by omega
    have he3 : ((r0 : ℤ) / 128) % 4 = ((r0 / 128) % 4 : ℕ) := by omega
    have he4 : ((r0 : ℤ) / 5120) % 2 = ((r0 / 5120) % 2 : ℕ) := by omega
    rw [he1, he2, he3, he4]
    have hmul8 : (((r0 / 2) % 2 : ℕ) : ℤ) * 8 % 2 ^ 64 = (((r0 / 2) % 2 * 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul16 : (((r0 / 128) % 4 : ℕ) : ℤ) * 16 % 2 ^ 64 = (((r0 / 128) % 4 * 16 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul64 : (((r0 / 5120) % 2 : ℕ) : ℤ) * 64 % 2 ^ 64 = (((r0 / 5120) % 2 * 64 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmul8, hmul16, hmul64]
    have hadd1 : ((((r0 / 2) % 2 * 8 : ℕ) : ℤ) + (((r0 / 16) % 8 : ℕ) : ℤ)) % 2 ^ 64 =
        (((r0 / 2) % 2 * 8 + (r0 / 16) % 8 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hadd1]
    have hadd2 : ((((r0 / 2) % 2 * 8 + (r0 / 16) % 8 : ℕ) : ℤ) + (((r0 / 128) % 4 * 16 : ℕ) : ℤ)) % 2 ^ 64 =
        (((r0 / 2) % 2 * 8 + (r0 / 16) % 8 + (r0 / 128) % 4 * 16 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hadd2]
    dsimp [mdQaccumColOfFlat]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]

private theorem h_mLSE_sh3_none : binding "mLSE.shape[3]" = none := rfl
private theorem h_mdP_sh3_none  : binding "mdPsum.shape[3]" = none := rfl
private theorem h_mdQa_sh3_none : binding "mdQaccum.shape[3]" = none := rfl

private theorem rank3_of_binding {name : String}
    (h0 : (binding (name ++ ".shape[0]")).isSome = true)
    (h1 : (binding (name ++ ".shape[1]")).isSome = true)
    (h2 : (binding (name ++ ".shape[2]")).isSome = true)
    (h3 : (binding (name ++ ".shape[3]")).isSome = false) :
    ((List.range 8).takeWhile fun k => (binding (name ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp only [List.takeWhile_cons]
  have s0 : name ++ ".shape[" ++ toString (0 : ℕ) ++ "]" = name ++ ".shape[0]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s1 : name ++ ".shape[" ++ toString (1 : ℕ) ++ "]" = name ++ ".shape[1]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s2 : name ++ ".shape[" ++ toString (2 : ℕ) ++ "]" = name ++ ".shape[2]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s3 : name ++ ".shape[" ++ toString (3 : ℕ) ++ "]" = name ++ ".shape[3]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  simp only [s0, s1, s2, s3, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]

private theorem mdQaccum_buffer_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[0]? = some view) :
    view.hasBuffer binding params L = true ∧
    ∀ (flat h b : ℕ), flat < ((preSq L + 79) / 80) * 10240 → h < sz.Hk → b < sz.B →
      view.BufferCellAt params binding L [(flat : ℤ), (h : ℤ), (b : ℤ)]
        (paramInt L 976 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
          (b : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) .w32 := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hnb_lt := F.hnb_bound; have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt
  have hdims : bufferDims binding params L "mdQaccum" =
      some [(((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ), 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1000 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1008 .w64))] := by
    unfold bufferDims
    have hrank := rank3_of_binding (name := "mdQaccum")
      (by rw [show "mdQaccum" ++ ".shape[0]" = "mdQaccum.shape[0]" from rfl, h_mdQa_sh0_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[1]" = "mdQaccum.shape[1]" from rfl, h_mdQa_sh1_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[2]" = "mdQaccum.shape[2]" from rfl, h_mdQa_sh2_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[3]" = "mdQaccum.shape[3]" from rfl, h_mdQa_sh3_none]; rfl)
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mdQaccum.shape[0]" = some (.int ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh0_val, F.hint_984]
      rw [signedBits_w32_of_lt (by exact_mod_cast hnb_lt)]
    have hs1 : srcVar binding params L "mdQaccum.shape[1]" = some (.int (sz.Hk : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh1_val, F.hint_988]
      rw [signedBits_w32_of_lt (by exact_mod_cast hHk_lt)]
    have hs2 : srcVar binding params L "mdQaccum.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh2_val, F.hint_992]
      rw [signedBits_w32_of_lt (by exact_mod_cast hB_lt)]
    have ht0 : srcVar binding params L "mdQaccum.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st0_val]
    have ht1 : srcVar binding params L "mdQaccum.stride[1]" = some (.int (signedBits .w64 (paramInt L 1000 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st1_val, F.hint_1000]
    have ht2 : srcVar binding params L "mdQaccum.stride[2]" = some (.int (signedBits .w64 (paramInt L 1008 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st2_val, F.hint_1008]
    have hs0' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 0 ++ "]") = _ := hs0
    have hs1' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 1 ++ "]") = _ := hs1
    have hs2' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 2 ++ "]") = _ := hs2
    have ht0' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 0 ++ "]") = _ := ht0
    have ht1' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 1 ++ "]") = _ := ht1
    have ht2' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 2 ++ "]") = _ := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 976 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, F.hint_976]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, hdims, h_mdQa_sh0_val], ?_⟩
  intro flat h b hflat hh hb
  refine Or.inl ⟨"mdQaccum", rfl, paramInt L 976 .w64, .float .fp32, hbase, rfl, _, hdims, ?_, ?_⟩
  · exact List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]
    ring

private theorem mLSE_buffer_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[10]? = some view) :
    view.hasBuffer binding params L = true ∧
    ∀ (idx0 h b : ℕ), idx0 < ((preSq L + 79) / 80) * 80 → h < sz.Hk → b < sz.B →
      view.BufferCell params binding L
        (paramInt L 896 .w64 + ((idx0 : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 920 .w64) +
          (b : ℤ) * signedBits .w64 (paramInt L 928 .w64)) * 4) .w32 := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hnb_lt := F.hnb_bound; have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt
  have hdims : bufferDims binding params L "mLSE" =
      some [(((((preSq L + 79) / 80) * 80 : ℕ) : ℤ), 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 920 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 928 .w64))] := by
    unfold bufferDims
    have hrank := rank3_of_binding (name := "mLSE")
      (by rw [show "mLSE" ++ ".shape[0]" = "mLSE.shape[0]" from rfl, h_mLSE_sh0_val]; rfl)
      (by rw [show "mLSE" ++ ".shape[1]" = "mLSE.shape[1]" from rfl, h_mLSE_sh1_val]; rfl)
      (by rw [show "mLSE" ++ ".shape[2]" = "mLSE.shape[2]" from rfl, h_mLSE_sh2_val]; rfl)
      (by rw [show "mLSE" ++ ".shape[3]" = "mLSE.shape[3]" from rfl, h_mLSE_sh3_none]; rfl)
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mLSE.shape[0]" = some (.int ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_sh0_val, F.hint_904]
      rw [signedBits_w32_of_lt (by omega)]
    have hs1 : srcVar binding params L "mLSE.shape[1]" = some (.int (sz.Hk : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_sh1_val, F.hint_908]
      rw [signedBits_w32_of_lt (by exact_mod_cast hHk_lt)]
    have hs2 : srcVar binding params L "mLSE.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_sh2_val, F.hint_912]
      rw [signedBits_w32_of_lt (by exact_mod_cast hB_lt)]
    have ht0 : srcVar binding params L "mLSE.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_st0_val]
    have ht1 : srcVar binding params L "mLSE.stride[1]" = some (.int (signedBits .w64 (paramInt L 920 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_st1_val, F.hint_920]
    have ht2 : srcVar binding params L "mLSE.stride[2]" = some (.int (signedBits .w64 (paramInt L 928 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, h_mLSE_st2_val, F.hint_928]
    have hs0' : srcVar binding params L ("mLSE.shape[" ++ Nat.repr 0 ++ "]") = _ := hs0
    have hs1' : srcVar binding params L ("mLSE.shape[" ++ Nat.repr 1 ++ "]") = _ := hs1
    have hs2' : srcVar binding params L ("mLSE.shape[" ++ Nat.repr 2 ++ "]") = _ := hs2
    have ht0' : srcVar binding params L ("mLSE.stride[" ++ Nat.repr 0 ++ "]") = _ := ht0
    have ht1' : srcVar binding params L ("mLSE.stride[" ++ Nat.repr 1 ++ "]") = _ := ht1
    have ht2' : srcVar binding params L ("mLSE.stride[" ++ Nat.repr 2 ++ "]") = _ := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mLSE" = some (.pointer (paramInt L 896 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name, F.hint_896]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, hdims, h_mLSE_sh0_val], ?_⟩
  intro idx0 h b hidx0 hh hb
  refine Or.inl ⟨"mLSE", rfl, paramInt L 896 .w64, .float .fp32, hbase, rfl, _, hdims,
    [(idx0 : ℤ), (h : ℤ), (b : ℤ)], ?_, ?_⟩
  · exact List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]
    ring

private theorem mdPsum_buffer_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[11]? = some view) :
    view.hasBuffer binding params L = true ∧
    ∀ (idx0 h b : ℕ), idx0 < ((preSq L + 79) / 80) * 80 → h < sz.Hk → b < sz.B →
      view.BufferCell params binding L
        (paramInt L 936 .w64 + ((idx0 : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 960 .w64) +
          (b : ℤ) * signedBits .w64 (paramInt L 968 .w64)) * 4) .w32 := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  have hnb_lt := F.hnb_bound; have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt
  have hdims : bufferDims binding params L "mdPsum" =
      some [(((((preSq L + 79) / 80) * 80 : ℕ) : ℤ), 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 960 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 968 .w64))] := by
    unfold bufferDims
    have hrank := rank3_of_binding (name := "mdPsum")
      (by rw [show "mdPsum" ++ ".shape[0]" = "mdPsum.shape[0]" from rfl, h_mdP_sh0_val]; rfl)
      (by rw [show "mdPsum" ++ ".shape[1]" = "mdPsum.shape[1]" from rfl, h_mdP_sh1_val]; rfl)
      (by rw [show "mdPsum" ++ ".shape[2]" = "mdPsum.shape[2]" from rfl, h_mdP_sh2_val]; rfl)
      (by rw [show "mdPsum" ++ ".shape[3]" = "mdPsum.shape[3]" from rfl, h_mdP_sh3_none]; rfl)
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mdPsum.shape[0]" = some (.int ((((preSq L + 79) / 80) * 80 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_sh0_val, F.hint_944]
      rw [signedBits_w32_of_lt (by omega)]
    have hs1 : srcVar binding params L "mdPsum.shape[1]" = some (.int (sz.Hk : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_sh1_val, F.hint_948]
      rw [signedBits_w32_of_lt (by exact_mod_cast hHk_lt)]
    have hs2 : srcVar binding params L "mdPsum.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_sh2_val, F.hint_952]
      rw [signedBits_w32_of_lt (by exact_mod_cast hB_lt)]
    have ht0 : srcVar binding params L "mdPsum.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_st0_val]
    have ht1 : srcVar binding params L "mdPsum.stride[1]" = some (.int (signedBits .w64 (paramInt L 960 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_st1_val, F.hint_960]
    have ht2 : srcVar binding params L "mdPsum.stride[2]" = some (.int (signedBits .w64 (paramInt L 968 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, h_mdP_st2_val, F.hint_968]
    have hs0' : srcVar binding params L ("mdPsum.shape[" ++ Nat.repr 0 ++ "]") = _ := hs0
    have hs1' : srcVar binding params L ("mdPsum.shape[" ++ Nat.repr 1 ++ "]") = _ := hs1
    have hs2' : srcVar binding params L ("mdPsum.shape[" ++ Nat.repr 2 ++ "]") = _ := hs2
    have ht0' : srcVar binding params L ("mdPsum.stride[" ++ Nat.repr 0 ++ "]") = _ := ht0
    have ht1' : srcVar binding params L ("mdPsum.stride[" ++ Nat.repr 1 ++ "]") = _ := ht1
    have ht2' : srcVar binding params L ("mdPsum.stride[" ++ Nat.repr 2 ++ "]") = _ := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mdPsum" = some (.pointer (paramInt L 936 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name, F.hint_936]
  refine ⟨by simp [TensorLayout.hasBuffer, TensorLayout.withBuffer, hdims, h_mdP_sh0_val], ?_⟩
  intro idx0 h b hidx0 hh hb
  refine Or.inl ⟨"mdPsum", rfl, paramInt L 936 .w64, .float .fp32, hbase, rfl, _, hdims,
    [(idx0 : ℤ), (h : ℤ), (b : ℤ)], ?_, ?_⟩
  · exact List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]
    ring

private theorem mod64_signed_linear (base flat h b st1 st2 : ℤ) :
    (base + (flat + h * st1 + b * st2) * 4) % 2 ^ 64 =
      (base + (flat + h * signedBits .w64 st1 + b * signedBits .w64 st2) * 4) % 2 ^ 64 := by
  have hmod_s : ∀ z : ℤ, signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := fun z => by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z
  have hm : ∀ a x : ℤ, (a * signedBits .w64 x) % 2 ^ 64 = (a * x) % 2 ^ 64 := fun a x => by
    rw [Int.mul_emod, hmod_s, ← Int.mul_emod]
  have hsum : (flat + h * signedBits .w64 st1 + b * signedBits .w64 st2) % 2 ^ 64 =
      (flat + h * st1 + b * st2) % 2 ^ 64 := by
    conv_lhs =>
      rw [Int.add_emod (flat + _) (b * _), Int.add_emod flat (h * _), hm, hm,
          ← Int.add_emod flat (h * _), ← Int.add_emod (flat + _) (b * _)]
  rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]

private theorem eval_t12_and_t13 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter box : Nat}
    (hcy : cid.y < sz.Hk) (hcz : cid.z < sz.B) (hiter : iter < (preSq L + 79) / 80) :
    let env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box
    evalInt env M₀ t12 = some ((paramInt L 976 .w64 +
      (((iter * 10240 : ℕ) : ℤ) + (cid.y : ℤ) * paramInt L 1000 .w64 +
        (cid.z : ℤ) * paramInt L 1008 .w64) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t13 = some (((box : ℤ) * 4) % 2 ^ 64) := by
  intro env
  have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt; have hnb_b := F.hnb_bound
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_box_ctaidY
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_box_ctaidZ
  have hit_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := evalInt_box_iter0 rfl
  have hbx_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := evalInt_box_boxElem
  have hp976 : evalInt env M₀ (.var (.param 976 .w64)) = some (paramInt L 976 .w64) := evalInt_box_param F.hload_976
  have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := evalInt_box_param F.hload_1000
  have hp1008 : evalInt env M₀ (.var (.param 1008 .w64)) = some (paramInt L 1008 .w64) := evalInt_box_param F.hload_1008
  have ht10 : evalInt env M₀ t10 = some (cid.y : ℤ) := by
    dsimp only [t10]; exact evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)
  have ht11 : evalInt env M₀ t11 = some (cid.z : ℤ) := by
    dsimp only [t11]; exact evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)
  have hmul1008 := evalInt_mulLo64 (bas := .s) hp1008 ht11
  have hmad := evalInt_madLo64 (bas := .s) hp1000 ht10 hmul1008
  have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 1000 .w64)) t10
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 1008 .w64)) t11))
      (.const 2)) =
      some (((paramInt L 1000 .w64 * (cid.y : ℤ) +
        (paramInt L 1008 .w64 * (cid.z : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64) :=
    evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad
  have hadd1 := evalInt_add64 (bas := .s) hp976 hshl
  have hmul32 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 10240)) =
      some ((iter * 10240 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 hit_e (evalInt_const _ _ _), Option.some.injEq]
    have hlt : iter * 10240 < 2 ^ 31 := by
      have : (iter + 1) * 10240 ≤ ((preSq L + 79) / 80) * 10240 := Nat.mul_le_mul_right 10240 hiter
      omega
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hmw : evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 10240)) (.const 4)) =
      some (((iter * 10240 : ℕ) : ℤ) * 4) := by
    have hlt : iter * 10240 < 2 ^ 31 := by
      have : (iter + 1) * 10240 ≤ ((preSq L + 79) / 80) * 10240 := Nat.mul_le_mul_right 10240 hiter
      omega
    exact evalInt_mulWide_u32 hmul32 (evalInt_const _ _ _) (by omega) (by omega) (by decide) (by decide)
  constructor
  · dsimp only [t12]
    rw [evalInt_add64 hadd1 hmw, Option.some.injEq]
    have hstep1 : ((paramInt L 1000 .w64 * (cid.y : ℤ) +
        (paramInt L 1008 .w64 * (cid.z : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
        (((cid.y : ℤ) * paramInt L 1000 .w64 + (cid.z : ℤ) * paramInt L 1008 .w64) * 4) % 2 ^ 64 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [Int.mul_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
      congr 1; ring
    have hmod : ∀ a b c : ℤ, ((a + b % 2 ^ 64) % 2 ^ 64 + c) % 2 ^ 64 = (a + b + c) % 2 ^ 64 :=
      fun a b c => by simp only [Int.add_emod, Int.emod_emod]
    rw [hstep1, hmod]; congr 1; ring
  · dsimp only [t13]; exact evalInt_mulLo64 hbx_e (evalInt_const _ _ _)

private theorem eval_t96_t97 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter box : Nat}
    (hcy : cid.y < sz.Hk) (hcz : cid.z < sz.B) :
    let env := cutIterBoxEnv cuts L cid t l? iter (some 80) box
    evalInt env M₀ t96 = some ((((cid.y : ℤ) * paramInt L 920 .w64 + (cid.z : ℤ) * paramInt L 928 .w64) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t97 = some ((((cid.y : ℤ) * paramInt L 960 .w64 + (cid.z : ℤ) * paramInt L 968 .w64) * 4) % 2 ^ 64) := by
  intro env
  have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt
  have ht10 : evalInt env M₀ t10 = some (cid.y : ℤ) := by
    dsimp only [t10]; exact evalInt_cvt_u32_u64 evalInt_box_ctaidY (by omega) (by omega)
  have ht11 : evalInt env M₀ t11 = some (cid.z : ℤ) := by
    dsimp only [t11]; exact evalInt_cvt_u32_u64 evalInt_box_ctaidZ (by omega) (by omega)
  have haux : ∀ (s1 s2 : ℤ),
      ((s2 * (cid.z : ℤ) + (s1 * (cid.y : ℤ)) % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
      (((cid.y : ℤ) * s1 + (cid.z : ℤ) * s2) * 4) % 2 ^ 64 := fun s1 s2 => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [Int.mul_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod]
    congr 1; ring
  constructor
  · dsimp only [t96]
    have hp920 := evalInt_box_param (cuts := cuts) (cid := cid) (t := t) (l? := l?)
      (iter := iter) (be := some 80) (box := box) (M := M₀) F.hload_920
    have hp928 := evalInt_box_param (cuts := cuts) (cid := cid) (t := t) (l? := l?)
      (iter := iter) (be := some 80) (box := box) (M := M₀) F.hload_928
    have hm := evalInt_mulLo64 (bas := .s) hp920 ht10
    have hmad := evalInt_madLo64 (bas := .s) hp928 ht11 hm
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shl64 (by decide) hmad, Option.some.injEq]
    exact haux _ _
  · dsimp only [t97]
    have hp960 := evalInt_box_param (cuts := cuts) (cid := cid) (t := t) (l? := l?)
      (iter := iter) (be := some 80) (box := box) (M := M₀) F.hload_960
    have hp968 := evalInt_box_param (cuts := cuts) (cid := cid) (t := t) (l? := l?)
      (iter := iter) (be := some 80) (box := box) (M := M₀) F.hload_968
    have hm := evalInt_mulLo64 (bas := .s) hp960 ht10
    have hmad := evalInt_madLo64 (bas := .s) hp968 ht11 hm
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shl64 (by decide) hmad, Option.some.injEq]
    exact haux _ _

/-! ### 4c. Unified 4D TMA Coordinate, Guard, & Address Helpers -/

private theorem eval_tma_stride_mul {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter : Nat} {be : Option Nat} {box : Nat}
    (k : Nat) {off s : Nat} {m : TensorMap} {a : SymTerm} {x : ℤ}
    (hm : L.tmaps off = some m) (hs : m.strides[k - 1]? = some s)
    (hs16 : s % 16 = 0) (hs_lt : s < 2 ^ 40)
    (ha : evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M₀ a = some x) :
    evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) a
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
          (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off k)) (.const 2))
          (.const 2))) = some ((x * (s : ℤ)) % 2 ^ 64) := by
  have hst := evalInt_box_tmapStride (cuts := cuts) (cid := cid) (t := t) (l? := l?)
    (iter := iter) (be := be) (box := box) (M := M₀) hm hs
  have hdiv : evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M₀
      (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off k)) (.const 2)) = some ((s / 2 : ℕ) : ℤ) := by
    rw [evalInt_div_u64 hst (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have hmul2 : evalInt (cutIterBoxEnv cuts L cid t l? iter be box) M₀
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
        (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off k)) (.const 2))
        (.const 2)) = some (s : ℤ) := by
    rw [evalInt_mulLo64 hdiv (evalInt_const _ _ _), Option.some.injEq]
    have : ((s / 2 : ℕ) : ℤ) * 2 = (s : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  exact evalInt_mulLo64 ha hmul2

private theorem eval_tma_addr4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tb a0 a1 a2 a3 : SymTerm} {base c0 c1 c2 c3 s0 s1 s2 : ℤ}
    (hb : evalInt env M₀ tb = some base)
    (h0 : evalInt env M₀ a0 = some ((c0 * 2) % 2 ^ 64))
    (h1 : evalInt env M₀ a1 = some ((c1 * s0) % 2 ^ 64))
    (h2 : evalInt env M₀ a2 = some ((c2 * s1) % 2 ^ 64))
    (h3 : evalInt env M₀ a3 = some ((c3 * s2) % 2 ^ 64)) :
    evalInt env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.u, .w64⟩)
            (.app2 (.ibin .add ⟨.u, .w64⟩) tb a0) a1) a2) a3) =
      some ((base + c0 * 2 + c1 * s0 + c2 * s1 + c3 * s2) % 2 ^ 64) := by
  have s1' := evalInt_add64 (bas := .u) hb h0
  have s2' := evalInt_add64 (bas := .u) s1' h1
  have s3' := evalInt_add64 (bas := .u) s2' h2
  have s4' := evalInt_add64 (bas := .u) s3' h3
  rw [s4', Option.some.injEq]
  simp only [Int.add_emod, Int.emod_emod]

private theorem tma_dim_bound_of_guard {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c dm : SymTerm} {vc d : ℕ}
    (hc : evalInt env M₀ c = some (vc : ℤ))
    (hd : evalInt env M₀ dm = some (d : ℤ))
    (hgd : HoldsIn env M₀ (.app2 (.pbin .and)
      (.app2 (.setp .ge ⟨.s, .w32⟩) c (.const 0))
      (.app2 (.setp .lt ⟨.u, .w32⟩) c dm))) :
    vc < d := by
  have ⟨_, hlt⟩ := holdsIn_pbin_and_elim hgd
  have hev := evalInt_setp_u (c := .lt) (w := .w32) hc hd
  rw [holdsIn_iff_evalInt hev] at hlt
  simp only [Cmp.eval, decide_eq_true_eq] at hlt
  split_ifs at hlt with h
  · exact_mod_cast h
  · omega

private theorem holdsIn_tma_dim_guard {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c dm : SymTerm} {vc d : ℕ} (hvc_lt : vc < 2 ^ 31) (hlt : vc < d)
    (hc : evalInt env M₀ c = some (vc : ℤ))
    (hd : evalInt env M₀ dm = some (d : ℤ)) :
    HoldsIn env M₀ (.app2 (.pbin .and)
      (.app2 (.setp .ge ⟨.s, .w32⟩) c (.const 0))
      (.app2 (.setp .lt ⟨.u, .w32⟩) c dm)) := by
  have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) c (.const 0)) = some 1 := by
    rw [evalInt_setp_s hc (evalInt_const _ _ _), toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by decide)]
    simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
  have hlt' : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) c dm) = some 1 := by
    rw [evalInt_setp_u hc hd]
    simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
  exact (holdsIn_pbin_and_iff hge hlt').mpr ⟨rfl, rfl⟩

private theorem eval_tma_box8192_coords {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t box sk Hk B : Nat}
    (hsk_lt : sk < 2 ^ 31) (hHk_lt : Hk < 2 ^ 31) (hB_lt : B < 2 ^ 31)
    (hcx : cid.x < (sk + 127) / 128) (hcy : cid.y < Hk) (hcz : cid.z < B) (hbox : box < 8192) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let j : ℕ := cid.x * 128 + box / 64
    j < 2 ^ 31 ∧
    evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t72 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t41 = some (j : ℤ) ∧
    evalInt env M₀ t45 = some (cid.y : ℤ) ∧
    evalInt env M₀ t48 = some (cid.z : ℤ) ∧
    evalInt env M₀ t52 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t53 = some ((((box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) ∧
    evalInt env M₀ t54 = some (j : ℤ) ∧
    evalInt env M₀ t56 = some (cid.y : ℤ) ∧
    evalInt env M₀ t58 = some (cid.z : ℤ) ∧
    evalInt env M₀ t75 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t76 = some ((((64 + box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) ∧
    evalInt env M₀ t112 = some (cid.z : ℤ) ∧
    evalInt env M₀ t113 = some (j : ℤ) ∧
    evalInt env M₀ t114 = some (cid.y : ℤ) ∧
    evalInt env M₀ t115 = some ((64 + box % 64 : ℕ) : ℤ) := by
  intro env j
  have hcx_le : cid.x ≤ 2 ^ 24 - 1 := by omega
  have hj_lt : j < 2 ^ 31 := by dsimp [j]; omega
  have hbx : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := evalInt_box_boxElem
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_box_ctaidX
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_box_ctaidY
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_box_ctaidZ
  have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t37]; rw [evalInt_rem_u32 hbx (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht72 : evalInt env M₀ t72 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t72]; rw [evalInt_add32 (evalInt_const _ _ _) ht37, Option.some.injEq]; omega
  have ht39 : evalInt env M₀ t39 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t39]; rw [evalInt_div_u32 hbx (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht40 : evalInt env M₀ t40 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t40]; rw [evalInt_rem_u32 ht39 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht41 : evalInt env M₀ t41 = some (j : ℤ) := by
    dsimp only [t41]
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) =
        some ((cid.x * 128 : ℕ) : ℤ) := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e, Option.some.injEq]
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [evalInt_add32 hshl ht40, Option.some.injEq]; dsimp [j]; push_cast
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht44 : evalInt env M₀ t44 = some 0 := by
    dsimp only [t44]; rw [evalInt_div_u32 ht39 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht45 : evalInt env M₀ t45 = some (cid.y : ℤ) := by
    dsimp only [t45]
    have hr1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t44 (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 ht44 (by decide) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcy_e hr1, Option.some.injEq]; omega
  have ht48 : evalInt env M₀ t48 = some (cid.z : ℤ) := by
    dsimp only [t48]
    have hd1 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) t44 (.const 1)) = some 0 := by
      rw [evalInt_div_u32 ht44 (by decide) (by decide) (by decide)]; rfl
    have hr1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩)
        (.app2 (.ibin .div ⟨.u, .w32⟩) t44 (.const 1)) (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 hd1 (by decide) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcz_e hr1, Option.some.injEq]; omega
  have ht52 : evalInt env M₀ t52 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t52]; exact evalInt_cvt_s32_u64_of_lt ht37 (by omega) (by omega)
  have ht53 : evalInt env M₀ t53 = some ((((box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) := by
    dsimp only [t53]; exact evalInt_mulLo64 ht52 (evalInt_const _ _ _)
  have ht54 : evalInt env M₀ t54 = some (j : ℤ) := by
    dsimp only [t54]; exact evalInt_cvt_s32_u64_of_lt ht41 (by omega) (by omega)
  have ht56 : evalInt env M₀ t56 = some (cid.y : ℤ) := by
    dsimp only [t56]; exact evalInt_cvt_s32_u64_of_lt ht45 (by omega) (by omega)
  have ht58 : evalInt env M₀ t58 = some (cid.z : ℤ) := by
    dsimp only [t58]; exact evalInt_cvt_s32_u64_of_lt ht48 (by omega) (by omega)
  have ht75 : evalInt env M₀ t75 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t75]; exact evalInt_cvt_s32_u64_of_lt ht72 (by omega) (by omega)
  have ht76 : evalInt env M₀ t76 = some ((((64 + box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) := by
    dsimp only [t76]; exact evalInt_mulLo64 ht75 (evalInt_const _ _ _)
  have ht112 : evalInt env M₀ t112 = some (cid.z : ℤ) := by
    dsimp only [t112]; exact evalInt_cvt_s32_u64_of_lt hcz_e (by omega) (by omega)
  have ht114 : evalInt env M₀ t114 = some (cid.y : ℤ) := by
    dsimp only [t114]; exact evalInt_cvt_s32_u64_of_lt hcy_e (by omega) (by omega)
  have ht113 : evalInt env M₀ t113 = some (j : ℤ) := by
    dsimp only [t113]
    have h40_64 := evalInt_cvt_s32_u64_of_lt ht40 (by omega) (by omega)
    have hcx_64 := evalInt_cvt_s32_u64_of_lt hcx_e (by omega) (by omega)
    have hmul := evalInt_mulLo64 (bas := .s) hcx_64 (evalInt_const _ _ 128)
    rw [evalInt_add64 h40_64 hmul, Option.some.injEq]
    have hm : (cid.x : ℤ) * 128 % 2 ^ 64 = ((cid.x * 128 : ℕ) : ℤ) := by
      push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm]; dsimp [j]; push_cast; omega
  have ht115 : evalInt env M₀ t115 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t115]; rw [evalInt_add64 (evalInt_const _ _ _) ht52, Option.some.injEq]; omega
  exact ⟨hj_lt, ht37, ht72, ht41, ht45, ht48, ht52, ht53, ht54, ht56, ht58, ht75, ht76, ht112, ht113, ht114, ht115⟩

private theorem eval_tma_box5120_coords {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t : Nat} {l? : Option LoopSummary} {iter box Hk B : Nat}
    (hHk_lt : Hk < 2 ^ 31) (hB_lt : B < 2 ^ 31)
    (hcy : cid.y < Hk) (hcz : cid.z < B) (hbox : box < 5120) :
    let env := cutIterBoxEnv cuts L cid t l? iter (some 5120) box
    evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t72 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t117 = some ((box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t121 = some (cid.y : ℤ) ∧
    evalInt env M₀ t124 = some (cid.z : ℤ) ∧
    evalInt env M₀ t52 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t53 = some ((((box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) ∧
    evalInt env M₀ t75 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t76 = some ((((64 + box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) ∧
    evalInt env M₀ t112 = some (cid.z : ℤ) ∧
    evalInt env M₀ t114 = some (cid.y : ℤ) ∧
    evalInt env M₀ t115 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t128 = some ((box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t131 = some (cid.y : ℤ) ∧
    evalInt env M₀ t133 = some (cid.z : ℤ) := by
  intro env
  have hbx : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := evalInt_box_boxElem
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_box_ctaidY
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_box_ctaidZ
  have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t37]; rw [evalInt_rem_u32 hbx (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht72 : evalInt env M₀ t72 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t72]; rw [evalInt_add32 (evalInt_const _ _ _) ht37, Option.some.injEq]; omega
  have ht39 : evalInt env M₀ t39 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t39]; rw [evalInt_div_u32 hbx (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht117 : evalInt env M₀ t117 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t117]; rw [evalInt_rem_u32 ht39 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht120 : evalInt env M₀ t120 = some 0 := by
    dsimp only [t120]; rw [evalInt_div_u32 ht39 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht121 : evalInt env M₀ t121 = some (cid.y : ℤ) := by
    dsimp only [t121]
    have hr1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t120 (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 ht120 (by decide) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcy_e hr1, Option.some.injEq]; omega
  have ht124 : evalInt env M₀ t124 = some (cid.z : ℤ) := by
    dsimp only [t124]
    have hd1 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) t120 (.const 1)) = some 0 := by
      rw [evalInt_div_u32 ht120 (by decide) (by decide) (by decide)]; rfl
    have hr1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩)
        (.app2 (.ibin .div ⟨.u, .w32⟩) t120 (.const 1)) (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 hd1 (by decide) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcz_e hr1, Option.some.injEq]; omega
  have ht52 : evalInt env M₀ t52 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t52]; exact evalInt_cvt_s32_u64_of_lt ht37 (by omega) (by omega)
  have ht53 : evalInt env M₀ t53 = some ((((box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) := by
    dsimp only [t53]; exact evalInt_mulLo64 ht52 (evalInt_const _ _ _)
  have ht75 : evalInt env M₀ t75 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t75]; exact evalInt_cvt_s32_u64_of_lt ht72 (by omega) (by omega)
  have ht76 : evalInt env M₀ t76 = some ((((64 + box % 64 : ℕ) : ℤ) * 2) % 2 ^ 64) := by
    dsimp only [t76]; exact evalInt_mulLo64 ht75 (evalInt_const _ _ _)
  have ht112 : evalInt env M₀ t112 = some (cid.z : ℤ) := by
    dsimp only [t112]; exact evalInt_cvt_s32_u64_of_lt hcz_e (by omega) (by omega)
  have ht114 : evalInt env M₀ t114 = some (cid.y : ℤ) := by
    dsimp only [t114]; exact evalInt_cvt_s32_u64_of_lt hcy_e (by omega) (by omega)
  have ht115 : evalInt env M₀ t115 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t115]; rw [evalInt_add64 (evalInt_const _ _ _) ht52, Option.some.injEq]; omega
  have ht128 : evalInt env M₀ t128 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t128]; exact evalInt_cvt_s32_u64_of_lt ht117 (by omega) (by omega)
  have ht131 : evalInt env M₀ t131 = some (cid.y : ℤ) := by
    dsimp only [t131]; exact evalInt_cvt_s32_u64_of_lt ht121 (by omega) (by omega)
  have ht133 : evalInt env M₀ t133 = some (cid.z : ℤ) := by
    dsimp only [t133]; exact evalInt_cvt_s32_u64_of_lt ht124 (by omega) (by omega)
  exact ⟨ht37, ht72, ht117, ht121, ht124, ht52, ht53, ht75, ht76, ht112, ht114, ht115, ht128, ht131, ht133⟩

private theorem eval_tma_loop1_row {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t iter box nb : Nat}
    (hnb_b : nb * 10240 < 2 ^ 31) (hiter : iter < nb - 1) (hbox : box < 5120) :
    let env := cutIterBoxEnv cuts L cid t (some loop1) iter (some 5120) box
    let r : ℕ := 80 + iter * 80 + box / 64
    r < 2 ^ 31 ∧
    evalInt env M₀ t154 = some (r : ℤ) ∧
    evalInt env M₀ t157 = some (r : ℤ) ∧
    evalInt env M₀ t159 = some (r : ℤ) := by
  intro env r
  have hr_lt : r < 2 ^ 31 := by dsimp [r]; omega
  have hbx : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := evalInt_box_boxElem
  have hit_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := evalInt_box_iter0 rfl
  have ht39 : evalInt env M₀ t39 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t39]; rw [evalInt_div_u32 hbx (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht117 : evalInt env M₀ t117 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t117]; rw [evalInt_rem_u32 ht39 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht128 : evalInt env M₀ t128 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t128]; exact evalInt_cvt_s32_u64_of_lt ht117 (by omega) (by omega)
  have ht154 : evalInt env M₀ t154 = some (r : ℤ) := by
    dsimp only [t154]
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 80)) =
        some ((iter * 80 : ℕ) : ℤ) := by
      rw [evalInt_mulLo32 hit_e (evalInt_const _ _ _), Option.some.injEq]; push_cast
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 80)) (.const 80)) =
        some ((iter * 80 + 80 : ℕ) : ℤ) := by
      rw [evalInt_add32 hmul (evalInt_const _ _ _), Option.some.injEq]; push_cast
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [evalInt_add32 hadd1 ht117, Option.some.injEq]
    have hsum : ((iter * 80 + 80 : ℕ) : ℤ) + ((box / 64 : ℕ) : ℤ) = (r : ℤ) := by
      dsimp [r]; push_cast; ring
    rw [hsum, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht157 : evalInt env M₀ t157 = some (r : ℤ) := by
    dsimp only [t157]; exact evalInt_cvt_s32_u64_of_lt ht154 (by omega) (by omega)
  have ht159 : evalInt env M₀ t159 = some (r : ℤ) := by
    dsimp only [t159]
    have hit64 := evalInt_cvt_s32_u64_of_lt hit_e (by omega) (by omega)
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 80)) =
        some ((iter * 80 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hit64 (evalInt_const _ _ _), Option.some.injEq]; push_cast
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 80)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 80))) =
        some ((80 + iter * 80 : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const _ _ _) hmul, Option.some.injEq]; push_cast
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [evalInt_add64 hadd1 ht128, Option.some.injEq]; dsimp [r]; push_cast
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨hr_lt, ht154, ht157, ht159⟩

/-! ## 5. `BoxWritesLand` (under `CudaLaunchFits`) -/

private theorem mdQaccum_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[0]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb eh ei ed : ℕ}
    (he : e.toInts = [(eb : ℤ), (eh : ℤ), (ei : ℤ), (ed : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer (paramInt L 976 .w64 +
        ((mdQaccumTileFlat ei ed : ℤ) +
          (eh : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
          (eb : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) (.float .fp32)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', eh', ei', ed', ⟨⟩⟩
  change [(eb'.val : ℤ), (eh'.val : ℤ), (ei'.val : ℤ), (ed'.val : ℤ)] =
    [(eb : ℤ), (eh : ℤ), (ei : ℤ), (ed : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, heh, hei, hed⟩ := he
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name,
    h_mdQa_st1_str, h_mdQa_st2_str, h_mdQa_st1_val, h_mdQa_st2_val,
    F.hint_976, F.hint_1000, F.hint_1008]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, heh, hei, hed]
  unfold mdQaccumTileFlat
  simp only [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg ei),
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg ed),
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg ei),
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg ed),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (ei : ℤ) (by decide : (80 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (ed : ℤ) (by decide : (64 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg (ed : ℤ) (by decide : (16 : ℤ) ≠ 0)),
      Int.tmod_eq_emod_of_nonneg (Int.emod_nonneg (ei : ℤ) (by decide : (80 : ℤ) ≠ 0)),
      Int.tdiv_eq_ediv_of_nonneg (Int.emod_nonneg ((ei : ℤ) % 80) (by decide : (8 : ℤ) ≠ 0))]
  push_cast; ring

private theorem mdQaccum_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hg : InGrid L summary.ntid cid t)
    (off : ℕ) (hoff : off = 0 ∨ off = 5120)
    (v addr : SymTerm)
    (hv_eq : ∀ iter box, box < 5120 →
      evalInt (cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box) M₀ v = some ((off + box : ℕ) : ℤ))
    (haddr_eq : ∀ iter box, iter < (preSq L + 79) / 80 → box < 5120 →
      evalInt (cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box) M₀ addr =
        some ((paramInt L 976 .w64 +
          (((iter * 10240 + (off + box) : ℕ) : ℤ) +
            (cid.y : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
            (cid.z : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64)) :
    LoopSummary.TripsCounted (some loop0) (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ iter, LoopSummary.InIteration (some loop0) (cutThreadEnv cuts L cid t) M₀ iter →
      ∀ box, InBox (some 5120) box →
        HoldsIn (cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box) M₀ t9 →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
          ∃ view, layout.outputs[0]? = some view ∧
          ∃ (f_layout : Spec.Shape.Tensor Spec.Layout.Expr view.shape), view.f_layout = some f_layout ∧
          ∃ idx, ({ view := 0, indices := [.var (.sreg .ctaidZ), .var (.sreg .ctaidY),
              mdQaccumRowTerm v, mdQaccumColTerm v] } : ViewElem).indicesAt
              (cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box) M₀ = some idx ∧
          ∃ start, evalInt (cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box) M₀ addr = some start ∧
            0 < 1 ∧ (widthOfBytes 4).isSome ∧
            ((∀ k : ℕ, k < 1 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
              ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
                target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0)) ∨
            (view.hasBuffer binding params L ∧ ∀ k : ℕ, k < 1 → ¬ view.shape.InShape (bumpLast idx k) ∧
              ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
                start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0) ∧
                ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
                  layout.outputs[k']? = some o →
                  ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
                    p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  have hloops := eval_nb_and_loops (env := cutThreadEnv cuts L cid t) (M₀ := M₀)
    F.hsq_pos F.hsq_lt F.hnb_bound (evalInt_thread_param F.hload_0)
  refine ⟨fun _ => hloops.2.2.2.2.1, fun iter hit box hbox _ layout hlay => ?_⟩
  obtain ⟨n, hn_eq, hiter_lt_n⟩ := hit
  dsimp only [loop0] at hn_eq
  rw [hloops.2.2.2.1, Option.some.injEq] at hn_eq; subst hn_eq
  have hiter_lt : iter < (preSq L + 79) / 80 := by exact_mod_cast hiter_lt_n
  have hnb_b := F.hnb_bound
  have hiter_20 : iter < 2 ^ 20 := by omega
  dsimp only [InBox] at hbox
  have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  set env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 5120) box
  set r0 : ℕ := off + box
  have hr0_lt : r0 < 10240 := by dsimp [r0]; rcases hoff with rfl | rfl <;> omega
  set flat : ℕ := iter * 10240 + r0
  have hflat_lt : flat < ((preSq L + 79) / 80) * 10240 := by
    have : (iter + 1) * 10240 ≤ ((preSq L + 79) / 80) * 10240 := Nat.mul_le_mul_right 10240 hiter_lt
    dsimp [flat]; omega
  set rowV : ℕ := mdQaccumRowOfFlat iter r0
  set colV : ℕ := mdQaccumColOfFlat r0
  have hcol_lt : colV < 128 := by dsimp [colV, mdQaccumColOfFlat]; omega
  have ⟨hrow_ev, hcol_ev⟩ := eval_mdQaccum_row_col (env := env) (M₀ := M₀)
    hiter_20 hr0_lt (evalInt_box_iter0 rfl) (hv_eq iter box hbox)
  set p : ℤ := paramInt L 976 .w64 +
    ((flat : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have ⟨hhasBuf, hBufAt⟩ := mdQaccum_buffer_facts F rfl (hv := rfl)
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (rowV : ℤ), (colV : ℤ)], ?_, p % 2 ^ 64,
    haddr_eq iter box hiter_lt hbox, by decide, by decide, ?_⟩
  · simp only [env, rowV, colV, ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
      evalInt_box_ctaidZ, evalInt_box_ctaidY, hrow_ev, hcol_ev, Option.bind_some, Option.pure_def,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  · by_cases hrow : rowV < preSq L
    · left
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [bumpLast, add_zero]
      refine ⟨?_, fun e he => ?_⟩
      · simp only [TensorLayout.withBuffer, TensorLayout.of, Spec.Shape.InShape]
        refine ⟨⟨by omega, by exact_mod_cast hcz⟩,
          ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩,
          ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hrow⟩,
          ⟨by omega, by rw [F.hD]; exact_mod_cast hcol_lt⟩, trivial⟩
      · have hcell := mdQaccum_eval_cell F (hlay := rfl) (hv := rfl) (hfl := rfl) e he
        refine ⟨p, .float .fp32, .w32, ?_, rfl, rfl, by simp, Or.inl trivial⟩
        dsimp only [rowV, colV, flat, p] at hcell ⊢
        simp only [Nat.add_zero] at hcell
        rw [hcell, mdQaccum_sm90_bijection iter r0 hr0_lt]
    · right
      refine ⟨hhasBuf, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [bumpLast, add_zero]
      have hBufAt_cur := hBufAt flat cid.y cid.z hflat_lt hcy hcz
      refine ⟨?_, p, .w32, ?_, rfl, by simp, Or.inl trivial, fun k' o ho e q wo hcell => ?_⟩
      · intro hin
        simp only [TensorLayout.withBuffer, TensorLayout.of, Spec.Shape.InShape] at hin
        have hlt := hin.2.2.1.2
        rw [F.hseq_q] at hlt
        exact hrow (by exact_mod_cast hlt)
      · rcases hBufAt_cur with ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, hfa, hp_eq⟩ | h2
        · exact Or.inl ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, _, hfa, hp_eq⟩
        · rcases h2 with ⟨base, target, n, hall, hpw, kc, _, hk0', hkn, hp_eq⟩
          exact Or.inr ⟨base, target, n, hall, hpw, kc, hk0', hkn, hp_eq⟩
      · have hob := F.hobuf _ rfl 0 _ rfl
        match k' with
        | 0 =>
          injection ho with ho_eq; subst ho_eq
          obtain ⟨fl', hfl', target', hev', hpw'⟩ := hcell
          rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
          have hcell' := mdQaccum_eval_cell F (hlay := rfl) (hv := rfl) (hfl := hfl') ⟨eb, eh, ei, ed, ⟨⟩⟩
            (eb := eb.val) (eh := eh.val) (ei := ei.val) (ed := ed.val) rfl
          have hev'' := hcell'.symm.trans hev'
          simp only [Option.some.injEq, SrcValue.pointer.injEq] at hev''
          obtain ⟨rfl, rfl⟩ := hev''
          have hwo : wo = .w32 := by
            change some Width.w32 = some wo at hpw'
            exact (Option.some.inj hpw').symm
          subst hwo
          have hei_lt_sq : ei.val < preSq L := lt_of_lt_of_eq ei.isLt (F.hseq_q eb)
          have hei_lt : ei.val < ((preSq L + 79) / 80) * 80 := by omega
          have hed_lt : ed.val < 128 := by rw [← F.hD]; exact ed.isLt
          have heh_lt : eh.val < sz.Hk := lt_of_lt_of_eq eh.isLt (by rw [F.hG]; omega)
          have ⟨hflat'_lt, hrow'_eq⟩ := mdQaccum_tileFlat_lt_and_row hei_lt hed_lt
          have hBufAt' := hBufAt (mdQaccumTileFlat ei.val ed.val) eh.val eb.val hflat'_lt heh_lt eb.isLt
          have hne : [(flat : ℤ), (cid.y : ℤ), (cid.z : ℤ)] ≠
              [(mdQaccumTileFlat ei.val ed.val : ℤ), (eh.val : ℤ), (eb.val : ℤ)] := by
            intro heq
            simp only [List.cons.injEq, Nat.cast_inj, and_true] at heq
            have hfeq : mdQaccumTileFlat ei.val ed.val = flat := heq.1.symm
            rw [hfeq] at hrow'_eq
            have hd : flat / 10240 = iter := by dsimp [flat]; omega
            have hm : flat % 10240 = r0 := by dsimp [flat]; omega
            rw [hd, hm] at hrow'_eq
            exact hrow (by dsimp only [rowV]; rw [hrow'_eq]; exact hei_lt_sq)
          exact hob.2 _ _ _ _ .w32 hBufAt_cur hBufAt' hne
        | 1 =>
          injection ho with ho_eq; subst ho_eq
          have hdisj := (hob.1 p .w32 (by
            rcases hBufAt_cur with ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, hfa, hp_eq⟩ | h2
            · exact Or.inl ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, _, hfa, hp_eq⟩
            · rcases h2 with ⟨base, target, n, hall, hpw, kc, _, hk0', hkn, hp_eq⟩
              exact Or.inr ⟨base, target, n, hall, hpw, kc, hk0', hkn, hp_eq⟩)).2.2
          exact (hdisj 1 _ rfl (by simp [TensorLayout.withBox, TensorLayout.withBuffer, TensorLayout.of])).1 e q wo hcell
        | 2 =>
          injection ho with ho_eq; subst ho_eq
          have hdisj := (hob.1 p .w32 (by
            rcases hBufAt_cur with ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, hfa, hp_eq⟩ | h2
            · exact Or.inl ⟨nm, hnm, base, target, hsv, hpw, dims, hdims, _, hfa, hp_eq⟩
            · rcases h2 with ⟨base, target, n, hall, hpw, kc, _, hk0', hkn, hp_eq⟩
              exact Or.inr ⟨base, target, n, hall, hpw, kc, hk0', hkn, hp_eq⟩)).2.2
          exact (hdisj 2 _ rfl (by simp [TensorLayout.withBox, TensorLayout.withBuffer, TensorLayout.of])).1 e q wo hcell
        | k' + 3 =>
          have hlen : k' + 3 < 3 := (List.getElem?_eq_some_iff.mp ho).1
          omega

private theorem mdK_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 640 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[1]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ej eg ed : ℕ}
    (he : e.toInts = [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ed : ℤ) * 2 + (ej : ℤ) * (s0 : ℤ) +
        (eg : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ej', eg', ed', ⟨⟩⟩
  change [(eb'.val : ℤ), (ej'.val : ℤ), (eg'.val : ℤ), (ed'.val : ℤ)] =
    [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hej, heg, hed⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p10Name,
    TensorLayout.withBox,
    h_mdK_st0_str, h_mdK_st1_str, h_mdK_st2_str, h_mdK_st3_str,
    h_mdK_st0_val, h_mdK_st1_val, h_mdK_st2_val, h_mdK_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hej, heg, hed]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ej : ℤ) * e0 + (eg : ℤ) * e1 + (eb : ℤ) * e2

private theorem mdV_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 768 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[2]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ej eg ee : ℕ}
    (he : e.toInts = [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ee : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ee : ℤ) * 2 + (ej : ℤ) * (s0 : ℤ) +
        (eg : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ej', eg', ee', ⟨⟩⟩
  change [(eb'.val : ℤ), (ej'.val : ℤ), (eg'.val : ℤ), (ee'.val : ℤ)] =
    [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ee : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hej, heg, hee⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p11Name,
    TensorLayout.withBox,
    h_mdV_st0_str, h_mdV_st1_str, h_mdV_st2_str, h_mdV_st3_str,
    h_mdV_st0_val, h_mdV_st1_val, h_mdV_st2_val, h_mdV_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hej, heg, hee]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ej : ℤ) * e0 + (eg : ℤ) * e1 + (eb : ℤ) * e2

private theorem tma_write_mdV_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box : Nat} (hg : InGrid L summary.ntid cid t)
    (hbox : box < 8192)
    (isHi : Bool)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ (if isHi then t74 else t51))
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let idxTerm : ViewElem := { view := 2, indices := [t58, t54, t56, if isHi then t75 else t52] }
    let addrTerm : SymTerm := if isHi then t77 else t60
    ∃ view, layout.outputs[2]? = some view ∧
    ∃ (f_layout : Spec.Shape.Tensor Spec.Layout.Expr view.shape), view.f_layout = some f_layout ∧
    ∃ idx, idxTerm.indicesAt env M₀ = some idx ∧
    ∃ start, evalInt env M₀ addrTerm = some start ∧
      0 < 1 ∧ (widthOfBytes 2).isSome ∧
      ∀ k : ℕ, k < 1 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0) := by
  intro env idxTerm addrTerm
  have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
  have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
    F.hmdV (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
  have ⟨_, _, _, ht41, _, _, ht52, ht53, ht54, ht56, ht58, ht75, ht76, _, _, _, _⟩ :=
    eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
      F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
  set j : ℕ := cid.x * 128 + box / 64
  set c0 : ℕ := if isHi then 64 + box % 64 else box % 64
  have hc0_lt : c0 < 128 := by dsimp [c0]; cases isHi <;> simp <;> omega
  have ht43_gd : HoldsIn env M₀ t43 := by
    cases isHi
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
  have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
    (evalInt_box_tmapDim hm (by rw [hdims]; rfl)) ht43_gd
  have ht55 : evalInt env M₀ t55 = some (((j : ℤ) * (s0 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
  have ht57 : evalInt env M₀ t57 = some (((cid.y : ℤ) * (s1 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
  have ht59 : evalInt env M₀ t59 = some (((cid.z : ℤ) * (s2 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
  set p : ℤ := (m.base : ℤ) + (c0 : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) + (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
  have haddr : evalInt env M₀ addrTerm = some (p % 2 ^ 64) := by
    cases isHi
    · exact eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 ht55 ht57 ht59
    · exact eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 ht55 ht57 ht59
  have hidx : idxTerm.indicesAt env M₀ = some [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), (c0 : ℤ)] := by
    cases isHi <;>
    · simp only [env, idxTerm, c0, Bool.false_eq_true, ↓reduceIte, ViewElem.indicesAt, List.mapM, List.mapM.loop,
        Option.bind_eq_bind, ht58, ht54, ht56, ht52, ht75, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, _, hidx, p % 2 ^ 64, haddr, by decide, by decide, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [bumpLast, add_zero]
  refine ⟨?_, fun e he => ?_⟩
  · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
    refine ⟨⟨by omega, by exact_mod_cast hcz⟩,
      ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
      ⟨by omega, by exact_mod_cast hcy⟩,
      ⟨by omega, by rw [F.hDv]; exact_mod_cast hc0_lt⟩, trivial⟩
  · exact ⟨p, .float .bf16, .w16,
      mdV_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl trivial⟩

private theorem tma_write_mdK_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box : Nat} (hg : InGrid L summary.ntid cid t)
    (hbox : box < 8192)
    (isHi : Bool)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ (if isHi then t91 else t86))
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let idxTerm : ViewElem := { view := 1, indices := [t58, t54, t56, if isHi then t75 else t52] }
    let addrTerm : SymTerm := if isHi then t92 else t90
    ∃ view, layout.outputs[1]? = some view ∧
    ∃ (f_layout : Spec.Shape.Tensor Spec.Layout.Expr view.shape), view.f_layout = some f_layout ∧
    ∃ idx, idxTerm.indicesAt env M₀ = some idx ∧
    ∃ start, evalInt env M₀ addrTerm = some start ∧
      0 < 1 ∧ (widthOfBytes 2).isSome ∧
      ∀ k : ℕ, k < 1 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0) := by
  intro env idxTerm addrTerm
  have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
  have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
    F.hmdK (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
  have ⟨_, _, _, ht41, _, _, ht52, ht53, ht54, ht56, ht58, ht75, ht76, _, _, _, _⟩ :=
    eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
      F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
  set j : ℕ := cid.x * 128 + box / 64
  set c0 : ℕ := if isHi then 64 + box % 64 else box % 64
  have hc0_lt : c0 < 128 := by dsimp [c0]; cases isHi <;> simp <;> omega
  have ht83_gd : HoldsIn env M₀ t83 := by
    cases isHi
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
  have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
    (evalInt_box_tmapDim hm (by rw [hdims]; rfl)) ht83_gd
  have ht87 : evalInt env M₀ t87 = some (((j : ℤ) * (s0 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
  have ht88 : evalInt env M₀ t88 = some (((cid.y : ℤ) * (s1 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
  have ht89 : evalInt env M₀ t89 = some (((cid.z : ℤ) * (s2 : ℤ)) % 2 ^ 64) :=
    eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
  set p : ℤ := (m.base : ℤ) + (c0 : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) + (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
  have haddr : evalInt env M₀ addrTerm = some (p % 2 ^ 64) := by
    cases isHi
    · exact eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 ht87 ht88 ht89
    · exact eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 ht87 ht88 ht89
  have hidx : idxTerm.indicesAt env M₀ = some [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), (c0 : ℤ)] := by
    cases isHi <;>
    · simp only [env, idxTerm, c0, Bool.false_eq_true, ↓reduceIte, ViewElem.indicesAt, List.mapM, List.mapM.loop,
        Option.bind_eq_bind, ht58, ht54, ht56, ht52, ht75, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, _, hidx, p % 2 ^ 64, haddr, by decide, by decide, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [bumpLast, add_zero]
  refine ⟨?_, fun e he => ?_⟩
  · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
    refine ⟨⟨by omega, by exact_mod_cast hcz⟩,
      ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
      ⟨by omega, by exact_mod_cast hcy⟩,
      ⟨by omega, by rw [F.hD]; exact_mod_cast hc0_lt⟩, trivial⟩
  · exact ⟨p, .float .bf16, .w16,
      mdK_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl trivial⟩

private theorem writes_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L) (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  have F := extract_pre_facts hC hT hSp hpre
  intro w hw cid t hg
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Write 0: mdQaccum (off = 0)
    refine mdQaccum_write_lands (s := s) (i := i) F hg 0 (Or.inl rfl) (.var .boxElem) _ (fun _ _ _ => by simp [evalInt_box_boxElem]) (fun iter box hiter hbox => ?_)
    have ⟨ht12, ht13⟩ := eval_t12_and_t13 (cuts := cuts) F (t := t) (box := box) hcy hcz hiter
    rw [evalInt_add64 ht12 ht13, Option.some.injEq, ← mod64_signed_linear]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  · -- Write 1: mdQaccum (off = 5120)
    refine mdQaccum_write_lands (s := s) (i := i) F hg 5120 (Or.inr rfl) t33 _
      (fun iter box hbox => by
        dsimp only [t33]; rw [evalInt_add64 (evalInt_const _ _ _) evalInt_box_boxElem, Option.some.injEq]
        push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)])
      (fun iter box hiter hbox => ?_)
    have ⟨ht12, ht13⟩ := eval_t12_and_t13 (cuts := cuts) F (t := t) (box := box) hcy hcz hiter
    have h1 := evalInt_add64 (bas := .s) ht12 (evalInt_const _ _ 20480)
    rw [evalInt_add64 h1 ht13, Option.some.injEq, ← mod64_signed_linear]
    have hmod : ∀ a b c : ℤ, ((a % 2 ^ 64 + b) % 2 ^ 64 + c % 2 ^ 64) % 2 ^ 64 = (a + b + c) % 2 ^ 64 :=
      fun a b c => by simp only [Int.add_emod, Int.emod_emod]
    rw [hmod]; congr 1; push_cast; ring
  · -- Write 2: mdV lo
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdV_lands (s := s) (i := i) F hg hbox false hgd hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 3: mdV hi
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdV_lands (s := s) (i := i) F hg hbox true hgd hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 4: mdK lo
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdK_lands (s := s) (i := i) F hg hbox false hgd hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 5: mdK hi
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdK_lands (s := s) (i := i) F hg hbox true hgd hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 6: mdV lo (t94-guarded)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdV_lands (s := s) (i := i) F hg hbox false (holdsIn_pbin_and_elim hgd).2 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 7: mdV hi (t94-guarded)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdV_lands (s := s) (i := i) F hg hbox true (holdsIn_pbin_and_elim hgd).2 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 8: mdK lo (t94-guarded)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdK_lands (s := s) (i := i) F hg hbox false (holdsIn_pbin_and_elim hgd).2 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩
  · -- Write 9: mdK hi (t94-guarded)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', hrun⟩ :=
      tma_write_mdK_lands (s := s) (i := i) F hg hbox true (holdsIn_pbin_and_elim hgd).2 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hs, hw', Or.inl hrun⟩

/-! ## 6. `BoxReadEventsLand` (under `CudaLaunchFits`) -/

private theorem mLSE_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[10]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb eh ei : ℕ}
    (he : e.toInts = [(eb : ℤ), (eh : ℤ), (ei : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer (paramInt L 896 .w64 +
        ((ei : ℤ) + (eh : ℤ) * signedBits .w64 (paramInt L 920 .w64) +
          (eb : ℤ) * signedBits .w64 (paramInt L 928 .w64)) * 4) (.float .fp32)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', eh', ei', ⟨⟩⟩
  change [(eb'.val : ℤ), (eh'.val : ℤ), (ei'.val : ℤ)] = [(eb : ℤ), (eh : ℤ), (ei : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, heh, hei⟩ := he
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12Name,
    h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_mLSE_st0_val, h_mLSE_st1_val, h_mLSE_st2_val,
    F.hint_896, F.hint_920, F.hint_928]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, heh, hei]

private theorem mdPsum_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[11]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb eh ei : ℕ}
    (he : e.toInts = [(eb : ℤ), (eh : ℤ), (ei : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer (paramInt L 936 .w64 +
        ((ei : ℤ) + (eh : ℤ) * signedBits .w64 (paramInt L 960 .w64) +
          (eb : ℤ) * signedBits .w64 (paramInt L 968 .w64)) * 4) (.float .fp32)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', eh', ei', ⟨⟩⟩
  change [(eb'.val : ℤ), (eh'.val : ℤ), (ei'.val : ℤ)] = [(eb : ℤ), (eh : ℤ), (ei : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, heh, hei⟩ := he
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p13Name,
    h_mdP_st0_str, h_mdP_st1_str, h_mdP_st2_str,
    h_mdP_st0_val, h_mdP_st1_val, h_mdP_st2_val,
    F.hint_936, F.hint_960, F.hint_968]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, heh, hei]

private theorem mQ_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 128 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[0]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ei eh ed : ℕ}
    (he : e.toInts = [(eb : ℤ), (ei : ℤ), (eh : ℤ), (ed : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ed : ℤ) * 2 + (ei : ℤ) * (s0 : ℤ) +
        (eh : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ei', eh', ed', ⟨⟩⟩
  change [(eb'.val : ℤ), (ei'.val : ℤ), (eh'.val : ℤ), (ed'.val : ℤ)] =
    [(eb : ℤ), (ei : ℤ), (eh : ℤ), (ed : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hei, heh, hed⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p6Name,
    TensorLayout.withBox,
    h_mQ_st0_str, h_mQ_st1_str, h_mQ_st2_str, h_mQ_st3_str,
    h_mQ_st0_val, h_mQ_st1_val, h_mQ_st2_val, h_mQ_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hei, heh, hed]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ei : ℤ) * e0 + (eh : ℤ) * e1 + (eb : ℤ) * e2

private theorem mK_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 256 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[1]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ej eg ed : ℕ}
    (he : e.toInts = [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ed : ℤ) * 2 + (ej : ℤ) * (s0 : ℤ) +
        (eg : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ej', eg', ed', ⟨⟩⟩
  change [(eb'.val : ℤ), (ej'.val : ℤ), (eg'.val : ℤ), (ed'.val : ℤ)] =
    [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ed : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hej, heg, hed⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p7Name,
    TensorLayout.withBox,
    h_mK_st0_str, h_mK_st1_str, h_mK_st2_str, h_mK_st3_str,
    h_mK_st0_val, h_mK_st1_val, h_mK_st2_val, h_mK_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hej, heg, hed]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ej : ℤ) * e0 + (eg : ℤ) * e1 + (eb : ℤ) * e2

private theorem mV_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 384 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[2]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ej eg ee : ℕ}
    (he : e.toInts = [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ee : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ee : ℤ) * 2 + (ej : ℤ) * (s0 : ℤ) +
        (eg : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ej', eg', ee', ⟨⟩⟩
  change [(eb'.val : ℤ), (ej'.val : ℤ), (eg'.val : ℤ), (ee'.val : ℤ)] =
    [(eb : ℤ), (ej : ℤ), (eg : ℤ), (ee : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hej, heg, hee⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p8Name,
    TensorLayout.withBox,
    h_mV_st0_str, h_mV_st1_str, h_mV_st2_str, h_mV_st3_str,
    h_mV_st0_val, h_mV_st1_val, h_mV_st2_val, h_mV_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hej, heg, hee]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ej : ℤ) * e0 + (eg : ℤ) * e1 + (eb : ℤ) * e2

private theorem mdO_eval_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 512 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.inputs[9]? = some view)
    {fl} (hfl : view.f_layout = some fl)
    (e : view.shape.Index) {eb ei eh ee : ℕ}
    (he : e.toInts = [(eb : ℤ), (ei : ℤ), (eh : ℤ), (ee : ℤ)]) :
    eval binding params L M₀ (view.shape.at view.var e + view.shape.at fl e) =
      some (.pointer ((m.base : ℤ) + (ee : ℤ) * 2 + (ei : ℤ) * (s0 : ℤ) +
        (eh : ℤ) * (s1 : ℤ) + (eb : ℤ) * (s2 : ℤ)) (.float .bf16)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  injection hfl with hfl_eq; subst hfl_eq
  rcases e with ⟨eb', ei', eh', ee', ⟨⟩⟩
  change [(eb'.val : ℤ), (ei'.val : ℤ), (eh'.val : ℤ), (ee'.val : ℤ)] =
    [(eb : ℤ), (ei : ℤ), (eh : ℤ), (ee : ℤ)] at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨heb, hei, heh, hee⟩ := he
  dsimp only [TensorLayout.withBox]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p9Name,
    TensorLayout.withBox,
    h_mdO_st0_str, h_mdO_st1_str, h_mdO_st2_str, h_mdO_st3_str,
    h_mdO_st0_val, h_mdO_st1_val, h_mdO_st2_val, h_mdO_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  rw [heb, hei, heh, hee]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (ei : ℤ) * e0 + (eh : ℤ) * e1 + (eb : ℤ) * e2

private theorem loop1_trips_counted {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} :
    LoopSummary.TripsCounted (some loop1) (cutThreadEnv cuts L cid t) M₀ := by
  have hloops := eval_nb_and_loops (env := cutThreadEnv cuts L cid t) (M₀ := M₀)
    F.hsq_pos F.hsq_lt F.hnb_bound (evalInt_thread_param F.hload_0)
  intro hent
  dsimp only [LoopSummary.TripsCounted, loop1] at hent ⊢
  rw [holdsIn_iff_evalInt hloops.2.2.2.2.2.1] at hent
  have h2 : 2 ≤ (preSq L + 79) / 80 := by split_ifs at hent with h <;> first | exact h | omega
  exact (hloops.2.2.2.2.2.2 h2).2

private theorem loop1_iter_lt {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {be : Option Nat} {box : Nat}
    (hit : LoopSummary.InIteration (some loop1) (cutThreadEnv cuts L cid t) M₀ iter)
    (h98 : HoldsIn (cutIterBoxEnv cuts L cid t (some loop1) iter be box) M₀ t98) :
    2 ≤ (preSq L + 79) / 80 ∧ iter < (preSq L + 79) / 80 - 1 := by
  have hbox_loops := eval_nb_and_loops (env := cutIterBoxEnv cuts L cid t (some loop1) iter be box) (M₀ := M₀)
    F.hsq_pos F.hsq_lt F.hnb_bound (evalInt_box_param F.hload_0)
  rw [holdsIn_iff_evalInt hbox_loops.2.2.2.2.2.1] at h98
  have h2 : 2 ≤ (preSq L + 79) / 80 := by split_ifs at h98 with h <;> first | exact h | omega
  have hth_loops := eval_nb_and_loops (env := cutThreadEnv cuts L cid t) (M₀ := M₀)
    F.hsq_pos F.hsq_lt F.hnb_bound (evalInt_thread_param F.hload_0)
  obtain ⟨n, hn_eq, hlt⟩ := hit
  dsimp only [loop1] at hn_eq
  rw [(hth_loops.2.2.2.2.2.2 h2).1, Option.some.injEq] at hn_eq; subst hn_eq
  exact ⟨h2, by exact_mod_cast hlt⟩

private theorem read_events_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L) (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ rd ∈ summary.reads, summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts rd := by
  have F := extract_pre_facts hC hT hSp hpre
  intro rd hrd
  rw [summary_eq] at hrd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrd
  rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Read 0: mLSE non-loop (view 10)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 80) box
    have ⟨ht96, _⟩ := eval_t96_t97 (cuts := cuts) F (t := t) (l? := none) (iter := 0) (box := box) hcy hcz
    have ht13 : evalInt env M₀ t13 = some (((box : ℤ) * 4) % 2 ^ 64) :=
      evalInt_mulLo64 evalInt_box_boxElem (evalInt_const _ _ _)
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := evalInt_box_param F.hload_896
    set p : ℤ := paramInt L 896 .w64 + ((box : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 920 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 928 .w64)) * 4
    have haddr : evalInt env M₀
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 896 .w64)) t96) t13) = some (p % 2 ^ 64) := by
      rw [evalInt_add64 (evalInt_add64 hp896 ht96) ht13, Option.some.injEq, ← mod64_signed_linear]
      have hmod : ∀ a b c : ℤ, ((a + b % 2 ^ 64) % 2 ^ 64 + c % 2 ^ 64) % 2 ^ 64 = (a + b + c) % 2 ^ 64 :=
        fun a b c => by simp only [Int.add_emod, Int.emod_emod]
      rw [hmod]; congr 1; ring
    have hbox_nb : box < ((preSq L + 79) / 80) * 80 := by have := F.hsq_pos; omega
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf⟩ := mLSE_buffer_facts F rfl (hv := rfl)
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (box : ℤ)],
      by simp only [env, ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          evalInt_box_ctaidZ, evalInt_box_ctaidY, evalInt_box_boxElem, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inl ⟨hhasBuf, p, .w32, hBuf box cid.y cid.z hbox_nb hcy hcz, rfl, by simp⟩, fun e he => ?_⟩
    exact ⟨p, .float .fp32, .w32,
      mLSE_eval_cell F (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl rfl⟩
  · -- Read 1: mdPsum non-loop (view 11)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 80) box
    have ⟨_, ht97⟩ := eval_t96_t97 (cuts := cuts) F (t := t) (l? := none) (iter := 0) (box := box) hcy hcz
    have ht13 : evalInt env M₀ t13 = some (((box : ℤ) * 4) % 2 ^ 64) :=
      evalInt_mulLo64 evalInt_box_boxElem (evalInt_const _ _ _)
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := evalInt_box_param F.hload_936
    set p : ℤ := paramInt L 936 .w64 + ((box : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 960 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 968 .w64)) * 4
    have haddr : evalInt env M₀
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 936 .w64)) t97) t13) = some (p % 2 ^ 64) := by
      rw [evalInt_add64 (evalInt_add64 hp936 ht97) ht13, Option.some.injEq, ← mod64_signed_linear]
      have hmod : ∀ a b c : ℤ, ((a + b % 2 ^ 64) % 2 ^ 64 + c % 2 ^ 64) % 2 ^ 64 = (a + b + c) % 2 ^ 64 :=
        fun a b c => by simp only [Int.add_emod, Int.emod_emod]
      rw [hmod]; congr 1; ring
    have hbox_nb : box < ((preSq L + 79) / 80) * 80 := by have := F.hsq_pos; omega
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf⟩ := mdPsum_buffer_facts F rfl (hv := rfl)
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (box : ℤ)],
      by simp only [env, ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          evalInt_box_ctaidZ, evalInt_box_ctaidY, evalInt_box_boxElem, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inl ⟨hhasBuf, p, .w32, hBuf box cid.y cid.z hbox_nb hcy hcz, rfl, by simp⟩, fun e he => ?_⟩
    exact ⟨p, .float .fp32, .w32,
      mdPsum_eval_cell F (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl rfl⟩
  · -- Read 2: mLSE loop1 (view 10)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h2, hiter⟩ := loop1_iter_lt F hit (holdsIn_pbin_and_elim hgd).1
    have hnb_b := F.hnb_bound
    set env := cutIterBoxEnv cuts L cid t (some loop1) iter (some 80) box
    set r : ℕ := 80 + iter * 80 + box
    have hr_lt : r < ((preSq L + 79) / 80) * 80 := by dsimp [r]; omega
    have ⟨ht96, _⟩ := eval_t96_t97 (cuts := cuts) F (t := t) (l? := some loop1) (iter := iter) (box := box) hcy hcz
    have ht13 : evalInt env M₀ t13 = some (((box : ℤ) * 4) % 2 ^ 64) :=
      evalInt_mulLo64 evalInt_box_boxElem (evalInt_const _ _ _)
    have ht100 : evalInt env M₀ t100 = some (((iter : ℤ) * 320) % 2 ^ 64) :=
      evalInt_mulLo64 (evalInt_box_iter0 rfl) (evalInt_const _ _ _)
    have ht105 : evalInt env M₀ t105 = some (r : ℤ) := by
      dsimp only [t105]
      have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.iter 0)) (.const 80)) =
          some ((iter * 80 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 (evalInt_box_iter0 rfl) (evalInt_const _ _ _), Option.some.injEq]
        push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 80)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.iter 0)) (.const 80))) = some ((80 + iter * 80 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const _ _ _) hm, Option.some.injEq]
        push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rw [evalInt_add64 ha1 evalInt_box_boxElem, Option.some.injEq]
      dsimp [r]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := evalInt_box_param F.hload_896
    set p : ℤ := paramInt L 896 .w64 + ((r : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 920 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 928 .w64)) * 4
    have haddr : evalInt env M₀
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.var (.param 896 .w64)))
              (.const 320))
            t100)
          t13) = some (p % 2 ^ 64) := by
      have s1 := evalInt_add64 (bas := .s) ht96 hp896
      have s2 := evalInt_add64 (bas := .s) s1 (evalInt_const _ _ 320)
      have s3 := evalInt_add64 (bas := .s) s2 ht100
      rw [evalInt_add64 s3 ht13, Option.some.injEq, ← mod64_signed_linear]
      have hmod : ∀ a b c d e : ℤ,
          ((((a % 2 ^ 64 + b) % 2 ^ 64 + c) % 2 ^ 64 + d % 2 ^ 64) % 2 ^ 64 + e % 2 ^ 64) % 2 ^ 64 =
            (a + b + c + d + e) % 2 ^ 64 := fun a b c d e => by simp only [Int.add_emod, Int.emod_emod]
      rw [hmod]; congr 1; dsimp [r]; push_cast; ring
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf⟩ := mLSE_buffer_facts F rfl (hv := rfl)
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (r : ℤ)],
      by dsimp only [env, loop1] at ht105
         simp only [env, ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          evalInt_box_ctaidZ, evalInt_box_ctaidY, ht105, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inl ⟨hhasBuf, p, .w32, hBuf r cid.y cid.z hr_lt hcy hcz, rfl, by simp⟩, fun e he => ?_⟩
    exact ⟨p, .float .fp32, .w32,
      mLSE_eval_cell F (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl rfl⟩
  · -- Read 3: mdPsum loop1 (view 11)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h2, hiter⟩ := loop1_iter_lt F hit (holdsIn_pbin_and_elim hgd).1
    have hnb_b := F.hnb_bound
    set env := cutIterBoxEnv cuts L cid t (some loop1) iter (some 80) box
    set r : ℕ := 80 + iter * 80 + box
    have hr_lt : r < ((preSq L + 79) / 80) * 80 := by dsimp [r]; omega
    have ⟨_, ht97⟩ := eval_t96_t97 (cuts := cuts) F (t := t) (l? := some loop1) (iter := iter) (box := box) hcy hcz
    have ht13 : evalInt env M₀ t13 = some (((box : ℤ) * 4) % 2 ^ 64) :=
      evalInt_mulLo64 evalInt_box_boxElem (evalInt_const _ _ _)
    have ht100 : evalInt env M₀ t100 = some (((iter : ℤ) * 320) % 2 ^ 64) :=
      evalInt_mulLo64 (evalInt_box_iter0 rfl) (evalInt_const _ _ _)
    have ht105 : evalInt env M₀ t105 = some (r : ℤ) := by
      dsimp only [t105]
      have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.iter 0)) (.const 80)) =
          some ((iter * 80 : ℕ) : ℤ) := by
        rw [evalInt_mulLo64 (evalInt_box_iter0 rfl) (evalInt_const _ _ _), Option.some.injEq]
        push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 80)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.iter 0)) (.const 80))) = some ((80 + iter * 80 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const _ _ _) hm, Option.some.injEq]
        push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rw [evalInt_add64 ha1 evalInt_box_boxElem, Option.some.injEq]
      dsimp [r]; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := evalInt_box_param F.hload_936
    set p : ℤ := paramInt L 936 .w64 + ((r : ℤ) + (cid.y : ℤ) * signedBits .w64 (paramInt L 960 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 968 .w64)) * 4
    have haddr : evalInt env M₀
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.ibin .add ⟨.s, .w64⟩) t97 (.var (.param 936 .w64)))
              (.const 320))
            t100)
          t13) = some (p % 2 ^ 64) := by
      have s1 := evalInt_add64 (bas := .s) ht97 hp936
      have s2 := evalInt_add64 (bas := .s) s1 (evalInt_const _ _ 320)
      have s3 := evalInt_add64 (bas := .s) s2 ht100
      rw [evalInt_add64 s3 ht13, Option.some.injEq, ← mod64_signed_linear]
      have hmod : ∀ a b c d e : ℤ,
          ((((a % 2 ^ 64 + b) % 2 ^ 64 + c) % 2 ^ 64 + d % 2 ^ 64) % 2 ^ 64 + e % 2 ^ 64) % 2 ^ 64 =
            (a + b + c + d + e) % 2 ^ 64 := fun a b c d e => by simp only [Int.add_emod, Int.emod_emod]
      rw [hmod]; congr 1; dsimp [r]; push_cast; ring
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have ⟨hhasBuf, hBuf⟩ := mdPsum_buffer_facts F rfl (hv := rfl)
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (r : ℤ)],
      by dsimp only [env, loop1] at ht105
         simp only [env, ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          evalInt_box_ctaidZ, evalInt_box_ctaidY, ht105, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inl ⟨hhasBuf, p, .w32, hBuf r cid.y cid.z hr_lt hcy hcz, rfl, by simp⟩, fun e he => ?_⟩
    exact ⟨p, .float .fp32, .w32,
      mdPsum_eval_cell F (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
      rfl, rfl, by simp, Or.inl rfl⟩
  · -- Read 4: mK lo (view 1, tmap 256)
    intro cid t hg
    have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmK (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, ht41, _, _, ht52, ht53, ht54, ht56, ht58, _, _, ht112, ht113, ht114, _⟩ :=
      eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
        F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
    set j : ℕ := cid.x * 128 + box / 64
    have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h109 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
    have h110 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
    have h111 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h109 h110 h111
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht113, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
        ⟨by omega, by exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mK_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 5: mK hi (view 1, tmap 256)
    intro cid t hg
    have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmK (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, ht41, _, _, _, _, ht54, ht56, ht58, _, ht76, ht112, ht113, ht114, ht115⟩ :=
      eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
        F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
    set j : ℕ := cid.x * 128 + box / 64
    have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h109 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
    have h110 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
    have h111 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h109 h110 h111
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht113, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
        ⟨by omega, by exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mK_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 6: mQ lo non-loop (view 0, tmap 128)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmQ (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, ht117, _, _, ht52, ht53, _, _, ht112, ht114, _, ht128, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := none) (iter := 0)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have hr_lt : box / 64 < preSq L := tma_dim_bound_of_guard ht117
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h130 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht128
    have h132 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h134 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + ((box / 64 : ℕ) : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h130 h132 h134
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), ((box / 64 : ℕ) : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht128, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mQ_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 7: mQ hi non-loop (view 0, tmap 128)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmQ (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, ht117, _, _, _, _, _, ht76, ht112, ht114, ht115, ht128, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := none) (iter := 0)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have hr_lt : box / 64 < preSq L := tma_dim_bound_of_guard ht117
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h130 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht128
    have h132 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h134 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + ((box / 64 : ℕ) : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h130 h132 h134
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), ((box / 64 : ℕ) : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht128, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mQ_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 8: mV lo (view 2, tmap 384)
    intro cid t hg
    have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmV (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, ht41, _, _, ht52, ht53, ht54, ht56, ht58, _, _, ht112, ht113, ht114, _⟩ :=
      eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
        F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
    set j : ℕ := cid.x * 128 + box / 64
    have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h140 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
    have h141 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
    have h142 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h140 h141 h142
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht113, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
        ⟨by omega, by exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mV_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 9: mV hi (view 2, tmap 384)
    intro cid t hg
    have hcx : cid.x < (preSk L + 127) / 128 := F.hgx ▸ hg.1
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmV (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, ht41, _, _, _, _, ht54, ht56, ht58, _, ht76, ht112, ht113, ht114, ht115⟩ :=
      eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t)
        F.hsk_lt F.hHk_lt F.hB_lt hcx hcy hcz hbox
    set j : ℕ := cid.x * 128 + box / 64
    have hj_lt : j < preSk L := tma_dim_bound_of_guard ht41
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h140 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht54
    have h141 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht56
    have h142 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht58
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h140 h141 h142
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (j : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht113, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_k]; exact_mod_cast hj_lt⟩,
        ⟨by omega, by exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mV_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 10: mdO lo non-loop (view 9, tmap 512)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmdO (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, ht117, _, _, ht52, ht53, _, _, ht112, ht114, _, ht128, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := none) (iter := 0)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have hr_lt : box / 64 < preSq L := tma_dim_bound_of_guard ht117
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h149 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht128
    have h150 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h151 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + ((box / 64 : ℕ) : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h149 h150 h151
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), ((box / 64 : ℕ) : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht128, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mdO_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 11: mdO hi non-loop (view 9, tmap 512)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmdO (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, ht117, _, _, _, _, _, ht76, ht112, ht114, ht115, ht128, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := none) (iter := 0)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have hr_lt : box / 64 < preSq L := tma_dim_bound_of_guard ht117
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
    have h149 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht128
    have h150 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h151 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + ((box / 64 : ℕ) : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h149 h150 h151
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), ((box / 64 : ℕ) : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht128, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mdO_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 12: mQ lo loop1 (view 0, tmap 128)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h98, htma_gd⟩ := holdsIn_pbin_and_elim hgd
    have ⟨_, hiter⟩ := loop1_iter_lt F hit h98
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmQ (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, _, _, ht52, ht53, _, _, ht112, ht114, _, _, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := some loop1) (iter := iter)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have ⟨_, ht154, ht157, ht159⟩ := eval_tma_loop1_row (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := t)
      F.hnb_bound hiter hbox
    set r : ℕ := 80 + iter * 80 + box / 64
    have hr_lt : r < preSq L := tma_dim_bound_of_guard ht154
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim htma_gd).1).1).2
    have h158 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht157
    have h132 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h134 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + (r : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h158 h132 h134
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (r : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by dsimp only [loop1] at ht112 ht159 ht114 ht52
         simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht159, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mQ_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 13: mQ hi loop1 (view 0, tmap 128)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h98, htma_gd⟩ := holdsIn_pbin_and_elim hgd
    have ⟨_, hiter⟩ := loop1_iter_lt F hit h98
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmQ (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, _, _, _, _, _, ht76, ht112, ht114, ht115, _, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := some loop1) (iter := iter)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have ⟨_, ht154, ht157, ht159⟩ := eval_tma_loop1_row (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := t)
      F.hnb_bound hiter hbox
    set r : ℕ := 80 + iter * 80 + box / 64
    have hr_lt : r < preSq L := tma_dim_bound_of_guard ht154
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim htma_gd).1).1).2
    have h158 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht157
    have h132 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h134 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + (r : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h158 h132 h134
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (r : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by dsimp only [loop1] at ht112 ht159 ht114 ht115
         simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht159, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mQ_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 14: mdO lo loop1 (view 9, tmap 512)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h98, htma_gd⟩ := holdsIn_pbin_and_elim hgd
    have ⟨_, hiter⟩ := loop1_iter_lt F hit h98
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmdO (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, _, _, ht52, ht53, _, _, ht112, ht114, _, _, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := some loop1) (iter := iter)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have ⟨_, ht154, ht157, ht159⟩ := eval_tma_loop1_row (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := t)
      F.hnb_bound hiter hbox
    set r : ℕ := 80 + iter * 80 + box / 64
    have hr_lt : r < preSq L := tma_dim_bound_of_guard ht154
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim htma_gd).1).1).2
    have h161 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht157
    have h150 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h151 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((box % 64 : ℕ) : ℤ) * 2 + (r : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht53 h161 h150 h151
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (r : ℤ), (cid.y : ℤ), ((box % 64 : ℕ) : ℤ)],
      by dsimp only [loop1] at ht112 ht159 ht114 ht52
         simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht159, ht114, ht52, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mdO_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩
  · -- Read 15: mdO hi loop1 (view 9, tmap 512)
    intro cid t hg
    have hcy : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    refine ⟨loop1_trips_counted F, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    have ⟨h98, htma_gd⟩ := holdsIn_pbin_and_elim hgd
    have ⟨_, hiter⟩ := loop1_iter_lt F hit h98
    obtain ⟨m, hm, _, hdims, _, _, s0, s1, s2, hs, hs0, hs0_lt, hs1, hs1_lt, hs2, hs2_lt⟩ :=
      F.hmdO (Nat.lt_of_le_of_lt (Nat.zero_le _) hcz)
    have ⟨_, _, _, _, _, _, _, _, ht76, ht112, ht114, ht115, _, ht131, ht133⟩ :=
      eval_tma_box5120_coords (cuts := cuts) (L := L) (M₀ := M₀) (t := t) (l? := some loop1) (iter := iter)
        F.hHk_lt F.hB_lt hcy hcz hbox
    have ⟨_, ht154, ht157, ht159⟩ := eval_tma_loop1_row (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := t)
      F.hnb_bound hiter hbox
    set r : ℕ := 80 + iter * 80 + box / 64
    have hr_lt : r < preSq L := tma_dim_bound_of_guard ht154
      (evalInt_box_tmapDim hm (by rw [hdims]; rfl))
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim htma_gd).1).1).2
    have h161 := eval_tma_stride_mul 1 hm (by rw [hs]; rfl) hs0 hs0_lt ht157
    have h150 := eval_tma_stride_mul 2 hm (by rw [hs]; rfl) hs1 hs1_lt ht131
    have h151 := eval_tma_stride_mul 3 hm (by rw [hs]; rfl) hs2 hs2_lt ht133
    set p : ℤ := (m.base : ℤ) + ((64 + box % 64 : ℕ) : ℤ) * 2 + (r : ℤ) * (s0 : ℤ) +
      (cid.y : ℤ) * (s1 : ℤ) + (cid.z : ℤ) * (s2 : ℤ)
    have haddr := eval_tma_addr4 (evalInt_box_tmapBase hm) ht76 h161 h150 h151
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (r : ℤ), (cid.y : ℤ), ((64 + box % 64 : ℕ) : ℤ)],
      by dsimp only [loop1] at ht112 ht159 ht114 ht115
         simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
          ht112, ht159, ht114, ht115, Option.bind_some, Option.pure_def,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append],
      p % 2 ^ 64, haddr, by decide, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast, add_zero]
    refine ⟨Or.inr ?_, fun e he => ?_⟩
    · simp only [TensorLayout.withBox, TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by exact_mod_cast hcz⟩, ⟨by omega, by rw [F.hseq_q]; exact_mod_cast hr_lt⟩,
        ⟨by omega, by rw [F.hG, mul_one]; exact_mod_cast hcy⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · exact ⟨p, .float .bf16, .w16,
        mdO_eval_cell hm hs hs0 hs1 hs2 (hlay := rfl) (hv := rfl) (hfl := rfl) e he,
        rfl, rfl, by simp, Or.inl trivial⟩

/-! ## 7. `OneWriter`, `OutputPlaces`, `ElementsWritten`, & `BoxAllStructuralUnder` -/

private theorem write_span_eq_one : ∀ w ∈ summary.writes, w.span = 1 := by
  intro w hw
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem one_writer_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hwp : summary.BoxWritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts) :
    ∀ w₁ ∈ summary.writes, summary.BoxOneWriterWith (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w₁ := by
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hwp
  intro w₁ hw₁ w₂ hw₂ cid₁ cid₂ t₁ t₂ iter₁ iter₂ box₁ box₂ a₁ a₂
    hg₁ hg₂ hit₁ hit₂ hb₁ hb₂ hgd₁ hgd₂ ha₁ ha₂ hmeet
  have hsp₁ : w₁.span = 1 := write_span_eq_one w₁ hw₁
  have hsp₂ : w₂.span = 1 := write_span_eq_one w₂ hw₂
  have hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some _ := rfl
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid₁ t₁ hg₁
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid₂ t₂ hg₂
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hidx₁, s₁, hs₁, -, -, hrun₁⟩ := hland₁ iter₁ hit₁ box₁ hb₁ hgd₁ _ hlay
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hidx₂, s₂, hs₂, -, -, hrun₂⟩ := hland₂ iter₂ hit₂ box₂ hb₂ hgd₂ _ hlay
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · -- InShape × InShape
    have h1 := hrun₁ 0 (by omega)
    have h2 := hrun₂ 0 (by omega)
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hsp₁, hsp₂, one_mul] at h1 h2
    obtain ⟨e₁, he₁⟩ := h1.1.exists_toInts
    obtain ⟨e₂, he₂⟩ := h2.1.exists_toInts
    obtain ⟨p₁, tgt₁, wt₁, hev₁, hpw₁, hwb₁, ha1_eq, -⟩ := h1.2 e₁ he₁
    obtain ⟨p₂, tgt₂, wt₂, hev₂, hpw₂, hwb₂, ha2_eq, -⟩ := h2.2 e₂ he₂
    have hbm₁ := (hmem _ hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tgt₁ wt₁ hev₁ hpw₁
    have hbm₂ := (hmem _ hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tgt₂ wt₂ hev₂ hpw₂
    have hp1_eq : a₁ = p₁ := by rw [ha1_eq, Int.emod_eq_of_lt hbm₁.1 (by have := Width.bytes_pos wt₁; omega)]
    have hp2_eq : a₂ = p₂ := by rw [ha2_eq, Int.emod_eq_of_lt hbm₂.1 (by have := Width.bytes_pos wt₂; omega)]
    have hc₁ : o₁.CellAt params binding L M₀ e₁ p₁ wt₁ := ⟨f₁, hf₁, tgt₁, hev₁, hpw₁⟩
    have hc₂ : o₂.CellAt params binding L M₀ e₂ p₂ wt₂ := ⟨f₂, hf₂, tgt₂, hev₂, hpw₂⟩
    have hdisj := (hapart _ hlay w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ hc₁).2.1 w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ hc₂
    have hno : ¬ (p₁ + wt₁.bytes ≤ p₂ ∨ p₂ + wt₂.bytes ≤ p₁) := by
      have := Width.bytes_pos wt₁; have := Width.bytes_pos wt₂; omega
    have hv_eq : w₁.elem.view = w₂.elem.view := by
      by_contra hne; exact hno (hdisj (fun h => absurd h hne))
    have hheq : HEq e₁ e₂ := by
      by_contra hne; exact hno (hdisj (fun _ => hne))
    have ho_eq : o₁ = o₂ := by rw [hv_eq, ho₂, Option.some.injEq] at ho₁; exact ho₁.symm
    subst ho_eq
    have he_eq : e₁ = e₂ := eq_of_heq hheq
    subst he_eq
    rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
    rw [hev₁, Option.some.injEq, SrcValue.pointer.injEq] at hev₂
    obtain ⟨rfl, rfl⟩ := hev₂
    rw [hpw₁, Option.some.injEq] at hpw₂; subst hpw₂
    have hbz : ∀ l : List ℤ, bumpLast l 0 = l := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => cases xs <;> simp [bumpLast] at ih ⊢; exact ih
    have hidx_eq : idx₂ = idx₁ := by
      rw [hbz] at he₁ he₂
      rw [← he₁, ← he₂]
    refine ⟨by rw [hp1_eq, hp2_eq], by omega, Or.inl ⟨by omega, hv_eq.symm, by rw [hidx₁, hidx₂, hidx_eq]⟩⟩
  · -- InShape × Padding: impossible by hpad₂ disjointness
    exfalso
    have h1 := hrun₁ 0 (by omega)
    have h2 := hpad₂ 0 (by omega)
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hsp₁, hsp₂, one_mul] at h1 h2
    obtain ⟨e₁, he₁⟩ := h1.1.exists_toInts
    obtain ⟨p₁, tgt₁, wt₁, hev₁, hpw₁, hwb₁, ha1_eq, -⟩ := h1.2 e₁ he₁
    obtain ⟨p₂, wt₂, hbc₂, hwb₂, ha2_eq, -, hfar₂⟩ := h2.2
    have hbm₁ := (hmem _ hlay).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tgt₁ wt₁ hev₁ hpw₁
    have hbm₂ := ((hobuf _ hlay w₂.elem.view o₂ ho₂).1 p₂ wt₂ hbc₂).1
    have hp1_eq : a₁ = p₁ := by rw [ha1_eq, Int.emod_eq_of_lt hbm₁.1 (by have := Width.bytes_pos wt₁; omega)]
    have hp2_eq : a₂ = p₂ := by rw [ha2_eq, Int.emod_eq_of_lt hbm₂.1 (by have := Width.bytes_pos wt₂; omega)]
    have hfar := hfar₂ w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tgt₁, hev₁, hpw₁⟩
    have := Width.bytes_pos wt₁; have := Width.bytes_pos wt₂; omega
  · -- Padding × InShape: impossible by hpad₁ disjointness
    exfalso
    have h1 := hpad₁ 0 (by omega)
    have h2 := hrun₂ 0 (by omega)
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hsp₁, hsp₂, one_mul] at h1 h2
    obtain ⟨p₁, wt₁, hbc₁, hwb₁, ha1_eq, -, hfar₁⟩ := h1.2
    obtain ⟨e₂, he₂⟩ := h2.1.exists_toInts
    obtain ⟨p₂, tgt₂, wt₂, hev₂, hpw₂, hwb₂, ha2_eq, -⟩ := h2.2 e₂ he₂
    have hbm₁ := ((hobuf _ hlay w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).1
    have hbm₂ := (hmem _ hlay).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tgt₂ wt₂ hev₂ hpw₂
    have hp1_eq : a₁ = p₁ := by rw [ha1_eq, Int.emod_eq_of_lt hbm₁.1 (by have := Width.bytes_pos wt₁; omega)]
    have hp2_eq : a₂ = p₂ := by rw [ha2_eq, Int.emod_eq_of_lt hbm₂.1 (by have := Width.bytes_pos wt₂; omega)]
    have hfar := hfar₁ w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ ⟨f₂, hf₂, tgt₂, hev₂, hpw₂⟩
    have := Width.bytes_pos wt₁; have := Width.bytes_pos wt₂; omega
  · -- Padding × Padding: only output 0 (`mdQaccum`) has a buffer!
    have h1 := hpad₁ 0 (by omega)
    have h2 := hpad₂ 0 (by omega)
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, hsp₁, hsp₂, one_mul] at h1 h2
    obtain ⟨p₁, wt₁, hbc₁, hwb₁, ha1_eq, -, -⟩ := h1.2
    obtain ⟨p₂, wt₂, hbc₂, hwb₂, ha2_eq, -, -⟩ := h2.2
    have hbm₁ := ((hobuf _ hlay w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).1
    have hbm₂ := ((hobuf _ hlay w₂.elem.view o₂ ho₂).1 p₂ wt₂ hbc₂).1
    have hp1_eq : a₁ = p₁ := by rw [ha1_eq, Int.emod_eq_of_lt hbm₁.1 (by have := Width.bytes_pos wt₁; omega)]
    have hp2_eq : a₂ = p₂ := by rw [ha2_eq, Int.emod_eq_of_lt hbm₂.1 (by have := Width.bytes_pos wt₂; omega)]
    -- All three outputs (`mdQaccum`, `mdK`, `mdV`) have distinct buffers and no `allocated`,
    -- so overlapping padding cells must belong to the same output view.
    have hno : ¬ (p₁ + wt₁.bytes ≤ p₂ ∨ p₂ + wt₂.bytes ≤ p₁) := by
      have := Width.bytes_pos wt₁; have := Width.bytes_pos wt₂; omega
    have hbuf_eq : o₂.buffer = o₁.buffer := by
      by_contra hne
      exact hno ((((hobuf _ hlay w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).2.2 w₂.elem.view o₂ ho₂ hne).2 p₂ wt₂ hbc₂)
    have hbuf_val : ∀ {k : ℕ} {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))},
        (Option.getD ((memSpec (𝕜 := 𝕜)).spec sz).Layout ⟨[], []⟩).outputs[k]? = some o →
        (k = 0 ∧ o.buffer = some "mdQaccum") ∨ (k = 1 ∧ o.buffer = some "mdK") ∨ (k = 2 ∧ o.buffer = some "mdV") := by
      intro k o hk
      dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hk
      match k with
      | 0 => injection hk with hk_eq; subst hk_eq; exact Or.inl ⟨rfl, rfl⟩
      | 1 => injection hk with hk_eq; subst hk_eq; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | 2 => injection hk with hk_eq; subst hk_eq; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | k + 3 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hk; cases hk
    have hno_alloc : ∀ {k : ℕ} {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
        {base target n},
        (Option.getD ((memSpec (𝕜 := 𝕜)).spec sz).Layout ⟨[], []⟩).outputs[k]? = some o →
        o.allocation binding params L = some (base, target, n) → False := by
      intro k o base target n hk hall
      dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hk
      match k with
      | 0 =>
        injection hk with hk_eq; subst hk_eq
        simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withTolerance, TensorLayout.of] at hall
      | 1 =>
        injection hk with hk_eq; subst hk_eq
        simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withBox, TensorLayout.withTolerance, TensorLayout.of] at hall
      | 2 =>
        injection hk with hk_eq; subst hk_eq
        simp [TensorLayout.allocation, TensorLayout.withBuffer, TensorLayout.withBox, TensorLayout.withTolerance, TensorLayout.of] at hall
      | k + 3 =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at hk; cases hk
    have hv_eq : w₁.elem.view = w₂.elem.view := by
      rcases hbuf_val ho₁ with ⟨h1, hb1⟩ | ⟨h1, hb1⟩ | ⟨h1, hb1⟩ <;>
        rcases hbuf_val ho₂ with ⟨h2, hb2⟩ | ⟨h2, hb2⟩ | ⟨h2, hb2⟩ <;>
        (rw [hb1, hb2] at hbuf_eq; first | exact h1.trans h2.symm | exact absurd hbuf_eq (by decide))
    have ho_eq : o₁ = o₂ := by rw [hv_eq, ho₂, Option.some.injEq] at ho₁; exact ho₁.symm
    subst ho_eq
    rcases hbc₁ with ⟨nm₁, hnm₁, base₁, tgt₁, hsv₁, hpw₁, dims₁, hdims₁, c₁, hfa₁, hp₁⟩ | ⟨_, _, _, hall₁, _⟩
    · rcases hbc₂ with ⟨nm₂, hnm₂, base₂, tgt₂, hsv₂, hpw₂, dims₂, hdims₂, c₂, hfa₂, hp₂⟩ | ⟨_, _, _, hall₂, _⟩
      · rw [hnm₁, Option.some.injEq] at hnm₂; subst hnm₂
        rw [hsv₁, Option.some.injEq, SrcValue.pointer.injEq] at hsv₂; obtain ⟨rfl, rfl⟩ := hsv₂
        rw [hpw₁, Option.some.injEq] at hpw₂; subst hpw₂
        rw [hdims₁, Option.some.injEq] at hdims₂; subst hdims₂
        have hba₁ : o₁.BufferCellAt params binding L c₁ p₁ wt₁ :=
          Or.inl ⟨nm₁, hnm₁, base₁, tgt₁, hsv₁, hpw₁, dims₁, hdims₁, hfa₁, hp₁⟩
        have hba₂ : o₁.BufferCellAt params binding L c₂ p₂ wt₁ :=
          Or.inl ⟨nm₁, hnm₁, base₁, tgt₁, hsv₁, hpw₁, dims₁, hdims₁, hfa₂, hp₂⟩
        have hc_eq : c₁ = c₂ := by
          by_contra hne
          have hfar := (hobuf _ hlay w₁.elem.view o₁ ho₁).2 c₁ c₂ p₁ p₂ wt₁ hba₁ hba₂ hne
          have := Width.bytes_pos wt₁; omega
        subst hc_eq
        have hp_eq : p₁ = p₂ := by rw [hp₁, hp₂]
        have hrp₁ : StructuralSummary.BoxRunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₁ cid₁ t₁ iter₁ box₁ := by
          intro layout' hl' o' ho' idx' hi' k hk
          have hl_eq := Option.some.inj (hl'.symm.trans hlay); subst hl_eq
          rw [ho₁, Option.some.injEq] at ho'; subst ho'
          rw [hidx₁, Option.some.injEq] at hi'; subst hi'
          exact (hpad₁ k hk).1
        have hrp₂ : StructuralSummary.BoxRunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₂ cid₂ t₂ iter₂ box₂ := by
          intro layout' hl' o' ho' idx' hi' k hk
          have hl_eq := Option.some.inj (hl'.symm.trans hlay); subst hl_eq
          rw [ho₂, Option.some.injEq] at ho'; subst ho'
          rw [hidx₂, Option.some.injEq] at hi'; subst hi'
          exact (hpad₂ k hk).1
        exact ⟨by rw [hp1_eq, hp2_eq, hp_eq], by omega, Or.inr ⟨hrp₁, hrp₂⟩⟩
      · exact False.elim (hno_alloc ho₂ hall₂)
    · exact False.elim (hno_alloc ho₁ hall₁)

private theorem or_mul64 {q r : ℕ} (hr : r < 64) : (r ||| (q * 64)) = q * 64 + r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  rcases lt_or_ge k 6 with hk | hk
  · have hq0 : (q * 64).testBit k = false := by
      have : 2 ^ (k + 1) ∣ 64 := ⟨2 ^ (5 - k), by
        rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add]; congr 1; omega⟩
      obtain ⟨m, hm⟩ := this
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, bne_eq_false_iff_eq]
      have hdiv : q * 64 / 2 ^ k = q * 2 * m := by
        rw [hm, show q * (2 ^ (k + 1) * m) = (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.mul_mod_left]
    have hsum : (q * 64 + r).testBit k = r.testBit k := by
      have hpow : 2 ^ (k + 1) ∣ 64 := ⟨2 ^ (5 - k), by
        rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add]; congr 1; omega⟩
      obtain ⟨m, hm⟩ := hpow
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (q * 64 + r) / 2 ^ k = q * 2 * m + r / 2 ^ k := by
        rw [hm, show q * (2 ^ (k + 1) * m) + r = r + (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hq0, Bool.or_false, hsum]
  · have hpow : 64 ∣ 2 ^ k := ⟨2 ^ (k - 6), by
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    obtain ⟨m, hm⟩ := hpow
    have hm_pos : 0 < m := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k; omega
    have hr0 : r / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    have hdiv : (q * 64 + r) / 2 ^ k = (q * 64) / 2 ^ k := by
      rw [hm]
      have h1 : (q * 64 + r) / (64 * m) = (q * 64 + r) / 64 / m := (Nat.div_div_eq_div_mul _ _ _).symm
      have h2 : (q * 64) / (64 * m) = (q * 64) / 64 / m := (Nat.div_div_eq_div_mul _ _ _).symm
      rw [h1, h2]
      have h3 : (q * 64 + r) / 64 = q := by omega
      have h4 : (q * 64) / 64 = q := by omega
      rw [h3, h4]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hr0, hdiv]

private theorem eval_tma_writer_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j g d : ℕ} (hb : b < 2 ^ 31) (hj : j < 2 ^ 31) (hg : g < 2 ^ 31) (hd : d < 128) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (g : ℤ), (d : ℤ)])
    evalInt wenv M₀ t61 = some (b : ℤ) ∧
    evalInt wenv M₀ t63 = some ((j / 128 : ℕ) : ℤ) ∧
    evalInt wenv M₀ t64 = some (g : ℤ) ∧
    (d < 64 → evalInt wenv M₀ t68 = some (((j % 128) * 64 + d : ℕ) : ℤ)) ∧
    (64 ≤ d → evalInt wenv M₀ t79 = some (((j % 128) * 64 + (d - 64) : ℕ) : ℤ)) := by
  intro wenv
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (j : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (g : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (d : ℤ) := by
    simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
  have hc0 := evalInt_cvt_u32_u64 ho0 (by omega) (by omega)
  have ht62 : evalInt wenv M₀ t62 = some (j : ℤ) := evalInt_cvt_u32_u64 ho1 (by omega) (by omega)
  have hc2 := evalInt_cvt_u32_u64 ho2 (by omega) (by omega)
  have ht65 : evalInt wenv M₀ t65 = some (d : ℤ) := evalInt_cvt_u32_u64 ho3 (by omega) (by omega)
  have ht61 : evalInt wenv M₀ t61 = some (b : ℤ) := by
    dsimp only [t61]; rw [evalInt_div_u64 hc0 (by omega) (by omega) (by decide)]; simp
  have ht63 : evalInt wenv M₀ t63 = some ((j / 128 : ℕ) : ℤ) := by
    dsimp only [t63]; rw [evalInt_div_u64 ht62 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have ht64 : evalInt wenv M₀ t64 = some (g : ℤ) := by
    dsimp only [t64]; rw [evalInt_div_u64 hc2 (by omega) (by omega) (by decide)]; simp
  have ht66 : evalInt wenv M₀ t66 = some ((j % 128 : ℕ) : ℤ) := by
    dsimp only [t66]; rw [evalInt_rem_u64 ht62 (by omega) (by omega) (by decide), Option.some.injEq]; omega
  have h127 : ∀ n < 128, n &&& 127 = n := by decide
  have h63 : ∀ n < 64, n &&& 63 = n := by decide
  have ht67 : evalInt wenv M₀ t67 = some (((j % 128) * 64 : ℕ) : ℤ) := by
    dsimp only [t67]
    have hshr : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) t66 (.const 0)) = some ((j % 128 : ℕ) : ℤ) := by
      have h0 := evalInt_shr64_u (k := 0) (by decide) ht66
      simp only [Nat.cast_zero, pow_zero, Int.ediv_one] at h0
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ ((j % 128 : ℕ) : ℤ))
        (by omega : ((j % 128 : ℕ) : ℤ) < 2 ^ 64)] at h0
      exact h0
    have hand := evalInt_and64_u_const (m := 127) hshr (by omega) (by omega) (by decide) (by decide)
    have hand' : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩)
        (.app2 (.shr ⟨.u, .w64⟩) t66 (.const 0)) (.const 127)) = some ((j % 128 : ℕ) : ℤ) := by
      rw [hand, Option.some.injEq]; exact_mod_cast h127 (j % 128) (Nat.mod_lt _ (by decide))
    rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl64 (by decide) hand', Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hbox_or : ∀ (x : SymTerm) (vx : ℕ), vx < 64 → evalInt wenv M₀ x = some (vx : ℤ) →
      evalInt wenv M₀
        (.app2 (.ibin .or ⟨.u, .w64⟩)
          (.app2 (.ibin .or ⟨.u, .w64⟩)
            (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
              (.app2 (.shl ⟨.u, .w64⟩)
                (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) (.const 63))
                (.const 0)))
            t67)
          (.const 0)) = some (((j % 128) * 64 + vx : ℕ) : ℤ) := by
    intro x vx hvx hx
    have hshr : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) = some (vx : ℤ) := by
      have h0 := evalInt_shr64_u (k := 0) (by decide) hx
      simp only [Nat.cast_zero, pow_zero, Int.ediv_one] at h0
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (vx : ℤ)) (by omega : (vx : ℤ) < 2 ^ 64)] at h0
      exact h0
    have hand := evalInt_and64_u_const (m := 63) hshr (by omega) (by omega) (by decide) (by decide)
    have hand' : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩)
        (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) (.const 63)) = some (vx : ℤ) := by
      rw [hand, Option.some.injEq]; exact_mod_cast h63 vx hvx
    have hshl : evalInt wenv M₀ (.app2 (.shl ⟨.u, .w64⟩)
        (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) (.const 63)) (.const 0)) =
        some (vx : ℤ) := by
      have h0 := evalInt_shl64 (bas := .u) (k := 0) (by decide) hand'
      simp only [Nat.cast_zero, pow_zero, mul_one] at h0
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (vx : ℤ)) (by omega : (vx : ℤ) < 2 ^ 64)] at h0
      exact h0
    have ho1' : evalInt wenv M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩)
          (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) (.const 63)) (.const 0))) =
        some (vx : ℤ) := by
      rw [evalInt_or64_u (evalInt_const _ _ _) hshl (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
      simp
    have ho2' : evalInt wenv M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩)
            (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) x (.const 0)) (.const 63)) (.const 0)))
        t67) = some (((j % 128) * 64 + vx : ℕ) : ℤ) := by
      rw [evalInt_or64_u ho1' ht67 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
      exact_mod_cast or_mul64 (q := j % 128) hvx
    have hlt_or : ((j % 128) * 64 + vx : ℕ) < 2 ^ 64 := by omega
    rw [evalInt_or64_u ho2' (evalInt_const _ _ _) (Int.natCast_nonneg _) (by exact_mod_cast hlt_or) (by decide) (by decide), Option.some.injEq]
    simp only [Int.toNat_natCast, Int.toNat_zero, Nat.or_zero]
  refine ⟨ht61, ht63, ht64, fun hd64 => hbox_or t65 d hd64 ht65, fun hd64 => ?_⟩
  have ht78 : evalInt wenv M₀ t78 = some ((d - 64 : ℕ) : ℤ) := by
    dsimp only [t78]; rw [evalInt_sub64 ht65 (evalInt_const _ _ _), Option.some.injEq]
    have : (d : ℤ) - 64 = ((d - 64 : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  exact hbox_or t78 (d - 64) (by omega) ht78

theorem all_structural :
    summary.BoxAllStructuralUnder (memSpec (𝕜 := 𝕜)) (fun L _ _ => CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) where
  view_forms := view_forms
  output_places := by
    intro L M₀ M₁ sz s i cuts hC hL hT hM hSp hpre hcuts hwp hcr hpres layout hlay view hview f_layout hfl idx
    dsimp only [MemSpec.of, memSpec] at sz
    have F := extract_pre_facts hC hT hSp hpre
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases List.mem_cons.mp hview with rfl | hview
    · injection hfl with hfl_eq; subst hfl_eq
      rcases idx with ⟨eb, eh, ei, ed, ⟨⟩⟩
      dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name,
        h_mdQa_st1_str, h_mdQa_st2_str, h_mdQa_st1_val, h_mdQa_st2_val]
    · rcases List.mem_cons.mp hview with rfl | hview
      · injection hfl with hfl_eq; subst hfl_eq
        rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
        obtain ⟨m, hm, _, _, _, _, s0, s1, s2, hs, _⟩ := F.hmdK (Nat.lt_of_le_of_lt (Nat.zero_le _) eb.isLt)
        dsimp only [MemSpec.of, memSpec, TensorLayout.withBox]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p10Name,
          TensorLayout.withBox,
          h_mdK_st0_str, h_mdK_st1_str, h_mdK_st2_str, h_mdK_st3_str,
          h_mdK_st0_val, h_mdK_st1_val, h_mdK_st2_val, h_mdK_st3_val, hm, hs]
      · rcases List.mem_cons.mp hview with rfl | hnil
        · injection hfl with hfl_eq; subst hfl_eq
          rcases idx with ⟨eb, ej, eg, ee, ⟨⟩⟩
          obtain ⟨m, hm, _, _, _, _, s0, s1, s2, hs, _⟩ := F.hmdV (Nat.lt_of_le_of_lt (Nat.zero_le _) eb.isLt)
          dsimp only [MemSpec.of, memSpec, TensorLayout.withBox]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p11Name,
            TensorLayout.withBox,
            h_mdV_st0_str, h_mdV_st1_str, h_mdV_st2_str, h_mdV_st3_str,
            h_mdV_st0_val, h_mdV_st1_val, h_mdV_st2_val, h_mdV_st3_val, hm, hs]
        · cases hnil
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts hC _ hT _ hSp hpre _ => writes_land_under hC hT hSp hpre
  read_events_land := fun L M₀ sz s i cuts hC _ hT _ hSp hpre _ => read_events_land_under hC hT hSp hpre
  one_writer := fun L M₀ sz s i cuts _ _ _ _ _ _ _ hwp => one_writer_under hwp
  elements_written := by
    intro k hk L M₀ sz s i cuts hC hL hT hM hSp hpre hcuts layout hlay view hview idx
    dsimp only [MemSpec.of, memSpec] at sz
    have F := extract_pre_facts hC hT hSp hpre
    dsimp only [MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    match k with
    | 0 =>
      exfalso
      have htrue : summary.isAtomicAccumView 0 = true := by rw [summary_eq]; decide
      rw [htrue] at hk; exact Bool.noConfusion hk
    | 1 =>
      -- mdK (view 1, tmap 640): covered by Writes 4 (d < 64) and 5 (64 ≤ d < 128)
      injection hview with hv_eq; subst hv_eq
      rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      have hj_sk : ej.val < preSk L := Nat.lt_of_lt_of_eq ej.isLt (F.hseq_k eb)
      have hd_128 : ed.val < 128 := Nat.lt_of_lt_of_eq ed.isLt F.hD
      have hb_lt : eb.val < 2 ^ 31 := lt_trans eb.isLt F.hB_lt
      have hj_lt : ej.val < 2 ^ 31 := lt_trans hj_sk F.hsk_lt
      have hg_lt : eg.val < 2 ^ 31 := lt_trans eg.isLt F.hHk_lt
      obtain ⟨m, hm, _, hdims, _, _, _⟩ := F.hmdK (Nat.lt_of_le_of_lt (Nat.zero_le _) eb.isLt)
      set cid : Dim3 := ⟨ej.val / 128, eg.val, eb.val⟩
      have hgrid : InGrid L 384 cid 128 := by
        refine ⟨?_, ?_, ?_, by decide⟩
        · rw [F.hgx]; dsimp [cid]; omega
        · rw [F.hgy]; exact eg.isLt
        · rw [F.hgz]; exact eb.isLt
      have ⟨ht61, ht63, ht64, ht68_fn, ht79_fn⟩ := eval_tma_writer_terms (L := L) (M₀ := M₀) (cuts := cuts)
        hb_lt hj_lt hg_lt hd_128
      by_cases hd64 : ed.val < 64
      · set box : ℕ := (ej.val % 128) * 64 + ed.val
        have hbox : box < 8192 := by dsimp [box]; omega
        have ⟨_, ht37, _, ht41, ht45, ht48, ht52, _, ht54, ht56, ht58, _, _, _, _, _, _⟩ :=
          eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := 128) (box := box)
            F.hsk_lt F.hHk_lt F.hB_lt (F.hgx ▸ hgrid.1) (F.hgy ▸ hgrid.2.1) (F.hgz ▸ hgrid.2.2.1) hbox
        have hbox_d : box % 64 = ed.val := by dsimp [box]; omega
        have hbox_j : cid.x * 128 + box / 64 = ej.val := by dsimp [cid, box]; omega
        refine ⟨{
            site := 1277, guard := t86, addr := t90, bytes := 2, span := 1,
            elem := { view := 1, indices := [t58, t54, t56, t52] }, loop := none, boxElems := some 8192,
            atomic := false,
            writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)],
            writerThread := SymTerm.const 128, writerInst := [(Var.boxElem, t68)], writerDomain := [t69, t70, t71]
          },
          by rw [summary_eq]; simp, rfl, cid, 128, 0, box, ?_,
          by rw [summary_ntid]; exact hgrid, rfl, hbox, ?_, by simp [runPos], ?_⟩
        · change WriteEventSummary.boxWriterAt _ L M₀ cuts [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ed.val : ℤ)] = _
          simp only [WriteEventSummary.boxWriterAt, List.lookup, BEq.beq, decide_eq_true_eq,
            Var.sreg.injEq, reduceCtorEq, decide_true, decide_false, ↓reduceIte,
            ht61, ht63, ht64, ht68_fn hd64, evalInt_const,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast]
          rfl
        · have g0 := holdsIn_tma_dim_guard (by omega) (by rw [hbox_d]; exact hd_128) ht37
            (evalInt_box_tmapDim (k := 0) hm (by rw [hdims]; rfl))
          have g1 := holdsIn_tma_dim_guard (by rw [hbox_j]; exact hj_lt) (by rw [hbox_j]; exact hj_sk) ht41
            (evalInt_box_tmapDim (k := 1) hm (by rw [hdims]; rfl))
          have g2 := holdsIn_tma_dim_guard hg_lt eg.isLt ht45
            (evalInt_box_tmapDim (k := 2) hm (by rw [hdims]; rfl))
          have g3 := holdsIn_tma_dim_guard hb_lt eb.isLt ht48
            (evalInt_box_tmapDim (k := 3) hm (by rw [hdims]; rfl))
          have h01 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn g0) (evalInt_of_holdsIn g1)).mpr ⟨rfl, rfl⟩
          have h012 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn h01) (evalInt_of_holdsIn g2)).mpr ⟨rfl, rfl⟩
          exact (holdsIn_pbin_and_iff (evalInt_of_holdsIn h012) (evalInt_of_holdsIn g3)).mpr ⟨rfl, rfl⟩
        · change Option.map (fun v => bumpLast v _) _ = some [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ed.val : ℤ)]
          simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
            ht58, ht54, ht56, ht52, Option.bind_some, Option.pure_def,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
            Option.some.injEq, List.cons.injEq, and_true]
          exact ⟨rfl, by exact_mod_cast hbox_j, rfl, by exact_mod_cast hbox_d⟩
      · set box : ℕ := (ej.val % 128) * 64 + (ed.val - 64)
        have hbox : box < 8192 := by dsimp [box]; omega
        have ⟨_, _, ht72, ht41, ht45, ht48, _, _, ht54, ht56, ht58, ht75, _, _, _, _, _⟩ :=
          eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := 128) (box := box)
            F.hsk_lt F.hHk_lt F.hB_lt (F.hgx ▸ hgrid.1) (F.hgy ▸ hgrid.2.1) (F.hgz ▸ hgrid.2.2.1) hbox
        have hbox_d : 64 + box % 64 = ed.val := by dsimp [box]; omega
        have hbox_j : cid.x * 128 + box / 64 = ej.val := by dsimp [cid, box]; omega
        refine ⟨{
            site := 1279, guard := t91, addr := t92, bytes := 2, span := 1,
            elem := { view := 1, indices := [t58, t54, t56, t75] }, loop := none, boxElems := some 8192,
            atomic := false,
            writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)],
            writerThread := SymTerm.const 128, writerInst := [(Var.boxElem, t79)], writerDomain := [t80, t81, t82]
          },
          by rw [summary_eq]; simp, rfl, cid, 128, 0, box, ?_,
          by rw [summary_ntid]; exact hgrid, rfl, hbox, ?_, by simp [runPos], ?_⟩
        · change WriteEventSummary.boxWriterAt _ L M₀ cuts [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ed.val : ℤ)] = _
          simp only [WriteEventSummary.boxWriterAt, List.lookup, BEq.beq, decide_eq_true_eq,
            Var.sreg.injEq, reduceCtorEq, decide_true, decide_false, ↓reduceIte,
            ht61, ht63, ht64, ht79_fn (by omega), evalInt_const,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast]
          rfl
        · have g0 := holdsIn_tma_dim_guard (by omega) (by rw [hbox_d]; exact hd_128) ht72
            (evalInt_box_tmapDim (k := 0) hm (by rw [hdims]; rfl))
          have g1 := holdsIn_tma_dim_guard (by rw [hbox_j]; exact hj_lt) (by rw [hbox_j]; exact hj_sk) ht41
            (evalInt_box_tmapDim (k := 1) hm (by rw [hdims]; rfl))
          have g2 := holdsIn_tma_dim_guard hg_lt eg.isLt ht45
            (evalInt_box_tmapDim (k := 2) hm (by rw [hdims]; rfl))
          have g3 := holdsIn_tma_dim_guard hb_lt eb.isLt ht48
            (evalInt_box_tmapDim (k := 3) hm (by rw [hdims]; rfl))
          have h01 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn g0) (evalInt_of_holdsIn g1)).mpr ⟨rfl, rfl⟩
          have h012 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn h01) (evalInt_of_holdsIn g2)).mpr ⟨rfl, rfl⟩
          exact (holdsIn_pbin_and_iff (evalInt_of_holdsIn h012) (evalInt_of_holdsIn g3)).mpr ⟨rfl, rfl⟩
        · change Option.map (fun v => bumpLast v _) _ = some [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ed.val : ℤ)]
          simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
            ht58, ht54, ht56, ht75, Option.bind_some, Option.pure_def,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
            Option.some.injEq, List.cons.injEq, and_true]
          exact ⟨rfl, by exact_mod_cast hbox_j, rfl, by exact_mod_cast hbox_d⟩
    | 2 =>
      -- mdV (view 2, tmap 768): covered by Writes 2 (e < 64) and 3 (64 ≤ e < 128)
      injection hview with hv_eq; subst hv_eq
      rcases idx with ⟨eb, ej, eg, ee, ⟨⟩⟩
      have hj_sk : ej.val < preSk L := Nat.lt_of_lt_of_eq ej.isLt (F.hseq_k eb)
      have he_128 : ee.val < 128 := Nat.lt_of_lt_of_eq ee.isLt F.hDv
      have hb_lt : eb.val < 2 ^ 31 := lt_trans eb.isLt F.hB_lt
      have hj_lt : ej.val < 2 ^ 31 := lt_trans hj_sk F.hsk_lt
      have hg_lt : eg.val < 2 ^ 31 := lt_trans eg.isLt F.hHk_lt
      obtain ⟨m, hm, _, hdims, _, _, _⟩ := F.hmdV (Nat.lt_of_le_of_lt (Nat.zero_le _) eb.isLt)
      set cid : Dim3 := ⟨ej.val / 128, eg.val, eb.val⟩
      have hgrid : InGrid L 384 cid 128 := by
        refine ⟨?_, ?_, ?_, by decide⟩
        · rw [F.hgx]; dsimp [cid]; omega
        · rw [F.hgy]; exact eg.isLt
        · rw [F.hgz]; exact eb.isLt
      have ⟨ht61, ht63, ht64, ht68_fn, ht79_fn⟩ := eval_tma_writer_terms (L := L) (M₀ := M₀) (cuts := cuts)
        hb_lt hj_lt hg_lt he_128
      by_cases he64 : ee.val < 64
      · set box : ℕ := (ej.val % 128) * 64 + ee.val
        have hbox : box < 8192 := by dsimp [box]; omega
        have ⟨_, ht37, _, ht41, ht45, ht48, ht52, _, ht54, ht56, ht58, _, _, _, _, _, _⟩ :=
          eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := 128) (box := box)
            F.hsk_lt F.hHk_lt F.hB_lt (F.hgx ▸ hgrid.1) (F.hgy ▸ hgrid.2.1) (F.hgz ▸ hgrid.2.2.1) hbox
        have hbox_e : box % 64 = ee.val := by dsimp [box]; omega
        have hbox_j : cid.x * 128 + box / 64 = ej.val := by dsimp [cid, box]; omega
        refine ⟨{
            site := 1250, guard := t51, addr := t60, bytes := 2, span := 1,
            elem := { view := 2, indices := [t58, t54, t56, t52] }, loop := none, boxElems := some 8192,
            atomic := false,
            writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)],
            writerThread := SymTerm.const 128, writerInst := [(Var.boxElem, t68)], writerDomain := [t69, t70, t71]
          },
          by rw [summary_eq]; simp, rfl, cid, 128, 0, box, ?_,
          by rw [summary_ntid]; exact hgrid, rfl, hbox, ?_, by simp [runPos], ?_⟩
        · change WriteEventSummary.boxWriterAt _ L M₀ cuts [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ee.val : ℤ)] = _
          simp only [WriteEventSummary.boxWriterAt, List.lookup, BEq.beq, decide_eq_true_eq,
            Var.sreg.injEq, reduceCtorEq, decide_true, decide_false, ↓reduceIte,
            ht61, ht63, ht64, ht68_fn he64, evalInt_const,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast]
          rfl
        · have g0 := holdsIn_tma_dim_guard (by omega) (by rw [hbox_e]; exact he_128) ht37
            (evalInt_box_tmapDim (k := 0) hm (by rw [hdims]; rfl))
          have g1 := holdsIn_tma_dim_guard (by rw [hbox_j]; exact hj_lt) (by rw [hbox_j]; exact hj_sk) ht41
            (evalInt_box_tmapDim (k := 1) hm (by rw [hdims]; rfl))
          have g2 := holdsIn_tma_dim_guard hg_lt eg.isLt ht45
            (evalInt_box_tmapDim (k := 2) hm (by rw [hdims]; rfl))
          have g3 := holdsIn_tma_dim_guard hb_lt eb.isLt ht48
            (evalInt_box_tmapDim (k := 3) hm (by rw [hdims]; rfl))
          have h01 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn g0) (evalInt_of_holdsIn g1)).mpr ⟨rfl, rfl⟩
          have h012 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn h01) (evalInt_of_holdsIn g2)).mpr ⟨rfl, rfl⟩
          exact (holdsIn_pbin_and_iff (evalInt_of_holdsIn h012) (evalInt_of_holdsIn g3)).mpr ⟨rfl, rfl⟩
        · change Option.map (fun v => bumpLast v _) _ = some [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ee.val : ℤ)]
          simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
            ht58, ht54, ht56, ht52, Option.bind_some, Option.pure_def,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
            Option.some.injEq, List.cons.injEq, and_true]
          exact ⟨rfl, by exact_mod_cast hbox_j, rfl, by exact_mod_cast hbox_e⟩
      · set box : ℕ := (ej.val % 128) * 64 + (ee.val - 64)
        have hbox : box < 8192 := by dsimp [box]; omega
        have ⟨_, _, ht72, ht41, ht45, ht48, _, _, ht54, ht56, ht58, ht75, _, _, _, _, _⟩ :=
          eval_tma_box8192_coords (cuts := cuts) (L := L) (M₀ := M₀) (cid := cid) (t := 128) (box := box)
            F.hsk_lt F.hHk_lt F.hB_lt (F.hgx ▸ hgrid.1) (F.hgy ▸ hgrid.2.1) (F.hgz ▸ hgrid.2.2.1) hbox
        have hbox_e : 64 + box % 64 = ee.val := by dsimp [box]; omega
        have hbox_j : cid.x * 128 + box / 64 = ej.val := by dsimp [cid, box]; omega
        refine ⟨{
            site := 1252, guard := t74, addr := t77, bytes := 2, span := 1,
            elem := { view := 2, indices := [t58, t54, t56, t75] }, loop := none, boxElems := some 8192,
            atomic := false,
            writerCta := [(Var.sreg (SReg.ctaidZ), t61), (Var.sreg (SReg.ctaidX), t63), (Var.sreg (SReg.ctaidY), t64)],
            writerThread := SymTerm.const 128, writerInst := [(Var.boxElem, t79)], writerDomain := [t80, t81, t82]
          },
          by rw [summary_eq]; simp, rfl, cid, 128, 0, box, ?_,
          by rw [summary_ntid]; exact hgrid, rfl, hbox, ?_, by simp [runPos], ?_⟩
        · change WriteEventSummary.boxWriterAt _ L M₀ cuts [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ee.val : ℤ)] = _
          simp only [WriteEventSummary.boxWriterAt, List.lookup, BEq.beq, decide_eq_true_eq,
            Var.sreg.injEq, reduceCtorEq, decide_true, decide_false, ↓reduceIte,
            ht61, ht63, ht64, ht79_fn (by omega), evalInt_const,
            Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast]
          rfl
        · have g0 := holdsIn_tma_dim_guard (by omega) (by rw [hbox_e]; exact he_128) ht72
            (evalInt_box_tmapDim (k := 0) hm (by rw [hdims]; rfl))
          have g1 := holdsIn_tma_dim_guard (by rw [hbox_j]; exact hj_lt) (by rw [hbox_j]; exact hj_sk) ht41
            (evalInt_box_tmapDim (k := 1) hm (by rw [hdims]; rfl))
          have g2 := holdsIn_tma_dim_guard hg_lt eg.isLt ht45
            (evalInt_box_tmapDim (k := 2) hm (by rw [hdims]; rfl))
          have g3 := holdsIn_tma_dim_guard hb_lt eb.isLt ht48
            (evalInt_box_tmapDim (k := 3) hm (by rw [hdims]; rfl))
          have h01 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn g0) (evalInt_of_holdsIn g1)).mpr ⟨rfl, rfl⟩
          have h012 := (holdsIn_pbin_and_iff (evalInt_of_holdsIn h01) (evalInt_of_holdsIn g2)).mpr ⟨rfl, rfl⟩
          exact (holdsIn_pbin_and_iff (evalInt_of_holdsIn h012) (evalInt_of_holdsIn g3)).mpr ⟨rfl, rfl⟩
        · change Option.map (fun v => bumpLast v _) _ = some [(eb.val : ℤ), (ej.val : ℤ), (eg.val : ℤ), (ee.val : ℤ)]
          simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
            ht58, ht54, ht56, ht75, Option.bind_some, Option.pure_def,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
            Option.some.injEq, List.cons.injEq, and_true]
          exact ⟨rfl, by exact_mod_cast hbox_j, rfl, by exact_mod_cast hbox_e⟩
    | k + 3 =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview
      cases hview

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Structural
