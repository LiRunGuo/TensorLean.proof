import FA3.FlashAttnBwdPreprocess.sm90_86c56b7081.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `FlashAttnBwdPreprocess`
(`86c56b7081`, `kBlockM=80`, `kHeadDim=128`, `sm90`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN7cutlass13device_kernelIN5flash22FlashAttnBwdPreprocessIN4cute5tupleIJNS3_1CILi80EEENS5_ILi128EEEEEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
  (FlashAttnBwdPreprocess_spec FlashAttnBwdPreprocess_In FlashAttnBwdPreprocess_State)

namespace FA_3.FlashAttnBwdPreprocess.«86c56b7081».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 4294967280))
private def t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 0))
private def t3 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t4 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80))
private def t5 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t6 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 4)
private def t7 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t3)) (t4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (t5))) (t7)) (SymTerm.const 2))
private def t9 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t11 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t12 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 80)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (t13)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 320)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 320)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t11)) (t13)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 64)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t11)) (t13)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 128)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t11)) (t13)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 192)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t11)) (t13)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 256)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
private def t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 79)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 79)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.const 1717986919)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t4) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.tid)))
private def t37 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (t37)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 4)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 10240)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 192 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 200 (Width.w64))) (t5))) (SymTerm.const 2))
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 10240)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 4)
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t41) (t42)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const (-4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 512))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4))
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 40960)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 40960)
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 16)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t41)) (t42)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 8)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 16)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 4096)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1024) (t41)) (t42)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 4096)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.const 16)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1026) (t41)) (t42)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 4104)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.const 16)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 8192)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2048) (t41)) (t42)
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 8192)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.const 16)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2050) (t41)) (t42)
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 8200)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 16)
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 12288)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3072) (t41)) (t42)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 12288)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t67) (SymTerm.const 16)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3074) (t41)) (t42)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 12296)
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t70) (SymTerm.const 16)
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 16384)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4096) (t41)) (t42)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 16384)
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t74) (SymTerm.const 16)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4098) (t41)) (t42)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 16392)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t77) (SymTerm.const 16)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 20480)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 5120) (t41)) (t42)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 20480)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t81) (SymTerm.const 16)
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 5122) (t41)) (t42)
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 20488)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t84) (SymTerm.const 16)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 24576)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6144) (t41)) (t42)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 24576)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t88) (SymTerm.const 16)
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6146) (t41)) (t42)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 24584)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 16)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 28672)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 7168) (t41)) (t42)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 28672)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.const 16)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 7170) (t41)) (t42)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 28680)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t98) (SymTerm.const 16)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 32768)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8192) (t41)) (t42)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 32768)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t102) (SymTerm.const 16)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8194) (t41)) (t42)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 32776)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t105) (SymTerm.const 16)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 36864)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 9216) (t41)) (t42)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 36864)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t109) (SymTerm.const 16)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 9218) (t41)) (t42)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 36872)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t112) (SymTerm.const 16)
private def t114 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 208 (Width.w32)))
private def t115 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967216) (SymTerm.var (Var.param 8 (Width.w32)))
private def t116 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 3)
private def t117 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t6) (t115)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t116) (SymTerm.var (Var.param 12 (Width.w32))))
private def t118 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t116)
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t3)) (t118)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t5))
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80)) (t7)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t122)
private def t124 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t7)
private def t125 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t118)
private def t126 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.var (Var.param 12 (Width.w32)))
private def t127 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t124) (SymTerm.const 16)) (t115)) (t126)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.const 16)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t128) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
private def t130 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t124) (SymTerm.const 32)) (t115)) (t126)
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.const 32)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t131) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
private def t133 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t124) (SymTerm.const 48)) (t115)) (t126)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.const 48)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t134) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
private def t136 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 64)) (t115)
private def t137 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t136) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.var (Var.param 12 (Width.w32)))))
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.const 64)
private def t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t138) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t3)) (t118)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t5))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t120) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t128) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t131) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t134) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
private def t145 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t136) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t116) (SymTerm.var (Var.param 12 (Width.w32)))))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t138) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))

private theorem summary_eq : summary =
  { ntid := 256
    params := [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64), (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64), (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64), (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32), (16, Width.w32), (224, Width.w64), (20, Width.w32), (176, Width.w32), (180, Width.w32), (184, Width.w32), (232, Width.w64)]
    writes := [
  { site := 526
    guard := t2
    addr := t8
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t10, t14] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t15), (Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18)]
    writerThread := t20
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t20) (SymTerm.const 4))) (SymTerm.const 4))] },
  { site := 528
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 64)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t10, t21] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t15), (Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18)]
    writerThread := t23
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 4))) (SymTerm.const 4))] },
  { site := 530
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t10, t24] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t15), (Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18)]
    writerThread := t26
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 4))) (SymTerm.const 4))] },
  { site := 532
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 192)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t10, t27] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t15), (Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18)]
    writerThread := t29
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t29) (SymTerm.const 4))) (SymTerm.const 4))] },
  { site := 534
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t10, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t15), (Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18)]
    writerThread := t32
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.const 4))) (SymTerm.const 4))] },
  { site := 565
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t33) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967216) (t34)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.const 5)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t35) (SymTerm.const 31))) (SymTerm.const 80)) (t34)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (t5))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t9, t10, t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t18), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t39
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 4))] },
  { site := 582
    guard := SymTerm.const 1
    addr := t40
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t47
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 16))] },
  { site := 582
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t48) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t48) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t50
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t50) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t50) (SymTerm.const 16))] },
  { site := 583
    guard := SymTerm.const 1
    addr := t51
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t52) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t52) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t54
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 16))] },
  { site := 583
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t51) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t57
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 16))] },
  { site := 584
    guard := SymTerm.const 1
    addr := t58
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t59) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t59) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t61
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 16))] },
  { site := 584
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t62) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t62) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t64
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.const 16))] },
  { site := 585
    guard := SymTerm.const 1
    addr := t65
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t66) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t66) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t68
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t67) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 16))] },
  { site := 585
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t65) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t71
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t70) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 16))] },
  { site := 586
    guard := SymTerm.const 1
    addr := t72
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t73) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t73) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t75
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t74) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 16))] },
  { site := 586
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t72) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t76) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t76) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t78
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t77) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.const 16))] },
  { site := 587
    guard := SymTerm.const 1
    addr := t79
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t82
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t82) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t81) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t82) (SymTerm.const 16))] },
  { site := 587
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t79) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t83) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t83) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t85
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t85) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t84) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t85) (SymTerm.const 16))] },
  { site := 588
    guard := SymTerm.const 1
    addr := t86
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t89
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t89) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t88) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t89) (SymTerm.const 16))] },
  { site := 588
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t90) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t90) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t92
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 16))] },
  { site := 589
    guard := SymTerm.const 1
    addr := t93
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t94) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t94) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t96
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t96) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t96) (SymTerm.const 16))] },
  { site := 589
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t93) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t99
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t98) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 16))] },
  { site := 590
    guard := SymTerm.const 1
    addr := t100
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t101) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t101) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t103
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t103) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t102) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t103) (SymTerm.const 16))] },
  { site := 590
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t100) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t106
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t106) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t105) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t106) (SymTerm.const 16))] },
  { site := 591
    guard := SymTerm.const 1
    addr := t107
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t108) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t108) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t110
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t110) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t109) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t110) (SymTerm.const 16))] },
  { site := 591
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t107) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t9, t10, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t111) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t111) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t113
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t113) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t112) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t113) (SymTerm.const 16))] },
  { site := 605
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 208 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 3, indices := [SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t9) (t114)), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t9) (t114), t10] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t15), (Var.sreg (SReg.ctaidX), t16), (Var.sreg (SReg.ctaidY), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 4))]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] }
  ]
    reads := [
  { site := 38
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t33) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (t115)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t5))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 2, indices := [t9, t10, t38] }) 1
    cells := [] },
  { site := 70
    guard := t117
    addr := t121
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t14, t10, t122] }) 4
    cells := [] },
  { site := 70
    guard := t117
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t121) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t14, t10, t123] }) 4
    cells := [] },
  { site := 89
    guard := t127
    addr := t129
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t21, t10, t122] }) 4
    cells := [] },
  { site := 89
    guard := t127
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t129) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t21, t10, t123] }) 4
    cells := [] },
  { site := 107
    guard := t130
    addr := t132
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t24, t10, t122] }) 4
    cells := [] },
  { site := 107
    guard := t130
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t132) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t24, t10, t123] }) 4
    cells := [] },
  { site := 123
    guard := t133
    addr := t135
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t27, t10, t122] }) 4
    cells := [] },
  { site := 123
    guard := t133
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t135) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t27, t10, t123] }) 4
    cells := [] },
  { site := 141
    guard := t137
    addr := t139
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t30, t10, t122] }) 4
    cells := [] },
  { site := 141
    guard := t137
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t139) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t9, t30, t10, t123] }) 4
    cells := [] },
  { site := 156
    guard := t117
    addr := t141
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t14, t10, t122] }) 4
    cells := [] },
  { site := 156
    guard := t117
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t141) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t14, t10, t123] }) 4
    cells := [] },
  { site := 171
    guard := t127
    addr := t142
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t21, t10, t122] }) 4
    cells := [] },
  { site := 171
    guard := t127
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t142) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t21, t10, t123] }) 4
    cells := [] },
  { site := 184
    guard := t130
    addr := t143
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t24, t10, t122] }) 4
    cells := [] },
  { site := 184
    guard := t130
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t143) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t24, t10, t123] }) 4
    cells := [] },
  { site := 198
    guard := t133
    addr := t144
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t27, t10, t122] }) 4
    cells := [] },
  { site := 198
    guard := t133
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t144) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t27, t10, t123] }) 4
    cells := [] },
  { site := 214
    guard := t145
    addr := t146
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t30, t10, t122] }) 4
    cells := [] },
  { site := 214
    guard := t145
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t9, t30, t10, t123] }) 4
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

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t none 0) where
  tid := rfl
  ctaidX := rfl
  ctaidY := rfl
  ctaidZ := rfl
  param _ _ := rfl

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜)
    {o : Nat} {w : Width} {z : ℤ} (hl : MemRead.load L.param o w = some (.int z)) :
    evalInt env M₀ (.var (.param o w)) = some z := by
  rw [evalInt, SymTerm.evalVal, he.param, hl]

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem signedBits_of_lt_half {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    signedBits .w32 x = x := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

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

private theorem mod64_stride3 (ptr s1 s2 y z i : ℤ) :
    (ptr + (((s1 * y % 2 ^ 64 + i) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (i + y * signedBits .w64 s1 + z * signedBits .w64 s2) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem mod64_stride3_alt (ptr s1 s2 y z i j : ℤ) :
    (ptr + ((((s1 * y % 2 ^ 64 + i) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 + j) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (y * signedBits .w64 s1 + z * signedBits .w64 s2 + (i + j)) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem mod64_dqa_base (ptr s1 s2 y z i : ℤ) :
    (ptr + (((i + s1 * y % 2 ^ 64) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (z * signedBits .w64 s2 + y * signedBits .w64 s1 + i) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem mod64_bf16_off (sh sb y z col : ℤ) :
    ((sh * y % 2 ^ 64 + col) % 2 ^ 64 + sb * z % 2 ^ 64) % 2 ^ 64 =
      (signedBits .w64 sh * y + col + signedBits .w64 sb * z) % 2 ^ 64 := by
  have h1 : (sh * y) % 2 ^ 64 = (signedBits .w64 sh * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sh, ← Int.mul_emod]
  have h2 : (sb * z) % 2 ^ 64 = (signedBits .w64 sb * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sb, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]

private theorem mod64_bf16_addr (ptr sr sh sb row y z col : ℤ) :
    (ptr + (((signedBits .w64 sh * y + col + signedBits .w64 sb * z) % 2 ^ 64 + row * sr % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (row * signedBits .w64 sr + y * signedBits .w64 sh + z * signedBits .w64 sb + col + 0) * 2) % 2 ^ 64 := by
  have hr : (row * sr) % 2 ^ 64 = (row * signedBits .w64 sr) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod sr, ← Int.mul_emod]
  rw [hr]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem bf16_addr_mod8 {p sr sh sb row y z col k : ℤ}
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

private theorem dqa_addr_mod8 {p s1 s2 y z i d k : ℤ}
    (hp : p % 16 = 0) (hs1 : s1 % 2 = 0) (hs2 : s2 % 2 = 0) (hd : d % 2 = 0) :
    ((p + (y * s1 + z * s2 + i * 128 + (d + k)) * 4) - k * 4) % 8 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨q1, rfl⟩ : 2 ∣ s1 := Int.dvd_of_emod_eq_zero hs1
  obtain ⟨q2, rfl⟩ : 2 ∣ s2 := Int.dvd_of_emod_eq_zero hs2
  obtain ⟨qd, rfl⟩ : 2 ∣ d := Int.dvd_of_emod_eq_zero hd
  have heq : (16 * qp + (y * (2 * q1) + z * (2 * q2) + i * 128 + (2 * qd + k)) * 4) - k * 4 =
      8 * (2 * qp + y * q1 + z * q2 + i * 64 + qd) := by ring
  rw [heq, Int.mul_emod_right]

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

private theorem evalInt_cvt_u64_u32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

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
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false]
  have hyne : y ≠ 0 := by omega
  simp only [hyne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / y := Int.ediv_nonneg hx0 (by omega)
  have hqle : x / y ≤ x := Int.ediv_le_self y hx0
  omega

private theorem evalInt_rem_u64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) (hy0 : 0 < y) (hylt : y < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false]
  have hyne : y ≠ 0 := by omega
  simp only [hyne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
  have hrlt : x % y < y := Int.emod_lt_of_pos x hy0
  omega

private theorem evalInt_div_s64_term {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x d : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 63 ≤ x) := by omega
  have hd' : ¬ (2 ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_rem_s64_term {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x d : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, reduceCtorEq, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 63 ≤ x) := by omega
  have hd' : ¬ (2 ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

private theorem evalInt_shr_u32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_shr_s32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 32)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  simp only [hx', ↓reduceIte]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_shr_u64_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : Nat) (kz : ℤ) (hkz : kz = k) (hk : k ≤ 64)
    {a : SymTerm} {x : ℤ} (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) a (.const kz)) = some (x / (2 ^ k : ℤ)) := by
  subst hkz
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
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

private theorem evalInt_bitpack_row16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {r : ℕ}
    (ha : evalInt env M₀ a = some ((r : ℤ) * 4)) (hr0 : 0 ≤ r) (hrlt : r < 1024) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩)
          (.app2 (.ibin .and ⟨.u, .w64⟩)
            (.app2 (.shr ⟨.u, .w64⟩) a (.const 2)) (.const 15))
          (.const 4)))
      (.const 0)) = some (((r % 16) * 16 : ℕ) : ℤ) := by
  have hsh := evalInt_shr_u64_lit 2 2 rfl (by decide) ha (by omega) (by omega)
  have hsh' : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) a (.const 2)) = some (r : ℤ) := by
    rw [hsh]; congr 1; omega
  have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) a (.const 2)) (.const 15)) =
      some ((r % 16 : ℕ) : ℤ) := by
    rw [evalInt_and64_u hsh' (by omega) (by omega) (by decide) (by decide)]
    congr 1; have h15 : (15 : ℤ).toNat = 2 ^ 4 - 1 := by decide
    rw [Int.toNat_natCast, h15, Nat.and_two_pow_sub_one_eq_mod]
  have hsl : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩)
      (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) a (.const 2)) (.const 15)) (.const 4)) =
      some (((r % 16) * 16 : ℕ) : ℤ) := by
    rw [evalInt_shl64_lit (bas := .u) 4 4 rfl (by decide) hand]; congr 1; omega
  have hor1 := evalInt_or64_u (evalInt_const env M₀ 0) hsl (by decide) (by decide) (by omega) (by omega)
  have hor1' : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
      (.app2 (.shl ⟨.u, .w64⟩)
        (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) a (.const 2)) (.const 15))
        (.const 4))) = some (((r % 16) * 16 : ℕ) : ℤ) := by
    rw [hor1]; congr 1; simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or]
  have hor2 := evalInt_or64_u hor1' (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)
  rw [hor2]; congr 1; simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero]

private theorem evalInt_setp_s32_lt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) a b) = some (if x < y then 1 else 0) := by
  rw [evalInt_setp_lt_s32 ha hb]
  congr 1; rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]

private theorem evalInt_setp_s32_ne {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) a b) = some (if x ≠ y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_s32_gt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) a b) = some (if y < x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_setp_s64_eq0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, Width.bits, toSigned, ↓reduceIte,
    decide_eq_true_eq, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_pbin_or_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {p q : Prop} [Decidable p] [Decidable q]
    (ha : evalInt env M₀ a = some (if p then 1 else 0))
    (hb : evalInt env M₀ b = some (if q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .or) a b) = some (if p ∨ q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem evalInt_pbin_and_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {p q : Prop} [Decidable p] [Decidable q]
    (ha : evalInt env M₀ a = some (if p then 1 else 0))
    (hb : evalInt env M₀ b = some (if q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if p ∧ q then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_pbin, Fn2.eval, Option.map_some]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {p : Prop} [Decidable p]
    (ha : evalInt env M₀ a = some (if p then 1 else 0)) :
    evalInt env M₀ (.app1 .pnot a) = some (if ¬ p then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_pnot, Fn1.eval, Option.map_some]
  by_cases hp : p <;> simp [hp]

private theorem evalInt_zbin_emod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M₀ a = some x) (hd : d ≠ 0) :
    evalInt env M₀ (.app2 (.zbin .emod .int) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, hd]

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
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"shape_O[0]", _, 8, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_LSE", _, 120, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_LSE[1]", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_LSE[2]", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_O[1]", _, 12, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_O", _, 0, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_O[2]", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_O[3]", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_O[0]", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_dO", _, 48, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dO[2]", _, 64, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dO[3]", _, 72, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dO[0]", _, 56, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_dPsum", _, 80, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dPsum[1]", _, 104, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dPsum[2]", _, 112, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_LSE_log2", _, 144, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_LSE_log2[1]", _, 152, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_LSE_log2[2]", _, 160, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"ptr_dQaccum", _, 168, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dQaccum[1]", _, 192, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"stride_dQaccum[2]", _, 200, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"dq_semaphore", _, 216, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"num_batch", _, 208, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_O[2]", _, 16, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"cu_seqlens", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_O[3]", _, 20, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_dQaccum[0]", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_dQaccum[1]", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"shape_dQaccum[2]", _, 184, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"seqused", _, 232, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM) : Prop where
  hgx : L.nctaid.x = sz.NM
  hgy : L.nctaid.y = sz.H
  hgz : L.nctaid.z = sz.B
  hD  : sz.D = 128
  hDv_pos : 0 < sz.Dv
  hDv_le  : sz.Dv ≤ 128
  hDv_mod8 : sz.Dv % 8 = 0
  hNM_eq : (sz.NM : ℤ) = ((sz.Lq : ℤ) + 79) / 80
  hR  : (sz.R : ℤ) = (sz.NM : ℤ) * 80
  hNM_bound : (sz.NM : ℤ) * 10240 < 2 ^ 31
  hLq_lt : (sz.Lq : ℤ) < 2 ^ 24
  hB_lt  : (sz.B : ℤ) < 2 ^ 31
  hH_lt  : (sz.H : ℤ) < 2 ^ 31
  hLq_eq : paramInt L 8 .w32 = (sz.Lq : ℤ)
  hDv_eq : paramInt L 12 .w32 = (sz.Dv : ℤ)
  hH_eq  : paramInt L 16 .w32 = (sz.H : ℤ)
  hB_eq  : paramInt L 208 .w32 = (sz.B : ℤ)
  hcu0   : paramInt L 224 .w64 = 0
  hseq0  : paramInt L 232 .w64 = 0
  hptrO_align : paramInt L 0 .w64 % 16 = 0
  hptrdO_align : paramInt L 48 .w64 % 16 = 0
  hptrdQ_align : paramInt L 168 .w64 % 16 = 0
  hsO0_mod8 : signedBits .w64 (paramInt L 24 .w64) % 8 = 0
  hsO2_mod8 : signedBits .w64 (paramInt L 32 .w64) % 8 = 0
  hsO3_mod8 : signedBits .w64 (paramInt L 40 .w64) % 8 = 0
  hsdO0_mod8 : signedBits .w64 (paramInt L 56 .w64) % 8 = 0
  hsdO2_mod8 : signedBits .w64 (paramInt L 64 .w64) % 8 = 0
  hsdO3_mod8 : signedBits .w64 (paramInt L 72 .w64) % 8 = 0
  hsdQ1_eq : signedBits .w64 (paramInt L 192 .w64) = (sz.R : ℤ) * 128
  hsdQ2_eq : signedBits .w64 (paramInt L 200 .w64) = (sz.R : ℤ) * 128 * (sz.H : ℤ)
  hsem_bound : paramInt L 216 .w64 ≠ 0 → (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31
  hsem_opt : paramInt L 216 .w64 = 0 → s.dq_semaphore = none
  hload_0   : MemRead.load L.param 0   .w64 = some (.int (paramInt L 0   .w64))
  hint_0    : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hload_8   : MemRead.load L.param 8   .w32 = some (.int (paramInt L 8   .w32))
  hload_12  : MemRead.load L.param 12  .w32 = some (.int (paramInt L 12  .w32))
  hload_16  : MemRead.load L.param 16  .w32 = some (.int (paramInt L 16  .w32))
  hint_16   : MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32)
  hload_24  : MemRead.load L.param 24  .w64 = some (.int (paramInt L 24  .w64))
  hint_24   : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hload_32  : MemRead.load L.param 32  .w64 = some (.int (paramInt L 32  .w64))
  hint_32   : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hload_40  : MemRead.load L.param 40  .w64 = some (.int (paramInt L 40  .w64))
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hload_48  : MemRead.load L.param 48  .w64 = some (.int (paramInt L 48  .w64))
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hload_56  : MemRead.load L.param 56  .w64 = some (.int (paramInt L 56  .w64))
  hint_56   : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hload_64  : MemRead.load L.param 64  .w64 = some (.int (paramInt L 64  .w64))
  hint_64   : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hload_72  : MemRead.load L.param 72  .w64 = some (.int (paramInt L 72  .w64))
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hload_80  : MemRead.load L.param 80  .w64 = some (.int (paramInt L 80  .w64))
  hint_80   : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hload_192 : MemRead.load L.param 192 .w64 = some (.int (paramInt L 192 .w64))
  hint_192  : MemRead.intAt? L.param 192 .w64 = some (paramInt L 192 .w64)
  hload_200 : MemRead.load L.param 200 .w64 = some (.int (paramInt L 200 .w64))
  hint_200  : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64)
  hload_208 : MemRead.load L.param 208 .w32 = some (.int (paramInt L 208 .w32))
  hint_208  : MemRead.intAt? L.param 208 .w32 = some (paramInt L 208 .w32)
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  hp216     : 0 ≤ paramInt L 216 .w64 ∧ paramInt L 216 .w64 < 2 ^ 64
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)

set_option maxHeartbeats 8000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {i : FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (_hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz s := by
  have p0   := hL.intParam_facts (off := 0)   (w := .w64) (by decide) (by decide)
  have p8   := hL.intParam_facts (off := 8)   (w := .w32) (by decide) (by decide)
  have p12  := hL.intParam_facts (off := 12)  (w := .w32) (by decide) (by decide)
  have p16  := hL.intParam_facts (off := 16)  (w := .w32) (by decide) (by decide)
  have p24  := hL.intParam_facts (off := 24)  (w := .w64) (by decide) (by decide)
  have p32  := hL.intParam_facts (off := 32)  (w := .w64) (by decide) (by decide)
  have p40  := hL.intParam_facts (off := 40)  (w := .w64) (by decide) (by decide)
  have p48  := hL.intParam_facts (off := 48)  (w := .w64) (by decide) (by decide)
  have p56  := hL.intParam_facts (off := 56)  (w := .w64) (by decide) (by decide)
  have p64  := hL.intParam_facts (off := 64)  (w := .w64) (by decide) (by decide)
  have p72  := hL.intParam_facts (off := 72)  (w := .w64) (by decide) (by decide)
  have p80  := hL.intParam_facts (off := 80)  (w := .w64) (by decide) (by decide)
  have p104 := hL.intParam_facts (off := 104) (w := .w64) (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have p152 := hL.intParam_facts (off := 152) (w := .w64) (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p168 := hL.intParam_facts (off := 168) (w := .w64) (by decide) (by decide)
  have p192 := hL.intParam_facts (off := 192) (w := .w64) (by decide) (by decide)
  have p200 := hL.intParam_facts (off := 200) (w := .w64) (by decide) (by decide)
  have p208 := hL.intParam_facts (off := 208) (w := .w32) (by decide) (by decide)
  have p216 := hL.intParam_facts (off := 216) (w := .w64) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _,
    h_sem_b, h_sem_is, _, h_novar, h_align, h_dv_pos, h_dv_le, h_str_align,
    h_dqa_al, h_B, h_H, h_Dv, h_D, h_Lq, h_R, h_NM, h_dqa_sh, h_grid, _⟩
  have p224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64)) ∧ MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64) ∧ 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ Width.w64.bits := by
    rcases intParam_of_mem_or_none hL 224 .w64 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, hnone] at h_novar
  have p232 : MemRead.load L.param 232 .w64 = some (.int (paramInt L 232 .w64)) ∧ MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64) ∧ 0 ≤ paramInt L 232 .w64 ∧ paramInt L 232 .w64 < 2 ^ Width.w64.bits := by
    rcases intParam_of_mem_or_none hL 232 .w64 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p224.2.1, hnone] at h_novar
  have p176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32)) ∧ MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32) ∧ 0 ≤ paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 176 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, hnone] at h_R
  have p180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32)) ∧ MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32) ∧ 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 180 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p8.2.1, p16.2.1, p176.2.1, hnone] at h_dqa_sh
  have p184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32)) ∧ MemRead.intAt? L.param 184 .w32 = some (paramInt L 184 .w32) ∧ 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 184 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p8.2.1, p16.2.1, p176.2.1, p180.2.1, p208.2.1, hnone] at h_dqa_sh
  have p20 : MemRead.load L.param 20 .w32 = some (.int (paramInt L 20 .w32)) ∧ MemRead.intAt? L.param 20 .w32 = some (paramInt L 20 .w32) ∧ 0 ≤ paramInt L 20 .w32 ∧ paramInt L 20 .w32 < 2 ^ Width.w32.bits := by
    rcases intParam_of_mem_or_none hL 20 .w32 (by decide) with h | hnone
    · exact h
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p8.2.1, p16.2.1, p176.2.1, p180.2.1, p184.2.1, p208.2.1, hnone] at h_dqa_sh
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, p0.2.1, p8.2.1, p12.2.1, p16.2.1, p20.2.1, p24.2.1, p32.2.1, p40.2.1, p48.2.1, p56.2.1, p64.2.1, p72.2.1, p168.2.1, p176.2.1, p180.2.1, p184.2.1, p192.2.1, p200.2.1, p208.2.1, p216.2.1, p224.2.1, p232.2.1] at h_sem_b h_sem_is h_novar h_align h_dv_pos h_dv_le h_str_align h_dqa_al h_B h_H h_Dv h_D h_Lq h_R h_NM h_dqa_sh h_grid
  have hB_s := signedBits_eq_of_nonneg p208.2.2.1 p208.2.2.2 (Nat.cast_nonneg sz.B) h_B
  have hH_s := signedBits_eq_of_nonneg p16.2.2.1 p16.2.2.2 (Nat.cast_nonneg sz.H) h_H
  have hDv_s := signedBits_eq_of_nonneg p12.2.2.1 p12.2.2.2 (Nat.cast_nonneg sz.Dv) h_Dv
  have hLq_s := signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg sz.Lq) h_Lq
  have hsB : signedBits .w32 (paramInt L 208 .w32) = (sz.B : ℤ) := h_B
  have hsH : signedBits .w32 (paramInt L 16 .w32) = (sz.H : ℤ) := h_H
  have hsDv : signedBits .w32 (paramInt L 12 .w32) = (sz.Dv : ℤ) := h_Dv
  have hsLq : signedBits .w32 (paramInt L 8 .w32) = (sz.Lq : ℤ) := h_Lq
  simp only [hsLq, hsH, hsB] at h_dqa_sh h_grid h_NM
  simp only [hsDv] at h_align h_dv_pos h_dv_le
  have htdiv_nm : ((sz.Lq : ℤ) + 80 - 1).tdiv 80 = ((sz.Lq : ℤ) + 79) / 80 := by
    rw [show (sz.Lq : ℤ) + 80 - 1 = (sz.Lq : ℤ) + 79 by omega]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp only [htdiv_nm] at h_NM h_dqa_sh h_grid
  have h176_lt31 : signedBits .w32 (paramInt L 176 .w32) < 2 ^ 31 := by
    have hp := p176.2.2
    unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hp ⊢
    split_ifs <;> omega
  have hNM_bound : (sz.NM : ℤ) * 10240 < 2 ^ 31 := by
    have hsh0 : signedBits .w32 (paramInt L 176 .w32) = ((sz.Lq : ℤ) + 79) / 80 * 80 * 128 := h_dqa_sh.1
    omega
  have h176_eq : signedBits .w32 (paramInt L 176 .w32) = (sz.NM : ℤ) * 10240 := by
    have := h_dqa_sh.1; omega
  have h180_eq : signedBits .w32 (paramInt L 180 .w32) = (sz.H : ℤ) := h_dqa_sh.2.1
  rw [h176_eq] at h_R h_dqa_al
  rw [h180_eq] at h_dqa_al
  have hR_eq : (sz.R : ℤ) = (sz.NM : ℤ) * 80 := by
    have ht128 : ((sz.NM : ℤ) * 10240).tdiv 128 = (sz.NM : ℤ) * 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [ht128] at h_R; omega
  have hsem_opt : paramInt L 216 .w64 = 0 → s.dq_semaphore = none := by
    intro h0; cases hs : s.dq_semaphore <;> simp [hs, h0] at h_sem_is ⊢
  have hsem_bound : paramInt L 216 .w64 ≠ 0 → (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31 := by
    intro hnz; simp [hnz] at h_sem_b; omega
  exact
    { hgx := by omega
      hgy := by omega
      hgz := by omega
      hD := by omega
      hDv_pos := by omega
      hDv_le := by omega
      hDv_mod8 := by have := Int.emod_eq_zero_of_dvd h_align.2.2; omega
      hNM_eq := by omega
      hR := hR_eq
      hNM_bound := hNM_bound
      hLq_lt := by omega
      hB_lt := by have := hB_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
      hH_lt := by have := hH_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
      hLq_eq := hLq_s.2
      hDv_eq := hDv_s.2
      hH_eq := hH_s.2
      hB_eq := hB_s.2
      hcu0 := by omega
      hseq0 := by omega
      hptrO_align := Int.emod_eq_zero_of_dvd h_align.1
      hptrdO_align := Int.emod_eq_zero_of_dvd h_align.2.1
      hptrdQ_align := Int.emod_eq_zero_of_dvd h_dqa_al.1
      hsO0_mod8 := Int.emod_eq_zero_of_dvd h_str_align.1
      hsO2_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.1
      hsO3_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.2.1
      hsdO0_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.2.2.1
      hsdO2_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.2.2.2.1
      hsdO3_mod8 := Int.emod_eq_zero_of_dvd h_str_align.2.2.2.2.2
      hsdQ1_eq := by have := h_dqa_al.2.1; omega
      hsdQ2_eq := by have := h_dqa_al.2.2; rw [hR_eq]; linarith
      hsem_bound := hsem_bound
      hsem_opt := hsem_opt
      hload_0 := p0.1, hint_0 := p0.2.1
      hload_8 := p8.1, hload_12 := p12.1, hload_16 := p16.1, hint_16 := p16.2.1
      hload_24 := p24.1, hint_24 := p24.2.1, hload_32 := p32.1, hint_32 := p32.2.1, hload_40 := p40.1, hint_40 := p40.2.1
      hload_48 := p48.1, hint_48 := p48.2.1, hload_56 := p56.1, hint_56 := p56.2.1, hload_64 := p64.1, hint_64 := p64.2.1, hload_72 := p72.1, hint_72 := p72.2.1
      hload_80 := p80.1, hint_80 := p80.2.1, hload_104 := p104.1, hint_104 := p104.2.1, hload_112 := p112.1, hint_112 := p112.2.1
      hload_120 := p120.1, hint_120 := p120.2.1, hload_128 := p128.1, hint_128 := p128.2.1, hload_136 := p136.1, hint_136 := p136.2.1
      hload_144 := p144.1, hint_144 := p144.2.1, hload_152 := p152.1, hint_152 := p152.2.1, hload_160 := p160.1, hint_160 := p160.2.1
      hload_168 := p168.1, hint_168 := p168.2.1, hload_192 := p192.1, hint_192 := p192.2.1, hload_200 := p200.1, hint_200 := p200.2.1
      hload_208 := p208.1, hint_208 := p208.2.1, hload_216 := p216.1, hint_216 := p216.2.1, hp216 := p216.2.2
      hint_224 := p224.2.1 }

/-! ## 2. Common Thread-Term Evaluations -/

private theorem eval_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256) :
    evalInt env M₀ t0 = some (t : ℤ) ∧
    evalInt env M₀ t1 = some ((t % 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t3 = some (cid.y : ℤ) ∧
    evalInt env M₀ t4 = some ((cid.x : ℤ) * 80) ∧
    evalInt env M₀ t5 = some (cid.z : ℤ) ∧
    evalInt env M₀ t6 = some ((t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t9 = some (cid.z : ℤ) ∧
    evalInt env M₀ t10 = some (cid.y : ℤ) ∧
    evalInt env M₀ t11 = some ((t / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t12 = some (cid.x : ℤ) ∧
    evalInt env M₀ t13 = some ((cid.x : ℤ) * 80) ∧
    (HoldsIn env M₀ t2 ↔ t % 16 = 0) ∧
    evalInt env M₀ t115 = some ((sz.Lq : ℤ) - (cid.x : ℤ) * 80) := by
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hLq_b := F.hLq_lt
  have hB_b := F.hB_lt
  have hH_b := F.hH_lt
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by rw [evalInt, SymTerm.evalVal, he.tid]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidY]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidZ]
  have ht0 : evalInt env M₀ t0 = some (t : ℤ) := by
    unfold t0
    have h1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) = some 0 := by
      rw [evalInt_shr_s32_lit 31 31 rfl (by decide) htid_ev (by omega) (by omega)]; congr 1; omega
    have h2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 28)) = some 0 := by
      rw [evalInt_shr_u32_lit 28 28 rfl (by decide) h1 (by decide) (by decide)]; rfl
    rw [evalInt_add32_exact (bas := .s) htid_ev h2 (by omega) (by omega)]; congr 1; try omega
  have ht1 : evalInt env M₀ t1 = some ((t % 16 : ℕ) : ℤ) := by
    unfold t1
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 4294967280)) = some (((t / 16 : ℕ) * 16 : ℕ) : ℤ) := by
      rw [evalInt_and32_b ht0 (by omega) (by omega) (by decide) (by decide)]
      congr 1
      have hm : (4294967280 : ℤ).toNat = 2 ^ 32 - 2 ^ 4 := by decide
      rw [Int.toNat_natCast, hm, nat_and_two_pow_sub_two_pow t 32 4 (by decide)]
      have hlt : t / 2 ^ 4 < 2 ^ (32 - 4) := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [evalInt_sub32_exact (bas := .s) htid_ev hand (by omega) (by omega)]; congr 1; omega
  have hcy64 : evalInt env M₀ t3 = some (cid.y : ℤ) := by
    unfold t3; exact evalInt_cvt_s32_s64_exact hcy_ev (by omega) (by omega)
  have hcz64 : evalInt env M₀ t5 = some (cid.z : ℤ) := by
    unfold t5; exact evalInt_cvt_s32_s64_exact hcz_ev (by omega) (by omega)
  have hcx80 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 80)) = some ((cid.x : ℤ) * 80) :=
    evalInt_mulLo32_exact (bas := .s) hcx_ev (evalInt_const env M₀ 80) (by omega) (by omega)
  have ht4 : evalInt env M₀ t4 = some ((cid.x : ℤ) * 80) := by
    unfold t4; exact evalInt_cvt_s32_s64_exact hcx80 (by omega) (by omega)
  have hrem_rows : evalInt env M₀ t115 = some ((sz.Lq : ℤ) - (cid.x : ℤ) * 80) := by
    unfold t115
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Lq : ℤ) := by
      rw [← F.hLq_eq]; exact evalInt_env_param he M₀ F.hload_8
    rw [evalInt_madLo32 (bas := .s) hcx_ev (evalInt_const env M₀ 4294967216) hp8]
    congr 1
    have hdiff_pos : 0 ≤ (sz.Lq : ℤ) - (cid.x : ℤ) * 80 := by have := F.hNM_eq; omega
    have hdiff_lt : (sz.Lq : ℤ) - (cid.x : ℤ) * 80 < 2 ^ 31 := by omega
    have hmod_eq : ((cid.x : ℤ) * 4294967216 + (sz.Lq : ℤ)) % 2 ^ 32 = ((sz.Lq : ℤ) - (cid.x : ℤ) * 80) % 2 ^ 32 := by
      have hsub : (cid.x : ℤ) * 4294967216 + (sz.Lq : ℤ) = ((sz.Lq : ℤ) - (cid.x : ℤ) * 80) + (cid.x : ℤ) * 2 ^ 32 := by ring
      rw [hsub, Int.add_mul_emod_self_right]
    rw [hmod_eq]; omega
  have hrow_tid : evalInt env M₀ t6 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t6
    have h := evalInt_shr_s32_lit 4 4 rfl (by decide) ht0 (by omega) (by omega)
    rw [h]; congr 1; try omega
  have hcz_u : evalInt env M₀ t9 = some (cid.z : ℤ) := by
    unfold t9; exact evalInt_cvt_s32_u64_exact hcz_ev (by omega) (by omega)
  have hcy_u : evalInt env M₀ t10 = some (cid.y : ℤ) := by
    unfold t10; exact evalInt_cvt_s32_u64_exact hcy_ev (by omega) (by omega)
  have hrow_tid_u : evalInt env M₀ t11 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t11
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t / 16 : ℕ) : ℤ) := by
      rw [evalInt_div_s32_exact htid_ev (by omega) (by omega) (by decide) (by decide)]; congr 1; try omega
    exact evalInt_cvt_s32_u64_exact hd (by omega) (by omega)
  have hcx_u : evalInt env M₀ t12 = some (cid.x : ℤ) := by
    unfold t12; exact evalInt_cvt_s32_u64_exact hcx_ev (by omega) (by omega)
  have hcx_bm_u : evalInt env M₀ t13 = some ((cid.x : ℤ) * 80) := by
    unfold t13; exact evalInt_mulLo64_exact (bas := .s) hcx_u (evalInt_const env M₀ 80) (by omega) (by omega)
  have ht2 : HoldsIn env M₀ t2 ↔ t % 16 = 0 := by
    unfold t2
    have hne := evalInt_setp_s32_ne ht1 (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)
    rw [holdsIn_iff_evalInt (evalInt_pnot_ite hne)]; split_ifs <;> omega
  exact ⟨ht0, ht1, hcy64, ht4, hcz64, hrow_tid, hcz_u, hcy_u, hrow_tid_u, hcx_u, hcx_bm_u, ht2, hrem_rows⟩

private theorem barrett_div80 (x : ℤ) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 25) :
    (x * 1717986919) / 2 ^ 32 / 32 = x / 80 := by
  omega

private theorem eval_lse_write_guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    HoldsIn env M₀ (.app1 .pnot (.app2 (.pbin .or) t33
      (.app2 (.setp .ge ⟨.s, .w32⟩) (.var .tid)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34)
          (.app2 (.ibin .sub ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
              (.app2 (.ibin .add ⟨.s, .w32⟩)
                (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5))
                (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
              (.const 80))
            t34))))) ↔ t < 80 := by
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by rw [evalInt, SymTerm.evalVal, he.tid]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Lq : ℤ) := by
    rw [← F.hLq_eq]; exact evalInt_env_param he M₀ F.hload_8
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hNM_b := F.hNM_bound
  have hLq_b := F.hLq_lt
  have hNM_eq := F.hNM_eq
  have ht33 : evalInt env M₀ t33 = some (if (79 : ℤ) < (t : ℤ) then 1 else 0) := by
    unfold t33; exact evalInt_setp_s32_gt htid_ev (evalInt_const env M₀ 79) (by omega) (by omega) (by decide) (by decide)
  have ht34 : evalInt env M₀ t34 = some ((sz.Lq : ℤ) + 79) := by
    unfold t34; exact evalInt_add32_exact (bas := .s) hp8 (evalInt_const env M₀ 79) (by omega) (by omega)
  have ht35 : evalInt env M₀ t35 = some (((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32) := by
    unfold t35
    exact evalInt_mulHi_s32_exact ht34 (evalInt_const env M₀ 1717986919) (by omega) (by omega) (by decide) (by decide)
  have hm_lt : ((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := by omega
  have hm_0 : 0 ≤ ((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32 := by omega
  have hsh5 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) = some (((sz.Lq : ℤ) + 79) / 80) := by
    rw [evalInt_shr_s32_lit 5 5 rfl (by decide) ht35 hm_0 hm_lt]
    congr 1; exact barrett_div80 ((sz.Lq : ℤ) + 79) (by omega) (by omega)
  have hsh31 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)) = some 0 := by
    rw [evalInt_shr_u32_lit 31 31 rfl (by decide) ht35 hm_0 (by omega)]; congr 1; omega
  have hq : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31))) =
      some (((sz.Lq : ℤ) + 79) / 80) := by
    rw [evalInt_add32_exact (bas := .s) hsh5 hsh31 (by omega) (by omega)]; congr 1; try omega
  have hq80 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
      (.const 80)) = some (((sz.Lq : ℤ) + 79) / 80 * 80) :=
    evalInt_mulLo32_exact (bas := .s) hq (evalInt_const env M₀ 80) (by omega) (by omega)
  have hmad : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34) =
      some (((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80) := by
    rw [evalInt_madLo32 (bas := .s) hcx_ev (evalInt_const env M₀ 4294967216) ht34]
    congr 1
    have hsub : (cid.x : ℤ) * 4294967216 + ((sz.Lq : ℤ) + 79) =
        (((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80) + (cid.x : ℤ) * 2 ^ 32 := by ring
    rw [hsub, Int.add_mul_emod_self_right]; omega
  have hsub2 := evalInt_sub32 (bas := .s) hq80 ht34
  have hlim : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34)
      (.app2 (.ibin .sub ⟨.s, .w32⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
          (.const 80))
        t34)) = some (((sz.Lq : ℤ) + 79) / 80 * 80 - (cid.x : ℤ) * 80) := by
    rw [evalInt_add32 (bas := .s) hmad hsub2]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have heq : ((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80 + (((sz.Lq : ℤ) + 79) / 80 * 80 - ((sz.Lq : ℤ) + 79)) =
        ((sz.Lq : ℤ) + 79) / 80 * 80 - (cid.x : ℤ) * 80 := by ring
    rw [heq]; omega
  have hge := evalInt_setp_s32_ge htid_ev hlim (by omega) (by omega) (by omega) (by omega)
  have hor := evalInt_pbin_or_ite ht33 hge
  have hnot := evalInt_pnot_ite hor
  rw [holdsIn_iff_evalInt hnot]
  split_ifs <;> omega

private theorem eval_dqa_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256) :
    evalInt env M₀ t40 =
      some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0)) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t41 = some ((cid.x : ℤ) * 10240) ∧
    evalInt env M₀ t42 = some ((t : ℤ) * 4) := by
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hB_b := F.hB_lt
  have hH_b := F.hH_lt
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by rw [evalInt, SymTerm.evalVal, he.tid]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidY]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidZ]
  have hcy64 : evalInt env M₀ t3 = some (cid.y : ℤ) := by
    unfold t3; exact evalInt_cvt_s32_s64_exact hcy_ev (by omega) (by omega)
  have hcz64 : evalInt env M₀ t5 = some (cid.z : ℤ) := by
    unfold t5; exact evalInt_cvt_s32_s64_exact hcz_ev (by omega) (by omega)
  have hcx_u : evalInt env M₀ t12 = some (cid.x : ℤ) := by
    unfold t12; exact evalInt_cvt_s32_u64_exact hcx_ev (by omega) (by omega)
  have htid_u : evalInt env M₀ t37 = some (t : ℤ) := by
    unfold t37; exact evalInt_cvt_s32_u64_exact htid_ev (by omega) (by omega)
  have h_cx_te : evalInt env M₀ t41 = some ((cid.x : ℤ) * 10240) := by
    unfold t41; exact evalInt_mulLo64_exact (bas := .s) hcx_u (evalInt_const env M₀ 10240) (by omega) (by omega)
  have h_t4 : evalInt env M₀ t42 = some ((t : ℤ) * 4) := by
    unfold t42; exact evalInt_mulLo64_exact (bas := .s) htid_u (evalInt_const env M₀ 4) (by omega) (by omega)
  have h_dqa_base : evalInt env M₀ t40 =
      some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0)) * 4) % 2 ^ 64) := by
    unfold t40
    have ht4_32 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2)) = some ((t : ℤ) * 4) := by
      rw [evalInt_shl32_lit 2 2 rfl (by decide) htid_ev]; congr 1; omega
    have ht4_64 := evalInt_cvt_s32_s64_exact ht4_32 (by omega) (by omega)
    have hcx_te32 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 10240)) = some ((cid.x : ℤ) * 10240) :=
      evalInt_mulLo32_exact (bas := .s) hcx_ev (evalInt_const env M₀ 10240) (by omega) (by omega)
    have hcx_te64 := evalInt_cvt_s32_s64_exact hcx_te32 (by omega) (by omega)
    have hsum1 := evalInt_add64_exact (bas := .s) ht4_64 hcx_te64 (by omega) (by omega)
    have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_192) hcy64
    have hsum2 := evalInt_add64 (bas := .s) hsum1 hm1
    have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_200) hcz64
    have hsum3 := evalInt_add64 (bas := .s) hsum2 hm2
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hsum3
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_168) hsh]
    congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, mod64_dqa_base]
    congr 1; ring
  exact ⟨h_dqa_base, h_cx_te, h_t4⟩

/-! ## 3. Shared Landing Helpers (`dq_accum` write, `O`/`dO` reads) -/

private theorem dqa_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cuts : CutVal} {cid : Dim3} {t : Nat}
    (F : PreFacts L M₀ sz s)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (linOff : ℤ) (hlo : 0 ≤ linOff) (hhi : linOff + 1021 < 10240) (heven : linOff % 2 = 0)
    (elem : ViewElem) (addr : SymTerm) (helem_view : elem.view = 2)
    (hidx_ev : elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) / 128,
            ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) % 128])
    (haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀ addr =
      some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
        ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff)) * 4) % 2 ^ 64)) :
    ∃ view, layout.outputs[elem.view]? = some view ∧ ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t none 0) M₀ addr = some start ∧ 0 < 2 ∧
      (widthOfBytes 8).isSome ∧
      ((∀ k < 2, view.shape.InShape (bumpLast idx k) ∧
        ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 2 * w_t.bytes = 8 ∧
            start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (2 = 1 ∨ (p - k * w_t.bytes) % 8 = 0)) ∨
       (view.hasBuffer binding params L ∧
        ∀ k < 2, ¬ view.shape.InShape (bumpLast idx k) ∧
          ∃ p w_t, view.BufferCell params binding L p w_t ∧
          2 * w_t.bytes = 8 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (2 = 1 ∨ (p - k * w_t.bytes) % 8 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome (FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM)
            (FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq) Unit)), layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [helem_view]
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hR := F.hR; have hD := F.hD
  refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
  intro k hk
  refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
  rcases e with ⟨b_f, h_f, i_f, d_f, ⟨⟩⟩
  change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] =
    [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) / 128,
     ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) % 128 + (k : ℤ)] at he_idx
  simp only [List.cons.injEq, and_true] at he_idx
  rcases he_idx with ⟨hbf, hhf, hif, hdf⟩
  refine ⟨paramInt L 168 .w64 + ((h_f : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
    (b_f : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (i_f : ℤ) * 128 + (d_f : ℤ)) * 4,
    .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inr ?_⟩
  · dsimp only [MemSpec.of, memSpec]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_168, F.hint_192, F.hint_200]
  · rw [hbf, hhf, hif, hdf]; congr 1
    have hdm : ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) / 128 * 128 +
        ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff) % 128 =
        (cid.x : ℤ) * 10240 + (t : ℤ) * 4 + linOff := by omega
    simp only [Width.bytes]
    ring_nf
    linarith
  · rw [hdf]; simp only [Width.bytes]
    exact dqa_addr_mod8 F.hptrdQ_align (by rw [F.hsdQ1_eq]; omega)
      (by rw [F.hsdQ2_eq]; rw [show (sz.R : ℤ) * 128 * (sz.H : ℤ) = 2 * ((sz.R : ℤ) * 64 * (sz.H : ℤ)) by ring, Int.mul_emod_right])
      (by have := heven; omega)

private theorem read_bf16_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {i : FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq}
    {cuts : CutVal} {cid : Dim3} {t : Nat}
    (F : PreFacts L M₀ sz s)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (vidx : Nat) (hvidx : vidx = 0 ∨ vidx = 1)
    {elem : ViewElem} {addrTerm : SymTerm}
    (hview_eq : elem.view = vidx)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (rowOff colOff : ℤ) (hrow0 : 0 ≤ rowOff)
    (hrow_lt : (cid.x : ℤ) * 80 + (t / 16 : ℕ) + rowOff < (sz.Lq : ℤ))
    (hcol_lt : ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ))
    (hcol_off : colOff = 0 ∨ colOff = 4)
    (hidx_ev : elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + rowOff), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + colOff)])
    (haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm =
      some ((paramInt L (if vidx = 0 then 0 else 48) .w64 +
        (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + rowOff) * signedBits .w64 (paramInt L (if vidx = 0 then 24 else 56) .w64) +
         (cid.y : ℤ) * signedBits .w64 (paramInt L (if vidx = 0 then 32 else 64) .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L (if vidx = 0 then 40 else 72) .w64) +
         ((t % 16 : ℕ) : ℤ) * 8 + colOff) * 2) % 2 ^ 64)) :
    ∃ view, layout.inputs[elem.view]? = some view ∧ ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm = some start ∧ 0 < 4 ∧
      ∀ (j : ℕ), j < 4 → ((view.hasBuffer binding params L ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 4 * w_t.bytes = 8 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64) ∨
        view.shape.InShape (bumpLast idx j)) ∧
      ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
        ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 8 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (4 = 1 ∨ (p - j * w_t.bytes) % 8 = 0 ∧ (∃ f, target = .float f) ∧
            ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hview_eq]
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hDv_m8 := F.hDv_mod8
  rcases hvidx with rfl | rfl
  · simp only [↓reduceIte] at haddr
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, ?_⟩
    intro j hj
    refine ⟨Or.inr (by lowered_simp [bumpLast]; rcases hcol_off with rfl | rfl <;> omega), fun e he_idx => ?_⟩
    rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
    change [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + rowOff), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + colOff) + (j : ℤ)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hif, hhf, hdf⟩
    refine ⟨paramInt L 0 .w64 + ((b_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
      (i_f : ℤ) * signedBits .w64 (paramInt L 24 .w64) + (h_f : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (d_f : ℤ)) * 2,
      .float .bf16, .w16, ?_, rfl, by decide, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, ⟨((i.o b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩⟩⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_0, F.hint_24, F.hint_32, F.hint_40, F.hint_224, F.hcu0]
    · rw [hbf, hif, hhf, hdf]; simp only [Width.bytes]; congr 1; ring
    · rw [hdf]; simp only [Width.bytes]
      exact bf16_addr_mod8 F.hptrO_align F.hsO0_mod8 F.hsO2_mod8 F.hsO3_mod8 (by rcases hcol_off with rfl | rfl <;> omega)
  · simp only [Nat.one_ne_zero, ↓reduceIte] at haddr
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, ?_⟩
    intro j hj
    refine ⟨Or.inr (by lowered_simp [bumpLast]; rcases hcol_off with rfl | rfl <;> omega), fun e he_idx => ?_⟩
    rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
    change [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + rowOff), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + colOff) + (j : ℤ)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hif, hhf, hdf⟩
    refine ⟨paramInt L 48 .w64 + ((b_f : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
      (i_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) + (h_f : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (d_f : ℤ)) * 2,
      .float .bf16, .w16, ?_, rfl, by decide, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, ⟨((i.dout b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩⟩⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_48, F.hint_56, F.hint_64, F.hint_72, F.hint_224, F.hcu0]
    · rw [hbf, hif, hhf, hdf]; simp only [Width.bytes]; congr 1; ring
    · rw [hdf]; simp only [Width.bytes]
      exact bf16_addr_mod8 F.hptrdO_align F.hsdO0_mod8 F.hsdO2_mod8 F.hsdO3_mod8 (by rcases hcol_off with rfl | rfl <;> omega)

private structure Bf16ReadCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (cid : Dim3) (t : Nat)
    (env : Var → Option (Val 𝕜)) : Prop where
  hcz_u : evalInt env M₀ t9 = some (cid.z : ℤ)
  hcy_u : evalInt env M₀ t10 = some (cid.y : ℤ)
  hcol_0 : evalInt env M₀ t122 = some (((t % 16 : ℕ) : ℤ) * 8 + 0)
  hcol_1 : evalInt env M₀ t123 = some (((t % 16 : ℕ) : ℤ) * 8 + 4)
  hrow_0 : evalInt env M₀ t14 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ))
  hrow_1 : evalInt env M₀ t21 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)
  hrow_2 : evalInt env M₀ t24 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)
  hrow_3 : evalInt env M₀ t27 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)
  hrow_4 : evalInt env M₀ t30 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)
  h_bf16_gd_o_0 : HoldsIn env M₀ t117 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_do_0 : HoldsIn env M₀ t117 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_o_1 : HoldsIn env M₀ t127 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_do_1 : HoldsIn env M₀ t127 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_o_2 : HoldsIn env M₀ t130 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_do_2 : HoldsIn env M₀ t130 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_o_3 : HoldsIn env M₀ t133 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_do_3 : HoldsIn env M₀ t133 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_o_4 : HoldsIn env M₀ t137 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_bf16_gd_do_4 : HoldsIn env M₀ t145 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ)
  h_o_addr_0_0 : evalInt env M₀ t121 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_o_addr_0_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t121 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_o_addr_1_0 : evalInt env M₀ t129 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_o_addr_1_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t129 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_o_addr_2_0 : evalInt env M₀ t132 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_o_addr_2_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t132 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_o_addr_3_0 : evalInt env M₀ t135 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_o_addr_3_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t135 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_o_addr_4_0 : evalInt env M₀ t139 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_o_addr_4_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t139 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_do_addr_0_0 : evalInt env M₀ t141 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_do_addr_0_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t141 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_do_addr_1_0 : evalInt env M₀ t142 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_do_addr_1_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t142 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_do_addr_2_0 : evalInt env M₀ t143 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_do_addr_2_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t143 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_do_addr_3_0 : evalInt env M₀ t144 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_do_addr_3_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t144 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)
  h_do_addr_4_0 : evalInt env M₀ t146 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64)
  h_do_addr_4_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t146 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64)

private theorem eval_bf16_read_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (F : PreFacts L M₀ sz s) (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256) :
    Bf16ReadCtx L M₀ sz cid t env := by
  obtain ⟨_, ht1, hcy64, _, hcz64, hrow_tid, hcz_u, hcy_u, hrow_tid_u, _, hcx_bm_u, _, hrem_rows⟩ := eval_common F he hcx hcy hcz ht
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hNM_eq := F.hNM_eq
  have hLq_b := F.hLq_lt
  have hDv_le := F.hDv_le
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by rw [evalInt, SymTerm.evalVal, he.tid]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by rw [evalInt, SymTerm.evalVal, he.ctaidX]
  have hp12 : evalInt env M₀ (.var (.param 12 .w32)) = some (sz.Dv : ℤ) := by
    rw [← F.hDv_eq]; exact evalInt_env_param he M₀ F.hload_12
  have hrow_tid64 : evalInt env M₀ t7 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t7; exact evalInt_cvt_s32_s64_exact hrow_tid (by omega) (by omega)
  have hcol32 : evalInt env M₀ t116 = some (((t % 16 : ℕ) : ℤ) * 8) := by
    unfold t116
    rw [evalInt_shl32_lit 3 3 rfl (by decide) ht1]; congr 1; omega
  have hcol64 : evalInt env M₀ t118 = some (((t % 16 : ℕ) : ℤ) * 8) := by
    unfold t118; exact evalInt_cvt_s32_s64_exact hcol32 (by omega) (by omega)
  have hcol_0 : evalInt env M₀ t122 = some (((t % 16 : ℕ) : ℤ) * 8 + 0) := by
    unfold t122
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t % 16 : ℕ) : ℤ) := by
      rw [evalInt_rem_s32_exact htid_ev (by omega) (by omega) (by decide) (by decide)]; congr 1; try omega
    have hc := evalInt_cvt_s32_u64_exact hrem (by omega) (by omega)
    rw [evalInt_mulLo64_exact (bas := .s) hc (evalInt_const env M₀ 8) (by omega) (by omega)]; congr 1; try omega
  have hcol_1 : evalInt env M₀ t123 = some (((t % 16 : ℕ) : ℤ) * 8 + 4) := by
    unfold t123
    rw [evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4) hcol_0 (by omega) (by omega)]; congr 1; omega
  have hrow_0 : evalInt env M₀ t14 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ)) := by
    unfold t14
    rw [evalInt_add64_exact (bas := .s) hrow_tid_u hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_1 : evalInt env M₀ t21 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) := by
    unfold t21
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 16) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_2 : evalInt env M₀ t24 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) := by
    unfold t24
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 32) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_3 : evalInt env M₀ t27 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) := by
    unfold t27
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 48) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_4 : evalInt env M₀ t30 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) := by
    unfold t30
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 64) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have h_rstep_0 : evalInt env M₀ t120 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) := by
    unfold t120
    have hm := evalInt_mulWide_s32_exact hcx_ev (evalInt_const env M₀ 80) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64_exact (bas := .s) hm hrow_tid64 (by omega) (by omega)]; congr 1; try omega
  have h_rstep_1 : evalInt env M₀ t128 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) := by
    unfold t128
    rw [evalInt_add64_exact (bas := .s) h_rstep_0 (evalInt_const env M₀ 16) (by omega) (by omega)]; congr 1; try omega
  have h_rstep_2 : evalInt env M₀ t131 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) := by
    unfold t131
    rw [evalInt_add64_exact (bas := .s) h_rstep_0 (evalInt_const env M₀ 32) (by omega) (by omega)]; congr 1; try omega
  have h_rstep_3 : evalInt env M₀ t134 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) := by
    unfold t134
    rw [evalInt_add64_exact (bas := .s) h_rstep_0 (evalInt_const env M₀ 48) (by omega) (by omega)]; congr 1; try omega
  have h_rstep_4 : evalInt env M₀ t138 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) := by
    unfold t138
    rw [evalInt_add64_exact (bas := .s) h_rstep_0 (evalInt_const env M₀ 64) (by omega) (by omega)]; congr 1; try omega
  have ht124 : evalInt env M₀ t124 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t124; exact evalInt_cvt_u64_u32_exact hrow_tid64 (by omega) (by omega)
  have ht125 : evalInt env M₀ t125 = some (((t % 16 : ℕ) : ℤ) * 8) := by
    unfold t125; exact evalInt_cvt_u64_u32_exact hcol64 (by omega) (by omega)
  have ht126 : evalInt env M₀ t126 = some (if ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) then 1 else 0) := by
    unfold t126; exact evalInt_setp_s32_lt ht125 hp12 (by omega) (by omega) (by omega) (by omega)
  have h_bf16_gd_o_0 : HoldsIn env M₀ t117 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t117
    have hlt1 := evalInt_setp_s32_lt hrow_tid hrem_rows (by omega) (by omega) (by omega) (by omega)
    have hlt2 := evalInt_setp_s32_lt hcol32 hp12 (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hlt1 hlt2)]; split_ifs <;> omega
  have h_bf16_gd_do_0 := h_bf16_gd_o_0
  have h_bf16_gd_o_1 : HoldsIn env M₀ t127 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t127
    have ha := evalInt_add32_exact (bas := .s) ht124 (evalInt_const env M₀ 16) (by omega) (by omega)
    have hlt1 := evalInt_setp_s32_lt ha hrem_rows (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hlt1 ht126)]; split_ifs <;> omega
  have h_bf16_gd_do_1 := h_bf16_gd_o_1
  have h_bf16_gd_o_2 : HoldsIn env M₀ t130 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t130
    have ha := evalInt_add32_exact (bas := .s) ht124 (evalInt_const env M₀ 32) (by omega) (by omega)
    have hlt1 := evalInt_setp_s32_lt ha hrem_rows (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hlt1 ht126)]; split_ifs <;> omega
  have h_bf16_gd_do_2 := h_bf16_gd_o_2
  have h_bf16_gd_o_3 : HoldsIn env M₀ t133 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t133
    have ha := evalInt_add32_exact (bas := .s) ht124 (evalInt_const env M₀ 48) (by omega) (by omega)
    have hlt1 := evalInt_setp_s32_lt ha hrem_rows (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pbin_and_ite hlt1 ht126)]; split_ifs <;> omega
  have h_bf16_gd_do_3 := h_bf16_gd_o_3
  have ht136 : evalInt env M₀ t136 = some (if (sz.Lq : ℤ) - (cid.x : ℤ) * 80 ≤ (t / 16 : ℕ) + 64 then 1 else 0) := by
    unfold t136
    have ha := evalInt_add32_exact (bas := .s) hrow_tid (evalInt_const env M₀ 64) (by omega) (by omega)
    exact evalInt_setp_s32_ge ha hrem_rows (by omega) (by omega) (by omega) (by omega)
  have h_bf16_gd_o_4 : HoldsIn env M₀ t137 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t137
    have hge2 := evalInt_setp_s32_ge ht125 hp12 (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pnot_ite (evalInt_pbin_or_ite ht136 hge2))]; split_ifs <;> omega
  have h_bf16_gd_do_4 : HoldsIn env M₀ t145 ↔ (cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64 < (sz.Lq : ℤ) ∧ ((t % 16 : ℕ) : ℤ) * 8 < (sz.Dv : ℤ) := by
    unfold t145
    have hge2 := evalInt_setp_s32_ge hcol32 hp12 (by omega) (by omega) (by omega) (by omega)
    rw [holdsIn_iff_evalInt (evalInt_pnot_ite (evalInt_pbin_or_ite ht136 hge2))]; split_ifs <;> omega
  have h_o_off : evalInt env M₀ t119 = some ((signedBits .w64 (paramInt L 32 .w64) * (cid.y : ℤ) + ((t % 16 : ℕ) : ℤ) * 8 + signedBits .w64 (paramInt L 40 .w64) * (cid.z : ℤ)) % 2 ^ 64) := by
    unfold t119
    have h1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_32) hcy64
    have h2 := evalInt_add64 (bas := .s) h1 hcol64
    have h3 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_40) hcz64
    rw [evalInt_add64 (bas := .s) h2 h3]
    congr 1; exact mod64_bf16_off (paramInt L 32 .w64) (paramInt L 40 .w64) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_0_0 : evalInt env M₀ t121 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t121
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_0 (evalInt_env_param he M₀ F.hload_24)
    have hadd := evalInt_add64 (bas := .s) h_o_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_0) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (paramInt L 40 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_0_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t121 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_o_addr_0_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_o_addr_1_0 : evalInt env M₀ t129 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t129
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_1 (evalInt_env_param he M₀ F.hload_24)
    have hadd := evalInt_add64 (bas := .s) h_o_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_0) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (paramInt L 40 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_1_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t129 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_o_addr_1_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_o_addr_2_0 : evalInt env M₀ t132 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t132
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_2 (evalInt_env_param he M₀ F.hload_24)
    have hadd := evalInt_add64 (bas := .s) h_o_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_0) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (paramInt L 40 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_2_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t132 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_o_addr_2_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_o_addr_3_0 : evalInt env M₀ t135 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t135
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_3 (evalInt_env_param he M₀ F.hload_24)
    have hadd := evalInt_add64 (bas := .s) h_o_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_0) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (paramInt L 40 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_3_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t135 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_o_addr_3_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_o_addr_4_0 : evalInt env M₀ t139 = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t139
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_4 (evalInt_env_param he M₀ F.hload_24)
    have hadd := evalInt_add64 (bas := .s) h_o_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_0) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 0 .w64) (paramInt L 24 .w64) (paramInt L 32 .w64) (paramInt L 40 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_o_addr_4_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t139 (.const 8)) = some ((paramInt L 0 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 24 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 40 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_o_addr_4_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_do_off : evalInt env M₀ t140 = some ((signedBits .w64 (paramInt L 64 .w64) * (cid.y : ℤ) + ((t % 16 : ℕ) : ℤ) * 8 + signedBits .w64 (paramInt L 72 .w64) * (cid.z : ℤ)) % 2 ^ 64) := by
    unfold t140
    have h1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_64) hcy64
    have h2 := evalInt_add64 (bas := .s) h1 hcol64
    have h3 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_72) hcz64
    rw [evalInt_add64 (bas := .s) h2 h3]
    congr 1; exact mod64_bf16_off (paramInt L 64 .w64) (paramInt L 72 .w64) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_0_0 : evalInt env M₀ t141 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t141
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_0 (evalInt_env_param he M₀ F.hload_56)
    have hadd := evalInt_add64 (bas := .s) h_do_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_48) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 48 .w64) (paramInt L 56 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_0_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t141 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_do_addr_0_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_do_addr_1_0 : evalInt env M₀ t142 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t142
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_1 (evalInt_env_param he M₀ F.hload_56)
    have hadd := evalInt_add64 (bas := .s) h_do_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_48) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 48 .w64) (paramInt L 56 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_1_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t142 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_do_addr_1_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_do_addr_2_0 : evalInt env M₀ t143 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t143
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_2 (evalInt_env_param he M₀ F.hload_56)
    have hadd := evalInt_add64 (bas := .s) h_do_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_48) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 48 .w64) (paramInt L 56 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_2_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t143 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_do_addr_2_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_do_addr_3_0 : evalInt env M₀ t144 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t144
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_3 (evalInt_env_param he M₀ F.hload_56)
    have hadd := evalInt_add64 (bas := .s) h_do_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_48) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 48 .w64) (paramInt L 56 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_3_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t144 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_do_addr_3_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  have h_do_addr_4_0 : evalInt env M₀ t146 = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 0) * 2) % 2 ^ 64) := by
    unfold t146
    have hmul := evalInt_mulLo64 (bas := .s) h_rstep_4 (evalInt_env_param he M₀ F.hload_56)
    have hadd := evalInt_add64 (bas := .s) h_do_off hmul
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 rfl (by decide) hadd
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_48) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_bf16_addr (paramInt L 48 .w64) (paramInt L 56 .w64) (paramInt L 64 .w64) (paramInt L 72 .w64) ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) (cid.y : ℤ) (cid.z : ℤ) (((t % 16 : ℕ) : ℤ) * 8)
  have h_do_addr_4_1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t146 (.const 8)) = some ((paramInt L 48 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) * signedBits .w64 (paramInt L 56 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 64 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + ((t % 16 : ℕ) : ℤ) * 8 + 4) * 2) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) h_do_addr_4_0 (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring_nf
  exact {
    hcz_u := hcz_u
    hcy_u := hcy_u
    hcol_0 := hcol_0
    hcol_1 := hcol_1
    hrow_0 := hrow_0
    hrow_1 := hrow_1
    hrow_2 := hrow_2
    hrow_3 := hrow_3
    hrow_4 := hrow_4
    h_bf16_gd_o_0 := h_bf16_gd_o_0
    h_bf16_gd_do_0 := h_bf16_gd_do_0
    h_bf16_gd_o_1 := h_bf16_gd_o_1
    h_bf16_gd_do_1 := h_bf16_gd_do_1
    h_bf16_gd_o_2 := h_bf16_gd_o_2
    h_bf16_gd_do_2 := h_bf16_gd_do_2
    h_bf16_gd_o_3 := h_bf16_gd_o_3
    h_bf16_gd_do_3 := h_bf16_gd_do_3
    h_bf16_gd_o_4 := h_bf16_gd_o_4
    h_bf16_gd_do_4 := h_bf16_gd_do_4
    h_o_addr_0_0 := h_o_addr_0_0
    h_o_addr_0_1 := h_o_addr_0_1
    h_o_addr_1_0 := h_o_addr_1_0
    h_o_addr_1_1 := h_o_addr_1_1
    h_o_addr_2_0 := h_o_addr_2_0
    h_o_addr_2_1 := h_o_addr_2_1
    h_o_addr_3_0 := h_o_addr_3_0
    h_o_addr_3_1 := h_o_addr_3_1
    h_o_addr_4_0 := h_o_addr_4_0
    h_o_addr_4_1 := h_o_addr_4_1
    h_do_addr_0_0 := h_do_addr_0_0
    h_do_addr_0_1 := h_do_addr_0_1
    h_do_addr_1_0 := h_do_addr_1_0
    h_do_addr_1_1 := h_do_addr_1_1
    h_do_addr_2_0 := h_do_addr_2_0
    h_do_addr_2_1 := h_do_addr_2_1
    h_do_addr_3_0 := h_do_addr_3_0
    h_do_addr_3_1 := h_do_addr_3_1
    h_do_addr_4_0 := h_do_addr_4_0
    h_do_addr_4_1 := h_do_addr_4_1 }

/-! ## 4. `CutsHold`, `ReadEventsLand`, and `WritesLand` -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

set_option maxHeartbeats 12000000 in
theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ r hr
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- r0: softmax_lse (input view 2)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    let env := cutIterEnv cuts L cid t none 0
    have he := envAgrees_cutIterEnv cuts L cid t
    obtain ⟨_, _, hcy64, hcx_bm64, hcz64, _, hcz_u, hcy_u, _, _, hcx_bm_u, _, hrem_rows⟩ := eval_common F he hcx hcy hcz ht
    have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
    have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
    have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
    have hNM_b := F.hNM_bound
    have hNM_eq := F.hNM_eq
    have hLq_b := F.hLq_lt
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
    have hgt : evalInt env M₀ t33 = some (if (79 : ℤ) < (t : ℤ) then 1 else 0) := by
      unfold t33; exact evalInt_setp_s32_gt htid_ev (evalInt_const env M₀ 79) (by omega) (by omega) (by decide) (by decide)
    have hge := evalInt_setp_s32_ge htid_ev hrem_rows (by omega) (by omega) (by omega) (by omega)
    have hgd' : t < 80 ∧ (cid.x : ℤ) * 80 + (t : ℤ) < (sz.Lq : ℤ) := by
      have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hgt hge)
      rw [holdsIn_iff_evalInt hnot] at hgd; split_ifs at hgd <;> omega
    have htid_u : evalInt env M₀ t37 = some (t : ℤ) := by
      unfold t37; exact evalInt_cvt_s32_u64_exact htid_ev (by omega) (by omega)
    have hrow_u : evalInt env M₀ t38 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t38; exact evalInt_add64_exact (bas := .s) hcx_bm_u htid_u (by omega) (by omega)
    have hrow64 : evalInt env M₀ t36 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t36
      have ht64 := evalInt_cvt_s32_s64_exact htid_ev (by omega) (by omega)
      exact evalInt_add64_exact (bas := .s) hcx_bm64 ht64 (by omega) (by omega)
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t36
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64)) t3))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64)) t5)) (.const 2))) =
        some ((paramInt L 120 .w64 + (((cid.x : ℤ) * 80 + (t : ℤ)) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 136 .w64)) * 4) % 2 ^ 64) := by
      have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_128) hcy64
      have ha1 := evalInt_add64 (bas := .s) hrow64 hm1
      have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_136) hcz64
      have ha2 := evalInt_add64 (bas := .s) ha1 hm2
      have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) ha2
      rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_120) hsh]
      congr 1
      simp only [Int.reducePow]
      have h := mod64_stride3 (paramInt L 120 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64) (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 80 + (t : ℤ))
      simpa [Int.add_comm, Int.add_left_comm, Int.add_assoc] using h
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, t38] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 80 + (t : ℤ)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t38 = _ from hrow_u]
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inr (by lowered_simp [bumpLast]; omega), fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 80 + (t : ℤ)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx; rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 120 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 136 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_120, F.hint_128, F.hint_136, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]
  · -- O chunk 0 half 0 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t14, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from by simpa using B.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 0 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_0_0
  · -- O chunk 0 half 1 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t14, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from by simpa using B.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 0 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_0_1
  · -- O chunk 1 half 0 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t21, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from by simpa using B.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 16 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_1_0
  · -- O chunk 1 half 1 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t21, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from by simpa using B.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 16 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_1_1
  · -- O chunk 2 half 0 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t24, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from by simpa using B.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 32 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_2_0
  · -- O chunk 2 half 1 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t24, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from by simpa using B.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 32 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_2_1
  · -- O chunk 3 half 0 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t27, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from by simpa using B.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 48 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_3_0
  · -- O chunk 3 half 1 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t27, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from by simpa using B.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 48 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_3_1
  · -- O chunk 4 half 0 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t30, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from by simpa using B.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 64 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_4_0
  · -- O chunk 4 half 1 (input view 0)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_o_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t30, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from by simpa using B.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 0 (Or.inl rfl) rfl hcx hcy hcz ht 64 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_o_addr_4_1
  · -- dO chunk 0 half 0 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t14, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from by simpa using B.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 0 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_0_0
  · -- dO chunk 0 half 1 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_0.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t14, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 0), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from by simpa using B.hrow_0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 0 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_0_1
  · -- dO chunk 1 half 0 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t21, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from by simpa using B.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 16 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_1_0
  · -- dO chunk 1 half 1 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_1.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t21, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from by simpa using B.hrow_1,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 16 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_1_1
  · -- dO chunk 2 half 0 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t24, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from by simpa using B.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 32 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_2_0
  · -- dO chunk 2 half 1 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_2.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t24, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from by simpa using B.hrow_2,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 32 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_2_1
  · -- dO chunk 3 half 0 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t27, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from by simpa using B.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 48 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_3_0
  · -- dO chunk 3 half 1 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_3.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t27, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from by simpa using B.hrow_3,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 48 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_3_1
  · -- dO chunk 4 half 0 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t30, t10, t122] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 0)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from by simpa using B.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t122 = _ from B.hcol_0]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 64 0 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_4_0
  · -- dO chunk 4 half 1 (input view 1)
    intro cid t hgrid
    obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
    have B := eval_bf16_read_ctx F (envAgrees_cutIterEnv cuts L cid t) hcx hcy hcz ht
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    have ⟨hrow_lt, hcol_lt⟩ := B.h_bf16_gd_do_4.mp hgd
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t30, t10, t123] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64), (cid.y : ℤ), (((t % 16 : ℕ) : ℤ) * 8 + 4)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from B.hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from by simpa using B.hrow_4,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from B.hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t123 = _ from B.hcol_1]
    exact read_bf16_lands (i := i) F hlay 1 (Or.inr rfl) rfl hcx hcy hcz ht 64 4 (by omega) hrow_lt hcol_lt (by decide) hidx_ev B.h_do_addr_4_1

set_option maxHeartbeats 12000000 in
theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ w hw cid t hgrid
  have F := launch_pre_facts hL hM hpre
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
  let env := cutIterEnv cuts L cid t none 0
  have he := envAgrees_cutIterEnv cuts L cid t
  obtain ⟨_, _, hcy64, hcx_bm64, hcz64, hrow_tid, hcz_u, hcy_u, hrow_tid_u, hcx_u, hcx_bm_u, _, _⟩ := eval_common F he hcx hcy hcz ht
  obtain ⟨h_dqa_base, h_cx_te, h_t4⟩ := eval_dqa_base F he hcx hcy hcz ht
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hR := F.hR
  have hB_b := F.hB_lt
  have hH_b := F.hH_lt
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := rfl
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := rfl
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := rfl
  have hrow_tid64 : evalInt env M₀ t7 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t7; exact evalInt_cvt_s32_s64_exact hrow_tid (by omega) (by omega)
  have h_dpsum_base : evalInt env M₀ t8 =
      some ((paramInt L 80 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64) + ((cid.x : ℤ) * 80 + (t / 16 : ℕ))) * 4) % 2 ^ 64) := by
    unfold t8
    have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_104) hcy64
    have ha1 := evalInt_add64 (bas := .s) hm1 hcx_bm64
    have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_112) hcz64
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    have ha3 := evalInt_add64 (bas := .s) ha2 hrow_tid64
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) ha3
    rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_80) hsh]
    congr 1; simp only [Int.reducePow]; exact mod64_stride3_alt (paramInt L 80 .w64) (paramInt L 104 .w64) (paramInt L 112 .w64) (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 80) ((t / 16 : ℕ) : ℤ)
  have hrow_0 : evalInt env M₀ t14 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ)) := by
    unfold t14
    rw [evalInt_add64_exact (bas := .s) hrow_tid_u hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_1 : evalInt env M₀ t21 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) := by
    unfold t21
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 16) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_2 : evalInt env M₀ t24 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) := by
    unfold t24
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 32) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_3 : evalInt env M₀ t27 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) := by
    unfold t27
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 48) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_4 : evalInt env M₀ t30 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) := by
    unfold t30
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 64) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- dsoftmax_sum chunk 0 (view 0)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr := h_dpsum_base
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t14] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from hrow_0]
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ))], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ))] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 80 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring
  · -- dsoftmax_sum chunk 1 (view 0)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 64)) = some ((paramInt L 80 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64) + ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 h_dpsum_base (evalInt_const env M₀ 64), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t21] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from hrow_1]
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 80 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring
  · -- dsoftmax_sum chunk 2 (view 0)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 128)) = some ((paramInt L 80 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64) + ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 h_dpsum_base (evalInt_const env M₀ 128), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t24] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from hrow_2]
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 80 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring
  · -- dsoftmax_sum chunk 3 (view 0)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 192)) = some ((paramInt L 80 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64) + ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 h_dpsum_base (evalInt_const env M₀ 192), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t27] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from hrow_3]
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 80 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring
  · -- dsoftmax_sum chunk 4 (view 0)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 256)) = some ((paramInt L 80 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64) + ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 h_dpsum_base (evalInt_const env M₀ 256), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t30] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from hrow_4]
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)], hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx
    rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 80 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring
  · -- softmax_lse_log2 (view 1)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have ht_lt : t < 80 := (eval_lse_write_guard F he hcx ht).mp hgd
    have htid_u : evalInt env M₀ t37 = some (t : ℤ) := by
      unfold t37; exact evalInt_cvt_s32_u64_exact htid_ev (by omega) (by omega)
    have hrow_u : evalInt env M₀ t38 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t38; exact evalInt_add64_exact (bas := .s) hcx_bm_u htid_u (by omega) (by omega)
    have hrow64 : evalInt env M₀ t36 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t36
      have ht64 := evalInt_cvt_s32_s64_exact htid_ev (by omega) (by omega)
      exact evalInt_add64_exact (bas := .s) hcx_bm64 ht64 (by omega) (by omega)
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 144 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t36
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 152 .w64)) t3))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64)) t5)) (.const 2))) =
        some ((paramInt L 144 .w64 + (((cid.x : ℤ) * 80 + (t : ℤ)) +
          (cid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64) := by
      have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_152) hcy64
      have ha1 := evalInt_add64 (bas := .s) hrow64 hm1
      have hm2 := evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_160) hcz64
      have ha2 := evalInt_add64 (bas := .s) ha1 hm2
      have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) ha2
      rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_144) hsh]
      congr 1
      simp only [Int.reducePow]
      have h := mod64_stride3 (paramInt L 144 .w64) (paramInt L 152 .w64) (paramInt L 160 .w64) (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 80 + (t : ℤ))
      simpa [Int.add_comm, Int.add_left_comm, Int.add_assoc] using h
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t10, t38] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 80 + (t : ℤ)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t38 = _ from hrow_u]
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨b_f, h_f, i_f, ⟨⟩⟩
    change [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 80 + (t : ℤ)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx; rcases he_idx with ⟨hbf, hhf, hif⟩
    refine ⟨paramInt L 144 .w64 + ((i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 152 .w64) + (b_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4,
      .float .fp32, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_144, F.hint_152, F.hint_160, F.hint_224, F.hcu0]
    · rw [hbf, hhf, hif]; simp only [Nat.cast_zero, zero_mul, sub_zero]
  · -- dq_accum p=0, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr := h_dqa_base
    have hlin : evalInt env M₀ t43 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) := by
      unfold t43
      rw [evalInt_add64_exact (bas := .s) h_cx_te h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 0 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=0, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t40 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t48 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) := by
      unfold t48
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 2 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=1, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t51 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024)) * 4) % 2 ^ 64) := by
      unfold t51
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 4096), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t52 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) := by
      unfold t52
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1024) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 1024 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=1, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t51 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024)) * 4) % 2 ^ 64) := by
      unfold t51
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 4096), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t51 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t55 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) := by
      unfold t55
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1026) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 1026 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=2, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t58 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048)) * 4) % 2 ^ 64) := by
      unfold t58
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 8192), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t59 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) := by
      unfold t59
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2048) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 2048 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=2, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t58 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048)) * 4) % 2 ^ 64) := by
      unfold t58
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 8192), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t58 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t62 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) := by
      unfold t62
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2050) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 2050 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=3, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t65 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072)) * 4) % 2 ^ 64) := by
      unfold t65
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 12288), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t66 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) := by
      unfold t66
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3072) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 3072 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=3, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t65 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072)) * 4) % 2 ^ 64) := by
      unfold t65
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 12288), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t65 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t69 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) := by
      unfold t69
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3074) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 3074 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=4, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t72 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096)) * 4) % 2 ^ 64) := by
      unfold t72
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 16384), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t73 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) := by
      unfold t73
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4096) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 4096 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=4, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t72 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096)) * 4) % 2 ^ 64) := by
      unfold t72
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 16384), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t72 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t76 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) := by
      unfold t76
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4098) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 4098 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=5, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t79 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120)) * 4) % 2 ^ 64) := by
      unfold t79
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 20480), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t80 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) := by
      unfold t80
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5120) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 5120 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=5, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t79 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120)) * 4) % 2 ^ 64) := by
      unfold t79
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 20480), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t79 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t83 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) := by
      unfold t83
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5122) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 5122 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=6, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t86 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144)) * 4) % 2 ^ 64) := by
      unfold t86
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 24576), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t87 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) := by
      unfold t87
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6144) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 6144 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=6, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t86 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144)) * 4) % 2 ^ 64) := by
      unfold t86
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 24576), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t86 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t90 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) := by
      unfold t90
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6146) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 6146 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=7, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t93 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168)) * 4) % 2 ^ 64) := by
      unfold t93
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 28672), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t94 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) := by
      unfold t94
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7168) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 7168 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=7, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t93 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168)) * 4) % 2 ^ 64) := by
      unfold t93
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 28672), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t93 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t97 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) := by
      unfold t97
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7170) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 7170 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=8, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t100 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192)) * 4) % 2 ^ 64) := by
      unfold t100
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 32768), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t101 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) := by
      unfold t101
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8192) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 8192 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=8, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t100 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192)) * 4) % 2 ^ 64) := by
      unfold t100
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 32768), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t100 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t104 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) := by
      unfold t104
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8194) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 8194 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=9, q=0 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr : evalInt env M₀ t107 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216)) * 4) % 2 ^ 64) := by
      unfold t107
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 36864), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t108 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) := by
      unfold t108
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9216) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 9216 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_accum p=9, q=1 (view 2)
    refine ⟨trivial, fun iter hiter _ layout hlay => ?_⟩
    cases hiter
    have haddr_p : evalInt env M₀ t107 = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216)) * 4) % 2 ^ 64) := by
      unfold t107
      rw [evalInt_add64 h_dqa_base (evalInt_const env M₀ 36864), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t107 (.const 8)) = some ((paramInt L 168 .w64 + ((cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) + ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218)) * 4) % 2 ^ 64) := by
      rw [evalInt_add64 haddr_p (evalInt_const env M₀ 8), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring_nf
    have hlin : evalInt env M₀ t111 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) := by
      unfold t111
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9218) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)) = _ from hrem]
    exact dqa_write_lands F hlay hcx hcy hcz ht 9218 (by omega) (by omega) (by decide) _ _ rfl hidx_ev haddr
  · -- dq_semaphore (view 3)
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    cases hiter
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hp216 := evalInt_env_param he M₀ F.hload_216
    have hgd' : t = 0 ∧ paramInt L 216 .w64 ≠ 0 := by
      have hne := evalInt_setp_s32_ne htid_ev (evalInt_const env M₀ 0) (by omega) (by omega) (by decide) (by decide)
      have heq0 := evalInt_setp_s64_eq0 hp216 F.hp216.1 F.hp216.2
      have hnot := evalInt_pnot_ite (evalInt_pbin_or_ite hne heq0)
      rw [holdsIn_iff_evalInt hnot] at hgd; split_ifs at hgd <;> omega
    have hsem_b : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31 := F.hsem_bound hgd'.2
    have hB_pos : (0 : ℤ) < (sz.B : ℤ) := by omega
    have hH_pos : (0 : ℤ) < (sz.H : ℤ) := by omega
    have hNM_pos : (0 : ℤ) < (sz.NM : ℤ) := by omega
    have hm1_lt : (sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ) < (sz.NM : ℤ) * (sz.B : ℤ) := by nlinarith
    have hm1_b : (sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by nlinarith
    have hm2_lt : ((sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ)) * (sz.H : ℤ) + (cid.y : ℤ) < (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) := by nlinarith
    have hp208 : evalInt env M₀ (.var (.param 208 .w32)) = some (sz.B : ℤ) := by
      rw [← F.hB_eq]; exact evalInt_env_param he M₀ F.hload_208
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.H : ℤ) := by
      rw [← F.hH_eq]; exact evalInt_env_param he M₀ F.hload_16
    have hB64 : evalInt env M₀ t114 = some (sz.B : ℤ) := by
      unfold t114; exact evalInt_cvt_s32_s64_exact hp208 (by omega) (by omega)
    have hdivB : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114) = some 0 := by
      rw [evalInt_div_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
      congr 1; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hremB : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114) = some (cid.z : ℤ) := by
      rw [evalInt_rem_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hidx0 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114)) = some (cid.x : ℤ) := by
      rw [evalInt_add64_exact (bas := .s) hcx_u hdivB (by omega) (by omega)]; congr 1; try omega
    have hidx_ev : ViewElem.indicesAt { view := 3, indices := [.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114), .app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114, t10] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.x : ℤ), (cid.z : ℤ), (cid.y : ℤ)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114)) = _ from hidx0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114) = _ from hremB,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u]
    have hm1 := evalInt_madLo32_exact (bas := .s) hp208 hcx_ev hcz_ev (by positivity) hm1_b
    have hm2 := evalInt_madLo32_exact (bas := .s) hm1 hp16 hcy_ev (by positivity) (by omega)
    have hmw := evalInt_mulWide_s32_exact hm2 (evalInt_const env M₀ 4) (by positivity) (by omega) (by decide) (by decide)
    have haddr := evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_216) hmw
    refine ⟨_, rfl, _, rfl, _, hidx_ev, _, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    refine ⟨by lowered_simp [bumpLast]; omega, fun e he_idx => ?_⟩
    rcases e with ⟨m_f, b_f, h_f, ⟨⟩⟩
    change [(m_f : ℤ), (b_f : ℤ), (h_f : ℤ)] = [(cid.x : ℤ), (cid.z : ℤ), (cid.y : ℤ)] at he_idx
    simp only [List.cons.injEq, and_true] at he_idx; rcases he_idx with ⟨hmf, hbf, hhf⟩
    refine ⟨paramInt L 216 .w64 + ((h_f : ℤ) + (b_f : ℤ) * (sz.H : ℤ) + (m_f : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4,
      .int .w32 true, .w32, ?_, rfl, by decide, ?_, Or.inl rfl⟩
    · dsimp only [MemSpec.of, memSpec]
      have h16_s : signedBits .w32 (paramInt L 16 .w32) = (sz.H : ℤ) := by
        rw [F.hH_eq]; exact signedBits_of_lt_half (by omega) (by omega)
      have h208_s : signedBits .w32 (paramInt L 208 .w32) = (sz.B : ℤ) := by
        rw [F.hB_eq]; exact signedBits_of_lt_half (by omega) (by omega)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, params, binding, F.hint_216, F.hint_16, F.hint_208, h16_s, h208_s]
    · rw [hmf, hbf, hhf]; simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; ring

/-! ## 5. No-Padding Helper, `OneWriter`, and `OutputPlaces` -/

set_option maxHeartbeats 12000000 in
private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM)
      (i : FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq) (cuts : CutVal),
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
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  let env := cutIterEnv cuts L cid t none 0
  have he := envAgrees_cutIterEnv cuts L cid t
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, hrow_tid_u, hcx_u, hcx_bm_u, _, _⟩ := eval_common F he hcx hcy hcz ht
  obtain ⟨_, h_cx_te, h_t4⟩ := eval_dqa_base F he hcx hcy hcz ht
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_lt : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hR := F.hR; have hD := F.hD
  have hB_b := F.hB_lt
  have htid_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
  have hrow_0 : evalInt env M₀ t14 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ)) := by
    unfold t14
    rw [evalInt_add64_exact (bas := .s) hrow_tid_u hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_1 : evalInt env M₀ t21 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16) := by
    unfold t21
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 16) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_2 : evalInt env M₀ t24 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32) := by
    unfold t24
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 32) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_3 : evalInt env M₀ t27 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48) := by
    unfold t27
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 48) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_4 : evalInt env M₀ t30 = some ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64) := by
    unfold t30
    have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 64) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha1 hcx_bm_u (by omega) (by omega)]; congr 1; omega
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t14] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ))] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t14 = _ from hrow_0]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t21] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 16)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t21 = _ from hrow_1]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t24] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 32)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t24 = _ from hrow_2]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t27] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 48)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t27 = _ from hrow_3]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hidx_ev : ViewElem.indicesAt { view := 0, indices := [t9, t10, t30] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 80 + (t / 16 : ℕ) + 64)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t30 = _ from hrow_4]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have ht_lt : t < 80 := (eval_lse_write_guard F he hcx ht).mp hgd
    have htid_u : evalInt env M₀ t37 = some (t : ℤ) := by
      unfold t37; exact evalInt_cvt_s32_u64_exact htid_ev (by omega) (by omega)
    have hrow_u : evalInt env M₀ t38 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t38; exact evalInt_add64_exact (bas := .s) hcx_bm_u htid_u (by omega) (by omega)
    have hidx_ev : ViewElem.indicesAt { view := 1, indices := [t9, t10, t38] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ) * 80 + (t : ℤ)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t38 = _ from hrow_u]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t43 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) := by
      unfold t43
      rw [evalInt_add64_exact (bas := .s) h_cx_te h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t48 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) := by
      unfold t48
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t52 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) := by
      unfold t52
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1024) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t55 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) := by
      unfold t55
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1026) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t59 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) := by
      unfold t59
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2048) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t62 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) := by
      unfold t62
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2050) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t66 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) := by
      unfold t66
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3072) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t69 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) := by
      unfold t69
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3074) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t73 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) := by
      unfold t73
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4096) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t76 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) := by
      unfold t76
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4098) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t80 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) := by
      unfold t80
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5120) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t83 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) := by
      unfold t83
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5122) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t87 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) := by
      unfold t87
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6144) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t90 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) := by
      unfold t90
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6146) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t94 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) := by
      unfold t94
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7168) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t97 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) := by
      unfold t97
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7170) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t101 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) := by
      unfold t101
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8192) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t104 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) := by
      unfold t104
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8194) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t108 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) := by
      unfold t108
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9216) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hlin : evalInt env M₀ t111 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) := by
      unfold t111
      have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9218) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega
  · cases hiter
    have hp208 : evalInt env M₀ (.var (.param 208 .w32)) = some (sz.B : ℤ) := by
      rw [← F.hB_eq]; exact evalInt_env_param he M₀ F.hload_208
    have hB64 : evalInt env M₀ t114 = some (sz.B : ℤ) := by
      unfold t114; exact evalInt_cvt_s32_s64_exact hp208 (by omega) (by omega)
    have hdivB : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114) = some 0 := by
      rw [evalInt_div_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
      congr 1; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hremB : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114) = some (cid.z : ℤ) := by
      rw [evalInt_rem_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hidx0 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114)) = some (cid.x : ℤ) := by
      rw [evalInt_add64_exact (bas := .s) hcx_u hdivB (by omega) (by omega)]; congr 1; try omega
    have hidx_ev : ViewElem.indicesAt { view := 3, indices := [.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114), .app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114, t10] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.x : ℤ), (cid.z : ℤ), (cid.y : ℤ)] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114)) = _ from hidx0,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114) = _ from hremB,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u]
    rw [hidx_ev] at hwidx; injection hwidx with hw_eq; subst hw_eq
    change some _ = some o at ho; injection ho with ho_eq; subst ho_eq
    refine ⟨0, by decide, ?_⟩
    lowered_simp [bumpLast]; omega

private theorem dqa_idx_even {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (F : PreFacts L M₀ sz s) (hgrid : InGrid L summary.ntid cid t)
    {w : WriteEventSummary} (hw : w ∈ summary.writes)
    (hview : w.elem.view = 2)
    (hiter : LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter)
    {idx : List ℤ} (hidx : w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx) :
    ∃ a b c d, idx = [a, b, c, d] ∧ d % 2 = 0 := by
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid; rw [summary_ntid] at ht
  let env := cutIterEnv cuts L cid t none 0
  have he := envAgrees_cutIterEnv cuts L cid t
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, _, _, _, _, _⟩ := eval_common F he hcx hcy hcz ht
  obtain ⟨_, h_cx_te, h_t4⟩ := eval_dqa_base F he hcx hcy hcz ht
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hNM_b := F.hNM_bound
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hview
  · cases hview
  · cases hview
  · cases hview
  · cases hview
  · cases hview
  · cases hiter
    have hlin : evalInt env M₀ t43 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) := by
      unfold t43; rw [evalInt_add64_exact (bas := .s) h_cx_te h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t43 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t43 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 0) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t48 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) := by
      unfold t48; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t48 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t48 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t52 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) := by
      unfold t52; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1024) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t52 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t52 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1024) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t55 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) := by
      unfold t55; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 1026) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t55 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t55 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 1026) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t59 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) := by
      unfold t59; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2048) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t59 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t59 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2048) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t62 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) := by
      unfold t62; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 2050) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t62 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t62 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 2050) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t66 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) := by
      unfold t66; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3072) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t66 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t66 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3072) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t69 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) := by
      unfold t69; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 3074) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t69 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t69 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 3074) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t73 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) := by
      unfold t73; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4096) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t73 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t73 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4096) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t76 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) := by
      unfold t76; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 4098) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t76 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t76 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 4098) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t80 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) := by
      unfold t80; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5120) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t80 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t80 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5120) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t83 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) := by
      unfold t83; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 5122) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t83 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t83 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 5122) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t87 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) := by
      unfold t87; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6144) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t87 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t87 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6144) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t90 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) := by
      unfold t90; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 6146) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t90 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t90 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 6146) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t94 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) := by
      unfold t94; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7168) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t94 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t94 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7168) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t97 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) := by
      unfold t97; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 7170) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t97 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t97 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 7170) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t101 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) := by
      unfold t101; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8192) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t101 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t101 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8192) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t104 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) := by
      unfold t104; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 8194) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t104 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t104 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 8194) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t108 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) := by
      unfold t108; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9216) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t108 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t108 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9216) % 128, rfl, by omega⟩
  · cases hiter
    have hlin : evalInt env M₀ t111 = some ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) := by
      unfold t111; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const env M₀ 9218) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; try omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hidx_ev : ViewElem.indicesAt { view := 2, indices := [t9, t10, .app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128), .app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)] } (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) % 128] := by
      simp [ViewElem.indicesAt, List.mapM, List.mapM.loop, show evalInt (cutIterEnv cuts L cid t none 0) M₀ t9 = _ from hcz_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ t10 = _ from hcy_u,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t111 (.const 128)) = _ from hdiv,
        show evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t111 (.const 128)) = _ from hrem]
    rw [hidx_ev] at hidx; injection hidx with heq; subst heq
    exact ⟨(cid.z : ℤ), (cid.y : ℤ), ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) / 128, ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + 9218) % 128, rfl, by omega⟩
  · cases hview

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.oneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜))
    (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hM _ hpre _ layout _ o _ hveq cid cid' t t' iter₁ iter₂
    hgrid₁ hgrid₂ hiter₁ hiter₂ _ _ idx₁ hidx₁ _ idx₂ hidx₂ _ k₁ hk₁ k₂ hk₂ hbump
  have hlen : summary.writes.length = 27 := rfl
  have hinfo : ∀ (n : Nat) (hn : n < summary.writes.length),
      ∃ v sp bys, (summary.writes[n]'hn).elem.view = v ∧ (summary.writes[n]'hn).span = sp ∧ (summary.writes[n]'hn).bytes = bys ∧
        ((v = 2 ∧ sp = 2 ∧ bys = 8) ∨ (v ≠ 2 ∧ sp = 1 ∧ bys = 4)) := by
    intro n hn
    match n, hn with
    | 0, _ => exact ⟨0, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 1, _ => exact ⟨0, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 2, _ => exact ⟨0, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 3, _ => exact ⟨0, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 4, _ => exact ⟨0, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 5, _ => exact ⟨1, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | 6, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 7, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 8, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 9, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 10, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 11, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 12, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 13, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 14, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 15, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 16, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 17, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 18, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 19, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 20, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 21, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 22, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 23, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 24, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 25, _ => exact ⟨2, 2, 8, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | 26, _ => exact ⟨3, 1, 4, rfl, rfl, rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
    | n' + 27, hn => omega
  obtain ⟨v₁, sp₁, by₁, hv₁, hsp₁, hby₁, hcase₁⟩ := hinfo n₁ h₁
  obtain ⟨v₂, sp₂, by₂, hv₂, hsp₂, hby₂, hcase₂⟩ := hinfo n₂ h₂
  have hv12 : v₁ = v₂ := by rw [← hv₁, ← hv₂]; exact hveq.symm
  subst hv12
  rcases hcase₁ with ⟨rfl, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩
  · rcases hcase₂ with ⟨_, rfl, rfl⟩ | ⟨hne2, _, _⟩
    · have F := launch_pre_facts hL hM hpre
      obtain ⟨a₁, b₁, c₁, d₁, rfl, hd₁⟩ := dqa_idx_even F hgrid₁ (List.getElem_mem h₁) hv₁ hiter₁ hidx₁
      obtain ⟨a₂, b₂, c₂, d₂, rfl, hd₂⟩ := dqa_idx_even F hgrid₂ (List.getElem_mem h₂) hv₂ hiter₂ hidx₂
      simp only [bumpLast, List.cons.injEq, and_true] at hbump
      rcases hbump with ⟨ha, hb, hc, hd⟩
      have hk12 : k₁ = k₂ ∧ d₁ = d₂ := by omega
      exact ⟨by simp [ha, hb, hc, hk12.2], by omega, by omega⟩
    · exact absurd rfl hne2
  · rcases hcase₂ with ⟨heq, _, _⟩ | ⟨_, rfl, rfl⟩
    · exact absurd heq hne
    · have hk1 : k₁ = 0 := by omega
      have hk2 : k₂ = 0 := by omega
      subst hk1; subst hk2
      have hzero : ∀ l : List ℤ, bumpLast l 0 = l := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih => cases tl with
          | nil => simp [bumpLast]
          | cons b rest => simp [bumpLast]; exact ih
      rw [hzero, hzero] at hbump
      exact ⟨hbump.symm, by omega, by omega⟩

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.outputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

/-! ## 6. `ElementsWritten` (Views 0, 1, 2 Unconditional; View 3 When `dq_semaphore ≠ 0`) -/

private theorem writerAt_dpsum {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {w : WriteEventSummary} {b h i_f : ℤ} {cid : Dim3} {tid : Nat}
    {ty tz tx tt : SymTerm}
    (hwl : w.loop = none)
    (hwcta : w.writerCta = [(.sreg .ctaidY, ty), (.sreg .ctaidZ, tz), (.sreg .ctaidX, tx)])
    (hwth : w.writerThread = tt)
    (hy : evalInt (withCutVal cuts (atIndices (launchEnv L) [b, h, i_f])) M₀ ty = some (cid.y : ℤ))
    (hz : evalInt (withCutVal cuts (atIndices (launchEnv L) [b, h, i_f])) M₀ tz = some (cid.z : ℤ))
    (hx : evalInt (withCutVal cuts (atIndices (launchEnv L) [b, h, i_f])) M₀ tx = some (cid.x : ℤ))
    (ht : evalInt (withCutVal cuts (atIndices (launchEnv L) [b, h, i_f])) M₀ tt = some (tid : ℤ)) :
    w.writerAt L M₀ cuts [b, h, i_f] = some (cid, tid, 0) := by
  rw [WriteEventSummary.writerAt, hwl, hwcta, hwth]
  have hlx : List.lookup (Var.sreg .ctaidX) [(.sreg .ctaidY, ty), (.sreg .ctaidZ, tz), (.sreg .ctaidX, tx)] = some tx := rfl
  have hly : List.lookup (Var.sreg .ctaidY) [(.sreg .ctaidY, ty), (.sreg .ctaidZ, tz), (.sreg .ctaidX, tx)] = some ty := rfl
  have hlz : List.lookup (Var.sreg .ctaidZ) [(.sreg .ctaidY, ty), (.sreg .ctaidZ, tz), (.sreg .ctaidX, tx)] = some tz := rfl
  simp only [hlx, hly, hlz, hx, hy, hz, ht, Option.map_some, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]
  rfl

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

private theorem eval_writer_dpsum_cta {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hb : b < sz.B) (hh : h < sz.H) (hi : i_f < sz.R) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
    evalInt env M₀ t15 = some (h : ℤ) ∧
    evalInt env M₀ t16 = some (b : ℤ) ∧
    evalInt env M₀ t18 = some ((i_f / 80 : ℕ) : ℤ) := by
  intro env
  have hb_lt : (b : ℤ) < 2 ^ 31 := by have := F.hB_lt; omega
  have hh_lt : (h : ℤ) < 2 ^ 31 := by have := F.hH_lt; omega
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (h : ℤ) := rfl
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht15 : evalInt env M₀ t15 = some (h : ℤ) := by
    unfold t15
    have hm := evalInt_mulLo64_exact (bas := .s) ho1 (evalInt_const env M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have ht16 : evalInt env M₀ t16 = some (b : ℤ) := by
    unfold t16
    have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const env M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht18 : evalInt env M₀ t18 = some ((i_f / 80 : ℕ) : ℤ) := by
    unfold t18
    rw [evalInt_div_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  exact ⟨ht15, ht16, ht18⟩

private theorem eval_writer_dpsum_tid_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hi : i_f < sz.R) (hc : (i_f % 80) / 16 = 0) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t20 =
      some ((((i_f % 80) % 16) * 16 : ℕ) : ℤ) := by
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht19 : evalInt env M₀ t19 = some (((i_f % 80 : ℕ) : ℤ) * 4) := by
    unfold t19
    rw [evalInt_rem_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have hsrc := ht19
  unfold t20
  exact evalInt_bitpack_row16 hsrc (by omega) (by omega)

private theorem eval_writer_dpsum_tid_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hi : i_f < sz.R) (hc : (i_f % 80) / 16 = 1) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t23 =
      some ((((i_f % 80) % 16) * 16 : ℕ) : ℤ) := by
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht19 : evalInt env M₀ t19 = some (((i_f % 80 : ℕ) : ℤ) * 4) := by
    unfold t19
    rw [evalInt_rem_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have hsrc : evalInt env M₀ t22 = some ((((i_f % 80 - 16 : ℕ) : ℤ)) * 4) := by
    unfold t22
    rw [evalInt_sub64_exact (bas := .u) ht19 (evalInt_const env M₀ 64) (by omega) (by omega)]
    congr 1; omega
  unfold t23
  rw [evalInt_bitpack_row16 hsrc (by omega) (by omega)]; congr 1; omega

private theorem eval_writer_dpsum_tid_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hi : i_f < sz.R) (hc : (i_f % 80) / 16 = 2) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t26 =
      some ((((i_f % 80) % 16) * 16 : ℕ) : ℤ) := by
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht19 : evalInt env M₀ t19 = some (((i_f % 80 : ℕ) : ℤ) * 4) := by
    unfold t19
    rw [evalInt_rem_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have hsrc : evalInt env M₀ t25 = some ((((i_f % 80 - 32 : ℕ) : ℤ)) * 4) := by
    unfold t25
    rw [evalInt_sub64_exact (bas := .u) ht19 (evalInt_const env M₀ 128) (by omega) (by omega)]
    congr 1; omega
  unfold t26
  rw [evalInt_bitpack_row16 hsrc (by omega) (by omega)]; congr 1; omega

private theorem eval_writer_dpsum_tid_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hi : i_f < sz.R) (hc : (i_f % 80) / 16 = 3) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t29 =
      some ((((i_f % 80) % 16) * 16 : ℕ) : ℤ) := by
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht19 : evalInt env M₀ t19 = some (((i_f % 80 : ℕ) : ℤ) * 4) := by
    unfold t19
    rw [evalInt_rem_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have hsrc : evalInt env M₀ t28 = some ((((i_f % 80 - 48 : ℕ) : ℤ)) * 4) := by
    unfold t28
    rw [evalInt_sub64_exact (bas := .u) ht19 (evalInt_const env M₀ 192) (by omega) (by omega)]
    congr 1; omega
  unfold t29
  rw [evalInt_bitpack_row16 hsrc (by omega) (by omega)]; congr 1; omega

private theorem eval_writer_dpsum_tid_4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM}
    (F : PreFacts L M₀ sz s) (cuts : CutVal)
    {b h i_f : ℕ} (hi : i_f < sz.R) (hc : (i_f % 80) / 16 = 4) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t32 =
      some ((((i_f % 80) % 16) * 16 : ℕ) : ℤ) := by
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := F.hR; have := F.hNM_bound; omega
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ht17 : evalInt env M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const env M₀ 4) (by omega) (by omega)
  have ht19 : evalInt env M₀ t19 = some (((i_f % 80 : ℕ) : ℤ) * 4) := by
    unfold t19
    rw [evalInt_rem_u64_exact ht17 (evalInt_const env M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; omega
  have hsrc : evalInt env M₀ t31 = some ((((i_f % 80 - 64 : ℕ) : ℤ)) * 4) := by
    unfold t31
    rw [evalInt_sub64_exact (bas := .u) ht19 (evalInt_const env M₀ 256) (by omega) (by omega)]
    congr 1; omega
  unfold t32
  rw [evalInt_bitpack_row16 hsrc (by omega) (by omega)]; congr 1; omega

theorem elements_written_view0 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, h, i_f, ⟨⟩⟩
  have hNM_b := F.hNM_bound
  let c : ℕ := ((i_f : ℕ) % 80) / 16
  have hc_lt : c < 5 := by dsimp only [c]; omega
  let cid : Dim3 := ⟨(i_f : ℕ) / 80, (h : ℕ), (b : ℕ)⟩
  let tid : ℕ := (((i_f : ℕ) % 80) % 16) * 16
  have hi_lt : (i_f : ℤ) < (sz.R : ℤ) := by exact_mod_cast i_f.isLt
  have hgrid : InGrid L summary.ntid cid tid := by
    refine ⟨by rw [F.hgx]; dsimp only [cid]; have := F.hR; omega, by rw [F.hgy]; exact h.isLt, by rw [F.hgz]; exact b.isLt, by rw [summary_ntid]; dsimp only [tid]; omega⟩
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := hgrid.1; have := F.hgx; omega
  have he := envAgrees_cutIterEnv cuts L cid tid
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, hrow_tid_u, _, hcx_bm_u, ht2, _⟩ :=
    eval_common F he hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)
  have hgd : HoldsIn (cutIterEnv cuts L cid tid none 0) M₀ t2 := ht2.mpr (by dsimp only [tid]; omega)
  have hrow_0 : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t14 = some ((cid.x : ℤ) * 80 + (tid / 16 : ℕ)) := by
    unfold t14; rw [evalInt_add64_exact (bas := .s) hrow_tid_u hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_1 : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t21 = some ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 16) := by
    unfold t21; have ha := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 16) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_2 : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t24 = some ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 32) := by
    unfold t24; have ha := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 32) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_3 : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t27 = some ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 48) := by
    unfold t27; have ha := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 48) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha hcx_bm_u (by omega) (by omega)]; congr 1; omega
  have hrow_4 : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t30 = some ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 64) := by
    unfold t30; have ha := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 64) hrow_tid_u (by omega) (by omega)
    rw [evalInt_add64_exact (bas := .s) ha hcx_bm_u (by omega) (by omega)]; congr 1; omega
  obtain ⟨hwy, hwz, hwx⟩ := eval_writer_dpsum_cta F cuts b.isLt h.isLt i_f.isLt
  rw [summary_eq]
  match hc : c with
  | 0 =>
    have hwt_c : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t20 = some (tid : ℤ) :=
      eval_writer_dpsum_tid_0 F cuts i_f.isLt (by dsimp only [c] at hc; omega)
    refine ⟨_, List.Mem.head _, rfl, cid, tid, 0,
      writerAt_dpsum rfl rfl rfl hwy hwz hwx hwt_c, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_0,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
      Nat.cast_zero, add_zero]
    change some [(b : ℤ), (h : ℤ), ((cid.x : ℤ) * 80 + (tid / 16 : ℕ))] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega
  | 1 =>
    have hwt_c : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t23 = some (tid : ℤ) :=
      eval_writer_dpsum_tid_1 F cuts i_f.isLt (by dsimp only [c] at hc; omega)
    refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, cid, tid, 0,
      writerAt_dpsum rfl rfl rfl hwy hwz hwx hwt_c, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_1,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
      Nat.cast_zero, add_zero]
    change some [(b : ℤ), (h : ℤ), ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 16)] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega
  | 2 =>
    have hwt_c : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t26 = some (tid : ℤ) :=
      eval_writer_dpsum_tid_2 F cuts i_f.isLt (by dsimp only [c] at hc; omega)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, cid, tid, 0,
      writerAt_dpsum rfl rfl rfl hwy hwz hwx hwt_c, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_2,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
      Nat.cast_zero, add_zero]
    change some [(b : ℤ), (h : ℤ), ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 32)] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega
  | 3 =>
    have hwt_c : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t29 = some (tid : ℤ) :=
      eval_writer_dpsum_tid_3 F cuts i_f.isLt (by dsimp only [c] at hc; omega)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, cid, tid, 0,
      writerAt_dpsum rfl rfl rfl hwy hwz hwx hwt_c, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_3,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
      Nat.cast_zero, add_zero]
    change some [(b : ℤ), (h : ℤ), ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 48)] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega
  | 4 =>
    have hwt_c : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])) M₀ t32 = some (tid : ℤ) :=
      eval_writer_dpsum_tid_4 F cuts i_f.isLt (by dsimp only [c] at hc; omega)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, cid, tid, 0,
      writerAt_dpsum rfl rfl rfl hwy hwz hwx hwt_c, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_4,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
      Nat.cast_zero, add_zero]
    change some [(b : ℤ), (h : ℤ), ((cid.x : ℤ) * 80 + (tid / 16 : ℕ) + 64)] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega
  | c' + 5 => omega

theorem elements_written_view1 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, h, i_f, ⟨⟩⟩
  have hNM_b := F.hNM_bound
  have hB_b := F.hB_lt
  have hH_b := F.hH_lt
  have hb_lt : (b : ℤ) < 2 ^ 31 := by have := b.isLt; omega
  have hh_lt : (h : ℤ) < 2 ^ 31 := by have := h.isLt; omega
  have hi_lt : (i_f : ℤ) < 2 ^ 24 := by have := i_f.isLt; have := F.hR; omega
  let cid : Dim3 := ⟨(i_f : ℕ) / 80, (h : ℕ), (b : ℕ)⟩
  let tid : Nat := (i_f : ℕ) % 80
  have hgrid : InGrid L summary.ntid cid tid := by
    refine ⟨by rw [F.hgx]; dsimp only [cid]; have := F.hR; have := i_f.isLt; omega,
            by rw [F.hgy]; exact h.isLt,
            by rw [F.hgz]; exact b.isLt,
            by rw [summary_ntid]; dsimp only [tid]; omega⟩
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := hgrid.1; have := F.hgx; omega
  have he := envAgrees_cutIterEnv cuts L cid tid
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, _, _, hcx_bm_u, _, _⟩ :=
    eval_common F he hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)
  have hgd := (eval_lse_write_guard F he hgrid.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)).mpr (by dsimp only [tid]; omega)
  have htid_ev : evalInt (cutIterEnv cuts L cid tid none 0) M₀ (.var .tid) = some (tid : ℤ) := rfl
  have htid_u : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t37 = some (tid : ℤ) := by
    unfold t37; exact evalInt_cvt_s32_u64_exact htid_ev (by omega) (by omega)
  have hrow_u : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t38 = some ((cid.x : ℤ) * 80 + (tid : ℤ)) := by
    unfold t38; exact evalInt_add64_exact (bas := .s) hcx_bm_u htid_u (by omega) (by omega)
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ)])
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (h : ℤ) := rfl
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have hwz : evalInt wenv M₀ t16 = some (cid.z : ℤ) := by
    unfold t16
    have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwy : evalInt wenv M₀ t15 = some (cid.y : ℤ) := by
    unfold t15
    have hm := evalInt_mulLo64_exact (bas := .s) ho1 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hi4 : evalInt wenv M₀ t17 = some ((i_f : ℤ) * 4) := by
    unfold t17; exact evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const wenv M₀ 4) (by omega) (by omega)
  have hwx : evalInt wenv M₀ t18 = some (cid.x : ℤ) := by
    unfold t18
    rw [evalInt_div_u64_exact hi4 (evalInt_const wenv M₀ 320) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwt : evalInt wenv M₀ t39 = some (tid : ℤ) := by
    unfold t39 t19
    have hrem := evalInt_rem_u64_exact hi4 (evalInt_const wenv M₀ 320) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_div_u64_exact hrem (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [tid]; omega
  rw [summary_eq]
  refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, cid, tid, 0,
    writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos], ?_⟩
  simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hrow_u,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
    List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
    Nat.cast_zero, add_zero]
  change some [(b : ℤ), (h : ℤ), (cid.x : ℤ) * 80 + (tid : ℤ)] = some [(b : ℤ), (h : ℤ), (i_f : ℤ)]
  congr 1; simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, tid]; omega

set_option maxHeartbeats 12000000 in
theorem elements_written_view2 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 2 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨b, h, i_f, d_f, ⟨⟩⟩
  have hNM_b := F.hNM_bound
  have hR := F.hR; have hD := F.hD
  have hB_b := F.hB_lt; have hH_b := F.hH_lt
  have hb_lt : (b : ℤ) < 2 ^ 31 := by have := b.isLt; omega
  have hh_lt : (h : ℤ) < 2 ^ 31 := by have := h.isLt; omega
  have hi_lt : (i_f : ℤ) < (sz.R : ℤ) := by exact_mod_cast i_f.isLt
  have hd_lt : (d_f : ℤ) < 128 := by have := d_f.isLt; omega
  let lin : ℕ := (i_f : ℕ) * 128 + ((d_f : ℕ) - (d_f : ℕ) % 2)
  let rem : ℕ := lin % 10240
  let p : ℕ := rem / 1024
  let q : ℕ := (rem % 4) / 2
  let cid : Dim3 := ⟨lin / 10240, (h : ℕ), (b : ℕ)⟩
  let tid : Nat := (rem % 1024) / 4
  have hp_lt : p < 10 := by dsimp only [p, rem]; omega
  have hq_lt : q < 2 := by dsimp only [q, rem, lin]; omega
  have hgrid : InGrid L summary.ntid cid tid := by
    refine ⟨by rw [F.hgx]; dsimp only [cid, lin]; omega, by rw [F.hgy]; exact h.isLt, by rw [F.hgz]; exact b.isLt, by rw [summary_ntid]; dsimp only [tid, rem]; omega⟩
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by dsimp only [cid, lin]; omega
  have he := envAgrees_cutIterEnv cuts L cid tid
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, _, _, _, _, _⟩ :=
    eval_common F he hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)
  obtain ⟨_, h_cx_te, h_t4⟩ := eval_dqa_base F he hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)])
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (h : ℤ) := rfl
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (d_f : ℤ) := rfl
  have hwz : evalInt wenv M₀ t16 = some (cid.z : ℤ) := by
    unfold t16
    have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwy : evalInt wenv M₀ t15 = some (cid.y : ℤ) := by
    unfold t15
    have hm := evalInt_mulLo64_exact (bas := .s) ho1 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hd_byte : evalInt wenv M₀ t44 = some ((lin : ℤ) * 4) := by
    unfold t44
    have hmod := evalInt_zbin_emod ho3 (by decide : (2 : ℤ) ≠ 0)
    have hm1 := evalInt_mulLo64 (bas := .s) hmod (evalInt_const wenv M₀ (-4))
    have hm2 := evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const wenv M₀ 512) (by omega) (by omega)
    have ha1 := evalInt_add64 (bas := .s) hm1 hm2
    have hm3 := evalInt_mulLo64_exact (bas := .s) ho3 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_add64 (bas := .s) ha1 hm3]
    congr 1
    simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
    have heq : (d_f : ℤ) % 2 * -4 + (i_f : ℤ) * 512 + (d_f : ℤ) * 4 = (lin : ℤ) * 4 := by dsimp only [lin]; omega
    rw [heq]; dsimp only [lin]; omega
  have hwx : evalInt wenv M₀ t45 = some (cid.x : ℤ) := by
    unfold t45
    rw [evalInt_div_u64_exact hd_byte (evalInt_const wenv M₀ 40960) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hrem : evalInt wenv M₀ t46 = some ((rem : ℤ) * 4) := by
    unfold t46
    rw [evalInt_rem_u64_exact hd_byte (evalInt_const wenv M₀ 40960) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [rem]; omega
  have hrem_decomp : (rem : ℤ) = (p : ℤ) * 1024 + (tid : ℤ) * 4 + (q : ℤ) * 2 := by
    dsimp only [p, q, tid, rem, lin]; omega
  have hlin_decomp : (cid.x : ℤ) * 10240 + (rem : ℤ) = (lin : ℤ) := by
    dsimp only [cid, rem]; omega
  rw [summary_eq]
  match hpq : 2 * p + q with
  | 0 =>
    have hwt : evalInt wenv M₀ t47 = some (tid : ℤ) := by
      unfold t47
      rw [evalInt_div_u64_exact hrem (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t43 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t43; rw [evalInt_add64_exact (bas := .s) h_cx_te h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 1 =>
    have hwt : evalInt wenv M₀ t50 = some (tid : ℤ) := by
      unfold t50 t49
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 8) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t48 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t48; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 2) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 2 =>
    have hwt : evalInt wenv M₀ t54 = some (tid : ℤ) := by
      unfold t54 t53
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 4096) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t52 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t52; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 1024) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 3 =>
    have hwt : evalInt wenv M₀ t57 = some (tid : ℤ) := by
      unfold t57 t56
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 4104) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t55 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t55; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 1026) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 4 =>
    have hwt : evalInt wenv M₀ t61 = some (tid : ℤ) := by
      unfold t61 t60
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 8192) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t59 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t59; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 2048) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 5 =>
    have hwt : evalInt wenv M₀ t64 = some (tid : ℤ) := by
      unfold t64 t63
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 8200) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t62 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t62; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 2050) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 6 =>
    have hwt : evalInt wenv M₀ t68 = some (tid : ℤ) := by
      unfold t68 t67
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 12288) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t66 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t66; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 3072) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 7 =>
    have hwt : evalInt wenv M₀ t71 = some (tid : ℤ) := by
      unfold t71 t70
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 12296) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t69 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t69; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 3074) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 8 =>
    have hwt : evalInt wenv M₀ t75 = some (tid : ℤ) := by
      unfold t75 t74
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 16384) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t73 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t73; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 4096) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 9 =>
    have hwt : evalInt wenv M₀ t78 = some (tid : ℤ) := by
      unfold t78 t77
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 16392) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t76 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t76; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 4098) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 10 =>
    have hwt : evalInt wenv M₀ t82 = some (tid : ℤ) := by
      unfold t82 t81
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 20480) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t80 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t80; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 5120) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 11 =>
    have hwt : evalInt wenv M₀ t85 = some (tid : ℤ) := by
      unfold t85 t84
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 20488) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t83 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t83; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 5122) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 12 =>
    have hwt : evalInt wenv M₀ t89 = some (tid : ℤ) := by
      unfold t89 t88
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 24576) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t87 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t87; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 6144) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 13 =>
    have hwt : evalInt wenv M₀ t92 = some (tid : ℤ) := by
      unfold t92 t91
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 24584) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t90 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t90; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 6146) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 14 =>
    have hwt : evalInt wenv M₀ t96 = some (tid : ℤ) := by
      unfold t96 t95
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 28672) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t94 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t94; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 7168) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 15 =>
    have hwt : evalInt wenv M₀ t99 = some (tid : ℤ) := by
      unfold t99 t98
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 28680) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t97 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t97; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 7170) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 16 =>
    have hwt : evalInt wenv M₀ t103 = some (tid : ℤ) := by
      unfold t103 t102
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 32768) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t101 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t101; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 8192) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 17 =>
    have hwt : evalInt wenv M₀ t106 = some (tid : ℤ) := by
      unfold t106 t105
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 32776) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t104 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t104; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 8194) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 18 =>
    have hwt : evalInt wenv M₀ t110 = some (tid : ℤ) := by
      unfold t110 t109
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 36864) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t108 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t108; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 9216) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | 19 =>
    have hwt : evalInt wenv M₀ t113 = some (tid : ℤ) := by
      unfold t113 t112
      have hsub := evalInt_sub64_exact (bas := .u) hrem (evalInt_const wenv M₀ 36872) (by omega) (by omega)
      rw [evalInt_div_u64_exact hsub (evalInt_const wenv M₀ 16) (by omega) (by omega) (by decide) (by decide)]
      congr 1; dsimp only [tid, rem]; omega
    have hlin : evalInt (cutIterEnv cuts L cid tid none 0) M₀ t111 = some ((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) := by
      unfold t111; have ha1 := evalInt_add64_exact (bas := .s) (evalInt_const _ M₀ 9218) h_cx_te (by omega) (by omega); rw [evalInt_add64_exact (bas := .s) ha1 h_t4 (by omega) (by omega)]; congr 1; dsimp only [cid, tid, rem]; omega
    have hdiv := evalInt_div_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    have hrem_d := evalInt_rem_s64 (d := 128) hlin (by omega) (by omega) (by decide) (by decide)
    refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))), rfl, cid, tid, 0,
      writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, rfl, by simp [runPos]; omega, ?_⟩
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hcz_u, hcy_u, hdiv, hrem_d,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    change some [(b : ℤ), (h : ℤ), (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) / 128),
      (((i_f : ℤ) * 128 + ((d_f : ℤ) - (d_f : ℤ) % 2)) % 128) + ↑(((d_f : ℤ) % 2).toNat)] =
      some [(b : ℤ), (h : ℤ), (i_f : ℤ), (d_f : ℤ)]
    congr 1; simp only [List.cons.injEq, true_and, and_true]; constructor <;> omega
  | k' + 20 => omega

theorem elements_written_view3_when_present :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM)
      (i : FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq) (cuts : CutVal),
      paramInt L 216 .w64 ≠ 0 →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[3]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 3 ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts h216 hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  change some _ = some view at hview; injection hview with hv; subst hv
  rcases idx with ⟨m_f, b_f, h_f, ⟨⟩⟩
  have hNM_b := F.hNM_bound; have hB_b := F.hB_lt; have hH_b := F.hH_lt
  have hm_lt : (m_f : ℤ) < 2 ^ 31 := by have := m_f.isLt; omega
  have hb_lt : (b_f : ℤ) < 2 ^ 31 := by have := b_f.isLt; omega
  have hh_lt : (h_f : ℤ) < 2 ^ 31 := by have := h_f.isLt; omega
  let cid : Dim3 := ⟨(m_f : ℕ), (h_f : ℕ), (b_f : ℕ)⟩
  have hgrid : InGrid L summary.ntid cid 0 := by
    dsimp only [cid]
    exact ⟨by rw [F.hgx]; exact m_f.isLt, by rw [F.hgy]; exact h_f.isLt, by rw [F.hgz]; exact b_f.isLt, by rw [summary_ntid]; decide⟩
  have hcx_lt : (cid.x : ℤ) < (sz.NM : ℤ) := by have := hgrid.1; have := F.hgx; omega
  let env := cutIterEnv cuts L cid 0 none 0
  have he := envAgrees_cutIterEnv cuts L cid 0
  obtain ⟨_, _, _, _, _, _, hcz_u, hcy_u, _, hcx_u, _, _, _⟩ :=
    eval_common F he hgrid.1 hgrid.2.1 hgrid.2.2.1 (by rw [← summary_ntid]; exact hgrid.2.2.2)
  have hgd : HoldsIn env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.var .tid) (.const 0))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)))) := by
    have htid_ev : evalInt env M₀ (.var .tid) = some 0 := rfl
    have hne := evalInt_setp_s32_ne htid_ev (evalInt_const env M₀ 0) (by decide) (by decide) (by decide) (by decide)
    have heq0 := evalInt_setp_s64_eq0 (evalInt_env_param he M₀ F.hload_216) F.hp216.1 F.hp216.2
    rw [holdsIn_iff_evalInt (evalInt_pnot_ite (evalInt_pbin_or_ite hne heq0))]; simp [h216]
  have hp208 : evalInt env M₀ (.var (.param 208 .w32)) = some (sz.B : ℤ) := by
    rw [← F.hB_eq]; exact evalInt_env_param he M₀ F.hload_208
  have hB64 : evalInt env M₀ t114 = some (sz.B : ℤ) := by
    unfold t114; exact evalInt_cvt_s32_s64_exact hp208 (by omega) (by omega)
  have hcz_lt : (cid.z : ℤ) < (sz.B : ℤ) := by dsimp only [cid]; exact_mod_cast b_f.isLt
  have hdivB : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114) = some 0 := by
    rw [evalInt_div_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
    congr 1; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hremB : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t9 t114) = some (cid.z : ℤ) := by
    rw [evalInt_rem_s64_term hcz_u hB64 (by omega) (by omega) (by omega) (by omega)]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hidx0 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t12 (.app2 (.ibin .div ⟨.s, .w64⟩) t9 t114)) = some (cid.x : ℤ) := by
    rw [evalInt_add64_exact (bas := .s) hcx_u hdivB (by omega) (by omega)]; congr 1; try omega
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(m_f : ℤ), (b_f : ℤ), (h_f : ℤ)])
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (m_f : ℤ) := rfl
  have ho1 : evalInt wenv M₀ (.var (.outIndex 1)) = some (b_f : ℤ) := rfl
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (h_f : ℤ) := rfl
  have hwz : evalInt wenv M₀ t15 = some (cid.z : ℤ) := by
    unfold t15
    have hm := evalInt_mulLo64_exact (bas := .s) ho1 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwx : evalInt wenv M₀ t16 = some (cid.x : ℤ) := by
    unfold t16
    have hm := evalInt_mulLo64_exact (bas := .s) ho0 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwy : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t17 (.const 4)) = some (cid.y : ℤ) := by
    unfold t17
    have hm := evalInt_mulLo64_exact (bas := .s) ho2 (evalInt_const wenv M₀ 4) (by omega) (by omega)
    rw [evalInt_div_u64_exact hm (evalInt_const wenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; dsimp only [cid]; omega
  have hwt : evalInt wenv M₀ (.const 0) = some (0 : ℤ) := rfl
  rw [summary_eq]
  refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))), rfl, cid, 0, 0,
    writerAt_zxy rfl rfl rfl hwz hwx hwy hwt, hgrid, rfl, hgd, by simp [runPos], ?_⟩
  simp only [show env = cutIterEnv cuts L cid 0 none 0 from rfl] at hidx0 hremB
  simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, hidx0, hremB, hcy_u,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
    List.reverse_cons, List.reverse_nil, List.nil_append, Nat.cast_one, Int.emod_one, Int.toNat_zero,
    Nat.cast_zero, add_zero]
  rfl

/-- Optional `dq_semaphore` output pointer is non-null (`s.dq_semaphore.isSome`). -/
def PresentSemaphore (L : Launch 𝕜) (_M₀ : Mem 𝕜) (_sz : Sizes) : Prop :=
  paramInt L 216 .w64 ≠ 0

theorem elements_written_present :
    ∀ (k : Nat) (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : FlashAttnBwdPreprocess_State 𝕜 sz.B sz.H sz.D sz.Lq sz.R sz.NM)
      (i : FlashAttnBwdPreprocess_In 𝕜 sz.B sz.H sz.Dv sz.Lq) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index,
          (k = 3 ∧ s.dq_semaphore = none) ∨
          (∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts) := by
  intro k L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  match k with
  | 0 => exact Or.inr (elements_written_view0 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx)
  | 1 => exact Or.inr (elements_written_view1 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx)
  | 2 => exact Or.inr (elements_written_view2 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx)
  | 3 =>
    by_cases h216 : paramInt L 216 .w64 = 0
    · exact Or.inl ⟨rfl, F.hsem_opt h216⟩
    · exact Or.inr (elements_written_view3_when_present L M₀ sz s i cuts h216 hL hM hS hpre hcuts layout hlay view hview idx)
  | k + 4 =>
    dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hnone := hview.symm.trans (List.getElem?_eq_none (by show 4 ≤ k + 4; omega))
    cases hnone

theorem all_structural_under_present :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) PresentSemaphore where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => writes_land L M₀ sz s i cuts
  read_events_land := fun L M₀ sz s i cuts _ => read_events_land L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := by
    intro k _ L M₀ sz s i cuts h216 hL hM hS hpre hcuts layout hlay view hview idx
    match k with
    | 0 => exact elements_written_view0 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
    | 1 => exact elements_written_view1 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
    | 2 => exact elements_written_view2 L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
    | 3 => exact elements_written_view3_when_present L M₀ sz s i cuts h216 hL hM hS hpre hcuts layout hlay view hview idx
    | k + 4 =>
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      have hnone := hview.symm.trans (List.getElem?_eq_none (by show 4 ≤ k + 4; omega))
      cases hnone

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written_view0
#print axioms elements_written_view1
#print axioms elements_written_view2
#print axioms elements_written_view3_when_present
#print axioms elements_written_present
#print axioms all_structural_under_present

end FA_3.FlashAttnBwdPreprocess.«86c56b7081».Structural
