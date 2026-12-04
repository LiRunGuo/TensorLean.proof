import FA4.FlashAttentionForwardSm90.sm90_19ccf74341.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for FA-4 `FlashAttentionForwardSm90`
(sm90, `19ccf74341`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90
  (FlashAttentionForwardSm90_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t1 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)
private def t2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t1)
private def t3 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967168))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t3) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (t3) (SymTerm.const 15)) (SymTerm.const 9))
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t4) (SymTerm.const 65408))
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t5)) (SymTerm.const 7)) (SymTerm.const 255)
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t5) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t6) (SymTerm.const 6))
private def t8 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t7)) (SymTerm.const 2)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (t4) (SymTerm.const 7))) (SymTerm.const 6)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t8) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t5) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t6) (SymTerm.const 3)))) (SymTerm.const 5)) (SymTerm.const 16))
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (t9))
private def t11 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 1))
private def t12 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t12) (SymTerm.const 3))
private def t14 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)) (SymTerm.const 1)
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (t14))
private def t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 0)
private def t17 : SymTerm := SymTerm.app1 (Fn1.pnot) (t16)
private def t18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t17)
private def t19 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 4)
private def t20 : SymTerm := SymTerm.app1 (Fn1.pnot) (t19)
private def t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t18) (t20)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t1))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t9))) (SymTerm.const 2))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t3) (SymTerm.const 128)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t24)) (SymTerm.const 7)) (SymTerm.const 255)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t24) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t25) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 16)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t3) (SymTerm.const 128)))) (SymTerm.const 64)
private def t28 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t24) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t25) (SymTerm.const 6)))) (SymTerm.const 2)
private def t29 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t28) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t28) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t28) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (t26)) (t27)) (t29)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 512)
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)) (SymTerm.const 4)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 512)
private def t36 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 9))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t22) (SymTerm.const 32)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8) (t23)) (t26)) (t27)) (t29)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t31)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 512)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 512)
private def t42 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t5) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t7) (SymTerm.const 65532))) (SymTerm.const 255)) (SymTerm.const 0))
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (t11)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t16)
private def t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t20)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 2)) (SymTerm.const 7)) (SymTerm.const 2))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t46) (SymTerm.const 0)) (SymTerm.const 0)) (SymTerm.const 128)) (SymTerm.const 0)
private def t48 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 4294967168))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t48) (SymTerm.const 128)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t49)) (SymTerm.const 7)) (SymTerm.const 255)
private def t51 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t49) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t50) (SymTerm.const 6)))) (SymTerm.const 2)
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (t36)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 2)) (SymTerm.const 7)) (SymTerm.const 2))
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.const 0)) (SymTerm.const 0)) (SymTerm.const 128)) (SymTerm.const 0)
private def t55 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 4294967168))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t55) (SymTerm.const 128)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t56)) (SymTerm.const 7)) (SymTerm.const 255)
private def t58 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t56) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t57) (SymTerm.const 6)))) (SymTerm.const 2)
private def t59 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t18) (t19)
private def t60 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (t60)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 128)) (SymTerm.const 0)
private def t63 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.const 4294967168))
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t63) (SymTerm.const 128)
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t64)) (SymTerm.const 7)) (SymTerm.const 255)
private def t66 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t64) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t65) (SymTerm.const 6)))) (SymTerm.const 2)
private def t67 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (t67)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 128)) (SymTerm.const 0)
private def t70 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.const 4294967168))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t70) (SymTerm.const 128)
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t71)) (SymTerm.const 7)) (SymTerm.const 255)
private def t73 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t71) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t72) (SymTerm.const 6)))) (SymTerm.const 2)
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t19)
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t46) (t60)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 128)) (SymTerm.const 0)
private def t77 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t76) (SymTerm.const 4294967168))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t77) (SymTerm.const 128)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t78)) (SymTerm.const 7)) (SymTerm.const 255)
private def t80 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t78) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t79) (SymTerm.const 6)))) (SymTerm.const 2)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t53) (t67)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t81) (SymTerm.const 128)) (SymTerm.const 0)
private def t83 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 4294967168))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t83) (SymTerm.const 128)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t84)) (SymTerm.const 7)) (SymTerm.const 255)
private def t86 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t84) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t85) (SymTerm.const 6)))) (SymTerm.const 2)
private def t87 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (t14)
private def t88 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t87) (t17)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 0)) (SymTerm.const 256)
private def t90 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t89) (SymTerm.const 4294967168))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t90) (SymTerm.const 128)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t91)) (SymTerm.const 7)) (SymTerm.const 255)
private def t93 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t91) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t92) (SymTerm.const 6)))) (SymTerm.const 2)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 0)) (SymTerm.const 256)
private def t95 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t94) (SymTerm.const 4294967168))
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t95) (SymTerm.const 128)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t96)) (SymTerm.const 7)) (SymTerm.const 255)
private def t98 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t96) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t97) (SymTerm.const 6)))) (SymTerm.const 2)
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t87) (t16)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 0)) (SymTerm.const 256)
private def t101 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t100) (SymTerm.const 4294967168))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t101) (SymTerm.const 128)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t102)) (SymTerm.const 7)) (SymTerm.const 255)
private def t104 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t102) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t103) (SymTerm.const 6)))) (SymTerm.const 2)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t81) (SymTerm.const 0)) (SymTerm.const 256)
private def t106 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t105) (SymTerm.const 4294967168))
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w16 }) (t106) (SymTerm.const 128)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (t107)) (SymTerm.const 7)) (SymTerm.const 255)
private def t109 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t107) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t108) (SymTerm.const 6)))) (SymTerm.const 2)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t111 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 0)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t112) (SymTerm.const 128)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (t113)
private def t115 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t114) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t114) (SymTerm.var (Var.tmapDim 512 1)))
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t112) (SymTerm.const 128)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t116) (SymTerm.const 1))
private def t118 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t117) (SymTerm.const 0)
private def t119 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 512 2)))
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t116) (SymTerm.const 1)) (SymTerm.const 1))
private def t121 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t120) (SymTerm.const 0)
private def t122 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t121) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.var (Var.tmapDim 512 3)))
private def t123 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 512 0)))) (t115)) (t119)) (t122)
private def t124 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t110)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t124) (SymTerm.const 2)
private def t126 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t114)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t126) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t128 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t117)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t130 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t120)
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t130) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 512 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 512)) (t125)) (t127)) (t129)) (t131)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 1)
private def t134 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 2))
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t134) (SymTerm.const 128)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 3))) (SymTerm.const 1)
private def t137 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 4))
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t134) (SymTerm.const 128)
private def t139 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t138) (SymTerm.const 0)) (SymTerm.const 127)) (SymTerm.const 6)
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t137) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 0))) (t139)) (SymTerm.const 0)
private def t141 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))) (SymTerm.const 0)
private def t142 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t140) (SymTerm.const 8192)
private def t143 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t138) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t140) (SymTerm.const 64)) (SymTerm.const 128)))
private def t144 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t137) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t140) (SymTerm.const 64)))
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 64) (t110)
private def t146 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t145) (SymTerm.const 0)
private def t147 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t146) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t145) (SymTerm.var (Var.tmapDim 512 0)))) (t115)) (t119)) (t122)
private def t148 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t145)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 2)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 512)) (t149)) (t127)) (t129)) (t131)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t137) (SymTerm.const 64)
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t151) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 0))) (t139)) (SymTerm.const 0)
private def t153 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t152) (SymTerm.const 8192)
private def t154 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t138) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t152) (SymTerm.const 64)) (SymTerm.const 128)))
private def t155 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t151) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t152) (SymTerm.const 64)))
private def t156 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 256 0)))
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.const 31)) (SymTerm.const 25))
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t157) (SymTerm.const 4294967168)
private def t159 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.const 4294967295)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (t158))) (SymTerm.const 1) (SymTerm.const 0)
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t157) (SymTerm.const 7)) (t159)
private def t161 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t160) (SymTerm.const 7)
private def t162 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t161) (SymTerm.const 4294967168)) (t113)
private def t163 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t162) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t162) (SymTerm.var (Var.tmapDim 256 1)))
private def t164 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 256 2)))
private def t165 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t121) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.var (Var.tmapDim 256 3)))
private def t166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 256)) (t125)
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 1)) (SymTerm.const 2)) (SymTerm.const 2)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t162)) (t167)
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t130) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 256 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t171 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t172 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t113)
private def t173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t172)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.const 128))) (SymTerm.const 128)
private def t175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t159) (SymTerm.const 128)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t173) (t174)) (t175)
private def t177 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t178 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t146) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t145) (SymTerm.var (Var.tmapDim 256 0)))
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 256)) (t149)
private def t180 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t124)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (t113)
private def t182 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t181) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t181) (SymTerm.var (Var.tmapDim 128 1)))
private def t183 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 128 2)))
private def t184 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t121) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.var (Var.tmapDim 128 3)))
private def t185 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t181)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t186 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t130) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 128 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 128))
private def t189 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t160) (SymTerm.const 2))
private def t190 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-128))
private def t191 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t161) (t190)) (SymTerm.const 4294967040)) (t113)
private def t192 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t191) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t191) (SymTerm.var (Var.tmapDim 256 1)))
private def t193 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t191)) (t167)
private def t194 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (t160)) (SymTerm.const 1))
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 18446744073709551615) (t194)
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t195) (SymTerm.const 1)
private def t197 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t194) (SymTerm.const 18446744073709551615)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t195) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t194) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t195))) (SymTerm.const 2147483647))
private def t198 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))) (SymTerm.const (-128))
private def t199 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-256)) (t172)) (t198)) (t174)) (t175)
private def t200 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 384 0)))
private def t201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t158) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t159) (SymTerm.const 7))) (t190)) (SymTerm.const 4294967168)) (t113)
private def t202 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t201) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t201) (SymTerm.var (Var.tmapDim 384 1)))
private def t203 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 384 2)))
private def t204 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t121) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.var (Var.tmapDim 384 3)))
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 384)) (t125)
private def t206 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 1)) (SymTerm.const 2)) (SymTerm.const 2)
private def t207 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t201)) (t206)
private def t208 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 2)) (SymTerm.const 2)) (SymTerm.const 2))
private def t209 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t130) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 384 3)) (SymTerm.const 2)) (SymTerm.const 2))
private def t210 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t173) (t198)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 16 (Width.w32)))) (SymTerm.const 128)) (SymTerm.const 128))) (t175)
private def t211 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t146) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t145) (SymTerm.var (Var.tmapDim 384 0)))
private def t212 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 384)) (t149)
private def t213 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t113) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t113) (SymTerm.var (Var.tmapDim 384 1)))
private def t214 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t172) (t206)

private def loop0 : LoopSummary :=
  { depth := 0, trips := t196, tripsHold := t197, site := 149, entry := t189 }

private theorem summary_eq : summary =
  { ntid := 384
    params := [(16, Width.w32), (0, Width.w32), (64, Width.w64), (96, Width.w64), (88, Width.w64)]
    writes := [
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (t21)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [SymTerm.const 1, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 0)] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t21)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [SymTerm.const 1, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 0)] },
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t45)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t47
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t48) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t49) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t50) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t51) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t51) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t51) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (t45)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t54
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t55) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t56) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t57) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t58) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t58) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (t59)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t62
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t63) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t64) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t65) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t66) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t66) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t66) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t59)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t69
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t69) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t70) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t71) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t72) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t73) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t73) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t73) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t74)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t76
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t76) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t77) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t78) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t79) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t80) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t80) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t80) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (t74)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t82
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t82) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t83) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t84) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t85) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t86) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (t88)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t89
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t89) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t90) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t91) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t92) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t93) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t93) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t93) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t88)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t94
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t94) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t95) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t96) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t97) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t98) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t98) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t98) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1701
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t99)
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t100
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t100) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t101) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t102) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t103) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t104) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t104) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t104) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1704
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (t99)
    addr := t37
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), t38] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t40), (Var.sreg (SReg.ctaidY), t33), (Var.sreg (SReg.ctaidZ), t34)]
    writerThread := t105
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t105) (SymTerm.const 384), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w16 }) (t106) (SymTerm.const 128)))) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t107) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t108) (SymTerm.const 3)))) (SymTerm.const 5)))) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t109) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) (t109) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (t109) (SymTerm.const 5)) (SymTerm.const 7))) (SymTerm.const 65528))))) (SymTerm.const 4)))] },
  { site := 1714
    guard := t123
    addr := t132
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t130, SymTerm.const 0, t126, t128, t124] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t133), (Var.sreg (SReg.ctaidX), t135), (Var.sreg (SReg.ctaidY), t136)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t140)]
    writerDomain := [t141, t142, t143, t144] },
  { site := 1716
    guard := t147
    addr := t150
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t130, SymTerm.const 0, t126, t128, t148] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t133), (Var.sreg (SReg.ctaidX), t135), (Var.sreg (SReg.ctaidY), t136)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t152)]
    writerDomain := [t141, t153, t154, t155] },
  { site := 1714
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t45) (t123)
    addr := t132
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t130, SymTerm.const 0, t126, t128, t124] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t133), (Var.sreg (SReg.ctaidX), t135), (Var.sreg (SReg.ctaidY), t136)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t140)]
    writerDomain := [t141, t142, t143, t144] },
  { site := 1716
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t45) (t147)
    addr := t150
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t130, SymTerm.const 0, t126, t128, t148] }
    loop := none
    boxElems := some 8192
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t133), (Var.sreg (SReg.ctaidX), t135), (Var.sreg (SReg.ctaidY), t136)]
    writerThread := SymTerm.var (Var.tid)
    writerInst := [(Var.boxElem, t152)]
    writerDomain := [t141, t153, t154, t155] }
  ]
    reads := [
  { site := 109
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t156) (t163)) (t164)) (t165)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t166) (t168)) (t169)) (t170)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t171, t176, t177, t124] }) 1
    cells := [] },
  { site := 116
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t178) (t163)) (t164)) (t165)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t179) (t168)) (t169)) (t170)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t171, t176, t177, t180] }) 1
    cells := [] },
  { site := 132
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 128 0)))) (t182)) (t183)) (t184)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 128)) (t125)) (t185)) (t186)) (t187)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 0, indices := [t171, t188, t177, t124] }) 1
    cells := [] },
  { site := 139
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t146) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t145) (SymTerm.var (Var.tmapDim 128 0)))) (t182)) (t183)) (t184)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 128)) (t149)) (t185)) (t186)) (t187)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 0, indices := [t171, t188, t177, t180] }) 1
    cells := [] },
  { site := 176
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t189) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t156) (t192)) (t164)) (t165))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t166) (t193)) (t169)) (t170)
    bytes := 2
    loop := some loop0
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t171, t199, t177, t124] }) 1
    cells := [] },
  { site := 183
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t189) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t178) (t192)) (t164)) (t165))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t179) (t193)) (t169)) (t170)
    bytes := 2
    loop := some loop0
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [t171, t199, t177, t180] }) 1
    cells := [] },
  { site := 204
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t189) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t200) (t202)) (t203)) (t204))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t205) (t207)) (t208)) (t209)
    bytes := 2
    loop := some loop0
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t171, t210, t177, t124] }) 1
    cells := [] },
  { site := 211
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t189) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t211) (t202)) (t203)) (t204))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t207)) (t208)) (t209)
    bytes := 2
    loop := some loop0
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t171, t210, t177, t180] }) 1
    cells := [] },
  { site := 238
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t200) (t213)) (t203)) (t204)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t205) (t214)) (t208)) (t209)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t171, t172, t177, t124] }) 1
    cells := [] },
  { site := 246
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t211) (t213)) (t203)) (t204)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t214)) (t208)) (t209)
    bytes := 2
    loop := none
    boxElems := some 8192
    lift := .elems ({ view := 2, indices := [t171, t172, t177, t180] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 384 := by rw [summary_eq]

/-! ## 2. Bitwise & Generic `evalInt` Helpers -/

private theorem nat_and_65408 (x : Nat) (hx : x < 65536) : x &&& 65408 = x / 128 * 128 := by
  have h := nat_and_mask_eq x 65408 16 7 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 7 : Nat) = 128 by decide, show (2 ^ (16 - 7) : Nat) = 512 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem nat_and_65528 (x : Nat) (hx : x < 65536) : x &&& 65528 = x / 8 * 8 := by
  have h := nat_and_mask_eq x 65528 16 3 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 3 : Nat) = 8 by decide, show (2 ^ (16 - 3) : Nat) = 8192 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem nat_and_65532 (x : Nat) (hx : x < 65536) : x &&& 65532 = x / 4 * 4 := by
  have h := nat_and_mask_eq x 65532 16 2 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 2 : Nat) = 4 by decide, show (2 ^ (16 - 2) : Nat) = 16384 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem nat_and_4294967168 (x : Nat) (hx : x < 2 ^ 32) : x &&& 4294967168 = x / 128 * 128 := by
  have h := nat_and_mask_eq x 4294967168 32 7 (by decide) (by decide)
  rw [h]; simp only [show (2 ^ 7 : Nat) = 128 by decide, show (2 ^ (32 - 7) : Nat) = 2 ^ 25 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem nat_and_pow2_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

section EvalHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_cvt_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss sd : Bool} {st dt : Width} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x)
    (hst : x < 2 ^ (st.bits - 1)) (hdt : x < 2 ^ dt.bits) :
    evalInt env M (.app1 (.cvt ss st sd dt dt) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hst2 : x < 2 ^ st.bits := by
    cases st <;> simp only [Width.bits, Nat.reduceSub] at hst ⊢ <;> omega
  rw [Int.emod_eq_of_lt hx0 hst2]
  cases ss <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Int.emod_eq_of_lt hx0 hdt, Int.emod_eq_of_lt hx0 hdt]
  · rw [toSigned_eq_self hx0 hst, Int.emod_eq_of_lt hx0 hdt, Int.emod_eq_of_lt hx0 hdt]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some (x % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq, Int.emod_emod]
  have hd : ((2 : ℤ) ^ 16) ∣ (2 ^ 32) := ⟨2 ^ 16, by decide⟩
  exact Int.emod_emod_of_dvd x hd

private theorem evalInt_add16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w16⟩) a b) = some ((x + y) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  exact toSigned_add_toSigned_emod .w16 x y

private theorem evalInt_sub16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w16⟩) a b) = some ((x - y) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  exact toSigned_sub_toSigned_emod .w16 x y

private theorem evalInt_and16_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x m : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hm0 : 0 ≤ m) (hml : m < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w16⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hm0 hml]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_shr16_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 16) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.u, .w16⟩) a (.const k)) = some ((x / 2 ^ k) % 2 ^ 16) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some]

private theorem evalInt_shr16_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 16) (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) :
    evalInt env M (.app2 (.shr ⟨.s, .w16⟩) a (.const k)) = some (x / 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  rw [toSigned_eq_self hx0 (by simp [Width.bits]; omega)]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hql : x / (2 ^ k : ℤ) < 2 ^ 16 := lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_shr32_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 32) (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) = some (x / 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  rw [toSigned_eq_self hx0 (by simp [Width.bits]; omega)]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hql : x / (2 ^ k : ℤ) < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_div_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hd0 : 0 < d) (hdl : d < 2 ^ 15) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w16⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 15 ≤ x) := by omega
  have hd' : ¬ (2 ^ 15 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 15 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 16 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_rem_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hd0 : 0 < d) (hdl : d < 2 ^ 15) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w16⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, reduceCtorEq, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 15 ≤ x) := by omega
  have hd' : ¬ (2 ^ 15 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 15 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 16 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

private theorem evalInt_div_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) (hd0 : 0 < d) (hdl : d < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 31 ≤ x) := by omega
  have hd' : ¬ (2 ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

private theorem evalInt_mulWide_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 15) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      toSigned_eq_self hy0 (by simp [Width.bits]; omega)]
  have h0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hlt : x * y < 2 ^ 32 := by nlinarith
  exact Int.emod_eq_of_lt h0 hlt

private theorem evalInt_neg_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.iun .neg ⟨.s, .w32⟩) a) = some ((-x) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Width.bits, Option.map_some]

end EvalHelpers

/-! ## 3. `LaunchFits`, `ViewForms`, `CutsHold`, & `PreFacts` -/

private theorem h_mQ_s0_str : ((Layout.Expr.var "mQ.shape").get (Layout.Expr.lit 0)).toString = "mQ.shape[0]" := rfl
private theorem h_mQ_s1_str : ((Layout.Expr.var "mQ.shape").get (Layout.Expr.lit 1)).toString = "mQ.shape[1]" := rfl
private theorem h_mQ_s2_str : ((Layout.Expr.var "mQ.shape").get (Layout.Expr.lit 2)).toString = "mQ.shape[2]" := rfl
private theorem h_mQ_s3_str : ((Layout.Expr.var "mQ.shape").get (Layout.Expr.lit 3)).toString = "mQ.shape[3]" := rfl
private theorem h_mK_s0_str : ((Layout.Expr.var "mK.shape").get (Layout.Expr.lit 0)).toString = "mK.shape[0]" := rfl
private theorem h_mK_s1_str : ((Layout.Expr.var "mK.shape").get (Layout.Expr.lit 1)).toString = "mK.shape[1]" := rfl
private theorem h_mK_s2_str : ((Layout.Expr.var "mK.shape").get (Layout.Expr.lit 2)).toString = "mK.shape[2]" := rfl
private theorem h_mK_s3_str : ((Layout.Expr.var "mK.shape").get (Layout.Expr.lit 3)).toString = "mK.shape[3]" := rfl
private theorem h_mV_s0_str : ((Layout.Expr.var "mV.shape").get (Layout.Expr.lit 0)).toString = "mV.shape[0]" := rfl
private theorem h_mV_s1_str : ((Layout.Expr.var "mV.shape").get (Layout.Expr.lit 1)).toString = "mV.shape[1]" := rfl
private theorem h_mV_s2_str : ((Layout.Expr.var "mV.shape").get (Layout.Expr.lit 2)).toString = "mV.shape[2]" := rfl
private theorem h_mV_s3_str : ((Layout.Expr.var "mV.shape").get (Layout.Expr.lit 3)).toString = "mV.shape[3]" := rfl
private theorem h_mO_s0_str : ((Layout.Expr.var "mO.shape").get (Layout.Expr.lit 0)).toString = "mO.shape[0]" := rfl
private theorem h_mO_s1_str : ((Layout.Expr.var "mO.shape").get (Layout.Expr.lit 1)).toString = "mO.shape[1]" := rfl
private theorem h_mO_s2_str : ((Layout.Expr.var "mO.shape").get (Layout.Expr.lit 2)).toString = "mO.shape[2]" := rfl
private theorem h_mO_s3_str : ((Layout.Expr.var "mO.shape").get (Layout.Expr.lit 3)).toString = "mO.shape[3]" := rfl
private theorem h_mQ_e0_str : ((Layout.Expr.var "mQ.extent").get (Layout.Expr.lit 0)).toString = "mQ.extent[0]" := rfl
private theorem h_mQ_e1_str : ((Layout.Expr.var "mQ.extent").get (Layout.Expr.lit 1)).toString = "mQ.extent[1]" := rfl
private theorem h_mQ_e2_str : ((Layout.Expr.var "mQ.extent").get (Layout.Expr.lit 2)).toString = "mQ.extent[2]" := rfl
private theorem h_mQ_e3_str : ((Layout.Expr.var "mQ.extent").get (Layout.Expr.lit 3)).toString = "mQ.extent[3]" := rfl
private theorem h_mK_e0_str : ((Layout.Expr.var "mK.extent").get (Layout.Expr.lit 0)).toString = "mK.extent[0]" := rfl
private theorem h_mK_e1_str : ((Layout.Expr.var "mK.extent").get (Layout.Expr.lit 1)).toString = "mK.extent[1]" := rfl
private theorem h_mK_e2_str : ((Layout.Expr.var "mK.extent").get (Layout.Expr.lit 2)).toString = "mK.extent[2]" := rfl
private theorem h_mK_e3_str : ((Layout.Expr.var "mK.extent").get (Layout.Expr.lit 3)).toString = "mK.extent[3]" := rfl
private theorem h_mV_e0_str : ((Layout.Expr.var "mV.extent").get (Layout.Expr.lit 0)).toString = "mV.extent[0]" := rfl
private theorem h_mV_e1_str : ((Layout.Expr.var "mV.extent").get (Layout.Expr.lit 1)).toString = "mV.extent[1]" := rfl
private theorem h_mV_e2_str : ((Layout.Expr.var "mV.extent").get (Layout.Expr.lit 2)).toString = "mV.extent[2]" := rfl
private theorem h_mV_e3_str : ((Layout.Expr.var "mV.extent").get (Layout.Expr.lit 3)).toString = "mV.extent[3]" := rfl
private theorem h_mO_e0_str : ((Layout.Expr.var "mO.extent").get (Layout.Expr.lit 0)).toString = "mO.extent[0]" := rfl
private theorem h_mO_e1_str : ((Layout.Expr.var "mO.extent").get (Layout.Expr.lit 1)).toString = "mO.extent[1]" := rfl
private theorem h_mO_e2_str : ((Layout.Expr.var "mO.extent").get (Layout.Expr.lit 2)).toString = "mO.extent[2]" := rfl
private theorem h_mO_e3_str : ((Layout.Expr.var "mO.extent").get (Layout.Expr.lit 3)).toString = "mO.extent[3]" := rfl
private theorem h_mQ_st0_str : ((Layout.Expr.var "mQ.stride").get (Layout.Expr.lit 0)).toString = "mQ.stride[0]" := rfl
private theorem h_mQ_st1_str : ((Layout.Expr.var "mQ.stride").get (Layout.Expr.lit 1)).toString = "mQ.stride[1]" := rfl
private theorem h_mQ_st2_str : ((Layout.Expr.var "mQ.stride").get (Layout.Expr.lit 2)).toString = "mQ.stride[2]" := rfl
private theorem h_mQ_st3_str : ((Layout.Expr.var "mQ.stride").get (Layout.Expr.lit 3)).toString = "mQ.stride[3]" := rfl
private theorem h_mK_st0_str : ((Layout.Expr.var "mK.stride").get (Layout.Expr.lit 0)).toString = "mK.stride[0]" := rfl
private theorem h_mK_st1_str : ((Layout.Expr.var "mK.stride").get (Layout.Expr.lit 1)).toString = "mK.stride[1]" := rfl
private theorem h_mK_st2_str : ((Layout.Expr.var "mK.stride").get (Layout.Expr.lit 2)).toString = "mK.stride[2]" := rfl
private theorem h_mK_st3_str : ((Layout.Expr.var "mK.stride").get (Layout.Expr.lit 3)).toString = "mK.stride[3]" := rfl
private theorem h_mV_st0_str : ((Layout.Expr.var "mV.stride").get (Layout.Expr.lit 0)).toString = "mV.stride[0]" := rfl
private theorem h_mV_st1_str : ((Layout.Expr.var "mV.stride").get (Layout.Expr.lit 1)).toString = "mV.stride[1]" := rfl
private theorem h_mV_st2_str : ((Layout.Expr.var "mV.stride").get (Layout.Expr.lit 2)).toString = "mV.stride[2]" := rfl
private theorem h_mV_st3_str : ((Layout.Expr.var "mV.stride").get (Layout.Expr.lit 3)).toString = "mV.stride[3]" := rfl
private theorem h_mO_st0_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 0)).toString = "mO.stride[0]" := rfl
private theorem h_mO_st1_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 1)).toString = "mO.stride[1]" := rfl
private theorem h_mO_st2_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 2)).toString = "mO.stride[2]" := rfl
private theorem h_mO_st3_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 3)).toString = "mO.stride[3]" := rfl
private theorem h_mLSE_s0_str : ((Layout.Expr.var "mLSE.shape").get (Layout.Expr.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_mLSE_s1_str : ((Layout.Expr.var "mLSE.shape").get (Layout.Expr.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_mLSE_s2_str : ((Layout.Expr.var "mLSE.shape").get (Layout.Expr.lit 2)).toString = "mLSE.shape[2]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_mQ_s0_val : binding "mQ.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 0 (.int .w32 true)) := rfl
private theorem h_mQ_s1_val : binding "mQ.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 4 (.int .w32 true)) := rfl
private theorem h_mQ_s2_val : binding "mQ.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_mQ_s3_val : binding "mQ.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 12 (.int .w32 true)) := rfl
private theorem h_mK_s0_val : binding "mK.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 0 (.int .w32 true)) := rfl
private theorem h_mK_s1_val : binding "mK.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 4 (.int .w32 true)) := rfl
private theorem h_mK_s2_val : binding "mK.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_mK_s3_val : binding "mK.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 12 (.int .w32 true)) := rfl
private theorem h_mV_s0_val : binding "mV.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 0 (.int .w32 true)) := rfl
private theorem h_mV_s1_val : binding "mV.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 4 (.int .w32 true)) := rfl
private theorem h_mV_s2_val : binding "mV.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 8 (.int .w32 true)) := rfl
private theorem h_mV_s3_val : binding "mV.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 12 (.int .w32 true)) := rfl
private theorem h_mO_s0_val : binding "mO.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 0 (.int .w32 true)) := rfl
private theorem h_mO_s1_val : binding "mO.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 4 (.int .w32 true)) := rfl
private theorem h_mO_s2_val : binding "mO.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 8 (.int .w32 true)) := rfl
private theorem h_mO_s3_val : binding "mO.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 12 (.int .w32 true)) := rfl
private theorem h_mQ_e0_val : binding "mQ.extent[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 4 (.int .w32 true)) := rfl
private theorem h_mQ_e1_val : binding "mQ.extent[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 0 (.int .w32 true)) := rfl
private theorem h_mQ_e2_val : binding "mQ.extent[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_mQ_e3_val : binding "mQ.extent[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_0" 12 (.int .w32 true)) := rfl
private theorem h_mK_e0_val : binding "mK.extent[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 4 (.int .w32 true)) := rfl
private theorem h_mK_e1_val : binding "mK.extent[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 0 (.int .w32 true)) := rfl
private theorem h_mK_e2_val : binding "mK.extent[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_mK_e3_val : binding "mK.extent[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 12 (.int .w32 true)) := rfl
private theorem h_mV_e0_val : binding "mV.extent[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 4 (.int .w32 true)) := rfl
private theorem h_mV_e1_val : binding "mV.extent[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 0 (.int .w32 true)) := rfl
private theorem h_mV_e2_val : binding "mV.extent[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 8 (.int .w32 true)) := rfl
private theorem h_mV_e3_val : binding "mV.extent[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 12 (.int .w32 true)) := rfl
private theorem h_mO_e0_val : binding "mO.extent[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 4 (.int .w32 true)) := rfl
private theorem h_mO_e1_val : binding "mO.extent[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 0 (.int .w32 true)) := rfl
private theorem h_mO_e2_val : binding "mO.extent[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 8 (.int .w32 true)) := rfl
private theorem h_mO_e3_val : binding "mO.extent[3]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_3" 12 (.int .w32 true)) := rfl
private theorem h_mQ_st0_val : binding "mQ.stride[0]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_5" 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mQ_st1_val : binding "mQ.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mQ_st2_val : binding "mQ.stride[2]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_5" 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mQ_st3_val : binding "mQ.stride[3]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_5" 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mK_st0_val : binding "mK.stride[0]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_6" 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mK_st1_val : binding "mK.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mK_st2_val : binding "mK.stride[2]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_6" 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mK_st3_val : binding "mK.stride[3]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_6" 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mV_st0_val : binding "mV.stride[0]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_7" 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mV_st1_val : binding "mV.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mV_st2_val : binding "mV.stride[2]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_7" 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mV_st3_val : binding "mV.stride[3]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_7" 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mO_st0_val : binding "mO.stride[0]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mO_st1_val : binding "mO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mO_st2_val : binding "mO.stride[2]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mO_st3_val : binding "mO.stride[3]" = some (.tensorMap "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_8" 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mLSE_s0_val : binding "mLSE.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 8 (.int .w32 true)) := rfl
private theorem h_mLSE_s1_val : binding "mLSE.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 12 (.int .w32 true)) := rfl
private theorem h_mLSE_s2_val : binding "mLSE.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 16 (.int .w32 true)) := rfl
private theorem h_mLSE_st0_val : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE_st1_val : binding "mLSE.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 24 (.int .w64 true)) := rfl
private theorem h_mLSE_st2_val : binding "mLSE.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_4" 32 (.int .w64 true)) := rfl

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p1 : Param := params[1]'(by decide)
  let p4 : Param := params[4]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  have hp4 : p4 ∈ (memSpec (𝕜 := 𝕜)).params := List.getElem_mem _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mK.shape[0]", _, 0, .int .w32 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mQ.shape[0]", _, 0, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE", _, 0, .pointer (.float .fp32), p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[2]", _, 32, .int .w64 true, p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mLSE.stride[1]", _, 24, .int .w64 true, p4, rfl, hp4, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttentionForwardSm90_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

private def TMap4Facts (L : Launch 𝕜) (off d0 d1 d2 d3 : Nat) : Prop :=
  ∃ (m : TensorMap) (s0 s1 s2 : Nat),
    L.tmaps off = some m ∧ m.elem = .w16 ∧ m.dims = [d0, d1, d2, d3] ∧
    m.base < 2 ^ 64 ∧ m.strides = [s0, s1, s2] ∧
    s0 < 2 ^ 40 ∧ s1 < 2 ^ 40 ∧ s2 < 2 ^ 40

private def LqOf (L : Launch 𝕜) : Nat := (paramInt L 0 .w32).toNat
private def LkOf (L : Launch 𝕜) : Nat := (paramInt L 16 .w32).toNat

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hLq_pos  : 0 < LqOf L
  hLq_le   : LqOf L ≤ 1048576
  hseq_q   : ∀ b, sz.seqlen_q b = LqOf L
  hLk_pos  : 0 < LkOf L
  hLk_le   : LkOf L ≤ 1048576
  hseq_k   : ∀ b, sz.seqlen_k b = LkOf L
  hB_pos   : 0 < sz.B
  hB_lt    : sz.B < 2 ^ 16
  hHk_pos  : 0 < sz.Hk
  hHk_lt   : sz.Hk < 2 ^ 16
  hG       : sz.G = 1
  hD       : sz.D = 128
  hDv      : sz.Dv = 128
  hgx      : L.nctaid.x = (LqOf L + 127) / 128
  hgy      : L.nctaid.y = sz.Hk
  hgz      : L.nctaid.z = sz.B
  hload_0  : MemRead.load L.param 0 .w32 = some (.int (LqOf L : ℤ))
  hload_16 : MemRead.load L.param 16 .w32 = some (.int (LkOf L : ℤ))
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hp64_0   : 0 ≤ paramInt L 64 .w64
  hp64_lt  : paramInt L 64 .w64 < 2 ^ 64
  hload_88 : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88  : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hp88_0   : 0 ≤ paramInt L 88 .w64
  hp88_lt  : paramInt L 88 .w64 < 2 ^ 64
  hload_96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96  : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hp96_0   : 0 ≤ paramInt L 96 .w64
  hp96_lt  : paramInt L 96 .w64 < 2 ^ 64
  tmQ      : TMap4Facts L 128 128 (LqOf L) sz.Hk sz.B
  tmK      : TMap4Facts L 256 128 (LkOf L) sz.Hk sz.B
  tmV      : TMap4Facts L 384 128 (LkOf L) sz.Hk sz.B
  tmO      : TMap4Facts L 512 128 (LqOf L) sz.Hk sz.B

private theorem extract_tmap4 {L : Launch 𝕜} (hT : TmaMapsFit L) {off d0 d1 d2 d3 : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (helem : some Width.w16 = some m.elem)
    (hext : ([some (d0 : ℤ), some (d1 : ℤ), some (d2 : ℤ), some (d3 : ℤ)] : List (Option ℤ)) =
      m.dims.map (fun x => some (x : ℤ))) :
    TMap4Facts L off d0 d1 d2 d3 := by
  have helem' : m.elem = .w16 := (Option.some.inj helem).symm
  have hdims : m.dims = [d0, d1, d2, d3] := by
    cases hd0 : m.dims with
    | nil => simp [hd0] at hext
    | cons a0 l1 =>
      cases l1 with
      | nil => simp [hd0] at hext
      | cons a1 l2 =>
        cases l2 with
        | nil => simp [hd0] at hext
        | cons a2 l3 =>
          cases l3 with
          | nil => simp [hd0] at hext
          | cons a3 l4 =>
            cases l4 with
            | nil =>
              rw [hd0] at hext
              injection hext with h0 t1
              injection t1 with h1 t2
              injection t2 with h2 t3
              injection t3 with h3 _
              have e0 : a0 = d0 := by exact_mod_cast (Option.some.inj h0).symm
              have e1 : a1 = d1 := by exact_mod_cast (Option.some.inj h1).symm
              have e2 : a2 = d2 := by exact_mod_cast (Option.some.inj h2).symm
              have e3 : a3 = d3 := by exact_mod_cast (Option.some.inj h3).symm
              rw [e0, e1, e2, e3]
            | cons _ _ => simp [hd0] at hext
  have hmw := hT off m hm
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  have hstr : ∃ s0 s1 s2, m.strides = [s0, s1, s2] ∧ s0 < 2 ^ 40 ∧ s1 < 2 ^ 40 ∧ s2 < 2 ^ 40 := by
    cases hs : m.strides with
    | nil => simp [hs] at hslen
    | cons s0 r1 =>
      cases r1 with
      | nil => simp [hs] at hslen
      | cons s1 r2 =>
        cases r2 with
        | nil => simp [hs] at hslen
        | cons s2 r3 =>
          cases r3 with
          | nil =>
            exact ⟨s0, s1, s2, rfl, (hsf s0 (by simp [hs])).2, (hsf s1 (by simp [hs])).2, (hsf s2 (by simp [hs])).2⟩
          | cons _ _ => simp [hs] at hslen
  obtain ⟨s0, s1, s2, hst, hs0, hs1, hs2⟩ := hstr
  exact ⟨m, s0, s1, s2, hm, helem', hdims, hmw.2.1, hst, hs0, hs1, hs2⟩

private theorem isIntParam_of_write0 {off : Nat} {w : Width}
    (h : usesParamAsInt off w true (SymTerm.app2 (Fn2.pbin (PBin.and)) t11 t21) = true ∨
         usesParamAsInt off w true t22 = true) :
    summary.isIntParam off w = true := by
  rw [summary_eq, StructuralSummary.isIntParam]
  simp only [Bool.or_eq_true, List.any_eq_true]
  left; left; right
  refine ⟨_, List.mem_cons_self, ?_⟩
  simp only [Bool.or_eq_true]
  rcases h with h | h
  · left; left; left; exact h
  · left; left; right; exact h

private theorem isIntParam_16 : summary.isIntParam 16 .w32 = true := by
  rw [summary_eq, StructuralSummary.isIntParam]
  simp only [Bool.or_eq_true, List.any_eq_true]
  left; left; left
  refine ⟨_, List.mem_cons_self, ?_⟩
  simp only [Bool.or_eq_true]
  left; left; left
  simp only [usesParamAsInt, Bool.or_eq_true]
  left; left; right
  simp only [t163, usesParamAsInt, Bool.or_eq_true]
  left; left
  simp only [t162, t161, t160, t157, usesParamAsInt, Bool.or_eq_true]
  left; left; left; left; left; left; rfl

private theorem isIntParam_0 : summary.isIntParam 0 .w32 = true := by
  apply isIntParam_of_write0; left
  simp only [t11, t10, usesParamAsInt, Bool.or_eq_true]
  left; left; left; rfl

private theorem isIntParam_64 : summary.isIntParam 64 .w64 = true := by
  apply isIntParam_of_write0; right
  simp only [t22, usesParamAsInt, Bool.or_eq_true]
  left; rfl

private theorem isIntParam_96 : summary.isIntParam 96 .w64 = true := by
  apply isIntParam_of_write0; right
  simp only [t22, usesParamAsInt, Bool.or_eq_true]
  right; left; left; left; left; rfl

private theorem isIntParam_88 : summary.isIntParam 88 .w64 = true := by
  apply isIntParam_of_write0; right
  simp only [t22, usesParamAsInt, Bool.or_eq_true]
  right; left; left; right; left; left; rfl

private theorem eval_and_nonzero {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    {v : SrcValue 𝕜} {z : ℤ}
    (h : eval binding params L M (.and a b) = some v) (hv : v.toInt = some z) (hz : z ≠ 0) :
    (∃ va za, eval binding params L M a = some va ∧ va.toInt = some za ∧ za ≠ 0) ∧
    (∃ vb zb, eval binding params L M b = some vb ∧ vb.toInt = some zb ∧ zb ≠ 0) := by
  dsimp only [eval] at h
  cases ha : eval binding params L M a with
  | none => simp [ha] at h
  | some va =>
    cases hva : va.toInt with
    | none => simp [ha, hva] at h
    | some za =>
      by_cases hza : za = 0
      · simp [ha, hva, hza] at h; subst h; simp [SrcValue.toInt] at hv; exact absurd hv.symm hz
      · cases hb : eval binding params L M b with
        | none => simp [ha, hva, hza, hb] at h
        | some vb =>
          cases hvb : vb.toInt with
          | none => simp [ha, hva, hza, hb, hvb] at h
          | some zb =>
            by_cases hzb : zb = 0
            · simp [ha, hva, hza, hb, hvb, hzb] at h; subst h; simp [SrcValue.toInt] at hv; exact absurd hv.symm hz
            · exact ⟨⟨va, za, rfl, hva, hza⟩, ⟨vb, zb, rfl, hvb, hzb⟩⟩

private theorem eval_and_same_one {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    (h : SrcValue.Same (eval binding params L M (.and a b)) (some (.int 1))) :
    (∃ va za, eval binding params L M a = some va ∧ va.toInt = some za ∧ za ≠ 0) ∧
    (∃ vb zb, eval binding params L M b = some vb ∧ vb.toInt = some zb ∧ zb ≠ 0) := by
  have heq : eval binding params L M (.and a b) = some (.int 1) := by
    dsimp only [eval] at h ⊢
    cases ha : eval binding params L M a with
    | none => simp [ha, SrcValue.Same] at h
    | some va =>
      cases hva : va.toInt with
      | none => simp [ha, hva, SrcValue.Same] at h
      | some za =>
        by_cases hza : za = 0
        · simp [ha, hva, hza, SrcValue.Same] at h
        · cases hb : eval binding params L M b with
          | none => simp [ha, hva, hza, hb, SrcValue.Same] at h
          | some vb =>
            cases hvb : vb.toInt with
            | none => simp [ha, hva, hza, hb, hvb, SrcValue.Same] at h
            | some zb =>
              by_cases hzb : zb = 0
              · simp [ha, hva, hza, hb, hvb, hzb, SrcValue.Same] at h
              · simp [ha, hva, hza, hb, hvb, hzb]
  exact eval_and_nonzero heq rfl (by decide)

private theorem eval_eq_nonzero {L : Launch 𝕜} {M : Mem 𝕜} {a b : Layout.Expr}
    {v : SrcValue 𝕜} {z : ℤ}
    (h : eval binding params L M (.eq a b) = some v) (hv : v.toInt = some z) (hz : z ≠ 0) :
    ∃ x : ℤ, (eval binding params L M a).bind SrcValue.toInt = some x ∧
             (eval binding params L M b).bind SrcValue.toInt = some x := by
  dsimp only [eval, intOp] at h
  cases ha : eval binding params L M a with
  | none => simp [ha] at h
  | some va =>
    cases hva : va.toInt with
    | none => simp [ha, hva] at h
    | some xa =>
      cases hb : eval binding params L M b with
      | none => simp [ha, hva, hb] at h
      | some vb =>
        cases hvb : vb.toInt with
        | none => simp [ha, hva, hb, hvb] at h
        | some xb =>
          by_cases hab : xa = xb
          · subst hab; exact ⟨xa, by simp [ha, hva], by simp [hb, hvb]⟩
          · simp [ha, hva, hb, hvb, hab] at h; subst h; simp [SrcValue.toInt] at hv; exact absurd hv.symm hz

private theorem intAt_of_map_signed {L : Launch 𝕜} {off : Nat} {z : ℤ}
    (h : Option.map (fun bits => SrcValue.int (𝕜 := 𝕜) (signedBits .w32 bits))
      (MemRead.intAt? L.param off .w32) = some (.int z) ∨
      ∃ r, Option.map (fun bits => SrcValue.int (𝕜 := 𝕜) (signedBits .w32 bits))
        (MemRead.intAt? L.param off .w32) = some (.real r) ∧ r = (((z : ℤ) : 𝕜) : ExtReal 𝕜)) :
    ∃ a, MemRead.intAt? L.param off .w32 = some a ∧ signedBits .w32 a = z := by
  cases ha : MemRead.intAt? L.param off .w32 with
  | none => simp [ha] at h
  | some a => simp [ha] at h; exact ⟨a, rfl, h⟩

set_option maxHeartbeats 600000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  have h16 := hL.intParam_facts (off := 16) (w := .w32) (by rw [summary_eq]; decide) isIntParam_16
  have h0  := hL.intParam_facts (off := 0)  (w := .w32) (by rw [summary_eq]; decide) isIntParam_0
  have h64 := hL.intParam_facts (off := 64) (w := .w64) (by rw [summary_eq]; decide) isIntParam_64
  have h96 := hL.intParam_facts (off := 96) (w := .w64) (by rw [summary_eq]; decide) isIntParam_96
  have h88 := hL.intParam_facts (off := 88) (w := .w64) (by rw [summary_eq]; decide) isIntParam_88
  obtain ⟨hload16, hint16, hp16_0, hp16_lt⟩ := h16
  obtain ⟨hload0,  hint0,  hp0_0,  hp0_lt⟩  := h0
  obtain ⟨hload64, hint64, hp64_0, hp64_lt⟩ := h64
  obtain ⟨hload96, hint96, hp96_0, hp96_lt⟩ := h96
  obtain ⟨hload88, hint88, hp88_0, hp88_lt⟩ := h88
  simp only [Width.bits] at hp16_lt hp0_lt hp64_lt hp96_lt hp88_lt
  have hcy_lt := hL.2.2.2.1
  have hcz_lt := hL.2.2.2.2.1
  -- Extract Pre + LoweredSpec.pre facts
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardSm90_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨hSpecPre, hLow⟩
  rcases hSpecPre with ⟨_, _, _, _, _, _, _, hSq_bnd, hSk_bnd⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hLq_in, hLk_in, _, _, _, _, _, _, _, _, _,
    hB_in, hHk_in, hG_in, hD_in, hDv_in, _, hQH_in, hKV_in, hPos_in, hDim_in, hO_in, hGrid_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s0_str, h_mQ_s1_str, h_mQ_s2_str, h_mQ_s3_str,
    h_mK_s0_str, h_mK_s2_str, h_mV_s1_str,
    h_mQ_s0_val, h_mQ_s1_val, h_mQ_s2_val, h_mQ_s3_val,
    h_mK_s0_val, h_mK_s2_val, h_mV_s1_val, hint0, hint16] at hLq_in hLk_in hB_in hHk_in hD_in hDv_in hDim_in
  obtain ⟨a12, ha12, hB_s⟩ := intAt_of_map_signed hB_in
  obtain ⟨a24, ha24, hHk_s⟩ := intAt_of_map_signed hHk_in
  obtain ⟨a4,  ha4,  hD_s⟩ := intAt_of_map_signed hD_in
  obtain ⟨a36, ha36, hDv_s⟩ := intAt_of_map_signed hDv_in
  have hD_eq : sz.D = 128 := by omega
  have hDv_eq : sz.Dv = 128 := by omega
  -- Extract mQ.shape[2] (offset 8) from hQH_in, and 0 < Hk, G = 1 from hG_in
  have h8_ex : ∃ a8, MemRead.intAt? L.param 8 .w32 = some a8 ∧ signedBits .w32 a8 = sz.Hk := by
    cases ha8 : MemRead.intAt? L.param 8 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24] at hQH_in
    | some a8 =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24, hHk_s] at hQH_in
      exact ⟨a8, rfl, by omega⟩
  obtain ⟨a8, ha8, hQ2_s⟩ := h8_ex
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s2_str, h_mK_s2_str, h_mQ_s2_val, h_mK_s2_val, ha8, ha24, hQ2_s, hHk_s] at hG_in
  have hHk_pos : 0 < sz.Hk := by
    by_contra h0
    have hHk0 : sz.Hk = 0 := by omega
    simp [hHk0] at hG_in
  have hG_eq : sz.G = 1 := by
    have hne : (sz.Hk : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Int.tdiv_self hne] at hG_in
    omega
  -- Extract mV.shape[0] (offset 32), B > 0, Lq > 0, Lk > 0 from hPos_in
  have h32_ex : ∃ a32, MemRead.intAt? L.param 32 .w32 = some a32 ∧ 0 < signedBits .w32 a32 ∧
      0 < signedBits .w32 (paramInt L 0 .w32) ∧ 0 < sz.B := by
    cases ha32 : MemRead.intAt? L.param 32 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s0_str, h_mQ_s3_str, h_mV_s0_str, h_mQ_s0_val, h_mQ_s3_val, h_mV_s0_val,
        hint0, ha12, ha32, hB_s] at hPos_in
    | some a32 =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
        h_mQ_s0_str, h_mQ_s3_str, h_mV_s0_str, h_mQ_s0_val, h_mQ_s3_val, h_mV_s0_val,
        hint0, ha12, ha32, hB_s] at hPos_in
      exact ⟨a32, rfl, by omega, by omega, by omega⟩
  obtain ⟨a32, ha32, hV0_pos, hQ0_pos, hB_pos⟩ := h32_ex
  let b0 : Fin sz.B := ⟨0, hB_pos⟩
  have hLq0 := hLq_in b0
  have hLk0 := hLk_in b0
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hLq0 hLk0 hQ0_pos
  have hp0_eq : paramInt L 0 .w32 = (sz.seqlen_q b0 : ℤ) := by
    split_ifs at hLq0 with h <;> omega
  have hp16_eq : paramInt L 16 .w32 = (sz.seqlen_k b0 : ℤ) := by
    split_ifs at hLk0 with h <;> omega
  have hLq_eq : LqOf L = sz.seqlen_q b0 := by dsimp [LqOf]; omega
  have hLk_eq : LkOf L = sz.seqlen_k b0 := by dsimp [LkOf]; omega
  have hp0_nat : paramInt L 0 .w32 = (LqOf L : ℤ) := by omega
  have hp16_nat : paramInt L 16 .w32 = (LkOf L : ℤ) := by omega
  have hLq_le : LqOf L ≤ 1048576 := by rw [hLq_eq]; exact (hSq_bnd b0).2
  have hLk_le : LkOf L ≤ 1048576 := by rw [hLk_eq]; exact (hSk_bnd b0).2
  have hLq_pos : 0 < LqOf L := by split_ifs at hQ0_pos with h <;> omega
  have hseq_q : ∀ b, sz.seqlen_q b = LqOf L := by
    intro b
    have hb := hLq_in b
    simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow, hp0_nat] at hb
    split_ifs at hb with h <;> omega
  have hseq_k : ∀ b, sz.seqlen_k b = LkOf L := by
    intro b
    have hb := hLk_in b
    simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow, hp16_nat] at hb
    split_ifs at hb with h <;> omega
  have hs0 : signedBits .w32 (paramInt L 0 .w32) = (LqOf L : ℤ) := by
    rw [hp0_nat, signedBits_w32_of_lt (by omega)]
  have hs16 : signedBits .w32 (paramInt L 16 .w32) = (LkOf L : ℤ) := by
    rw [hp16_nat, signedBits_w32_of_lt (by omega)]
  -- Extract remaining K/V shape params (offsets 20, 40, 28, 44) from hKV_in
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mK_s0_str, h_mK_s1_str, h_mK_s2_str, h_mK_s3_str,
    h_mQ_s1_str, h_mQ_s3_str, h_mV_s0_str, h_mV_s2_str, h_mV_s3_str,
    h_mK_s0_val, h_mK_s1_val, h_mK_s2_val, h_mK_s3_val,
    h_mQ_s1_val, h_mQ_s3_val, h_mV_s0_val, h_mV_s2_val, h_mV_s3_val,
    hint16, hs16, ha4, ha24, ha12, ha32, hD_s, hD_eq, hHk_s, hB_s] at hKV_in
  have hKV_ex : (∃ a20, MemRead.intAt? L.param 20 .w32 = some a20 ∧ signedBits .w32 a20 = 128) ∧
      signedBits .w32 a32 = (LkOf L : ℤ) ∧
      (∃ a40, MemRead.intAt? L.param 40 .w32 = some a40 ∧ signedBits .w32 a40 = sz.Hk) ∧
      (∃ a28, MemRead.intAt? L.param 28 .w32 = some a28 ∧ signedBits .w32 a28 = sz.B) ∧
      (∃ a44, MemRead.intAt? L.param 44 .w32 = some a44 ∧ signedBits .w32 a44 = sz.B) := by
    cases ha20 : MemRead.intAt? L.param 20 .w32 <;> simp [ha20] at hKV_in
    rename_i a20
    by_cases h20 : signedBits .w32 a20 = 128 <;> simp [h20] at hKV_in
    by_cases h32 : (LkOf L : ℤ) = signedBits .w32 a32 <;> simp [h32] at hKV_in
    cases ha40 : MemRead.intAt? L.param 40 .w32 <;> simp [ha40] at hKV_in
    rename_i a40
    by_cases h40 : (sz.Hk : ℤ) = signedBits .w32 a40 <;> simp [h40] at hKV_in
    cases ha28 : MemRead.intAt? L.param 28 .w32 <;> simp [ha28] at hKV_in
    rename_i a28
    by_cases h28 : signedBits .w32 a28 = (sz.B : ℤ) <;> simp [h28] at hKV_in
    cases ha44 : MemRead.intAt? L.param 44 .w32 <;> simp [ha44] at hKV_in
    rename_i a44
    by_cases h44 : signedBits .w32 a44 = (sz.B : ℤ) <;> simp [h44] at hKV_in
    exact ⟨⟨a20, rfl, h20⟩, h32.symm, ⟨a40, rfl, h40.symm⟩, ⟨a28, rfl, h28⟩, ⟨a44, rfl, h44⟩⟩
  obtain ⟨⟨a20, ha20, hK1_s⟩, hV0_s, ⟨a40, ha40, hV2_s⟩, ⟨a28, ha28, hK3_s⟩, ⟨a44, ha44, hV3_s⟩⟩ := hKV_ex
  have hLk_pos : 0 < LkOf L := by omega
  -- Grid facts
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
    h_mQ_s0_str, h_mQ_s2_str, h_mQ_s3_str, h_mQ_s0_val, h_mQ_s2_val, h_mQ_s3_val,
    hint0, hs0, ha8, hQ2_s, ha12, hB_s] at hGrid_in
  have hgx : L.nctaid.x = (LqOf L + 127) / 128 := by
    have hg1 := hGrid_in.1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hg1
    omega
  have hgy : L.nctaid.y = sz.Hk := by omega
  have hgz : L.nctaid.z = sz.B := by omega
  have hB_lt : sz.B < 2 ^ 16 := by omega
  have hHk_lt : sz.Hk < 2 ^ 16 := by omega
  -- Extract TensorMapsLaid from S.pre
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [FlashAttentionForwardSm90_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨hQ_map, hK_map, hV_map, _⟩
  rcases ht_out with ⟨hO_map, _⟩
  -- Extract mO descriptor & shape params from hO_map + hO_in
  have hO_hv := hO_map.1 _ rfl
    ⟨b0, ⟨0, by decide⟩, ⟨0, by rw [hseq_q]; exact hLq_pos⟩, ⟨0, by rw [hG_eq]; omega⟩, ⟨0, by omega⟩, ⟨⟩⟩
    "mO" rfl _ 0 (.float .bf16) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
  obtain ⟨mo, hmo_eq, hmo_elem, _, _, hmo_ext⟩ := hO_hv
  have hmo_ext' := hmo_ext _ rfl
  -- Extract mO.shape[0..3] (offsets 48, 52, 56, 60) from hO_in
  have hO_ex : (∃ a48, MemRead.intAt? L.param 48 .w32 = some a48 ∧ signedBits .w32 a48 = (LqOf L : ℤ)) ∧
      (∃ a52, MemRead.intAt? L.param 52 .w32 = some a52 ∧ signedBits .w32 a52 = 128) ∧
      (∃ a56, MemRead.intAt? L.param 56 .w32 = some a56 ∧ signedBits .w32 a56 = sz.Hk) ∧
      (∃ a60, MemRead.intAt? L.param 60 .w32 = some a60 ∧ signedBits .w32 a60 = sz.B) := by
    have hO_same := hO_in ()
    have habs : Spec.Lowering.absent (𝕜 := 𝕜) true = false := by
      simp [Spec.Lowering.absent, HasSpecEntryType.specEntryType]
    have hsv : (⌞true⌟ : Option (SrcValue 𝕜)) = some (.int 1) := by
      simp [Spec.Lowering.srcValue, HasSpecEntryType.specEntryType, SpecEntryType.type, SpecEntryType.lower]
      rfl
    dsimp only [Tolerance.Holds] at hO_same
    change SrcValue.Same (if Spec.Lowering.absent (𝕜 := 𝕜) true = true then none else eval binding params L M₀ _) (⌞true⌟) at hO_same
    rw [habs, hsv] at hO_same
    simp only [Bool.false_eq_true, ↓reduceIte] at hO_same
    obtain ⟨⟨v1, z1, h1, hv1, hz1⟩, ⟨v2, z2, h2, hv2, hz2⟩⟩ := eval_and_same_one hO_same
    obtain ⟨⟨v3, z3, h3, hv3, hz3⟩, ⟨v4, z4, h4, hv4, hz4⟩⟩ := eval_and_nonzero h2 hv2 hz2
    obtain ⟨⟨v5, z5, h5, hv5, hz5⟩, ⟨v6, z6, h6, hv6, hz6⟩⟩ := eval_and_nonzero h4 hv4 hz4
    obtain ⟨_, ⟨v7, z7, h7, hv7, hz7⟩⟩ := eval_and_nonzero h6 hv6 hz6
    obtain ⟨_, ⟨v8, z8, h8, hv8, hz8⟩⟩ := eval_and_nonzero h7 hv7 hz7
    obtain ⟨⟨v9, z9, h9, hv9, hz9⟩, _⟩ := eval_and_nonzero h8 hv8 hz8
    -- h9 is `if mCuSeqlensQ then 0 = 0 else mO.shape[3] = mQ.shape[3] ∧ mO.stride[3] ≠ 0`
    have h9' : eval binding params L M₀
        (Layout.Expr.and (Layout.Expr.eq ((Layout.Expr.var "mO.shape").get (Layout.Expr.lit 3))
          ((Layout.Expr.var "mQ.shape").get (Layout.Expr.lit 3)))
          (Layout.Expr.ne ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 3)) (Layout.Expr.lit 0))) = some v9 := by
      rw [eval] at h9
      have hcu : eval (𝕜 := 𝕜) binding params L M₀ (Layout.Expr.var "mCuSeqlensQ") = some (.int 0) := rfl
      rw [hcu] at h9
      simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ↓reduceIte] at h9
      exact h9
    obtain ⟨⟨v10, z10, h10, hv10, hz10⟩, _⟩ := eval_and_nonzero h9' hv9 hz9
    obtain ⟨x1, hx1a, hx1b⟩ := eval_eq_nonzero h1 hv1 hz1
    obtain ⟨x2, hx2a, hx2b⟩ := eval_eq_nonzero h3 hv3 hz3
    obtain ⟨x3, hx3a, hx3b⟩ := eval_eq_nonzero h5 hv5 hz5
    obtain ⟨x4, hx4a, hx4b⟩ := eval_eq_nonzero h10 hv10 hz10
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s0_str, h_mO_s0_val, h_mQ_s0_str, h_mQ_s0_val, hint0, hs0] at hx1a hx1b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s1_str, h_mO_s1_val, h_mV_s1_str, h_mV_s1_val, ha36, hDv_s, hDv_eq] at hx2a hx2b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s2_str, h_mO_s2_val, h_mQ_s2_str, h_mQ_s2_val, ha8, hQ2_s] at hx3a hx3b
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_s3_str, h_mO_s3_val, h_mQ_s3_str, h_mQ_s3_val, ha12, hB_s] at hx4a hx4b
    cases ha48 : MemRead.intAt? L.param 48 .w32 <;> simp [ha48, SrcValue.toInt] at hx1a
    cases ha52 : MemRead.intAt? L.param 52 .w32 <;> simp [ha52, SrcValue.toInt] at hx2a
    cases ha56 : MemRead.intAt? L.param 56 .w32 <;> simp [ha56, SrcValue.toInt] at hx3a
    cases ha60 : MemRead.intAt? L.param 60 .w32 <;> simp [ha60, SrcValue.toInt] at hx4a
    exact ⟨⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩, ⟨_, rfl, by omega⟩⟩
  obtain ⟨⟨a48, ha48, hO0_s⟩, ⟨a52, ha52, hO1_s⟩, ⟨a56, ha56, hO2_s⟩, ⟨a60, ha60, hO3_s⟩⟩ := hO_ex
  -- Extract the 4 TMA descriptors
  have tmQ : TMap4Facts L 128 128 (LqOf L) sz.Hk sz.B := by
    have hv := hQ_map.1 _ rfl
      ⟨b0, ⟨0, by rw [hseq_q]; exact hLq_pos⟩, ⟨0, by rw [hG_eq]; omega⟩, ⟨0, by omega⟩, ⟨⟩⟩
      "mQ" rfl _ 0 (.float .bf16) rfl (params[5]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mq, hmq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    lowered_simp [List.map, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mQ_e0_str, h_mQ_e1_str, h_mQ_e2_str, h_mQ_e3_str,
      h_mQ_e0_val, h_mQ_e1_val, h_mQ_e2_val, h_mQ_e3_val,
      hint0, hs0, ha4, hD_s, hD_eq, ha8, hQ2_s, ha12, hB_s] at hext'
    exact extract_tmap4 hT hmq helem hext'
  have tmK : TMap4Facts L 256 128 (LkOf L) sz.Hk sz.B := by
    have hv := hK_map.1 _ rfl
      ⟨b0, ⟨0, by rw [hseq_k]; exact hLk_pos⟩, ⟨0, hHk_pos⟩, ⟨0, by omega⟩, ⟨⟩⟩
      "mK" rfl _ 0 (.float .bf16) rfl (params[6]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mk, hmk, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    lowered_simp [List.map, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mK_e0_str, h_mK_e1_str, h_mK_e2_str, h_mK_e3_str,
      h_mK_e0_val, h_mK_e1_val, h_mK_e2_val, h_mK_e3_val,
      hint16, hs16, ha20, hK1_s, ha24, hHk_s, ha28, hK3_s] at hext'
    exact extract_tmap4 hT hmk helem hext'
  have tmV : TMap4Facts L 384 128 (LkOf L) sz.Hk sz.B := by
    have hv := hV_map.1 _ rfl
      ⟨b0, ⟨0, by rw [hseq_k]; exact hLk_pos⟩, ⟨0, hHk_pos⟩, ⟨0, by omega⟩, ⟨⟩⟩
      "mV" rfl _ 0 (.float .bf16) rfl (params[7]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mv, hmv, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    lowered_simp [List.map, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mV_e0_str, h_mV_e1_str, h_mV_e2_str, h_mV_e3_str,
      h_mV_e0_val, h_mV_e1_val, h_mV_e2_val, h_mV_e3_val,
      ha36, hDv_s, hDv_eq, ha32, hV0_s, ha40, hV2_s, ha44, hV3_s] at hext'
    exact extract_tmap4 hT hmv helem hext'
  have tmO : TMap4Facts L 512 128 (LqOf L) sz.Hk sz.B := by
    lowered_simp [List.map, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
      h_mO_e0_str, h_mO_e1_str, h_mO_e2_str, h_mO_e3_str,
      h_mO_e0_val, h_mO_e1_val, h_mO_e2_val, h_mO_e3_val,
      ha52, hO1_s, ha48, hO0_s, ha56, hO2_s, ha60, hO3_s] at hmo_ext'
    exact extract_tmap4 hT hmo_eq hmo_elem hmo_ext'
  rw [hp0_nat] at hload0
  rw [hp16_nat] at hload16
  exact ⟨hLq_pos, hLq_le, hseq_q, hLk_pos, hLk_le, hseq_k, hB_pos, hB_lt, hHk_pos, hHk_lt,
    hG_eq, hD_eq, hDv_eq, hgx, hgy, hgz, hload0, hload16,
    hload64, hint64, hp64_0, hp64_lt,
    hload88, hint88, hp88_0, hp88_lt,
    hload96, hint96, hp96_0, hp96_lt,
    tmQ, tmK, tmV, tmO⟩

/-! ## 4. Symbolic Evaluation Helpers -/

private theorem toSigned_w32_emod_eq_self {z : ℤ} (hlo : -2 ^ 31 ≤ z) (hhi : z < 2 ^ 31) :
    toSigned .w32 (z % 2 ^ 32) = z := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  by_cases h : 0 ≤ z
  · have hm : z % 4294967296 = z := Int.emod_eq_of_lt h (by omega)
    simp only [hm]; split_ifs <;> omega
  · have hm : z % 4294967296 = z + 4294967296 := by
      have := Int.emod_add_mul_ediv z 4294967296
      have hdiv : z / 4294967296 = -1 := by omega
      omega
    simp only [hm]; split_ifs <;> omega

private theorem toSigned_w64_emod_eq_self {z : ℤ} (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    toSigned .w64 (z % 2 ^ 64) = z := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  by_cases h : 0 ≤ z
  · have hm : z % 18446744073709551616 = z := Int.emod_eq_of_lt h (by omega)
    simp only [hm]; split_ifs <;> omega
  · have hm : z % 18446744073709551616 = z + 18446744073709551616 := by
      have := Int.emod_add_mul_ediv z 18446744073709551616
      have hdiv : z / 18446744073709551616 = -1 := by omega
      omega
    simp only [hm]; split_ifs <;> omega

private theorem mod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_mid (a b c m : ℤ) : (a % m + b + c) % m = (a + b + c) % m := by
  rw [Int.add_assoc, mod_add_l, ← Int.add_assoc]

private theorem mod_add_mid_r (a b c m : ℤ) : (a + b % m + c) % m = (a + b + c) % m := by
  rw [Int.add_comm a (b % m), mod_add_mid, Int.add_comm b a]

private theorem fn2_evalVal_pbin_and_num_l (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (f : Spec.Numerics.FloatFormat) (v : ExtReal 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M (.pbin .and) (.num f v) vb = some (.int 0) := by
  have hrun : Fn2.evalVal env M (.pbin .and) (.num f v) vb =
      Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [.num f v, vb] := rfl
  have hne : ((Val.num f v : Val 𝕜) == .int 1) = false := rfl
  rw [hrun]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
    Nat.reduceEqDiff, Nat.reduceSub, List.getElem?_cons_zero, Option.getD_some,
    hne, Bool.false_and, ↓reduceIte]
  rfl

private theorem fn2_evalVal_pbin_and_pair_l (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (lo hi vb : Val 𝕜) :
    Fn2.evalVal env M (.pbin .and) (.pair lo hi) vb = some (.int 0) := by
  have hrun : Fn2.evalVal env M (.pbin .and) (.pair lo hi) vb =
      Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [.pair lo hi, vb] := rfl
  have hne : ((Val.pair lo hi : Val 𝕜) == .int 1) = false := rfl
  rw [hrun]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
    Nat.reduceEqDiff, Nat.reduceSub, List.getElem?_cons_zero, Option.getD_some,
    hne, Bool.false_and, ↓reduceIte]
  rfl

private theorem fn2_evalVal_pbin_and_num_r (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (x : ℤ) (f : Spec.Numerics.FloatFormat) (v : ExtReal 𝕜) :
    Fn2.evalVal env M (.pbin .and) (.int x) (.num f v) = some (.int 0) := by
  have hrun : Fn2.evalVal env M (.pbin .and) (.int x) (.num f v) =
      Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [.int x, .num f v] := rfl
  have hne : ((Val.num f v : Val 𝕜) == .int 1) = false := rfl
  rw [hrun]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
    Nat.reduceEqDiff, Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hne, Bool.and_false, ↓reduceIte]
  rfl

private theorem fn2_evalVal_pbin_and_pair_r (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (x : ℤ) (lo hi : Val 𝕜) :
    Fn2.evalVal env M (.pbin .and) (.int x) (.pair lo hi) = some (.int 0) := by
  have hrun : Fn2.evalVal env M (.pbin .and) (.int x) (.pair lo hi) =
      Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [.int x, .pair lo hi] := rfl
  have hne : ((Val.pair lo hi : Val 𝕜) == .int 1) = false := rfl
  rw [hrun]
  simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
    Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
    Nat.reduceEqDiff, Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hne, Bool.and_false, ↓reduceIte]
  rfl

private theorem holdsIn_pbin_and_iff_any {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} :
    HoldsIn env M (.app2 (.pbin .and) a b) ↔ HoldsIn env M a ∧ HoldsIn env M b := by
  unfold HoldsIn
  constructor
  · intro h
    simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
    cases ha : a.evalVal env M with
    | none => simp [ha] at h
    | some va =>
      cases hb : b.evalVal env M with
      | none => simp [ha, hb] at h
      | some vb =>
        simp only [ha, hb, Option.bind_some] at h
        cases va with
        | int x =>
          cases vb with
          | int y =>
            simp only [fn2_evalVal_pbin, Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
            split_ifs at h with hxy
            · simp only [Bool.and_eq_true, beq_iff_eq] at hxy
              exact ⟨by rw [hxy.1], by rw [hxy.2]⟩
            · omega
          | num f v => rw [fn2_evalVal_pbin_and_num_r] at h; cases h
          | pair lo hi => rw [fn2_evalVal_pbin_and_pair_r] at h; cases h
        | num f v => rw [fn2_evalVal_pbin_and_num_l] at h; cases h
        | pair lo hi => rw [fn2_evalVal_pbin_and_pair_l] at h; cases h
  · rintro ⟨ha, hb⟩
    simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some, fn2_evalVal_pbin, Fn2.eval]
    rfl

private theorem holdsIn_pbin_and_intro {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (ha : HoldsIn env M a) (hb : HoldsIn env M b) :
    HoldsIn env M (.app2 (.pbin .and) a b) :=
  holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mpr ⟨ha, hb⟩

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) :
    evalInt env M (.app1 .pnot a) = some (if ¬ P then 1 else 0) := by
  rw [evalInt_pnot ha]; congr 1; split_ifs <;> omega

private theorem evalInt_pbin_and_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0))
    (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  rw [evalInt_pbin_and ha hb]; congr 1
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-! ### 4a. Warp/Lane Guards & `mLSE` Row Evaluation -/

private def lseRow (t : Nat) : Nat :=
  ((t - 128) / 128) * 64 + (((t - 128) % 128) / 32) * 16 + ((t - 128) % 32) / 4

private theorem lseRow_bounds {t : Nat} (h1 : 128 ≤ t) (h2 : t < 384) :
    lseRow t < 128 ∧ lseRow t % 16 < 8 := by
  dsimp [lseRow]; omega

private theorem eval_warp_guards {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (htid : evalInt env M₀ (.var .tid) = some (t : ℤ)) (ht_lt : t < 384) :
    evalInt env M₀ t21 = some (if t = 128 then 1 else 0) ∧
    evalInt env M₀ t45 = some (if 128 < t ∧ t < 160 then 1 else 0) ∧
    evalInt env M₀ t59 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) ∧
    evalInt env M₀ t74 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ t88 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0) ∧
    evalInt env M₀ t99 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0) := by
  have ht12 : evalInt env M₀ t12 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t12]
    rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr32_u (by decide) htid]
    congr 1; omega
  have ht13 : evalInt env M₀ t13 = some (if 128 ≤ t then 1 else 0) := by
    dsimp only [t13]
    have h1 := evalInt_setp_b (c := .ne) (w := .w32) ht12 (evalInt_const _ _ 0)
    have h2 := evalInt_setp_s (c := .gt) (w := .w32) ht12 (evalInt_const _ _ 3)
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((t / 32 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (3 : ℤ) < 2147483648)] at h1 h2
    rw [evalInt_pbin_and_ite h1 h2]; congr 1
    by_cases h : 128 ≤ t <;> simp [h] <;> omega
  have ht14 : evalInt env M₀ t14 = some (if t / 128 ≠ 1 then 1 else 0) := by
    dsimp only [t14]
    have hsh : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 7)) = some ((t / 128 : ℕ) : ℤ) := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr32_u (by decide) htid]; congr 1; omega
    have h1 := evalInt_setp_b (c := .ne) (w := .w32) hsh (evalInt_const _ _ 1)
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    rw [h1]; congr 1
    by_cases h : t / 128 = 1 <;> simp [h]; omega
  have ht15 : evalInt env M₀ t15 = some (if 128 ≤ t ∧ t < 256 then 1 else 0) := by
    dsimp only [t15]
    rw [evalInt_pbin_and_ite ht13 (evalInt_pnot_ite ht14)]; congr 1
    by_cases h : 128 ≤ t ∧ t < 256 <;> simp [h] <;> omega
  have ht16 : evalInt env M₀ t16 = some (if t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t16]
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) = some ((t % 32 : ℕ) : ℤ) := by
      rw [evalInt_and32_b htid (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 2 ^ 5 - 1 by decide, nat_and_pow2_sub_one]; rfl
    have h1 := evalInt_setp_b (c := .ne) (w := .w32) hand (evalInt_const _ _ 0)
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    rw [h1]; congr 1
    by_cases h : t % 32 = 0 <;> simp [h]; omega
  have ht17 : evalInt env M₀ t17 = some (if t % 32 = 0 then 1 else 0) := by
    dsimp only [t17]; rw [evalInt_pnot_ite ht16]; congr 1; simp
  have ht18 : evalInt env M₀ t18 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) := by
    dsimp only [t18]; rw [evalInt_pbin_and_ite ht15 ht17]; congr 1
    by_cases h : 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 <;> simp [h]; omega
  have ht19 : evalInt env M₀ t19 = some (if t / 32 ≠ 4 then 1 else 0) := by
    dsimp only [t19]
    have h1 := evalInt_setp_b (c := .ne) (w := .w32) ht12 (evalInt_const _ _ 4)
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    rw [h1]; congr 1
    by_cases h : t / 32 = 4 <;> simp [h]; omega
  have ht20 : evalInt env M₀ t20 = some (if t / 32 = 4 then 1 else 0) := by
    dsimp only [t20]; rw [evalInt_pnot_ite ht19]; congr 1; simp
  have ht21 : evalInt env M₀ t21 = some (if t = 128 then 1 else 0) := by
    dsimp only [t21]; rw [evalInt_pbin_and_ite ht18 ht20]; congr 1
    by_cases h : t = 128 <;> simp [h]; omega
  have ht44 : evalInt env M₀ t44 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t44]; rw [evalInt_pbin_and_ite ht15 ht16]; congr 1
    by_cases h : 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 <;> simp [h]; omega
  have ht45 : evalInt env M₀ t45 = some (if 128 < t ∧ t < 160 then 1 else 0) := by
    dsimp only [t45]; rw [evalInt_pbin_and_ite ht44 ht20]; congr 1
    by_cases h : 128 < t ∧ t < 160 <;> simp [h] <;> omega
  have ht59 : evalInt env M₀ t59 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) := by
    dsimp only [t59]; rw [evalInt_pbin_and_ite ht18 ht19]; congr 1
    by_cases h : 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 <;> simp [h] <;> omega
  have ht74 : evalInt env M₀ t74 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t74]; rw [evalInt_pbin_and_ite ht44 ht19]; congr 1
    by_cases h : 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 <;> simp [h] <;> omega
  have ht87 : evalInt env M₀ t87 = some (if 256 ≤ t ∧ t < 384 then 1 else 0) := by
    dsimp only [t87]; rw [evalInt_pbin_and_ite ht13 ht14]; congr 1
    by_cases h : 256 ≤ t ∧ t < 384 <;> simp [h] <;> omega
  have ht88 : evalInt env M₀ t88 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0) := by
    dsimp only [t88]; rw [evalInt_pbin_and_ite ht87 ht17]; congr 1
    by_cases h : 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 <;> simp [h]; omega
  have ht99 : evalInt env M₀ t99 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0) := by
    dsimp only [t99]; rw [evalInt_pbin_and_ite ht87 ht16]; congr 1
    by_cases h : 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 <;> simp [h]; omega
  exact ⟨ht21, ht45, ht59, ht74, ht88, ht99⟩

private theorem eval_lse_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t : Nat}
    (hg : InGrid L summary.ntid cid t) (ht128 : 128 ≤ t) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    let r := lseRow t
    evalInt env M₀ t11 = some (if cid.x * 128 + r < LqOf L then 1 else 0) ∧
    evalInt env M₀ t36 = some (if cid.x * 128 + r + 8 < LqOf L then 1 else 0) ∧
    evalInt env M₀ t42 = some (if t % 4 = 0 then 1 else 0) ∧
    evalInt env M₀ t30 = some ((cid.x * 128 + r : ℕ) : ℤ) ∧
    evalInt env M₀ t38 = some ((cid.x * 128 + r + 8 : ℕ) : ℤ) ∧
    evalInt env M₀ t22 = some ((paramInt L 64 .w64 + ((cid.x * 128 + r : ℕ) + cid.y * paramInt L 88 .w64 + cid.z * paramInt L 96 .w64) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t37 = some ((paramInt L 64 .w64 + ((cid.x * 128 + r + 8 : ℕ) + cid.y * paramInt L 88 .w64 + cid.z * paramInt L 96 .w64) * 4) % 2 ^ 64) := by
  intro env r
  have hntid := summary_ntid
  have ht_lt : t < 384 := by have := hg.2.2.2; omega
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  set u : ℕ := t - 128
  have hu_lt : u < 256 := by omega
  have hr_eq : r = (u / 128) * 64 + ((u % 128) / 32) * 16 + (u % 32) / 4 := rfl
  have hr_lt : r < 128 := by omega
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := rfl
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := rfl
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := rfl
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (LqOf L : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hp64_e : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_64]
  have hp88_e : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_88]
  have hp96_e : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_96]
  have ht0 : evalInt env M₀ t0 = some ((cid.x * 128 : ℕ) : ℤ) := by
    dsimp only [t0]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e]
    congr 1; push_cast; omega
  have ht1 : evalInt env M₀ t1 = some ((cid.x * 128 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 128 : ℕ) : ℤ) :=
    evalInt_cvt_nonneg ht1 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht3 : evalInt env M₀ t3 = some (u : ℤ) := by
    dsimp only [t3]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 4294967168)) = some (u : ℤ) := by
      rw [evalInt_add32 htid_e (evalInt_const _ _ 4294967168)]
      apply congrArg some
      rw [show (t : ℤ) + 4294967168 = (u : ℤ) + 2 ^ 32 by omega, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalInt_cvt_u32_u16 hadd]
    exact congrArg some (Int.emod_eq_of_lt (by omega) (by omega))
  have ht4 : evalInt env M₀ t4 = some (u : ℤ) := by
    dsimp only [t4]
    have hs1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t3 (.const 15)) = some 0 := by
      rw [show (15 : ℤ) = (15 : ℕ) from rfl, evalInt_shr16_s (by decide) ht3 (by omega) (by omega)]; congr 1; omega
    have hs2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t3 (.const 15)) (.const 9)) = some 0 := by
      rw [show (9 : ℤ) = (9 : ℕ) from rfl, evalInt_shr16_u (by decide) hs1]; rfl
    rw [evalInt_add16 ht3 hs2]; congr 1; omega
  have ht5 : evalInt env M₀ t5 = some ((u % 128 : ℕ) : ℤ) := by
    dsimp only [t5]
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t4 (.const 65408)) = some ((u / 128 * 128 : ℕ) : ℤ) := by
      rw [evalInt_and16_b ht4 (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (65408 : ℤ).toNat = 65408 by decide, nat_and_65408 u (by omega)]
    rw [evalInt_sub16 ht3 ha]; congr 1; omega
  have ht6 : evalInt env M₀ t6 = some 0 := by
    dsimp only [t6]
    have hc : evalInt env M₀ (.app1 (.cvt true .w8 true .w16 .w16) t5) = some ((u % 128 : ℕ) : ℤ) :=
      evalInt_cvt_nonneg ht5 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app1 (.cvt true .w8 true .w16 .w16) t5) (.const 7)) = some 0 := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr16_u (by decide) hc]; congr 1; omega
    rw [evalInt_and16_b hs (by omega) (by omega) (by omega) (by omega)]; rfl
  have ht7 : evalInt env M₀ t7 = some ((u % 128 : ℕ) : ℤ) := by
    dsimp only [t7]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) t6 (.const 6)) = some 0 := by
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr16_u (by decide) ht6]; rfl
    rw [evalInt_add16 ht5 hs]; congr 1; omega
  have ht8 : evalInt env M₀ t8 = some (((u % 128) / 4 : ℕ) : ℤ) := by
    dsimp only [t8]
    have hc : evalInt env M₀ (.app1 (.cvt true .w8 true .w16 .w16) t7) = some ((u % 128 : ℕ) : ℤ) :=
      evalInt_cvt_nonneg ht7 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr16_s (by decide) hc (by omega) (by omega)]
    norm_cast
  -- Helper for the recurring `x - ((x + ((x >> 5) & 7)) & 65528)` idiom when `x < 32`
  have hmod8 : ∀ (xTerm : SymTerm) (x : ℕ), x < 32 → evalInt env M₀ xTerm = some (x : ℤ) →
      evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) xTerm
        (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 })
          (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) xTerm
            (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 })
              (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) xTerm (SymTerm.const 5))
              (SymTerm.const 7))) (SymTerm.const 65528))) = some ((x % 8 : ℕ) : ℤ) := by
    intro xTerm x hx hxe
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) xTerm (.const 5)) = some 0 := by
      rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr16_u (by decide) hxe]; congr 1; omega
    have ha1 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) xTerm (.const 5)) (.const 7)) = some 0 := by
      rw [evalInt_and16_b hs (by omega) (by omega) (by omega) (by omega)]; rfl
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) xTerm
        (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) xTerm (.const 5)) (.const 7))) = some (x : ℤ) := by
      rw [evalInt_add16 hxe ha1]; apply congrArg some; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) xTerm
          (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) xTerm (.const 5)) (.const 7)))
        (.const 65528)) = some ((x / 8 * 8 : ℕ) : ℤ) := by
      rw [evalInt_and16_b hadd (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (65528 : ℤ).toNat = 65528 by decide, nat_and_65528 x (by omega)]
    rw [evalInt_sub16 hxe ha2]; congr 1; omega
  have ht9 : evalInt env M₀ t9 = some (r : ℤ) := by
    dsimp only [t9]
    have hpA : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app1 (.cvt true .w16 true .w32 .w32)
        (.app2 (.shr ⟨.s, .w16⟩) t4 (.const 7))) (.const 6)) = some (((u / 128) * 64 : ℕ) : ℤ) := by
      have hs : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t4 (.const 7)) = some ((u / 128 : ℕ) : ℤ) := by
        rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr16_s (by decide) ht4 (by omega) (by omega)]; norm_cast
      have hc := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hs
        (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hc]; apply congrArg some; push_cast; omega
    have hm8 := hmod8 t8 ((u % 128) / 4) (by omega) ht8
    rw [show ((u % 128) / 4) % 8 = (u % 32) / 4 by omega] at hm8
    have hpB := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hm8
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hAB := evalInt_add32 (bas := .s) hpA hpB
    have hAB_val : (((u / 128 * 64 : ℕ) : ℤ) + ((u % 32 / 4 : ℕ) : ℤ)) % 2 ^ 32 = (((u / 128) * 64 + (u % 32) / 4 : ℕ) : ℤ) := by omega
    rw [hAB_val] at hAB
    have hs0 := evalInt_shr16_u (k := 3) (by decide) ht6
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl] at hs0
    have ha := evalInt_add16 (bas := .s) ht5 hs0
    have ha_val : (((u % 128 : ℕ) : ℤ) + (0 / 2 ^ 3) % 2 ^ 16) % 2 ^ 16 = ((u % 128 : ℕ) : ℤ) := by omega
    rw [ha_val] at ha
    have hcC := evalInt_cvt_nonneg (ss := true) (st := .w8) (sd := true) (dt := .w16) ha
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs5 := evalInt_shr16_s (k := 5) (by decide) hcC (by omega) (by omega)
    have hs5_val : ((u % 128 : ℕ) : ℤ) / 2 ^ 5 = (((u % 128) / 32 : ℕ) : ℤ) := by omega
    rw [show ((5 : ℕ) : ℤ) = 5 from rfl, hs5_val] at hs5
    have hpC := evalInt_mulWide_s16 hs5 (evalInt_const _ _ 16) (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_add32 hAB hpC]; apply congrArg some; push_cast; omega
  have ht10 : evalInt env M₀ t10 = some (((LqOf L : ℤ) - ((cid.x * 128 + r : ℕ) : ℤ)) % 2 ^ 32) := by
    dsimp only [t10]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t2 t9) = some ((cid.x * 128 + r : ℕ) : ℤ) := by
      rw [evalInt_add32 ht2 ht9]; congr 1; omega
    rw [evalInt_sub32 hp0_e ha]
  have ht10_s : toSigned .w32 (((LqOf L : ℤ) - ((cid.x * 128 + r : ℕ) : ℤ)) % 2 ^ 32) =
      (LqOf L : ℤ) - ((cid.x * 128 + r : ℕ) : ℤ) :=
    toSigned_w32_emod_eq_self (by omega) (by omega)
  have ht11 : evalInt env M₀ t11 = some (if cid.x * 128 + r < LqOf L then 1 else 0) := by
    dsimp only [t11]
    have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht10 (evalInt_const _ _ 1)
    rw [ht10_s, toSigned_w32_of_lt (by omega : (1 : ℤ) < 2147483648)] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt
    rw [evalInt_pnot_ite hlt]; congr 1
    by_cases h : cid.x * 128 + r < LqOf L <;> simp [h] <;> omega
  have ht36 : evalInt env M₀ t36 = some (if cid.x * 128 + r + 8 < LqOf L then 1 else 0) := by
    dsimp only [t36]
    have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht10 (evalInt_const _ _ 9)
    rw [ht10_s, toSigned_w32_of_lt (by omega : (9 : ℤ) < 2147483648)] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt
    rw [evalInt_pnot_ite hlt]; congr 1
    by_cases h : cid.x * 128 + r + 8 < LqOf L <;> simp [h] <;> omega
  have ht42 : evalInt env M₀ t42 = some (if t % 4 = 0 then 1 else 0) := by
    dsimp only [t42]
    have ha1 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t7 (.const 65532)) = some (((u % 128) / 4 * 4 : ℕ) : ℤ) := by
      rw [evalInt_and16_b ht7 (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (65532 : ℤ).toNat = 65532 by decide, nat_and_65532 (u % 128) (by omega)]
    have hsub := evalInt_sub16 (bas := .s) ht5 ha1
    rw [show (((u % 128 : ℕ) : ℤ) - (((u % 128) / 4 * 4 : ℕ) : ℤ)) % 2 ^ 16 = ((t % 4 : ℕ) : ℤ) by omega] at hsub
    have ha2 := evalInt_and16_b hsub (by omega) (by omega) (by omega) (by omega) (m := 255)
    simp only [Int.toNat_natCast, show (255 : ℤ).toNat = 2 ^ 8 - 1 by decide, nat_and_pow2_sub_one] at ha2
    rw [show ((t % 4 % 2 ^ 8 : ℕ) : ℤ) = ((t % 4 : ℕ) : ℤ) by omega] at ha2
    have hne := evalInt_setp_b (c := .ne) (w := .w16) ha2 (evalInt_const _ _ 0)
    simp only [Cmp.eval, decide_eq_true_eq] at hne
    rw [evalInt_pnot_ite hne]; apply congrArg some
    by_cases h : t % 4 = 0
    · simp [h]
    · simp [h]; omega
  have ht23 : evalInt env M₀ t23 = some ((cid.x * 128 : ℕ) : ℤ) := by
    dsimp only [t23]; rw [evalInt_mulLo64 hcx_e (evalInt_const _ _ 128)]; apply congrArg some; omega
  have ht24 : evalInt env M₀ t24 = some ((u % 128 : ℕ) : ℤ) := by
    dsimp only [t24]; rw [evalInt_rem_s16 ht3 (by omega) (by omega) (by omega) (by omega)]; norm_cast
  have ht25 : evalInt env M₀ t25 = some 0 := by
    dsimp only [t25]
    have hc := evalInt_cvt_nonneg (ss := true) (st := .w8) (sd := true) (dt := .w16) ht24
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs := evalInt_shr16_u (k := 7) (by decide) hc
    rw [show ((7 : ℕ) : ℤ) = 7 from rfl, show (((u % 128 : ℕ) : ℤ) / 2 ^ 7) % 2 ^ 16 = 0 by omega] at hs
    rw [evalInt_and16_b hs (by omega) (by omega) (by omega) (by omega)]; rfl
  have ht26 : evalInt env M₀ t26 = some ((((u % 128) / 32) * 16 : ℕ) : ℤ) := by
    dsimp only [t26]
    have hs0 := evalInt_shr16_u (k := 3) (by decide) ht25
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl] at hs0
    have ha := evalInt_add16 (bas := .s) ht24 hs0
    rw [show (((u % 128 : ℕ) : ℤ) + (0 / 2 ^ 3) % 2 ^ 16) % 2 ^ 16 = ((u % 128 : ℕ) : ℤ) by omega] at ha
    have hc1 := evalInt_cvt_nonneg (ss := true) (st := .w8) (sd := true) (dt := .w16) ha
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs5 := evalInt_shr16_s (k := 5) (by decide) hc1 (by omega) (by omega)
    rw [show ((5 : ℕ) : ℤ) = 5 from rfl, show ((u % 128 : ℕ) : ℤ) / 2 ^ 5 = (((u % 128) / 32 : ℕ) : ℤ) by omega] at hs5
    have hc2 := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := false) (dt := .w32) hs5
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hc3 := evalInt_cvt_s32_s64_of_lt hc2 (by omega) (by omega)
    rw [evalInt_mulLo64 hc3 (evalInt_const _ _ 16)]; apply congrArg some; omega
  have ht27 : evalInt env M₀ t27 = some (((u / 128) * 64 : ℕ) : ℤ) := by
    dsimp only [t27]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w16⟩) t3 (.const 128)) = some ((u / 128 : ℕ) : ℤ) := by
      rw [evalInt_div_s16 ht3 (by omega) (by omega) (by omega) (by omega)]; norm_cast
    have hc1 := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hd
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hc2 := evalInt_cvt_s32_s64_of_lt hc1 (by omega) (by omega)
    rw [evalInt_mulLo64 hc2 (evalInt_const _ _ 64)]; apply congrArg some; omega
  have ht28 : evalInt env M₀ t28 = some (((u % 128) / 4 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hs0 := evalInt_shr16_u (k := 6) (by decide) ht25
    rw [show ((6 : ℕ) : ℤ) = 6 from rfl] at hs0
    have ha := evalInt_add16 (bas := .s) ht24 hs0
    rw [show (((u % 128 : ℕ) : ℤ) + (0 / 2 ^ 6) % 2 ^ 16) % 2 ^ 16 = ((u % 128 : ℕ) : ℤ) by omega] at ha
    have hc := evalInt_cvt_nonneg (ss := true) (st := .w8) (sd := true) (dt := .w16) ha
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr16_s (by decide) hc (by omega) (by omega)]; norm_cast
  have ht29 : evalInt env M₀ t29 = some (((u % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t29]
    have hm := hmod8 t28 ((u % 128) / 4) (by omega) ht28
    rw [show ((u % 128) / 4) % 8 = (u % 32) / 4 by omega] at hm
    have hc1 := evalInt_cvt_nonneg (ss := true) (st := .w16) (sd := true) (dt := .w32) hm
      (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    exact evalInt_cvt_s32_s64_of_lt hc1 (by omega) (by omega)
  have ht30 : evalInt env M₀ t30 = some ((cid.x * 128 + r : ℕ) : ℤ) := by
    dsimp only [t30]
    have h1 := evalInt_add64 (bas := .s) ht23 ht26
    have h2 := evalInt_add64 (bas := .s) h1 ht27
    rw [evalInt_add64 h2 ht29]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    omega
  have ht38 : evalInt env M₀ t38 = some ((cid.x * 128 + r + 8 : ℕ) : ℤ) := by
    dsimp only [t38]
    have h0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 8) ht23
    have h1 := evalInt_add64 (bas := .s) h0 ht26
    have h2 := evalInt_add64 (bas := .s) h1 ht27
    rw [evalInt_add64 h2 ht29]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    omega
  have ht22 : evalInt env M₀ t22 = some ((paramInt L 64 .w64 + ((cid.x * 128 + r : ℕ) + cid.y * paramInt L 88 .w64 + cid.z * paramInt L 96 .w64) * 4) % 2 ^ 64) := by
    dsimp only [t22]
    have hcy64 := evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)
    have hcz64 := evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)
    have hm1 := evalInt_madLo64 (bas := .s) hp88_e hcy64 ht1
    have hm2 := evalInt_madLo64 (bas := .s) hp96_e hcz64 hm1
    have ht9_64 := evalInt_cvt_s32_s64_signed ht9 (by omega) (by omega)
    have hsum := evalInt_add64 (bas := .s) hm2 ht9_64
    have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hsum
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hsh
    rw [evalInt_add64 hp64_e hsh]; apply congrArg some
    have hinner : ((paramInt L 96 .w64 * (cid.z : ℤ) + (paramInt L 88 .w64 * (cid.y : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 + (r : ℤ)) % 2 ^ 64 =
        ((cid.x * 128 + r : ℕ) + cid.y * paramInt L 88 .w64 + cid.z * paramInt L 96 .w64) % 2 ^ 64 := by
      simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]; congr 1; push_cast; ring
    rw [hinner, mul_emod_left, mod_add_r]
    apply congrArg (· % 2 ^ 64); ring
  have ht37 : evalInt env M₀ t37 = some ((paramInt L 64 .w64 + ((cid.x * 128 + r + 8 : ℕ) + cid.y * paramInt L 88 .w64 + cid.z * paramInt L 96 .w64) * 4) % 2 ^ 64) := by
    dsimp only [t37]
    rw [evalInt_add64 ht22 (evalInt_const _ _ 32)]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  exact ⟨ht11, ht36, ht42, ht30, ht38, ht22, ht37⟩

/-! ### 4b. TMA 4D Box Coordinates & Generic Address Evaluator -/

private theorem eval_box_coords {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {cid : Dim3} {box : Nat}
    (hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ))
    (hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ))
    (hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ))
    (hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ))
    (hcx : cid.x ≤ 8192) (hcy : cid.y < 2 ^ 16) (hcz : cid.z < 2 ^ 16) (hbox : box < 8192) :
    evalInt env M₀ t110 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t111 = some 1 ∧
    evalInt env M₀ t113 = some ((box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t114 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t117 = some (cid.y : ℤ) ∧
    evalInt env M₀ t118 = some 1 ∧
    evalInt env M₀ t120 = some (cid.z : ℤ) ∧
    evalInt env M₀ t121 = some 1 ∧
    evalInt env M₀ t124 = some ((box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t125 = some (((box % 64 : ℕ) : ℤ) * 2) ∧
    evalInt env M₀ t126 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t128 = some (cid.y : ℤ) ∧
    evalInt env M₀ t130 = some (cid.z : ℤ) ∧
    evalInt env M₀ t145 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t146 = some 1 ∧
    evalInt env M₀ t148 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t149 = some (((64 + box % 64 : ℕ) : ℤ) * 2) ∧
    evalInt env M₀ t171 = some (cid.z : ℤ) ∧
    evalInt env M₀ t172 = some ((box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t177 = some (cid.y : ℤ) ∧
    evalInt env M₀ t180 = some ((64 + box % 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t181 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t188 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) := by
  have ht0 : evalInt env M₀ t0 = some ((cid.x * 128 : ℕ) : ℤ) := by
    dsimp only [t0]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e]
    congr 1; push_cast; omega
  have ht1 : evalInt env M₀ t1 = some ((cid.x * 128 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
  have ht2 : evalInt env M₀ t2 = some ((cid.x * 128 : ℕ) : ℤ) :=
    evalInt_cvt_nonneg ht1 (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht110 : evalInt env M₀ t110 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t110]; rw [evalInt_rem_u32 hbox_e (by omega) (by decide) (by decide)]; norm_cast
  have ht111 : evalInt env M₀ t111 = some 1 := by
    dsimp only [t111]
    rw [evalInt_setp_s (c := .ge) (w := .w32) ht110 (evalInt_const _ _ 0)]
    simp only [toSigned_w32_of_lt (by omega : ((box % 64 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
      Int.natCast_nonneg, ↓reduceIte]
  have ht112 : evalInt env M₀ t112 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t112]; rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
  have ht113 : evalInt env M₀ t113 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t113]; rw [evalInt_rem_u32 ht112 (by omega) (by decide) (by decide)]; apply congrArg some; omega
  have ht114 : evalInt env M₀ t114 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t114]; rw [evalInt_add32 ht2 ht113]; apply congrArg some; omega
  have ht116 : evalInt env M₀ t116 = some 0 := by
    dsimp only [t116]; rw [evalInt_div_u32 ht112 (by omega) (by omega) (by decide)]; apply congrArg some; omega
  have ht117 : evalInt env M₀ t117 = some (cid.y : ℤ) := by
    dsimp only [t117]
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t116 (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 ht116 (by omega) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcy_e hr]; apply congrArg some; omega
  have ht118 : evalInt env M₀ t118 = some 1 := by
    dsimp only [t118]
    rw [evalInt_setp_s (c := .ge) (w := .w32) ht117 (evalInt_const _ _ 0)]
    simp only [toSigned_w32_of_lt (by omega : (cid.y : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
      Int.natCast_nonneg, ↓reduceIte]
  have ht120 : evalInt env M₀ t120 = some (cid.z : ℤ) := by
    dsimp only [t120]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) t116 (.const 1)) = some 0 := by
      rw [evalInt_div_u32 ht116 (by omega) (by omega) (by decide)]; rfl
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .div ⟨.u, .w32⟩) t116 (.const 1)) (.const 1)) = some 0 := by
      rw [evalInt_rem_u32 hd (by omega) (by decide) (by decide)]; rfl
    rw [evalInt_add32 hcz_e hr]; apply congrArg some; omega
  have ht121 : evalInt env M₀ t121 = some 1 := by
    dsimp only [t121]
    rw [evalInt_setp_s (c := .ge) (w := .w32) ht120 (evalInt_const _ _ 0)]
    simp only [toSigned_w32_of_lt (by omega : (cid.z : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
      Int.natCast_nonneg, ↓reduceIte]
  have ht124 : evalInt env M₀ t124 = some ((box % 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht110 (by omega) (by omega)
  have ht125 : evalInt env M₀ t125 = some (((box % 64 : ℕ) : ℤ) * 2) := by
    dsimp only [t125]; rw [evalInt_mulLo64 ht124 (evalInt_const _ _ 2)]; apply congrArg some; omega
  have ht126 : evalInt env M₀ t126 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht114 (by omega) (by omega)
  have ht128 : evalInt env M₀ t128 = some (cid.y : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht117 (by omega) (by omega)
  have ht130 : evalInt env M₀ t130 = some (cid.z : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht120 (by omega) (by omega)
  have ht145 : evalInt env M₀ t145 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t145]; rw [evalInt_add32 (evalInt_const _ _ 64) ht110]; apply congrArg some; omega
  have ht146 : evalInt env M₀ t146 = some 1 := by
    dsimp only [t146]
    rw [evalInt_setp_s (c := .ge) (w := .w32) ht145 (evalInt_const _ _ 0)]
    simp only [toSigned_w32_of_lt (by omega : ((64 + box % 64 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
      Int.natCast_nonneg, ↓reduceIte]
  have ht148 : evalInt env M₀ t148 = some ((64 + box % 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht145 (by omega) (by omega)
  have ht149 : evalInt env M₀ t149 = some (((64 + box % 64 : ℕ) : ℤ) * 2) := by
    dsimp only [t149]; rw [evalInt_mulLo64 ht148 (evalInt_const _ _ 2)]; congr 1; omega
  have ht171 : evalInt env M₀ t171 = some (cid.z : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hcz_e (by omega) (by omega)
  have ht172 : evalInt env M₀ t172 = some ((box / 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht113 (by omega) (by omega)
  have ht177 : evalInt env M₀ t177 = some (cid.y : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hcy_e (by omega) (by omega)
  have ht180 : evalInt env M₀ t180 = some ((64 + box % 64 : ℕ) : ℤ) := by
    dsimp only [t180]; rw [evalInt_add64 (evalInt_const _ _ 64) ht124]; congr 1; omega
  have ht181 : evalInt env M₀ t181 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t181]; rw [evalInt_add32 ht0 ht113]; congr 1; omega
  have ht188 : evalInt env M₀ t188 = some ((cid.x * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t188]
    have hcx64 := evalInt_cvt_s32_s64_of_lt hcx_e (by omega) (by omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 128)) = some ((cid.x * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcx64 (evalInt_const _ _ 128)]; apply congrArg some; omega
    rw [evalInt_add64 ht172 hm]; apply congrArg some; omega
  exact ⟨ht110, ht111, ht113, ht114, ht117, ht118, ht120, ht121, ht124, ht125, ht126, ht128, ht130,
    ht145, ht146, ht148, ht149, ht171, ht172, ht177, ht180, ht181, ht188⟩

private theorem eval_tmap4_addr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {off : Nat} {m : TensorMap} {s0 s1 s2 : Nat} {cid : Dim3} {col row : Nat}
    {colBytesTerm rowTerm : SymTerm}
    (hbase_e : evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ))
    (hs0_e : evalInt env M₀ (.var (.tmapStride off 1)) = some (s0 : ℤ))
    (hs1_e : evalInt env M₀ (.var (.tmapStride off 2)) = some (s1 : ℤ))
    (hs2_e : evalInt env M₀ (.var (.tmapStride off 3)) = some (s2 : ℤ))
    (hs0_lt : s0 < 2 ^ 40) (hs1_lt : s1 < 2 ^ 40) (hs2_lt : s2 < 2 ^ 40)
    (hcol_e : evalInt env M₀ colBytesTerm = some ((col : ℤ) * 2))
    (hrow_e : evalInt env M₀ rowTerm = some (row : ℤ)) (hrow_lt : row < 2 ^ 31)
    (ht128 : evalInt env M₀ t128 = some (cid.y : ℤ))
    (ht130 : evalInt env M₀ t130 = some (cid.z : ℤ)) :
    evalInt env M₀
      (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
            (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase off)) colBytesTerm)
            (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
              (SymTerm.app1 (.cvt true .w32 false .w64 .w64) rowTerm)
              (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
                (SymTerm.app2 (Fn2.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 1)) (.const 2)) (.const 2))))
          (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩) t128
            (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
              (SymTerm.app2 (Fn2.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 2)) (.const 2)) (.const 2))))
        (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩) t130
          (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
            (SymTerm.app2 (Fn2.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off 3)) (.const 2)) (.const 2)))) =
      some (((m.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2) % 2 ^ 64) := by
  have hst : ∀ (i s : Nat), s < 2 ^ 40 → evalInt env M₀ (.var (.tmapStride off i)) = some (s : ℤ) →
      evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off i)) (.const 2)) (.const 2)) =
        some (((s / 2 : ℕ) : ℤ) * 2) := by
    intro i s hsl hse
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride off i)) (.const 2)) = some ((s / 2 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hse (by omega) (by omega) (by decide)]; norm_cast
    rw [evalInt_mulLo64 hd (evalInt_const _ _ 2)]; congr 1; omega
  have hrow64 := evalInt_cvt_s32_s64_of_lt hrow_e (by omega) (by omega)
  have hm0 := evalInt_mulLo64 (bas := .u) hrow64 (hst 1 s0 hs0_lt hs0_e)
  have hm1 := evalInt_mulLo64 (bas := .u) ht128 (hst 2 s1 hs1_lt hs1_e)
  have hm2 := evalInt_mulLo64 (bas := .u) ht130 (hst 3 s2 hs2_lt hs2_e)
  have ha0 := evalInt_add64 (bas := .u) hbase_e hcol_e
  have ha1 := evalInt_add64 (bas := .u) ha0 hm0
  have ha2 := evalInt_add64 (bas := .u) ha1 hm1
  rw [evalInt_add64 ha2 hm2]; apply congrArg some
  simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
  congr 1; ring

/-! ### 4c. Key-Block Count (`nBlock`) & `loop0` Evaluation -/

private def nBlock (Lk : Nat) : Nat := (Lk + 127) / 128

private theorem eval_k_blocks {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {Lk : Nat}
    (hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (Lk : ℤ))
    (hLk_pos : 0 < Lk) (hLk_le : Lk ≤ 1048576) :
    evalInt env M₀ t157 = some (Lk : ℤ) ∧
    evalInt env M₀ t158 = some ((Lk / 128 * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t159 = some (if Lk % 128 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ t160 = some (nBlock Lk : ℤ) ∧
    evalInt env M₀ t161 = some ((nBlock Lk * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t174 = some ((Lk / 128 * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t175 = some (if Lk % 128 ≠ 0 then 128 else 0) ∧
    evalInt env M₀ t189 = some (if 2 ≤ nBlock Lk then 1 else 0) ∧
    evalInt env M₀ t196 = some ((nBlock Lk - 1 : ℕ) : ℤ) ∧
    (2 ≤ nBlock Lk → HoldsIn env M₀ t197) := by
  have hN_pos : 1 ≤ nBlock Lk := by dsimp [nBlock]; omega
  have hN_le : nBlock Lk ≤ 8192 := by dsimp [nBlock]; omega
  have hN_eq : nBlock Lk = Lk / 128 + (if Lk % 128 ≠ 0 then 1 else 0) := by
    dsimp [nBlock]; split_ifs <;> omega
  have ht157 : evalInt env M₀ t157 = some (Lk : ℤ) := by
    dsimp only [t157]
    have hs1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 31)) = some 0 := by
      rw [show (31 : ℤ) = (31 : ℕ) from rfl, evalInt_shr32_s (by decide) hp16 (by omega) (by omega)]
      apply congrArg some; omega
    have hs2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 31)) (.const 25)) = some 0 := by
      rw [show (25 : ℤ) = (25 : ℕ) from rfl, evalInt_shr32_u (by decide) hs1]; rfl
    rw [evalInt_add32 hp16 hs2]; apply congrArg some; omega
  have ht158 : evalInt env M₀ t158 = some ((Lk / 128 * 128 : ℕ) : ℤ) := by
    dsimp only [t158]
    rw [evalInt_and32_b ht157 (by omega) (by omega) (by omega) (by omega)]
    simp only [Int.toNat_natCast, show (4294967168 : ℤ).toNat = 4294967168 by decide, nat_and_4294967168 Lk (by omega)]
  have ht159 : evalInt env M₀ t159 = some (if Lk % 128 ≠ 0 then 1 else 0) := by
    dsimp only [t159]
    have hgt := evalInt_setp_s (c := .gt) (w := .w32) hp16 (evalInt_const _ _ 4294967295)
    have hts1 : toSigned .w32 (Lk : ℤ) = (Lk : ℤ) := toSigned_w32_of_lt (by omega)
    have hts2 : toSigned .w32 4294967295 = -1 := by decide
    rw [hts1, hts2] at hgt
    simp only [Cmp.eval, decide_eq_true_eq] at hgt
    have hgt' : evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 4294967295)) = some (if True then 1 else 0) := by
      rw [hgt]; apply congrArg some; split_ifs <;> omega
    have hne := evalInt_setp_b (c := .ne) (w := .w32) hp16 ht158
    simp only [Cmp.eval, decide_eq_true_eq] at hne
    have hne' : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 16 .w32)) t158) = some (if Lk % 128 ≠ 0 then 1 else 0) := by
      rw [hne]; apply congrArg some; by_cases h : Lk % 128 = 0 <;> simp [h] <;> omega
    have hand := evalInt_pbin_and_ite hgt' hne'
    rw [evalInt_selp hand (evalInt_const _ _ 1) (evalInt_const _ _ 0)]
    apply congrArg some; by_cases h : Lk % 128 ≠ 0 <;> simp [h]
  have ht160 : evalInt env M₀ t160 = some (nBlock Lk : ℤ) := by
    dsimp only [t160]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t157 (.const 7)) = some ((Lk / 128 : ℕ) : ℤ) := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shr32_s (by decide) ht157 (by omega) (by omega)]
      apply congrArg some; norm_cast
    rw [evalInt_add32 hs ht159]; apply congrArg some; rw [hN_eq]; split_ifs <;> omega
  have ht161 : evalInt env M₀ t161 = some ((nBlock Lk * 128 : ℕ) : ℤ) := by
    dsimp only [t161]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht160]
    apply congrArg some; push_cast; omega
  have ht174 : evalInt env M₀ t174 = some ((Lk / 128 * 128 : ℕ) : ℤ) := by
    dsimp only [t174]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 128)) = some ((Lk / 128 : ℕ) : ℤ) := by
      rw [evalInt_div_s32 hp16 (by omega) (by omega) (by omega) (by omega)]
      apply congrArg some; norm_cast
    have hc := evalInt_cvt_s32_s64_of_lt hd (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const _ _ 128)]; apply congrArg some; omega
  have ht175 : evalInt env M₀ t175 = some (if Lk % 128 ≠ 0 then 128 else 0) := by
    dsimp only [t175]
    rw [evalInt_mulLo64 ht159 (evalInt_const _ _ 128)]; apply congrArg some; split_ifs <;> omega
  have ht189 : evalInt env M₀ t189 = some (if 2 ≤ nBlock Lk then 1 else 0) := by
    dsimp only [t189]
    have hlt := evalInt_setp_s (c := .lt) (w := .w32) ht160 (evalInt_const _ _ 2)
    rw [toSigned_w32_of_lt (by omega : (nBlock Lk : ℤ) < 2147483648),
        toSigned_w32_of_lt (by omega : (2 : ℤ) < 2147483648)] at hlt
    simp only [Cmp.eval, decide_eq_true_eq] at hlt
    rw [evalInt_pnot_ite hlt]; apply congrArg some
    by_cases h : 2 ≤ nBlock Lk <;> simp [h] <;> omega
  have ht194 : evalInt env M₀ t194 = some ((1 - (nBlock Lk : ℤ)) % 2 ^ 64) := by
    dsimp only [t194]
    have hneg := evalInt_neg_s32 ht160
    have hadd := evalInt_add32 (bas := .s) hneg (evalInt_const _ _ 1)
    rw [evalInt_cvt_s32_s64 hadd]; apply congrArg some
    rw [Int.emod_emod, mod_add_l]
    rw [show (-(nBlock Lk : ℤ) + 1) = (1 - (nBlock Lk : ℤ)) by ring]
    rw [toSigned_w32_emod_eq_self (by omega) (by omega)]
  have ht195 : evalInt env M₀ t195 = some (((nBlock Lk : ℤ) - 2) % 2 ^ 64) := by
    dsimp only [t195]
    rw [evalInt_sub64 (evalInt_const _ _ 18446744073709551615) ht194]; apply congrArg some
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have : (18446744073709551615 - (1 - (nBlock Lk : ℤ))) = ((nBlock Lk : ℤ) - 2) + 2 ^ 64 := by ring
    rw [this, Int.add_emod_right]
  have ht196 : evalInt env M₀ t196 = some ((nBlock Lk - 1 : ℕ) : ℤ) := by
    dsimp only [t196]
    rw [evalInt_add64 ht195 (evalInt_const _ _ 1)]; apply congrArg some
    rw [mod_add_l]
    omega
  refine ⟨ht157, ht158, ht159, ht160, ht161, ht174, ht175, ht189, ht196, ?_⟩
  intro hN2
  have ht194_s : toSigned .w64 ((1 - (nBlock Lk : ℤ)) % 2 ^ 64) = 1 - (nBlock Lk : ℤ) :=
    toSigned_w64_emod_eq_self (by omega) (by omega)
  have ht195_eq : evalInt env M₀ t195 = some ((nBlock Lk : ℤ) - 2) := by
    rw [ht195]; exact congrArg some (Int.emod_eq_of_lt (by omega) (by omega))
  have hc1 : HoldsIn env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) t194 (.const 18446744073709551615)) := by
    rw [holdsIn_iff_evalInt (evalInt_setp_s (c := .le) (w := .w64) ht194 (evalInt_const _ _ 18446744073709551615))]
    rw [ht194_s, show toSigned .w64 18446744073709551615 = -1 by decide]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  have hc2 : HoldsIn env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t195 (.const 1)) (.const 0)) := by
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t195 (.const 1)) = some 0 := by
      rw [evalInt_rem_s64 ht195_eq (by omega) (by omega) (by omega) (by omega)]; simp
    rw [holdsIn_iff_evalInt (evalInt_setp_s (c := .eq) (w := .w64) hrem (evalInt_const _ _ 0))]
    simp [toSigned, Width.bits, Cmp.eval]
  have hc3 : HoldsIn env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) t194 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t195))
      (.const 2147483647)) := by
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t195) = some ((nBlock Lk : ℤ) - 2) := by
      rw [evalInt_mulLo64 (evalInt_const _ _ 1) ht195_eq]; apply congrArg some; omega
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t194 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t195)) = some ((-1 : ℤ) % 2 ^ 64) := by
      rw [evalInt_add64 ht194 hm]; apply congrArg some
      rw [mod_add_l]; congr 1; ring
    rw [holdsIn_iff_evalInt (evalInt_setp_s (c := .le) (w := .w64) ha (evalInt_const _ _ 2147483647))]
    rw [toSigned_w64_emod_eq_self (by omega) (by omega), toSigned_w64_of_lt (by omega : (2147483647 : ℤ) < 9223372036854775808)]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  dsimp only [t197]
  exact holdsIn_pbin_and_intro (holdsIn_pbin_and_intro hc1 hc2) hc3

private theorem eval_k_rows_noloop {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {Lk box : Nat}
    (hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (Lk : ℤ))
    (hLk_pos : 0 < Lk) (hLk_le : Lk ≤ 1048576)
    (ht113 : evalInt env M₀ t113 = some ((box / 64 : ℕ) : ℤ))
    (ht172 : evalInt env M₀ t172 = some ((box / 64 : ℕ) : ℤ))
    (hbox : box < 8192) :
    evalInt env M₀ t162 = some (((nBlock Lk - 1) * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t176 = some (((nBlock Lk - 1) * 128 + box / 64 : ℕ) : ℤ) := by
  have hN_pos : 1 ≤ nBlock Lk := by dsimp [nBlock]; omega
  have hN_le : nBlock Lk ≤ 8192 := by dsimp [nBlock]; omega
  have hN_eq : nBlock Lk * 128 = Lk / 128 * 128 + (if Lk % 128 ≠ 0 then 128 else 0) := by
    dsimp [nBlock]; split_ifs <;> omega
  obtain ⟨_, _, _, _, ht161, ht174, ht175, _, _, _⟩ := eval_k_blocks hp16 hLk_pos hLk_le
  have ht162 : evalInt env M₀ t162 = some (((nBlock Lk - 1) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t162]
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t161 (.const 4294967168)) = some (((nBlock Lk - 1) * 128 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht161 (evalInt_const _ _ 4294967168)]
      apply congrArg some
      rw [show ((nBlock Lk * 128 : ℕ) : ℤ) + 4294967168 = (((nBlock Lk - 1) * 128 : ℕ) : ℤ) + 2 ^ 32 by omega,
          Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalInt_add32 h1 ht113]; apply congrArg some; omega
  have ht176 : evalInt env M₀ t176 = some (((nBlock Lk - 1) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t176]
    have ht173 : evalInt env M₀ t173 = some ((-128 + ((box / 64 : ℕ) : ℤ)) % 2 ^ 64) :=
      evalInt_add64 (evalInt_const _ _ (-128)) ht172
    have h1 := evalInt_add64 (bas := .s) ht173 ht174
    rw [evalInt_add64 h1 ht175]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    split_ifs at hN_eq ⊢ <;> omega
  exact ⟨ht162, ht176⟩

private theorem eval_k_rows_loop0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {Lk box iter : Nat}
    (hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (Lk : ℤ))
    (hLk_pos : 0 < Lk) (hLk_le : Lk ≤ 1048576)
    (ht113 : evalInt env M₀ t113 = some ((box / 64 : ℕ) : ℤ))
    (ht172 : evalInt env M₀ t172 = some ((box / 64 : ℕ) : ℤ))
    (hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ))
    (hbox : box < 8192) (hiter : iter < nBlock Lk - 1) :
    evalInt env M₀ t191 = some (((nBlock Lk - 2 - iter) * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t199 = some (((nBlock Lk - 2 - iter) * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t201 = some (((nBlock Lk - 1 - iter) * 128 + box / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t210 = some (((nBlock Lk - 1 - iter) * 128 + box / 64 : ℕ) : ℤ) := by
  have hN_le : nBlock Lk ≤ 8192 := by dsimp [nBlock]; omega
  have hN_eq : nBlock Lk * 128 = Lk / 128 * 128 + (if Lk % 128 ≠ 0 then 128 else 0) := by
    dsimp [nBlock]; split_ifs <;> omega
  obtain ⟨_, ht158, ht159, _, ht161, ht174, ht175, _, _, _⟩ := eval_k_blocks hp16 hLk_pos hLk_le
  have ht190 : evalInt env M₀ t190 = some ((-(iter * 128 : ℤ)) % 2 ^ 32) := by
    dsimp only [t190]; rw [evalInt_mulLo32 hiter_e (evalInt_const _ _ (-128))]
    apply congrArg some; apply congrArg (· % 2 ^ 32); ring
  have ht191 : evalInt env M₀ t191 = some (((nBlock Lk - 2 - iter) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t191]
    have h1 := evalInt_add32 (bas := .s) ht161 ht190
    have h2 := evalInt_add32 (bas := .s) h1 (evalInt_const _ _ 4294967040)
    rw [evalInt_add32 h2 ht113]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    have hval : ((nBlock Lk * 128 : ℕ) : ℤ) + -(iter * 128 : ℤ) + 4294967040 + ((box / 64 : ℕ) : ℤ) =
        (((nBlock Lk - 2 - iter) * 128 + box / 64 : ℕ) : ℤ) + 2 ^ 32 := by omega
    rw [hval, Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht198 : evalInt env M₀ t198 = some ((-(iter * 128 : ℤ)) % 2 ^ 64) := by
    dsimp only [t198]
    have hc := evalInt_cvt_s32_s64_of_lt hiter_e (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const _ _ (-128))]
    apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  have ht199 : evalInt env M₀ t199 = some (((nBlock Lk - 2 - iter) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t199]
    have h1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ (-256)) ht172
    have h2 := evalInt_add64 (bas := .s) h1 ht198
    have h3 := evalInt_add64 (bas := .s) h2 ht174
    rw [evalInt_add64 h3 ht175]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    split_ifs at hN_eq ⊢ <;> omega
  have ht201 : evalInt env M₀ t201 = some (((nBlock Lk - 1 - iter) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t201]
    have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t159 (.const 7)) = some (if Lk % 128 ≠ 0 then 128 else 0) := by
      rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht159]; apply congrArg some; split_ifs <;> omega
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t158 (.app2 (.shl ⟨.b, .w32⟩) t159 (.const 7))) = some ((nBlock Lk * 128 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht158 hsh]; apply congrArg some; split_ifs at hN_eq ⊢ <;> omega
    have h2 := evalInt_add32 (bas := .s) h1 ht190
    have h3 := evalInt_add32 (bas := .s) h2 (evalInt_const _ _ 4294967168)
    rw [evalInt_add32 h3 ht113]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    have hval : ((nBlock Lk * 128 : ℕ) : ℤ) + -(iter * 128 : ℤ) + 4294967168 + ((box / 64 : ℕ) : ℤ) =
        (((nBlock Lk - 1 - iter) * 128 + box / 64 : ℕ) : ℤ) + 2 ^ 32 := by omega
    rw [hval, Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht210 : evalInt env M₀ t210 = some (((nBlock Lk - 1 - iter) * 128 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t210]
    have ht173 : evalInt env M₀ t173 = some ((-128 + ((box / 64 : ℕ) : ℤ)) % 2 ^ 64) :=
      evalInt_add64 (evalInt_const _ _ (-128)) ht172
    have h1 := evalInt_add64 (bas := .s) ht173 ht198
    have hdiv : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
        (.app2 (.ibin .div ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 16 .w32))) (.const 128))
        (.const 128)) = some ((Lk / 128 * 128 : ℕ) : ℤ) := by
      have hc := evalInt_cvt_s32_s64_of_lt hp16 (by omega) (by omega)
      have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 16 .w32))) (.const 128)) = some ((Lk / 128 : ℕ) : ℤ) := by
        rw [evalInt_div_u64 hc (by omega) (by omega) (by decide)]; apply congrArg some; norm_cast
      rw [evalInt_mulLo64 hd (evalInt_const _ _ 128)]; apply congrArg some; omega
    have h2 := evalInt_add64 (bas := .s) h1 hdiv
    rw [evalInt_add64 h2 ht175]; apply congrArg some
    simp only [mod_add_l, mod_add_r, mod_add_mid, mod_add_mid_r]
    split_ifs at hN_eq ⊢ <;> omega
  exact ⟨ht191, ht199, ht201, ht210⟩

/-! ## 5. Writes Land, No Padding, Output Places, & One Writer -/

private theorem evalInt_tmapBase_env {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat} {l : Option LoopSummary} {b : Option Nat}
    {off : Nat} {m : TensorMap} (hm : L.tmaps off = some m) :
    evalInt (cutIterBoxEnv cuts L cid t l iter b box) M₀ (.var (.tmapBase off)) = some (m.base : ℤ) := by
  cases l <;> cases b <;>
    simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hm]

private theorem evalInt_tmapDim_env {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat} {l : Option LoopSummary} {b : Option Nat}
    {off k d : Nat} {m : TensorMap} (hm : L.tmaps off = some m) (hd : m.dims[k]? = some d) :
    evalInt (cutIterBoxEnv cuts L cid t l iter b box) M₀ (.var (.tmapDim off k)) = some (d : ℤ) := by
  cases l <;> cases b <;>
    simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hm, hd]

private theorem evalInt_tmapStride_env {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat} {l : Option LoopSummary} {b : Option Nat}
    {off k s : Nat} {m : TensorMap} (hm : L.tmaps off = some m) (hs : m.strides[k - 1]? = some s) :
    evalInt (cutIterBoxEnv cuts L cid t l iter b box) M₀ (.var (.tmapStride off k)) = some (s : ℤ) := by
  cases l <;> cases b <;>
    simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hm, hs]

private theorem row_lt_of_tmap_guard {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rowTerm : SymTerm} {off row dim1 : Nat}
    (hrow : evalInt env M₀ rowTerm = some (row : ℤ))
    (hdim : evalInt env M₀ (.var (.tmapDim off 1)) = some (dim1 : ℤ))
    (hgd : HoldsIn env M₀ (.app2 (.pbin .and)
      (.app2 (.setp .ge ⟨.s, .w32⟩) rowTerm (.const 0))
      (.app2 (.setp .lt ⟨.u, .w32⟩) rowTerm (.var (.tmapDim off 1))))) :
    row < dim1 := by
  have hlt := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2
  rw [holdsIn_iff_evalInt (evalInt_setp_u (c := .lt) (w := .w32) hrow hdim)] at hlt
  simp only [Cmp.eval, decide_eq_true_eq] at hlt
  split_ifs at hlt with h
  · omega
  · omega

private theorem lse_addr_mod_eq (p64 row h s88 b s96 : ℤ) :
    (p64 + (row + h * s88 + b * s96) * 4) % 2 ^ 64 =
    (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4) % 2 ^ 64 := by
  have h1 : signedBits .w64 s88 % 2 ^ 64 = s88 % 2 ^ 64 := by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 s88
  have h2 : signedBits .w64 s96 % 2 ^ 64 = s96 % 2 ^ 64 := by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 s96
  have hsub : (2 ^ 64 : ℤ) ∣
      ((p64 + (row + h * s88 + b * s96) * 4) -
       (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4)) := by
    have hd1 : (2 ^ 64 : ℤ) ∣ s88 - signedBits .w64 s88 :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self]; simp)
    have hd2 : (2 ^ 64 : ℤ) ∣ s96 - signedBits .w64 s96 :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self]; simp)
    obtain ⟨k1, hk1⟩ := hd1
    obtain ⟨k2, hk2⟩ := hd2
    refine ⟨(h * k1 + b * k2) * 4, ?_⟩
    calc (p64 + (row + h * s88 + b * s96) * 4) -
          (p64 + (row * 1 + h * signedBits .w64 s88 + b * signedBits .w64 s96) * 4)
        = (h * (s88 - signedBits .w64 s88) + b * (s96 - signedBits .w64 s96)) * 4 := by ring
      _ = 2 ^ 64 * ((h * k1 + b * k2) * 4) := by rw [hk1, hk2]; ring
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)

private theorem lse_write_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t : Nat}
    (hg : InGrid L summary.ntid cid t)
    {row : Nat} {rowTerm addrTerm : SymTerm}
    (hrow_lt : row < LqOf L)
    (hrow_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ rowTerm = some (row : ℤ))
    (haddr_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ addrTerm =
      some ((paramInt L 64 .w64 + ((row : ℤ) + (cid.y : ℤ) * paramInt L 88 .w64 + (cid.z : ℤ) * paramInt L 96 .w64) * 4) % 2 ^ 64))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [.var (.sreg .ctaidZ), .const 0, .var (.sreg .ctaidY), rowTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addrTerm = some start ∧ 0 < 1 ∧ (widthOfBytes 4).isSome ∧
        (∀ (k : ℕ), k < 1 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0)) := by
  intro env
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), 0, (cid.y : ℤ), (row : ℤ)], ?_, _, haddr_e, by decide, by decide, ?_⟩
  · have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := rfl
    have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := rfl
    have hrow_e' : evalInt env M₀ rowTerm = some (row : ℤ) := hrow_e
    simp [ViewElem.indicesAt, hcz_e, hcy_e, hrow_e', evalInt_const]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by rw [F.hG]; omega⟩, ?_, trivial⟩
      refine ⟨by omega, ?_⟩
      rw [F.hseq_q]; omega
    · intro e he
      rcases e with ⟨eb, es, eh, ei, ⟨⟩⟩
      change [((eb : ℕ) : ℤ), ((es : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ei : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨heb, _, heh, hei⟩ := he
      have heb_eq : (eb : ℕ) = cid.z := by omega
      have heh_eq : (eh : ℕ) = cid.y := by omega
      have hei_eq : (ei : ℕ) = row := by omega
      refine ⟨paramInt L 64 .w64 + ((row : ℤ) * 1 + (cid.y : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4, .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
          Spec.TensorLayout.of, Spec.Shape.at,
          h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
          h_mLSE_st0_val, h_mLSE_st1_val, h_mLSE_st2_val,
          F.hint_64, F.hint_88, F.hint_96, heb_eq, heh_eq, hei_eq]
      · exact lse_addr_mod_eq _ _ _ _ _ _

private theorem o_write_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t box : Nat}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 8192)
    {col : Nat} {colTerm colBytesTerm : SymTerm}
    (hcol_lt : col < 128)
    (hrow_lt : cid.x * 128 + box / 64 < LqOf L)
    (hcol_e : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ colTerm = some (col : ℤ))
    (hcolb_e : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ colBytesTerm = some ((col : ℤ) * 2))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let addr := SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 512)) colBytesTerm) t127) t129) t131
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[0]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [t130, .const 0, t126, t128, colTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧ (widthOfBytes 2).isSome ∧
        (∀ (k : ℕ), k < 1 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0)) := by
  intro env addr
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  obtain ⟨mo, s0, s1, s2, hmo, _, _, hmo_base, hmo_str, hs0_lt, hs1_lt, hs2_lt⟩ := F.tmO
  obtain ⟨_, _, _, ht114, _, _, _, _, _, _, ht126, ht128, ht130, _, _, _, _, _, _, _, _, _, _⟩ :=
    eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
      (by omega) (by omega) (by omega) hbox
  set row : ℕ := cid.x * 128 + box / 64
  have haddr : evalInt env M₀ addr =
      some (((mo.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2) % 2 ^ 64) :=
    eval_tmap4_addr (evalInt_tmapBase_env hmo)
      (evalInt_tmapStride_env hmo (by rw [hmo_str]; rfl))
      (evalInt_tmapStride_env hmo (by rw [hmo_str]; rfl))
      (evalInt_tmapStride_env hmo (by rw [hmo_str]; rfl))
      hs0_lt hs1_lt hs2_lt hcolb_e ht114 (by omega) ht128 ht130
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), 0, (row : ℤ), (cid.y : ℤ), (col : ℤ)], ?_, _, haddr, by decide, by decide, ?_⟩
  · have hcol_e' : evalInt env M₀ colTerm = some (col : ℤ) := hcol_e
    simp [ViewElem.indicesAt, ht130, ht126, ht128, hcol_e', evalInt_const]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by rw [F.hseq_q]; omega⟩,
        ⟨by omega, by rw [F.hG]; omega⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, es, ei, eh, ee, ⟨⟩⟩
      change [((eb : ℕ) : ℤ), ((es : ℕ) : ℤ), ((ei : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ee : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨heb, _, hei, heh, hee⟩ := he
      have heb_eq : (eb : ℕ) = cid.z := by omega
      have hei_eq : (ei : ℕ) = row := by omega
      have heh_eq : (eh : ℕ) = cid.y := by omega
      have hee_eq : (ee : ℕ) = col := by omega
      refine ⟨(mo.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) * 1 + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2,
        .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
          Spec.TensorLayout.of, Spec.Shape.at,
          h_mO_st0_str, h_mO_st1_str, h_mO_st2_str, h_mO_st3_str,
          h_mO_st0_val, h_mO_st1_val, h_mO_st2_val, h_mO_st3_val,
          hmo, hmo_str, heb_eq, hei_eq, heh_eq, hee_eq]
      · congr 1; ring

private theorem writes_land_no_pad {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
      LoopSummary.TripsCounted w.loop (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
        ∀ box, InBox w.boxElems box →
          HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
          ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
            ∃ view, layout.outputs[w.elem.view]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx ∧
            ∃ start, evalInt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.addr = some start ∧
              0 < w.span ∧ (widthOfBytes w.bytes).isSome ∧
              (∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) := by
  have F := extract_pre_facts hL hT hSp hpre
  intro w hw cid t hg
  have hntid := summary_ntid
  have ht_lt : t < 384 := by have := hg.2.2.2; omega
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Write 0: mLSE even, t21
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h11, h21⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨ht21, _, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht21] at h21
    have ht128 : 128 ≤ t := by split_ifs at h21 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 1: mLSE odd, t21
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h36, h21⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨ht21, _, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht21] at h21
    have ht128 : 128 ≤ t := by split_ifs at h21 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 2: mLSE even, t43 && t45
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h43, h45⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h11⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h43
    obtain ⟨_, ht45, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht45] at h45
    have ht128 : 128 ≤ t := by split_ifs at h45 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 3: mLSE odd, t52 && t45
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h52, h45⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h36⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h52
    obtain ⟨_, ht45, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht45] at h45
    have ht128 : 128 ≤ t := by split_ifs at h45 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 4: mLSE even, t59
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h11, h59⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, _, ht59, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht59] at h59
    have ht128 : 128 ≤ t := by split_ifs at h59 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 5: mLSE odd, t59
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h36, h59⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, _, ht59, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht59] at h59
    have ht128 : 128 ≤ t := by split_ifs at h59 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 6: mLSE even, t43 && t74
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h43, h74⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h11⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h43
    obtain ⟨_, _, _, ht74, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht74] at h74
    have ht128 : 128 ≤ t := by split_ifs at h74 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 7: mLSE odd, t52 && t74
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h52, h74⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h36⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h52
    obtain ⟨_, _, _, ht74, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht74] at h74
    have ht128 : 128 ≤ t := by split_ifs at h74 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 8: mLSE even, t88
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h11, h88⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, _, _, _, ht88, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht88] at h88
    have ht128 : 128 ≤ t := by split_ifs at h88 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 9: mLSE odd, t88
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h36, h88⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, _, _, _, ht88, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht88] at h88
    have ht128 : 128 ≤ t := by split_ifs at h88 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 10: mLSE even, t43 && t99
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h43, h99⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h11⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h43
    obtain ⟨_, _, _, _, _, ht99⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht99] at h99
    have ht128 : 128 ≤ t := by split_ifs at h99 <;> omega
    obtain ⟨ht11, _, _, ht30, _, ht22, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht11] at h11
    have hrow_lt : cid.x * 128 + lseRow t < LqOf L := by split_ifs at h11 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht30 ht22 hlay
  -- Write 11: mLSE odd, t52 && t99
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨h52, h99⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd
    obtain ⟨_, h36⟩ := holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h52
    obtain ⟨_, _, _, _, _, ht99⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl ht_lt
    rw [holdsIn_iff_evalInt ht99] at h99
    have ht128 : 128 ≤ t := by split_ifs at h99 <;> omega
    obtain ⟨_, ht36, _, _, ht38, _, ht37⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F hg ht128
    rw [holdsIn_iff_evalInt ht36] at h36
    have hrow_lt : cid.x * 128 + lseRow t + 8 < LqOf L := by split_ifs at h36 <;> omega
    exact lse_write_lands_common F hg hrow_lt ht38 ht37 hlay
  -- Write 12: mO cols 0..63, guard t123
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    obtain ⟨mo, _, _, _, hmo, _, hmo_dims, _, _, _, _, _⟩ := F.tmO
    obtain ⟨_, _, _, ht114, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      eval_box_coords (env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box) (M₀ := M₀)
        (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h115 : HoldsIn _ M₀ t115 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht114 (evalInt_tmapDim_env hmo (by rw [hmo_dims]; rfl)) h115
    exact o_write_lands_common F hg hbox (by omega) hrow_lt ht124 ht125 hlay
  -- Write 13: mO cols 64..127, guard t147
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    obtain ⟨mo, _, _, _, hmo, _, hmo_dims, _, _, _, _, _⟩ := F.tmO
    obtain ⟨_, _, _, ht114, _, _, _, _, _, _, _, _, _, _, _, ht148, ht149, _, _, _, _, _, _⟩ :=
      eval_box_coords (env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box) (M₀ := M₀)
        (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h115 : HoldsIn _ M₀ t115 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht114 (evalInt_tmapDim_env hmo (by rw [hmo_dims]; rfl)) h115
    exact o_write_lands_common F hg hbox (by omega) hrow_lt ht148 ht149 hlay
  -- Write 14: mO cols 0..63, guard t45 && t123
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    have h123 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2
    obtain ⟨mo, _, _, _, hmo, _, hmo_dims, _, _, _, _, _⟩ := F.tmO
    obtain ⟨_, _, _, ht114, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      eval_box_coords (env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box) (M₀ := M₀)
        (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h115 : HoldsIn _ M₀ t115 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h123).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht114 (evalInt_tmapDim_env hmo (by rw [hmo_dims]; rfl)) h115
    exact o_write_lands_common F hg hbox (by omega) hrow_lt ht124 ht125 hlay
  -- Write 15: mO cols 64..127, guard t45 && t147
  · refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    have h147 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2
    obtain ⟨mo, _, _, _, hmo, _, hmo_dims, _, _, _, _, _⟩ := F.tmO
    obtain ⟨_, _, _, ht114, _, _, _, _, _, _, _, _, _, _, _, ht148, ht149, _, _, _, _, _, _⟩ :=
      eval_box_coords (env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box) (M₀ := M₀)
        (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h115 : HoldsIn _ M₀ t115 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp h147).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht114 (evalInt_tmapDim_env hmo (by rw [hmo_dims]; rfl)) h115
    exact o_write_lands_common F hg hbox (by omega) hrow_lt ht148 ht149 hlay

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ w hw cid t hg
  obtain ⟨htrips, hland⟩ := writes_land_no_pad hL hT hSp hpre w hw cid t hg
  refine ⟨htrips, fun iter hit box hbox hgd layout hlay => ?_⟩
  obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, hrun⟩ := hland iter hit box hbox hgd layout hlay
  exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, Or.inl hrun⟩

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hT _ hSp hpre _ layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  obtain ⟨_, hland⟩ := writes_land_no_pad hL hT hSp hpre w hw cid t hg
  obtain ⟨v, hv, _, _, idx', hidx', _, _, hspos, _, hrun⟩ := hland iter hit box hbox hgd layout hlay
  rw [ho, Option.some.injEq] at hv; subst hv
  rw [hidx, Option.some.injEq] at hidx'; subst hidx'
  exact ⟨0, hspos, (hrun 0 hspos).1⟩

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ no_padding
  have hlen : summary.writes.length = 16 := by rw [summary_eq]; rfl
  have hinfo : ∀ (n : ℕ) (hn : n < summary.writes.length),
      summary.writes[n].span = 1 ∧
      ((summary.writes[n].elem.view = 1 ∧ summary.writes[n].bytes = 4) ∨
       (summary.writes[n].elem.view = 0 ∧ summary.writes[n].bytes = 2)) := by
    intro n hn
    have hn' : n < 16 := hlen ▸ hn
    interval_cases n <;> (simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
  intro n₁ n₂ h₁ h₂ _
  obtain ⟨hsp1, hvb1⟩ := hinfo n₁ h₁
  obtain ⟨hsp2, hvb2⟩ := hinfo n₂ h₂
  rcases hvb1 with ⟨hv1, hb1⟩ | ⟨hv1, hb1⟩ <;> rcases hvb2 with ⟨hv2, hb2⟩ | ⟨hv2, hb2⟩
  · exact StructuralSummary.boxOneWriterElems_of_span_one _ _ hsp1 hsp2 (by omega)
  · exact StructuralSummary.boxOneWriterElems_of_view_ne _ _ (by omega)
  · exact StructuralSummary.boxOneWriterElems_of_view_ne _ _ (by omega)
  · exact StructuralSummary.boxOneWriterElems_of_span_one _ _ hsp1 hsp2 (by omega)

/-! ## 6. TMA Input Read Events (`read_events_land`) -/

private theorem q_read_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t box : Nat}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 8192)
    {col : Nat} {colIdxTerm colBytesTerm : SymTerm}
    (hcol_lt : col < 128)
    (hrow_lt : cid.x * 128 + box / 64 < LqOf L)
    (hcol_idx : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ colIdxTerm = some (col : ℤ))
    (hcol_b : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 8192) box) M₀ colBytesTerm = some ((col : ℤ) * 2))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    let addr := SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 128)) colBytesTerm) t185) t186) t187
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[0]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [t171, t188, t177, colIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ (j : ℕ), j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  obtain ⟨mq, s0, s1, s2, hmq, _, _, _, hmq_str, hs0_lt, hs1_lt, hs2_lt⟩ := F.tmQ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht128, ht130, _, _, _, _, ht171, _, ht177, _, ht181, ht188⟩ :=
    eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
      (by omega) (by omega) (by omega) hbox
  set row : ℕ := cid.x * 128 + box / 64
  have haddr : evalInt env M₀ addr =
      some (((mq.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2) % 2 ^ 64) :=
    eval_tmap4_addr (evalInt_tmapBase_env hmq)
      (evalInt_tmapStride_env hmq (by rw [hmq_str]; rfl))
      (evalInt_tmapStride_env hmq (by rw [hmq_str]; rfl))
      (evalInt_tmapStride_env hmq (by rw [hmq_str]; rfl))
      hs0_lt hs1_lt hs2_lt hcol_b ht181 (by omega) ht128 ht130
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)], ?_, _, haddr, by decide, ?_⟩
  · have hcol_idx' : evalInt env M₀ colIdxTerm = some (col : ℤ) := hcol_idx
    simp [ViewElem.indicesAt, ht171, ht188, ht177, hcol_idx']
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by rw [F.hseq_q]; omega⟩,
        ⟨by omega, by rw [F.hG]; omega⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, ei, eh, ed, ⟨⟩⟩
      change [((eb : ℕ) : ℤ), ((ei : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨heb, hei, heh, hed⟩ := he
      have heb_eq : (eb : ℕ) = cid.z := by omega
      have hei_eq : (ei : ℕ) = row := by omega
      have heh_eq : (eh : ℕ) = cid.y := by omega
      have hed_eq : (ed : ℕ) = col := by omega
      refine ⟨(mq.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) * 1 + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2,
        .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
          Spec.TensorLayout.of, Spec.Shape.at,
          h_mQ_st0_str, h_mQ_st1_str, h_mQ_st2_str, h_mQ_st3_str,
          h_mQ_st0_val, h_mQ_st1_val, h_mQ_st2_val, h_mQ_st3_val,
          hmq, hmq_str, heb_eq, hei_eq, heh_eq, hed_eq]
      · congr 1; ring

private theorem k_read_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t iter box : Nat} {l : Option LoopSummary}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 8192)
    {row col : Nat} {rowTerm rowIdxTerm colIdxTerm colBytesTerm : SymTerm}
    (hrow_lt : row < LkOf L) (hcol_lt : col < 128)
    (hrow_e : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ rowTerm = some (row : ℤ))
    (hrow_idx : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ rowIdxTerm = some (row : ℤ))
    (hcol_idx : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ colIdxTerm = some (col : ℤ))
    (hcol_b : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ colBytesTerm = some ((col : ℤ) * 2))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t l iter (some 8192) box
    let addr := SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 256)) colBytesTerm)
          (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
            (SymTerm.app1 (.cvt true .w32 false .w64 .w64) rowTerm) t167)) t169) t170
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [t171, rowIdxTerm, t177, colIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ (j : ℕ), j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hLk_le := F.hLk_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  obtain ⟨mk, s0, s1, s2, hmk, _, _, _, hmk_str, hs0_lt, hs1_lt, hs2_lt⟩ := F.tmK
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht128, ht130, _, _, _, _, ht171, _, ht177, _, _, _⟩ :=
    eval_box_coords hcx_e hcy_e hcz_e hbox_e (by omega) (by omega) (by omega) hbox
  have haddr : evalInt env M₀ addr =
      some (((mk.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2) % 2 ^ 64) :=
    eval_tmap4_addr (evalInt_tmapBase_env hmk)
      (evalInt_tmapStride_env hmk (by rw [hmk_str]; rfl))
      (evalInt_tmapStride_env hmk (by rw [hmk_str]; rfl))
      (evalInt_tmapStride_env hmk (by rw [hmk_str]; rfl))
      hs0_lt hs1_lt hs2_lt hcol_b hrow_e (by omega) ht128 ht130
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)], ?_, _, haddr, by decide, ?_⟩
  · have hrow_idx' : evalInt env M₀ rowIdxTerm = some (row : ℤ) := hrow_idx
    have hcol_idx' : evalInt env M₀ colIdxTerm = some (col : ℤ) := hcol_idx
    simp [ViewElem.indicesAt, ht171, hrow_idx', ht177, hcol_idx']
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by rw [F.hseq_k]; omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by rw [F.hD]; omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, ej, eg, ed, ⟨⟩⟩
      change [((eb : ℕ) : ℤ), ((ej : ℕ) : ℤ), ((eg : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨heb, hej, heg, hed⟩ := he
      have heb_eq : (eb : ℕ) = cid.z := by omega
      have hej_eq : (ej : ℕ) = row := by omega
      have heg_eq : (eg : ℕ) = cid.y := by omega
      have hed_eq : (ed : ℕ) = col := by omega
      refine ⟨(mk.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) * 1 + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2,
        .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
          Spec.TensorLayout.of, Spec.Shape.at,
          h_mK_st0_str, h_mK_st1_str, h_mK_st2_str, h_mK_st3_str,
          h_mK_st0_val, h_mK_st1_val, h_mK_st2_val, h_mK_st3_val,
          hmk, hmk_str, heb_eq, hej_eq, heg_eq, hed_eq]
      · congr 1; ring

private theorem v_read_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L sz) {cid : Dim3} {t iter box : Nat} {l : Option LoopSummary}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 8192)
    {row col : Nat} {rowTerm rowIdxTerm colIdxTerm colBytesTerm : SymTerm}
    (hrow_lt : row < LkOf L) (hcol_lt : col < 128)
    (hrow_e : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ rowTerm = some (row : ℤ))
    (hrow_idx : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ rowIdxTerm = some (row : ℤ))
    (hcol_idx : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ colIdxTerm = some (col : ℤ))
    (hcol_b : evalInt (cutIterBoxEnv cuts L cid t l iter (some 8192) box) M₀ colBytesTerm = some ((col : ℤ) * 2))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t l iter (some 8192) box
    let addr := SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 384)) colBytesTerm)
          (SymTerm.app2 (Fn2.ibin .mulLo ⟨.u, .w64⟩)
            (SymTerm.app1 (.cvt true .w32 false .w64 .w64) rowTerm) t206)) t208) t209
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[2]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 2, indices := [t171, rowIdxTerm, t177, colIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ (j : ℕ), j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
  have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hLq_le := F.hLq_le
  have hLk_le := F.hLk_le
  have hB_lt := F.hB_lt
  have hHk_lt := F.hHk_lt
  obtain ⟨mv, s0, s1, s2, hmv, _, _, _, hmv_str, hs0_lt, hs1_lt, hs2_lt⟩ := F.tmV
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_e : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_e : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    cases l <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht128, ht130, _, _, _, _, ht171, _, ht177, _, _, _⟩ :=
    eval_box_coords hcx_e hcy_e hcz_e hbox_e (by omega) (by omega) (by omega) hbox
  have haddr : evalInt env M₀ addr =
      some (((mv.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2) % 2 ^ 64) :=
    eval_tmap4_addr (evalInt_tmapBase_env hmv)
      (evalInt_tmapStride_env hmv (by rw [hmv_str]; rfl))
      (evalInt_tmapStride_env hmv (by rw [hmv_str]; rfl))
      (evalInt_tmapStride_env hmv (by rw [hmv_str]; rfl))
      hs0_lt hs1_lt hs2_lt hcol_b hrow_e (by omega) ht128 ht130
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (row : ℤ), (cid.y : ℤ), (col : ℤ)], ?_, _, haddr, by decide, ?_⟩
  · have hrow_idx' : evalInt env M₀ rowIdxTerm = some (row : ℤ) := hrow_idx
    have hcol_idx' : evalInt env M₀ colIdxTerm = some (col : ℤ) := hcol_idx
    simp [ViewElem.indicesAt, ht171, hrow_idx', ht177, hcol_idx']
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    refine ⟨Or.inr ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.InShape]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by rw [F.hseq_k]; omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by rw [F.hDv]; omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, ej, eg, ee, ⟨⟩⟩
      change [((eb : ℕ) : ℤ), ((ej : ℕ) : ℤ), ((eg : ℕ) : ℤ), ((ee : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨heb, hej, heg, hee⟩ := he
      have heb_eq : (eb : ℕ) = cid.z := by omega
      have hej_eq : (ej : ℕ) = row := by omega
      have heg_eq : (eg : ℕ) = cid.y := by omega
      have hee_eq : (ee : ℕ) = col := by omega
      refine ⟨(mv.base : ℤ) + ((row : ℤ) * (s0 / 2 : ℕ) + (col : ℤ) * 1 + (cid.y : ℤ) * (s1 / 2 : ℕ) + (cid.z : ℤ) * (s2 / 2 : ℕ)) * 2,
        .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Option.isSome_some,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
          Spec.TensorLayout.of, Spec.Shape.at,
          h_mV_st0_str, h_mV_st1_str, h_mV_st2_str, h_mV_st3_str,
          h_mV_st0_val, h_mV_st1_val, h_mV_st2_val, h_mV_st3_val,
          hmv, hmv_str, heb_eq, hej_eq, heg_eq, hee_eq]
      · congr 1; ring

theorem read_events_land : summary.BoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ r hr
  have F := extract_pre_facts hL hT hSp hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hloop0_trips : ∀ cid t, LoopSummary.TripsCounted (some loop0) (cutThreadEnv cuts L cid t) M₀ := by
    intro cid t hentry
    have hp16 : evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    obtain ⟨_, _, _, _, _, _, _, ht189, _, ht197⟩ := eval_k_blocks hp16 F.hLk_pos F.hLk_le
    dsimp only [loop0] at hentry ⊢
    rw [holdsIn_iff_evalInt ht189] at hentry
    exact ht197 (by split_ifs at hentry <;> omega)
  have hloop0_iter : ∀ cid t iter,
      LoopSummary.InIteration (some loop0) (cutThreadEnv cuts L cid t) M₀ iter → iter < nBlock (LkOf L) - 1 := by
    intro cid t iter ⟨n, hn, hlt⟩
    have hp16 : evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    obtain ⟨_, _, _, _, _, _, _, _, ht196, _⟩ := eval_k_blocks hp16 F.hLk_pos F.hLk_le
    dsimp only [loop0] at hn
    rw [ht196, Option.some.injEq] at hn; subst hn; omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Read 0: mK no-loop cols 0..63
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mk, _, _, _, hmk, _, hmk_dims, _, _, _, _, _⟩ := F.tmK
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    obtain ⟨_, _, ht113, _, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, ht172, _, _, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    obtain ⟨ht162, ht176⟩ := eval_k_rows_noloop hp16 F.hLk_pos F.hLk_le ht113 ht172 hbox
    have h163 : HoldsIn env M₀ t163 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht162 (evalInt_tmapDim_env hmk (by rw [hmk_dims]; rfl)) h163
    exact k_read_lands_common F hg hbox hrow_lt (by omega) ht162 ht176 ht124 ht125 hlay
  -- Read 1: mK no-loop cols 64..127
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mk, _, _, _, hmk, _, hmk_dims, _, _, _, _, _⟩ := F.tmK
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    obtain ⟨_, _, ht113, _, _, _, _, _, _, _, _, _, _, _, _, _, ht149, _, ht172, _, ht180, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    obtain ⟨ht162, ht176⟩ := eval_k_rows_noloop hp16 F.hLk_pos F.hLk_le ht113 ht172 hbox
    have h163 : HoldsIn env M₀ t163 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht162 (evalInt_tmapDim_env hmk (by rw [hmk_dims]; rfl)) h163
    exact k_read_lands_common F hg hbox hrow_lt (by omega) ht162 ht176 ht180 ht149 hlay
  -- Read 2: mQ no-loop cols 0..63
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mq, _, _, _, hmq, _, hmq_dims, _, _, _, _, _⟩ := F.tmQ
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    obtain ⟨_, _, _, _, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, _, _, _, ht181, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h182 : HoldsIn env M₀ t182 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht181 (evalInt_tmapDim_env hmq (by rw [hmq_dims]; rfl)) h182
    exact q_read_lands_common F hg hbox (by omega) hrow_lt ht124 ht125 hlay
  -- Read 3: mQ no-loop cols 64..127
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mq, _, _, _, hmq, _, hmq_dims, _, _, _, _, _⟩ := F.tmQ
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht149, _, _, _, ht180, ht181, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h182 : HoldsIn env M₀ t182 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht181 (evalInt_tmapDim_env hmq (by rw [hmq_dims]; rfl)) h182
    exact q_read_lands_common F hg hbox (by omega) hrow_lt ht180 ht149 hlay
  -- Read 4: mK loop0 cols 0..63
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨hloop0_trips cid t, fun iter hit box hbox hgd layout hlay => ?_⟩
    have hiter := hloop0_iter cid t iter hit
    dsimp only [InBox] at hbox
    obtain ⟨mk, _, _, _, hmk, _, hmk_dims, _, _, _, _, _⟩ := F.tmK
    let env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    obtain ⟨_, _, ht113, _, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, ht172, _, _, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box)
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt])
        (by omega) (by omega) (by omega) hbox
    obtain ⟨ht191, ht199, _, _⟩ := eval_k_rows_loop0 hp16 F.hLk_pos F.hLk_le ht113 ht172 hiter_e hbox hiter
    have h192 : HoldsIn env M₀ t192 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
        (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht191 (evalInt_tmapDim_env hmk (by rw [hmk_dims]; rfl)) h192
    exact k_read_lands_common F hg hbox hrow_lt (by omega) ht191 ht199 ht124 ht125 hlay
  -- Read 5: mK loop0 cols 64..127
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨hloop0_trips cid t, fun iter hit box hbox hgd layout hlay => ?_⟩
    have hiter := hloop0_iter cid t iter hit
    dsimp only [InBox] at hbox
    obtain ⟨mk, _, _, _, hmk, _, hmk_dims, _, _, _, _, _⟩ := F.tmK
    let env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    obtain ⟨_, _, ht113, _, _, _, _, _, _, _, _, _, _, _, _, _, ht149, _, ht172, _, ht180, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box)
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt])
        (by omega) (by omega) (by omega) hbox
    obtain ⟨ht191, ht199, _, _⟩ := eval_k_rows_loop0 hp16 F.hLk_pos F.hLk_le ht113 ht172 hiter_e hbox hiter
    have h192 : HoldsIn env M₀ t192 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
        (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht191 (evalInt_tmapDim_env hmk (by rw [hmk_dims]; rfl)) h192
    exact k_read_lands_common F hg hbox hrow_lt (by omega) ht191 ht199 ht180 ht149 hlay
  -- Read 6: mV loop0 cols 0..63
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨hloop0_trips cid t, fun iter hit box hbox hgd layout hlay => ?_⟩
    have hiter := hloop0_iter cid t iter hit
    dsimp only [InBox] at hbox
    obtain ⟨mv, _, _, _, hmv, _, hmv_dims, _, _, _, _, _⟩ := F.tmV
    let env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    obtain ⟨_, _, ht113, _, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, ht172, _, _, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box)
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt])
        (by omega) (by omega) (by omega) hbox
    obtain ⟨_, _, ht201, ht210⟩ := eval_k_rows_loop0 hp16 F.hLk_pos F.hLk_le ht113 ht172 hiter_e hbox hiter
    have h202 : HoldsIn env M₀ t202 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
        (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht201 (evalInt_tmapDim_env hmv (by rw [hmv_dims]; rfl)) h202
    exact v_read_lands_common F hg hbox hrow_lt (by omega) ht201 ht210 ht124 ht125 hlay
  -- Read 7: mV loop0 cols 64..127
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨hloop0_trips cid t, fun iter hit box hbox hgd layout hlay => ?_⟩
    have hiter := hloop0_iter cid t iter hit
    dsimp only [InBox] at hbox
    obtain ⟨mv, _, _, _, hmv, _, hmv_dims, _, _, _, _, _⟩ := F.tmV
    let env := cutIterBoxEnv cuts L cid t (some loop0) iter (some 8192) box
    have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (LkOf L : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    obtain ⟨_, _, ht113, _, _, _, _, _, _, _, _, _, _, _, _, _, ht149, _, ht172, _, ht180, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box)
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (by simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt])
        (by omega) (by omega) (by omega) hbox
    obtain ⟨_, _, ht201, ht210⟩ := eval_k_rows_loop0 hp16 F.hLk_pos F.hLk_le ht113 ht172 hiter_e hbox hiter
    have h202 : HoldsIn env M₀ t202 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
        (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).2).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht201 (evalInt_tmapDim_env hmv (by rw [hmv_dims]; rfl)) h202
    exact v_read_lands_common F hg hbox hrow_lt (by omega) ht201 ht210 ht180 ht149 hlay
  -- Read 8: mV no-loop cols 0..63
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mv, _, _, _, hmv, _, hmv_dims, _, _, _, _, _⟩ := F.tmV
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    obtain ⟨_, _, ht113, _, _, _, _, _, ht124, ht125, _, _, _, _, _, _, _, _, ht172, _, _, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h213 : HoldsIn env M₀ t213 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht113 (evalInt_tmapDim_env hmv (by rw [hmv_dims]; rfl)) h213
    exact v_read_lands_common F hg hbox hrow_lt (by omega) ht113 ht172 ht124 ht125 hlay
  -- Read 9: mV no-loop cols 64..127
  · intro cid t hg
    have hcx_lt : cid.x < (LqOf L + 127) / 128 := F.hgx ▸ hg.1
    have hcy_lt : cid.y < sz.Hk := F.hgy ▸ hg.2.1
    have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
    have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; dsimp only [InBox] at hbox
    obtain ⟨mv, _, _, _, hmv, _, hmv_dims, _, _, _, _, _⟩ := F.tmV
    let env := cutIterBoxEnv cuts L cid t none 0 (some 8192) box
    obtain ⟨_, _, ht113, _, _, _, _, _, _, _, _, _, _, _, _, _, ht149, _, ht172, _, ht180, _, _⟩ :=
      eval_box_coords (env := env) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl (by omega) (by omega) (by omega) hbox
    have h213 : HoldsIn env M₀ t213 := (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp
      (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp (holdsIn_pbin_and_iff_any (𝕜 := 𝕜).mp hgd).1).1).2
    have hrow_lt := row_lt_of_tmap_guard ht113 (evalInt_tmapDim_env hmv (by rw [hmv_dims]; rfl)) h213
    exact v_read_lands_common F hg hbox hrow_lt (by omega) ht113 ht172 ht180 ht149 hlay

/-! ## 7. Output Element Coverage (`elements_written`) & Full Bundle (`all_structural`) -/

private theorem holdsIn_tmap_coord {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {term : SymTerm} {off k v d : Nat}
    (hv : evalInt env M₀ term = some (v : ℤ))
    (hd : evalInt env M₀ (.var (.tmapDim off k)) = some (d : ℤ))
    (hge : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) term (.const 0)) = some 1)
    (hlt : v < d) :
    HoldsIn env M₀ (.app2 (.pbin .and)
      (.app2 (.setp .ge ⟨.s, .w32⟩) term (.const 0))
      (.app2 (.setp .lt ⟨.u, .w32⟩) term (.var (.tmapDim off k)))) := by
  refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt hge).mpr rfl) ?_
  rw [holdsIn_iff_evalInt (evalInt_setp_u (c := .lt) (w := .w32) hv hd)]
  simp only [Cmp.eval, decide_eq_true_eq]
  split_ifs with h
  · rfl
  · omega

private theorem boxWriterAt_no_box {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {w : WriteEventSummary} {tx ty tz tt : SymTerm} {cx cy cz th : ℕ}
    (hloop : w.loop = none) (hbox : w.boxElems = none)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = some ty)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (ht : w.writerThread = tt)
    (ex : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tx = some (cx : ℤ))
    (ey : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ ty = some (cy : ℤ))
    (ez : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tz = some (cz : ℤ))
    (et : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tt = some (th : ℤ)) :
    w.boxWriterAt L M₀ cuts idx = some (⟨cx, cy, cz⟩, th, 0, 0) := by
  simp [WriteEventSummary.boxWriterAt, hloop, hbox, hcx, hcy, hcz, ht, ex, ey, ez, et]

private theorem boxWriterAt_with_box {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {w : WriteEventSummary} {n : ℕ} {tx ty tz tt tb : SymTerm} {cx cy cz th bx : ℕ}
    (hloop : w.loop = none) (hbox : w.boxElems = some n)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = some ty)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (hb : w.writerInst.lookup .boxElem = some tb)
    (ht : w.writerThread = tt)
    (ex : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tx = some (cx : ℤ))
    (ey : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ ty = some (cy : ℤ))
    (ez : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tz = some (cz : ℤ))
    (eb : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tb = some (bx : ℤ))
    (et : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ tt = some (th : ℤ)) :
    w.boxWriterAt L M₀ cuts idx = some (⟨cx, cy, cz⟩, th, 0, bx) := by
  simp [WriteEventSummary.boxWriterAt, hloop, hbox, hcx, hcy, hcz, hb, ht, ex, ey, ez, eb, et]

theorem elements_written_0 : summary.BoxElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview; injection hview with hv_eq; subst hv_eq
  have htoInts_ex : ∃ eb : Fin sz.B, ∃ es : Fin 1, ∃ ei : Fin (sz.seqlen_q eb),
      ∃ eh : Fin (sz.Hk * sz.G), ∃ ee : Fin sz.Dv,
      idx.toInts = [(eb.val : ℤ), 0, (ei.val : ℤ), (eh.val : ℤ), (ee.val : ℤ)] := by
    rcases idx with ⟨eb, es, ei, eh, ee, ⟨⟩⟩
    have hes0 : es.val = 0 := by omega
    refine ⟨eb, es, ei, eh, ee, ?_⟩
    change [(eb.val : ℤ), (es.val : ℤ), (ei.val : ℤ), (eh.val : ℤ), (ee.val : ℤ)] = _
    rw [hes0]; rfl
  obtain ⟨eb, es, ei, eh, ee, htoInts⟩ := htoInts_ex
  have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
  have heb_lt : eb.val < sz.B := eb.isLt
  have hei_lt : ei.val < LqOf L := F.hseq_q eb ▸ ei.isLt
  have heh_lt : eh.val < sz.Hk := by
    have h1 : eh.val < sz.Hk * sz.G := eh.isLt
    have h2 : sz.Hk * sz.G = sz.Hk := by rw [F.hG, mul_one]
    omega
  have hee_lt : ee.val < 128 := F.hDv ▸ ee.isLt
  let wenv := withCutVal cuts (atIndices (launchEnv L) idx.toInts)
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (eb.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (ei.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (eh.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ho4 : evalInt wenv M₀ (.var (.outIndex 4)) = some (ee.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ht133 : evalInt wenv M₀ t133 = some (eb.val : ℤ) := by
    dsimp only [t133]
    have hc := evalInt_cvt_u32_u64 ho0 (by omega) (by omega)
    rw [evalInt_div_u64 hc (by omega) (by omega) (by decide)]; apply congrArg some; omega
  have ht134 : evalInt wenv M₀ t134 = some (ei.val : ℤ) :=
    evalInt_cvt_u32_u64 ho2 (by omega) (by omega)
  have ht135 : evalInt wenv M₀ t135 = some ((ei.val / 128 : ℕ) : ℤ) := by
    dsimp only [t135]; rw [evalInt_div_u64 ht134 (by omega) (by omega) (by decide)]; norm_cast
  have ht136 : evalInt wenv M₀ t136 = some (eh.val : ℤ) := by
    dsimp only [t136]
    have hc := evalInt_cvt_u32_u64 ho3 (by omega) (by omega)
    rw [evalInt_div_u64 hc (by omega) (by omega) (by decide)]; apply congrArg some; omega
  have ht137 : evalInt wenv M₀ t137 = some (ee.val : ℤ) :=
    evalInt_cvt_u32_u64 ho4 (by omega) (by omega)
  have ht138 : evalInt wenv M₀ t138 = some ((ei.val % 128 : ℕ) : ℤ) := by
    dsimp only [t138]; rw [evalInt_rem_u64 ht134 (by omega) (by decide) (by decide)]; norm_cast
  have ht139 : evalInt wenv M₀ t139 = some (((ei.val % 128) * 64 : ℕ) : ℤ) := by
    dsimp only [t139]
    have hs : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) t138 (.const 0)) = some ((ei.val % 128 : ℕ) : ℤ) := by
      rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht138]; apply congrArg some; omega
    have ha : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t138 (.const 0)) (.const 127)) = some ((ei.val % 128 : ℕ) : ℤ) := by
      rw [evalInt_and64_u_const hs (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (127 : ℤ).toNat = 2 ^ 7 - 1 by decide, nat_and_pow2_sub_one]
      apply congrArg some; omega
    rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl64 (by decide) ha]; apply congrArg some; push_cast; omega
  obtain ⟨mo, _, _, _, hmo, _, hmo_dims, _, _, _, _, _⟩ := F.tmO
  let cid : Dim3 := ⟨ei.val / 128, eh.val, eb.val⟩
  have hgrid : InGrid L summary.ntid cid 128 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [F.hgx]; dsimp [cid]; omega
    · rw [F.hgy]; exact heh_lt
    · rw [F.hgz]; exact heb_lt
    · rw [summary_ntid]; decide
  by_cases hee64 : ee.val < 64
  · -- Write 12 (cols 0..63)
    let box : ℕ := (ei.val % 128) * 64 + ee.val
    have hbox_lt : box < 8192 := by dsimp [box]; omega
    have ht140 : evalInt wenv M₀ t140 = some (box : ℤ) := by
      dsimp only [t140]
      have hs : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) t137 (.const 0)) = some (ee.val : ℤ) := by
        rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht137]; apply congrArg some; omega
      have ha : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t137 (.const 0)) (.const 63)) = some (ee.val : ℤ) := by
        rw [evalInt_and64_u_const hs (by omega) (by omega) (by omega) (by omega)]
        simp only [Int.toNat_natCast, show (63 : ℤ).toNat = 2 ^ 6 - 1 by decide, nat_and_pow2_sub_one]
        apply congrArg some; omega
      have hsh := evalInt_shl64 (bas := .u) (k := 0) (by decide) ha
      rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show ((ee.val : ℤ) * 2 ^ 0) % 2 ^ 64 = (ee.val : ℤ) by omega] at hsh
      have ho1 := evalInt_or64_u (evalInt_const wenv M₀ 0) hsh (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1
      have ho2 := evalInt_or64_u ho1 ht139 (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_natCast] at ho2
      rw [Nat.or_comm, or_eq_add_of_dvd 6 ⟨ei.val % 128, by ring⟩ (by omega)] at ho2
      have ho3 := evalInt_or64_u ho2 (evalInt_const wenv M₀ 0) (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3
      exact ho3
    refine ⟨summary.writes[12]'(by rw [summary_eq]; decide), List.getElem_mem _,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero],
      cid, 128, 0, box, ?_, hgrid,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, InBox]; exact hbox_lt,
      ?_, by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, runPos]; simp, ?_⟩
    · exact boxWriterAt_with_box (n := 8192)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        ht135 ht136 ht133 ht140 (evalInt_const wenv M₀ 128)
    · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
      let benv := cutIterBoxEnv cuts L cid 128 none 0 (some 8192) box
      obtain ⟨ht110, ht111, _, ht114, ht117, ht118, ht120, ht121, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        eval_box_coords (env := benv) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
          (by dsimp [cid]; omega) (by dsimp [cid]; omega) (by dsimp [cid]; omega) hbox_lt
      have hc0 := holdsIn_tmap_coord ht110 (evalInt_tmapDim_env (k := 0) hmo (by rw [hmo_dims]; rfl)) ht111 (by omega)
      have hge1 : evalInt benv M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t114 (.const 0)) = some 1 := by
        rw [evalInt_setp_s (c := .ge) (w := .w32) ht114 (evalInt_const _ _ 0)]
        simp only [toSigned_w32_of_lt (by dsimp [cid, box]; omega : ((cid.x * 128 + box / 64 : ℕ) : ℤ) < 2147483648),
          toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
          Int.natCast_nonneg, ↓reduceIte]
      have hc1 := holdsIn_tmap_coord ht114 (evalInt_tmapDim_env (k := 1) hmo (by rw [hmo_dims]; rfl)) hge1 (by dsimp [cid, box]; omega)
      have hc2 := holdsIn_tmap_coord ht117 (evalInt_tmapDim_env (k := 2) hmo (by rw [hmo_dims]; rfl)) ht118 (by dsimp [cid]; omega)
      have hc3 := holdsIn_tmap_coord ht120 (evalInt_tmapDim_env (k := 3) hmo (by rw [hmo_dims]; rfl)) ht121 (by dsimp [cid]; omega)
      exact holdsIn_pbin_and_intro (holdsIn_pbin_and_intro (holdsIn_pbin_and_intro hc0 hc1) hc2) hc3
    · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, runPos]
      obtain ⟨_, _, _, _, _, _, _, _, ht124, _, ht126, ht128, ht130, _, _, _, _, _, _, _, _, _, _⟩ :=
        eval_box_coords (env := cutIterBoxEnv cuts L cid 128 none 0 (some 8192) box) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
          (by dsimp [cid]; omega) (by dsimp [cid]; omega) (by dsimp [cid]; omega) hbox_lt
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
        ht130, ht126, ht128, ht124, evalInt_const, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Option.map_some, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero, htoInts,
        Option.some.injEq, List.cons.injEq, cid, box, true_and, and_true]
      exact ⟨by omega, by omega⟩
  · -- Write 13 (cols 64..127)
    let box : ℕ := (ei.val % 128) * 64 + (ee.val - 64)
    have hbox_lt : box < 8192 := by dsimp [box]; omega
    have ht151 : evalInt wenv M₀ t151 = some ((ee.val - 64 : ℕ) : ℤ) := by
      dsimp only [t151]; rw [evalInt_sub64 ht137 (evalInt_const _ _ 64)]; apply congrArg some; omega
    have ht152 : evalInt wenv M₀ t152 = some (box : ℤ) := by
      dsimp only [t152]
      have hs : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) t151 (.const 0)) = some ((ee.val - 64 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht151]; apply congrArg some; omega
      have ha : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t151 (.const 0)) (.const 63)) = some ((ee.val - 64 : ℕ) : ℤ) := by
        rw [evalInt_and64_u_const hs (by omega) (by omega) (by omega) (by omega)]
        simp only [Int.toNat_natCast, show (63 : ℤ).toNat = 2 ^ 6 - 1 by decide, nat_and_pow2_sub_one]
        apply congrArg some; omega
      have hsh := evalInt_shl64 (bas := .u) (k := 0) (by decide) ha
      rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show (((ee.val - 64 : ℕ) : ℤ) * 2 ^ 0) % 2 ^ 64 = ((ee.val - 64 : ℕ) : ℤ) by omega] at hsh
      have ho1 := evalInt_or64_u (evalInt_const wenv M₀ 0) hsh (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1
      have ho2 := evalInt_or64_u ho1 ht139 (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_natCast] at ho2
      rw [Nat.or_comm, or_eq_add_of_dvd 6 ⟨ei.val % 128, by ring⟩ (by omega)] at ho2
      have ho3 := evalInt_or64_u ho2 (evalInt_const wenv M₀ 0) (by omega) (by omega) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3
      exact ho3
    refine ⟨summary.writes[13]'(by rw [summary_eq]; decide), List.getElem_mem _,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero],
      cid, 128, 0, box, ?_, hgrid,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl,
      by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, InBox]; exact hbox_lt,
      ?_, by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, runPos]; simp, ?_⟩
    · exact boxWriterAt_with_box (n := 8192)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
        (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        ht135 ht136 ht133 ht152 (evalInt_const wenv M₀ 128)
    · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
      let benv := cutIterBoxEnv cuts L cid 128 none 0 (some 8192) box
      obtain ⟨_, _, _, ht114, ht117, ht118, ht120, ht121, _, _, _, _, _, ht145, ht146, _, _, _, _, _, _, _, _⟩ :=
        eval_box_coords (env := benv) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
          (by dsimp [cid]; omega) (by dsimp [cid]; omega) (by dsimp [cid]; omega) hbox_lt
      have hc0 := holdsIn_tmap_coord ht145 (evalInt_tmapDim_env (k := 0) hmo (by rw [hmo_dims]; rfl)) ht146 (by omega)
      have hge1 : evalInt benv M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t114 (.const 0)) = some 1 := by
        rw [evalInt_setp_s (c := .ge) (w := .w32) ht114 (evalInt_const _ _ 0)]
        simp only [toSigned_w32_of_lt (by dsimp [cid, box]; omega : ((cid.x * 128 + box / 64 : ℕ) : ℤ) < 2147483648),
          toSigned_w32_of_lt (by omega : (0 : ℤ) < 2147483648), Cmp.eval, decide_eq_true_eq,
          Int.natCast_nonneg, ↓reduceIte]
      have hc1 := holdsIn_tmap_coord ht114 (evalInt_tmapDim_env (k := 1) hmo (by rw [hmo_dims]; rfl)) hge1 (by dsimp [cid, box]; omega)
      have hc2 := holdsIn_tmap_coord ht117 (evalInt_tmapDim_env (k := 2) hmo (by rw [hmo_dims]; rfl)) ht118 (by dsimp [cid]; omega)
      have hc3 := holdsIn_tmap_coord ht120 (evalInt_tmapDim_env (k := 3) hmo (by rw [hmo_dims]; rfl)) ht121 (by dsimp [cid]; omega)
      exact holdsIn_pbin_and_intro (holdsIn_pbin_and_intro (holdsIn_pbin_and_intro hc0 hc1) hc2) hc3
    · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero, runPos]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, ht126, ht128, ht130, _, _, ht148, _, _, _, _, _, _, _⟩ :=
        eval_box_coords (env := cutIterBoxEnv cuts L cid 128 none 0 (some 8192) box) (M₀ := M₀) (cid := cid) (box := box) rfl rfl rfl rfl
          (by dsimp [cid]; omega) (by dsimp [cid]; omega) (by dsimp [cid]; omega) hbox_lt
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
        ht130, ht126, ht128, ht148, evalInt_const, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Option.map_some, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero, htoInts,
        Option.some.injEq, List.cons.injEq, cid, box, true_and, and_true]
      exact ⟨by omega, by omega⟩

private theorem eval_lse_writer_threads {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {remTerm : SymTerm} {r' : Nat} (hr'_lt : r' < 128) (hr'_half : r' % 16 < 8)
    (hrem : evalInt env M₀ remTerm = some ((r' * 4 : ℕ) : ℤ)) :
    let lane := SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) (.const 0)
      (SymTerm.app2 (Fn2.shl ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .and ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.shr ⟨.u, .w64⟩) remTerm (.const 2)) (.const 7)) (.const 2))
    let warp := SymTerm.app2 (Fn2.shl ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .and ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.shr ⟨.u, .w64⟩) remTerm (.const 6)) (.const 3)) (.const 5)
    let w0 := SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) (.const 0) warp
    let wl := SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) lane warp
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
        (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
          (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) lane (.const 0)) (.const 0)) (.const 128)) (.const 0)) =
      some ((128 + (r' % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) w0 (.const 128)) (.const 0)) =
      some ((128 + ((r' / 16) % 4) * 32 : ℕ) : ℤ) ∧
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) wl (.const 128)) (.const 0)) =
      some ((128 + ((r' / 16) % 4) * 32 + (r' % 8) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) w0 (.const 0)) (.const 256)) =
      some ((256 + ((r' / 16) % 4) * 32 : ℕ) : ℤ) ∧
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (Fn2.ibin .or ⟨.u, .w64⟩) wl (.const 0)) (.const 256)) =
      some ((256 + ((r' / 16) % 4) * 32 + (r' % 8) * 4 : ℕ) : ℤ) := by
  intro lane warp w0 wl
  have hlane : evalInt env M₀ lane = some (((r' % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [lane]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) remTerm (.const 2)) = some (r' : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr64_u (by decide) hrem]; apply congrArg some; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remTerm (.const 2)) (.const 7)) = some ((r' % 8 : ℕ) : ℤ) := by
      rw [evalInt_and64_u_const hs (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 2 ^ 3 - 1 by decide, nat_and_pow2_sub_one]; rfl
    have hsh := evalInt_shl64 (bas := .u) (k := 2) (by decide) ha
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, show (((r' % 8 : ℕ) : ℤ) * 2 ^ 2) % 2 ^ 64 = (((r' % 8) * 4 : ℕ) : ℤ) by push_cast; omega] at hsh
    have ho := evalInt_or64_u (evalInt_const env M₀ 0) hsh (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho
    exact ho
  have hwarp : evalInt env M₀ warp = some ((((r' / 16) % 4) * 32 : ℕ) : ℤ) := by
    dsimp only [warp]
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) remTerm (.const 6)) = some ((r' / 16 : ℕ) : ℤ) := by
      rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr64_u (by decide) hrem]; apply congrArg some; omega
    have ha : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remTerm (.const 6)) (.const 3)) = some (((r' / 16) % 4 : ℕ) : ℤ) := by
      rw [evalInt_and64_u_const hs (by omega) (by omega) (by omega) (by omega)]
      simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 2 ^ 2 - 1 by decide, nat_and_pow2_sub_one]; rfl
    rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shl64 (by decide) ha]; apply congrArg some; push_cast; omega
  have hw0 : evalInt env M₀ w0 = some ((((r' / 16) % 4) * 32 : ℕ) : ℤ) := by
    dsimp only [w0]
    have ho := evalInt_or64_u (evalInt_const env M₀ 0) hwarp (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho; exact ho
  have hwl : evalInt env M₀ wl = some ((((r' / 16) % 4) * 32 + (r' % 8) * 4 : ℕ) : ℤ) := by
    dsimp only [wl]
    have ho := evalInt_or64_u hlane hwarp (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast] at ho
    rw [Nat.or_comm, or_eq_add_of_dvd 5 ⟨(r' / 16) % 4, by ring⟩ (by omega)] at ho; exact ho
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := evalInt_or64_u hlane (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h1
    have h2 := evalInt_or64_u h1 (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h2
    have h3 := evalInt_or64_u h2 (evalInt_const env M₀ 128) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (128 : ℤ).toNat = 128 by decide] at h3
    rw [Nat.or_comm, or_eq_add_of_dvd 7 ⟨1, by decide⟩ (by omega)] at h3
    have h4 := evalInt_or64_u h3 (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h4; exact h4
  · have h1 := evalInt_or64_u hw0 (evalInt_const env M₀ 128) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (128 : ℤ).toNat = 128 by decide] at h1
    rw [Nat.or_comm, or_eq_add_of_dvd 7 ⟨1, by decide⟩ (by omega)] at h1
    have h2 := evalInt_or64_u h1 (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h2; exact h2
  · have h1 := evalInt_or64_u hwl (evalInt_const env M₀ 128) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (128 : ℤ).toNat = 128 by decide] at h1
    rw [Nat.or_comm, or_eq_add_of_dvd 7 ⟨1, by decide⟩ (by omega)] at h1
    have h2 := evalInt_or64_u h1 (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h2
    rw [h2]; apply congrArg some; push_cast; omega
  · have h1 := evalInt_or64_u hw0 (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h1
    have h2 := evalInt_or64_u h1 (evalInt_const env M₀ 256) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (256 : ℤ).toNat = 256 by decide] at h2
    rw [Nat.or_comm, or_eq_add_of_dvd 8 ⟨1, by decide⟩ (by omega)] at h2; exact h2
  · have h1 := evalInt_or64_u hwl (evalInt_const env M₀ 0) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at h1
    have h2 := evalInt_or64_u h1 (evalInt_const env M₀ 256) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (256 : ℤ).toNat = 256 by decide] at h2
    rw [Nat.or_comm, or_eq_add_of_dvd 8 ⟨1, by decide⟩ (by omega)] at h2
    rw [h2]; apply congrArg some; push_cast; omega

set_option maxHeartbeats 800000 in
theorem elements_written_1 : summary.BoxElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hT _ hSp hpre _ layout hlay view hview idx
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview; injection hview with hv_eq; subst hv_eq
  have htoInts_ex : ∃ eb : Fin sz.B, ∃ es : Fin 1, ∃ eh : Fin (sz.Hk * sz.G),
      ∃ ei : Fin (sz.seqlen_q eb),
      idx.toInts = [(eb.val : ℤ), 0, (eh.val : ℤ), (ei.val : ℤ)] := by
    rcases idx with ⟨eb, es, eh, ei, ⟨⟩⟩
    have hes0 : es.val = 0 := by omega
    refine ⟨eb, es, eh, ei, ?_⟩
    change [(eb.val : ℤ), (es.val : ℤ), (eh.val : ℤ), (ei.val : ℤ)] = _
    rw [hes0]; rfl
  obtain ⟨eb, es, eh, ei, htoInts⟩ := htoInts_ex
  have hLq_le := F.hLq_le; have hB_lt := F.hB_lt; have hHk_lt := F.hHk_lt
  have heb_lt : eb.val < sz.B := eb.isLt
  have heh_lt : eh.val < sz.Hk := by
    have h1 : eh.val < sz.Hk * sz.G := eh.isLt
    have h2 : sz.Hk * sz.G = sz.Hk := by rw [F.hG, mul_one]
    omega
  have hei_lt : ei.val < LqOf L := F.hseq_q eb ▸ ei.isLt
  let wenv := withCutVal cuts (atIndices (launchEnv L) idx.toInts)
  have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (eb.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (eh.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (ei.val : ℤ) := by
    simp [wenv, evalInt, SymTerm.evalVal, withCutVal, atIndices, htoInts]
  have ht31 : evalInt wenv M₀ t31 = some ((ei.val * 4 : ℕ) : ℤ) := by
    dsimp only [t31]; rw [evalInt_mulLo64 ho3 (evalInt_const _ _ 4)]; apply congrArg some; omega
  have ht32 : evalInt wenv M₀ t32 = some ((ei.val / 128 : ℕ) : ℤ) := by
    dsimp only [t32]; rw [evalInt_div_u64 ht31 (by omega) (by omega) (by decide)]; apply congrArg some; omega
  have ht33 : evalInt wenv M₀ t33 = some (eh.val : ℤ) := by
    dsimp only [t33]
    have hm : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4)) = some ((eh.val * 4 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 ho2 (evalInt_const _ _ 4)]; apply congrArg some; omega
    rw [evalInt_div_u64 hm (by omega) (by omega) (by decide)]; apply congrArg some; omega
  have ht34 : evalInt wenv M₀ t34 = some (eb.val : ℤ) := by
    dsimp only [t34]
    have hm : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) = some ((eb.val * 4 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 ho0 (evalInt_const _ _ 4)]; apply congrArg some; omega
    rw [evalInt_div_u64 hm (by omega) (by omega) (by decide)]; apply congrArg some; omega
  let cid : Dim3 := ⟨ei.val / 128, eh.val, eb.val⟩
  have hgrid_of : ∀ t, t < 384 → InGrid L summary.ntid cid t := fun t ht => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [F.hgx]; dsimp [cid]; omega
    · rw [F.hgy]; exact heh_lt
    · rw [F.hgz]; exact heb_lt
    · rw [summary_ntid]; exact ht
  set r : ℕ := ei.val % 128
  by_cases hhalf : r % 16 < 8
  · -- Even writes (0, 2, 4, 6, 8, 10)
    have ht35 : evalInt wenv M₀ t35 = some ((r * 4 : ℕ) : ℤ) := by
      dsimp only [t35]; rw [evalInt_rem_u64 ht31 (by omega) (by decide) (by decide)]; apply congrArg some; omega
    obtain ⟨ht47', ht62', ht76', ht89', ht100'⟩ := eval_lse_writer_threads (by omega) hhalf ht35
    have ht47 : evalInt wenv M₀ t47 = some ((128 + (r % 8) * 4 : ℕ) : ℤ) := ht47'
    have ht62 : evalInt wenv M₀ t62 = some ((128 + ((r / 16) % 4) * 32 : ℕ) : ℤ) := ht62'
    have ht76 : evalInt wenv M₀ t76 = some ((128 + ((r / 16) % 4) * 32 + (r % 8) * 4 : ℕ) : ℤ) := ht76'
    have ht89 : evalInt wenv M₀ t89 = some ((256 + ((r / 16) % 4) * 32 : ℕ) : ℤ) := ht89'
    have ht100 : evalInt wenv M₀ t100 = some ((256 + ((r / 16) % 4) * 32 + (r % 8) * 4 : ℕ) : ℤ) := ht100'
    have hfinish : ∀ (k : ℕ) (hk : k < 16) (t : ℕ) (ht128 : 128 ≤ t) (ht_lt : t < 384)
        (hrow_eq : lseRow t = r)
        (hwt : (summary.writes[k]'(by rw [summary_eq]; exact hk)).boxWriterAt L M₀ cuts idx.toInts = some (cid, t, 0, 0))
        (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (summary.writes[k]'(by rw [summary_eq]; exact hk)).guard)
        (helem : (summary.writes[k]'(by rw [summary_eq]; exact hk)).elem = { view := 1, indices := [.var (.sreg .ctaidZ), .const 0, .var (.sreg .ctaidY), t30] })
        (hloop : (summary.writes[k]'(by rw [summary_eq]; exact hk)).loop = none)
        (hbox : (summary.writes[k]'(by rw [summary_eq]; exact hk)).boxElems = none)
        (hspan : (summary.writes[k]'(by rw [summary_eq]; exact hk)).span = 1),
        ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid' t' iter box,
          w.boxWriterAt L M₀ cuts idx.toInts = some (cid', t', iter, box) ∧
          InGrid L summary.ntid cid' t' ∧ LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t') M₀ iter ∧
          InBox w.boxElems box ∧ HoldsIn (cutIterBoxEnv cuts L cid' t' w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
      intro k hk t ht128 ht_lt hrow_eq hwt hgd helem hloop hbox hspan
      refine ⟨summary.writes[k]'(by rw [summary_eq]; exact hk), List.getElem_mem _, by rw [helem],
        cid, t, 0, 0, hwt, hgrid_of t ht_lt, by rw [hloop]; rfl, by rw [hbox]; trivial,
        by rw [hloop, hbox]; exact hgd, by rw [hspan]; simp [runPos], ?_⟩
      rw [hloop, hbox, hspan, helem]
      obtain ⟨_, _, _, ht30, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t ht_lt) ht128
      have hcz_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (.var (.sreg .ctaidZ)) = some (eb.val : ℤ) := rfl
      have hcy_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (.var (.sreg .ctaidY)) = some (eh.val : ℤ) := rfl
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
        hcz_e, hcy_e, ht30, evalInt_const, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
        htoInts, Option.some.injEq, List.cons.injEq, true_and, and_true]
      dsimp [cid]; omega
    by_cases hr64 : r < 64
    · by_cases hr16 : r < 16
      · by_cases hr0 : r = 0
        · -- Write 0: t = 128
          refine hfinish 0 (by decide) 128 (by decide) (by decide) (by dsimp [lseRow]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_zero])
              ht32 ht33 ht34 (evalInt_const wenv M₀ 128)
          · simp only [summary_eq, List.getElem_cons_zero]
            obtain ⟨ht11, _, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of 128 (by decide)) (by decide)
            obtain ⟨ht21, _, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid 128 none 0 none 0) (M₀ := M₀) rfl (by decide)
            refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht11).mpr ?_) ((holdsIn_iff_evalInt ht21).mpr (by decide))
            have : lseRow 128 = 0 := rfl
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
        · -- Write 2: t = 128 + (r % 8) * 4
          let t : ℕ := 128 + (r % 8) * 4
          refine hfinish 2 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht32 ht33 ht34 ht47
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨ht11, _, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, ht45, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht11).mpr ?_))
              ((holdsIn_iff_evalInt ht45).mpr ?_)
            · split_ifs; dsimp [t] at *; omega
            · have : lseRow t = r := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
      · by_cases hr8 : r % 8 = 0
        · -- Write 4: t = 128 + ((r / 16) % 4) * 32
          let t : ℕ := 128 + ((r / 16) % 4) * 32
          refine hfinish 4 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht32 ht33 ht34 ht62
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨ht11, _, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, _, ht59, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht11).mpr ?_) ((holdsIn_iff_evalInt ht59).mpr ?_)
            · have : lseRow t = r := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
        · -- Write 6: t = 128 + ((r / 16) % 4) * 32 + (r % 8) * 4
          let t : ℕ := 128 + ((r / 16) % 4) * 32 + (r % 8) * 4
          refine hfinish 6 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht32 ht33 ht34 ht76
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨ht11, _, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, _, _, ht74, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht11).mpr ?_))
              ((holdsIn_iff_evalInt ht74).mpr ?_)
            · split_ifs; dsimp [t] at *; omega
            · have : lseRow t = r := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
    · by_cases hr8 : r % 8 = 0
      · -- Write 8: t = 256 + ((r / 16) % 4) * 32
        let t : ℕ := 256 + ((r / 16) % 4) * 32
        refine hfinish 8 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        · exact boxWriterAt_no_box
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            ht32 ht33 ht34 ht89
        · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
          obtain ⟨ht11, _, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
          obtain ⟨_, _, _, _, ht88, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
          refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht11).mpr ?_) ((holdsIn_iff_evalInt ht88).mpr ?_)
          · have : lseRow t = r := by dsimp [lseRow, t]; omega
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
          · split_ifs; dsimp [t] at *; omega
      · -- Write 10: t = 256 + ((r / 16) % 4) * 32 + (r % 8) * 4
        let t : ℕ := 256 + ((r / 16) % 4) * 32 + (r % 8) * 4
        refine hfinish 10 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        · exact boxWriterAt_no_box
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            ht32 ht33 ht34 ht100
        · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
          obtain ⟨ht11, _, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
          obtain ⟨_, _, _, _, _, ht99⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
          refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht11).mpr ?_))
            ((holdsIn_iff_evalInt ht99).mpr ?_)
          · split_ifs; dsimp [t] at *; omega
          · have : lseRow t = r := by dsimp [lseRow, t]; omega
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
          · split_ifs; dsimp [t] at *; omega
  · -- Odd writes (1, 3, 5, 7, 9, 11)
    set r' : ℕ := r - 8
    have hr'_half : r' % 16 < 8 := by omega
    have hr'_lt : r' < 128 := by omega
    have ht39 : evalInt wenv M₀ t39 = some (((ei.val - 8) * 4 : ℕ) : ℤ) := by
      dsimp only [t39]; rw [evalInt_add64 (evalInt_const _ _ (-32)) ht31]; apply congrArg some; omega
    have ht40 : evalInt wenv M₀ t40 = some ((ei.val / 128 : ℕ) : ℤ) := by
      dsimp only [t40]; rw [evalInt_div_u64 ht39 (by omega) (by omega) (by decide)]; apply congrArg some; omega
    have ht41 : evalInt wenv M₀ t41 = some ((r' * 4 : ℕ) : ℤ) := by
      dsimp only [t41]; rw [evalInt_rem_u64 ht39 (by omega) (by decide) (by decide)]; apply congrArg some; omega
    obtain ⟨ht54', ht69', ht82', ht94', ht105'⟩ := eval_lse_writer_threads hr'_lt hr'_half ht41
    have ht54 : evalInt wenv M₀ t54 = some ((128 + (r' % 8) * 4 : ℕ) : ℤ) := ht54'
    have ht69 : evalInt wenv M₀ t69 = some ((128 + ((r' / 16) % 4) * 32 : ℕ) : ℤ) := ht69'
    have ht82 : evalInt wenv M₀ t82 = some ((128 + ((r' / 16) % 4) * 32 + (r' % 8) * 4 : ℕ) : ℤ) := ht82'
    have ht94 : evalInt wenv M₀ t94 = some ((256 + ((r' / 16) % 4) * 32 : ℕ) : ℤ) := ht94'
    have ht105 : evalInt wenv M₀ t105 = some ((256 + ((r' / 16) % 4) * 32 + (r' % 8) * 4 : ℕ) : ℤ) := ht105'
    have hfinish : ∀ (k : ℕ) (hk : k < 16) (t : ℕ) (ht128 : 128 ≤ t) (ht_lt : t < 384)
        (hrow_eq : lseRow t = r')
        (hwt : (summary.writes[k]'(by rw [summary_eq]; exact hk)).boxWriterAt L M₀ cuts idx.toInts = some (cid, t, 0, 0))
        (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (summary.writes[k]'(by rw [summary_eq]; exact hk)).guard)
        (helem : (summary.writes[k]'(by rw [summary_eq]; exact hk)).elem = { view := 1, indices := [.var (.sreg .ctaidZ), .const 0, .var (.sreg .ctaidY), t38] })
        (hloop : (summary.writes[k]'(by rw [summary_eq]; exact hk)).loop = none)
        (hbox : (summary.writes[k]'(by rw [summary_eq]; exact hk)).boxElems = none)
        (hspan : (summary.writes[k]'(by rw [summary_eq]; exact hk)).span = 1),
        ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid' t' iter box,
          w.boxWriterAt L M₀ cuts idx.toInts = some (cid', t', iter, box) ∧
          InGrid L summary.ntid cid' t' ∧ LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid' t') M₀ iter ∧
          InBox w.boxElems box ∧ HoldsIn (cutIterBoxEnv cuts L cid' t' w.loop iter w.boxElems box) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterBoxEnv cuts L cid' t' w.loop iter w.boxElems box) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
      intro k hk t ht128 ht_lt hrow_eq hwt hgd helem hloop hbox hspan
      refine ⟨summary.writes[k]'(by rw [summary_eq]; exact hk), List.getElem_mem _, by rw [helem],
        cid, t, 0, 0, hwt, hgrid_of t ht_lt, by rw [hloop]; rfl, by rw [hbox]; trivial,
        by rw [hloop, hbox]; exact hgd, by rw [hspan]; simp [runPos], ?_⟩
      rw [hloop, hbox, hspan, helem]
      obtain ⟨_, _, _, _, ht38, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t ht_lt) ht128
      have hcz_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (.var (.sreg .ctaidZ)) = some (eb.val : ℤ) := rfl
      have hcy_e : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ (.var (.sreg .ctaidY)) = some (eh.val : ℤ) := rfl
      simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind,
        hcz_e, hcy_e, ht38, evalInt_const, Option.bind_some, Option.pure_def,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Option.map_some, runPos, Nat.cast_one, Int.emod_one, Int.toNat_zero, bumpLast, add_zero,
        htoInts, Option.some.injEq, List.cons.injEq, true_and, and_true]
      dsimp [cid]; omega
    by_cases hr64 : r' < 64
    · by_cases hr16 : r' < 16
      · by_cases hr0 : r' = 0
        · -- Write 1: t = 128
          refine hfinish 1 (by decide) 128 (by decide) (by decide) (by dsimp [lseRow]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht40 ht33 ht34 (evalInt_const wenv M₀ 128)
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨_, ht36, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of 128 (by decide)) (by decide)
            obtain ⟨ht21, _, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid 128 none 0 none 0) (M₀ := M₀) rfl (by decide)
            refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht36).mpr ?_) ((holdsIn_iff_evalInt ht21).mpr (by decide))
            have : lseRow 128 = 0 := rfl
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
        · -- Write 3: t = 128 + (r' % 8) * 4
          let t : ℕ := 128 + (r' % 8) * 4
          refine hfinish 3 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht40 ht33 ht34 ht54
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨_, ht36, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, ht45, _, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht36).mpr ?_))
              ((holdsIn_iff_evalInt ht45).mpr ?_)
            · split_ifs; dsimp [t] at *; omega
            · have : lseRow t = r' := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
      · by_cases hr8 : r' % 8 = 0
        · -- Write 5: t = 128 + ((r' / 16) % 4) * 32
          let t : ℕ := 128 + ((r' / 16) % 4) * 32
          refine hfinish 5 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht40 ht33 ht34 ht69
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨_, ht36, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, _, ht59, _, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht36).mpr ?_) ((holdsIn_iff_evalInt ht59).mpr ?_)
            · have : lseRow t = r' := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
        · -- Write 7: t = 128 + ((r' / 16) % 4) * 32 + (r' % 8) * 4
          let t : ℕ := 128 + ((r' / 16) % 4) * 32 + (r' % 8) * 4
          refine hfinish 7 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          · exact boxWriterAt_no_box
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
              (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
              ht40 ht33 ht34 ht82
          · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            obtain ⟨_, ht36, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
            obtain ⟨_, _, _, ht74, _, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
            refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht36).mpr ?_))
              ((holdsIn_iff_evalInt ht74).mpr ?_)
            · split_ifs; dsimp [t] at *; omega
            · have : lseRow t = r' := by dsimp [lseRow, t]; omega
              split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
            · split_ifs; dsimp [t] at *; omega
    · by_cases hr8 : r' % 8 = 0
      · -- Write 9: t = 256 + ((r' / 16) % 4) * 32
        let t : ℕ := 256 + ((r' / 16) % 4) * 32
        refine hfinish 9 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        · exact boxWriterAt_no_box
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            ht40 ht33 ht34 ht94
        · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
          obtain ⟨_, ht36, _, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
          obtain ⟨_, _, _, _, ht88, _⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
          refine holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht36).mpr ?_) ((holdsIn_iff_evalInt ht88).mpr ?_)
          · have : lseRow t = r' := by dsimp [lseRow, t]; omega
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
          · split_ifs; dsimp [t] at *; omega
      · -- Write 11: t = 256 + ((r' / 16) % 4) * 32 + (r' % 8) * 4
        let t : ℕ := 256 + ((r' / 16) % 4) * 32 + (r' % 8) * 4
        refine hfinish 11 (by decide) t (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [lseRow, t]; omega) ?_ ?_
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
        · exact boxWriterAt_no_box
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]; rfl)
            (by simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero])
            ht40 ht33 ht34 ht105
        · simp only [summary_eq, List.getElem_cons_succ, List.getElem_cons_zero]
          obtain ⟨_, ht36, ht42, _, _, _, _⟩ := eval_lse_terms (M₀ := M₀) (cuts := cuts) F (hgrid_of t (by dsimp [t]; omega)) (by dsimp [t]; omega)
          obtain ⟨_, _, _, _, _, ht99⟩ := eval_warp_guards (env := cutIterBoxEnv cuts L cid t none 0 none 0) (M₀ := M₀) rfl (by dsimp [t]; omega)
          refine holdsIn_pbin_and_intro (holdsIn_pbin_and_intro ((holdsIn_iff_evalInt ht42).mpr ?_) ((holdsIn_iff_evalInt ht36).mpr ?_))
            ((holdsIn_iff_evalInt ht99).mpr ?_)
          · split_ifs; dsimp [t] at *; omega
          · have : lseRow t = r' := by dsimp [lseRow, t]; omega
            split_ifs; rfl; have : cid.x = ei.val / 128 := rfl; omega
          · split_ifs; dsimp [t] at *; omega

theorem elements_written : summary.BoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  match k with
  | 0 => exact elements_written_0 L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  | 1 => exact elements_written_1 L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  | k + 2 =>
    dsimp only [MemSpec.of, memSpec, FlashAttentionForwardSm90_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases hview

theorem all_structural : summary.BoxAllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.BoxAllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
    view_forms output_places cuts_hold writes_land read_events_land one_writer elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written_0
#print axioms elements_written_1
#print axioms elements_written
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».Structural
