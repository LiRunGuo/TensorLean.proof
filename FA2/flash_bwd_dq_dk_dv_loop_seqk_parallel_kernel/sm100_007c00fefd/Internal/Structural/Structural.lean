import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm100.flash_bwd_hdim128_bf16_sm80
import FA2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_007c00fefd.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for
`flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (`sm100_007c00fefd`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic PtxSem.Symbolic.Reconstruct.TermEquiv
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec
   flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In
   dqAccumRow dqAccumCol)
open _ZN5flash44flash_bwd_dq_dk_dv_loop_seqk_parallel_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EELb0ELb0ELb0ELb0ELb1ELb1ELb0EEEvNS_16Flash_bwd_paramsE

namespace FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_007c00fefd.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (SymTerm.const 127)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)
private def t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t1))
private def t3 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.var (Var.sreg (SReg.nctaidX))))) (SymTerm.const 7)
private def t4 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)
private def t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t7 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t6) (SymTerm.const 2)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t7)
private def t9 : SymTerm := SymTerm.app3 (Fn3.selp) (t5) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t8))
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t7)
private def t11 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t3) (SymTerm.app3 (Fn3.selp) (t4) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (t9)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t10)) (t9))))
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 1)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (t12)
private def t14 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7))
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 63)
private def t16 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 31)) (SymTerm.const 26))) (SymTerm.const 6)
private def t17 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 6)) (SymTerm.const 4294967232))
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (SymTerm.var (Var.param 96 (Width.w32)))
private def t19 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t21 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 204 (Width.w32)))) (SymTerm.const 6))) (SymTerm.const 4)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 504 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 196 (Width.w32)))) (t6)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32))))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 204 (Width.w32))))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 204 (Width.w32)))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (t14)) (t17)))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 632 (Width.w8)))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 640 (Width.w64))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX))))))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t18) (t19) (t20)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 6)))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (t21))) (t21)
private def t23 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 632 (Width.w8))) (SymTerm.const 0)
private def t24 : SymTerm := SymTerm.app3 (Fn3.selp) (t23) (SymTerm.const 0) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-8192))
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t19)) (SymTerm.const 128)
private def t27 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 64))
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.const 8192)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-8192)) (t25)) (t26)) (t28)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 8192)) (SymTerm.const 64))
private def t31 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t20)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.const 4)) (SymTerm.const 8)
private def t33 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.const 128))
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t29) (SymTerm.const 1024)) (SymTerm.const 2))
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.const 4)) (SymTerm.const 2)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 32)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 4294967295)
private def t39 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t38)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t39)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t40) (SymTerm.const 1)
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t39) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t40))) (SymTerm.const (-2147483648))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 512)) (SymTerm.const 512)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 64)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 2)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 8)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 512))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 32)) (SymTerm.const 128))
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 512)
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
private def t48 : SymTerm := SymTerm.app3 (Fn3.selp) (t23) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 4))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 512)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 2)) (SymTerm.const 4096)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 16)) (SymTerm.const 2)) (SymTerm.const 512)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 32)) (SymTerm.const 16384)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 64)) (SymTerm.const 32768)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.const (-32768))
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 8)) (SymTerm.const 2)) (SymTerm.const 8192)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 8)) (SymTerm.const 4)) (SymTerm.const 1024)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t50) (t51)) (t52)) (t53)) (t54)) (t55)) (t56)) (SymTerm.const 32768)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 9)) (SymTerm.const 7)) (SymTerm.const 5))) (SymTerm.const 0)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32768) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t60 : SymTerm := SymTerm.app3 (Fn3.selp) (t23) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 0)) (SymTerm.const 1)
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 256)
private def t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 4)) (SymTerm.const 0)
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 128)) (SymTerm.const 4)
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 0)
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 512)) (SymTerm.const 0)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 4096)) (SymTerm.const 8)
private def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 0)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 3)) (SymTerm.const 4))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-7168)) (t25)) (t26)) (t28)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 8192)) (SymTerm.const 64))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 1024)) (SymTerm.const 2))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 28672) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 1)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 4)) (SymTerm.const 4))
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-6144)) (t25)) (t26)) (t28)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 8192)) (SymTerm.const 64))
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.const 1024)) (SymTerm.const 2))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 24576) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t79 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 2)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 24)) (SymTerm.const 4))
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-5120)) (t25)) (t26)) (t28)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 8192)) (SymTerm.const 64))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 1024)) (SymTerm.const 2))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 20480) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t85 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 3)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 5)) (SymTerm.const 4))
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4096)) (t25)) (t26)) (t28)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 8192)) (SymTerm.const 64))
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 1024)) (SymTerm.const 2))
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16384) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t91 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 4)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 40)) (SymTerm.const 4))
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-3072)) (t25)) (t26)) (t28)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 8192)) (SymTerm.const 64))
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t93) (SymTerm.const 1024)) (SymTerm.const 2))
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 12288) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t97 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 5)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 48)) (SymTerm.const 4))
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2048)) (t25)) (t26)) (t28)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 8192)) (SymTerm.const 64))
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 1024)) (SymTerm.const 2))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8192) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t103 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 6)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 56)) (SymTerm.const 4))
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1024)) (t25)) (t26)) (t28)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 128)) (SymTerm.const 2)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 2048)) (SymTerm.const 2)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 4096)) (SymTerm.const 2)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 8192)) (SymTerm.const 64))
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 256)) (SymTerm.const 4)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.const 1024)) (SymTerm.const 2))
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 32767) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4096) (t50)) (t51)) (t52)) (t53)) (t54)) (t55)) (t56))) (SymTerm.const 32768)
private def t109 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 7)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t31)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 4)) (SymTerm.const 8)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 128))
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 4)) (SymTerm.const 2)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 32)
private def t115 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 1)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t31)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t116) (SymTerm.const 4)) (SymTerm.const 8)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t116) (SymTerm.const 128))
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t116) (SymTerm.const 4)) (SymTerm.const 2)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t116) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 32)
private def t121 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 2)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t31)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.const 4)) (SymTerm.const 8)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.const 128))
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.const 4)) (SymTerm.const 2)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.const 32)) (SymTerm.const 4)) (SymTerm.const 32)
private def t127 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 3)
private def t128 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (t11)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t9)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t3))
private def t130 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56))
private def t131 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t132 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 584 (Width.w64))) (t129)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 560 (Width.w64))) (t6))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 608 (Width.w64))) (t131))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 584 (Width.w64))) (t132))
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 488 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t133) (t133))
private def t135 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.nctaidX)))
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t135) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0)))) (SymTerm.const 128)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 128)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t136) (t137)) (t132)
private def t139 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.var (Var.sreg (SReg.nctaidX))))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t1)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1))) (SymTerm.var (Var.sreg (SReg.nctaidX))))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.const 1)
private def t142 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (t140))) (SymTerm.const 2147483647)
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t143) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t135) (SymTerm.const 0)) (SymTerm.const 256))) (SymTerm.const 256)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t143) (SymTerm.const 256)
private def t149 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 1)) (SymTerm.const 31)) (SymTerm.const 3)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t149)) (SymTerm.const 0)
private def t151 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t150) (SymTerm.const 256)
private def t152 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 2)) (SymTerm.const 0)
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 64)) (SymTerm.const 4)
private def t154 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t153) (SymTerm.const 0)
private def t155 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t150) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t130)
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 8)
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t157) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t149)) (SymTerm.const 0)
private def t159 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t158) (SymTerm.const 256)
private def t160 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t157) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t158) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t161 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t134) (SymTerm.const 128)
private def t162 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t130)
private def t163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 128)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t163) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t149)) (SymTerm.const 0)
private def t165 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t164) (SymTerm.const 256)
private def t166 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t163) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t164) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t130)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 136)
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t168) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t149)) (SymTerm.const 0)
private def t170 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t169) (SymTerm.const 256)
private def t171 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t168) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t169) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t172 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 584 (Width.w64))) (SymTerm.const 6)
private def t173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t134) (t172)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t136)) (t137)) (t132)
private def t175 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t153) (SymTerm.const 1)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t173) (SymTerm.const 128)
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t173) (t172)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t136)) (t137)) (t132)
private def t179 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t153) (SymTerm.const 2)
private def t180 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t177) (SymTerm.const 128)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t177) (t172)
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t136)) (t137)) (t132)
private def t183 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t153) (SymTerm.const 3)
private def t184 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 128)
private def t185 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 592 (Width.w64))) (t129)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 568 (Width.w64))) (t6))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 616 (Width.w64))) (t131))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 592 (Width.w64))) (t132))
private def t186 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 496 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t185) (t185))
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t186) (SymTerm.const 128)
private def t188 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 592 (Width.w64))) (SymTerm.const 6)
private def t189 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (t188)
private def t190 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t189) (SymTerm.const 128)
private def t191 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t189) (t188)
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 128)
private def t193 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t191) (t188)
private def t194 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 128)
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 528 (Width.w64))) (t6)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t17))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 544 (Width.w64))) (t131))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t132))
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t195) (t195))
private def t197 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.const 64)
private def t198 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t197)) (t132)
private def t199 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (SymTerm.const 5)) (t195)
private def t200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t199) (t199))
private def t201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t197)) (t132)
private def t202 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t17)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t6))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t131))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t132))
private def t203 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t202) (t202))
private def t204 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 5)) (t202)
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t204) (t204))
private def t206 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
private def t207 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t208 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t38) (SymTerm.const 6)
private def t209 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t206) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t207) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 212 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))))) (t208)) (SymTerm.const 4))
private def t210 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t19) (SymTerm.const 4)) (SymTerm.const 16)
private def t211 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 7)
private def t212 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t210) (t211)) (SymTerm.const 4))
private def t213 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t214 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t211)
private def t215 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t210)) (t197)) (t214)
private def t216 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.var (Var.param 104 (Width.w32)))
private def t217 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t216)
private def t218 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t129)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t6))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t217))
private def t219 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t132)
private def t220 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (t219)
private def t221 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t220) (t220))
private def t222 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t216)
private def t223 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 5)
private def t224 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t219) (t223)
private def t225 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (t224)
private def t226 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t225) (t225))
private def t227 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t224) (t223)
private def t228 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (t227)
private def t229 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t228) (t228))
private def t230 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t227) (t223))
private def t231 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t230) (t230))
private def t232 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t129)) (t130)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t6))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (t217))
private def t233 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t132)
private def t234 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t232) (t233)
private def t235 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t234) (t234))
private def t236 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 5)
private def t237 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t233) (t236)
private def t238 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t232) (t237)
private def t239 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t238) (t238))
private def t240 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t237) (t236)
private def t241 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t232) (t240)
private def t242 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (t241))
private def t243 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t232) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t240) (t236))
private def t244 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t243) (t243))
private def t245 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-256))
private def t246 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 16)
private def t247 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t246) (t211)) (SymTerm.const 4)
private def t248 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 624 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t206) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t207) (SymTerm.var (Var.param 196 (Width.w32)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 7)) (SymTerm.var (Var.param 212 (Width.w32)))) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 196 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t14))))) (t208)) (SymTerm.const 4))) (t245)) (t247)
private def t249 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t246)) (t197)) (t214)
private def t250 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 64)
private def t251 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t38) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-1)))
private def t252 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t251) (SymTerm.const 1)) (SymTerm.const 1))))
private def t253 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t203) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.var (Var.iter 1))) (SymTerm.const (-128)))) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 38))) (SymTerm.const 31))
private def t254 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-64))
private def t255 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t254)) (t197)) (t132)
private def t256 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t253) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 6))
private def t257 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t254)) (t197)) (t132)
private def t258 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t196) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.var (Var.param 536 (Width.w64)))) (SymTerm.const (-128)))) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (SymTerm.const 38))) (SymTerm.const 31))
private def t259 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t258) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (SymTerm.const 6))
private def t260 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t251) (SymTerm.const 0))))
private def t261 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t209) (t245)) (t247)

private def outerLoop : LoopSummary :=
  { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }

set_option maxHeartbeats 1600000 in
private theorem summary_eq : summary =
  { ntid := 256
    params := [(184, Width.w32), (240, Width.w64), (248, Width.w64), (264, Width.w64), (188, Width.w32), (472, Width.w64), (528, Width.w64), (536, Width.w64), (180, Width.w32), (544, Width.w64), (0, Width.w64), (48, Width.w64), (24, Width.w64), (72, Width.w64), (160, Width.w64), (464, Width.w8), (96, Width.w32), (212, Width.w32), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (624, Width.w64), (196, Width.w32), (176, Width.w32), (504, Width.w64), (204, Width.w32), (224, Width.w64), (632, Width.w8), (640, Width.w64), (488, Width.w64), (584, Width.w64), (560, Width.w64), (608, Width.w64), (496, Width.w64), (592, Width.w64), (568, Width.w64), (616, Width.w64), (232, Width.w64), (448, Width.w64), (456, Width.w64)]
    writes := [
  { site := 1434
    guard := t13
    addr := t22
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t59)]
    writerDomain := [t60, t61, t62, t64, t65, t67] },
  { site := 1441
    guard := t13
    addr := t68
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t70) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t72)]
    writerDomain := [t60, t61, t62, t64, t65, t73] },
  { site := 1445
    guard := t13
    addr := t74
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t76) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t77) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t78)]
    writerDomain := [t60, t61, t62, t64, t65, t79] },
  { site := 1449
    guard := t13
    addr := t80
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t83) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t84)]
    writerDomain := [t60, t61, t62, t64, t65, t85] },
  { site := 1453
    guard := t13
    addr := t86
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t90)]
    writerDomain := [t60, t61, t62, t64, t65, t91] },
  { site := 1457
    guard := t13
    addr := t92
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t95) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t96)]
    writerDomain := [t60, t61, t62, t64, t65, t97] },
  { site := 1461
    guard := t13
    addr := t98
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t102)]
    writerDomain := [t60, t61, t62, t64, t65, t103] },
  { site := 1465
    guard := t13
    addr := t104
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t106) (t32), t34, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t107) (t36)) (t37)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t108)]
    writerDomain := [t60, t61, t62, t64, t65, t109] },
  { site := 1467
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t59)]
    writerDomain := [t60, t61, t62, t115, t65, t67] },
  { site := 1469
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t68) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t70) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t72)]
    writerDomain := [t60, t61, t62, t115, t65, t73] },
  { site := 1471
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t76) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t77) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t78)]
    writerDomain := [t60, t61, t62, t115, t65, t79] },
  { site := 1473
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t83) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t84)]
    writerDomain := [t60, t61, t62, t115, t65, t85] },
  { site := 1475
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t90)]
    writerDomain := [t60, t61, t62, t115, t65, t91] },
  { site := 1477
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t95) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t96)]
    writerDomain := [t60, t61, t62, t115, t65, t97] },
  { site := 1479
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t98) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t102)]
    writerDomain := [t60, t61, t62, t115, t65, t103] },
  { site := 1481
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t106) (t111), t112, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t107) (t113)) (t114)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t108)]
    writerDomain := [t60, t61, t62, t115, t65, t109] },
  { site := 1483
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t59)]
    writerDomain := [t60, t61, t62, t121, t65, t67] },
  { site := 1485
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t68) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t70) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t72)]
    writerDomain := [t60, t61, t62, t121, t65, t73] },
  { site := 1487
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t76) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t77) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t78)]
    writerDomain := [t60, t61, t62, t121, t65, t79] },
  { site := 1489
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t83) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t84)]
    writerDomain := [t60, t61, t62, t121, t65, t85] },
  { site := 1491
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t90)]
    writerDomain := [t60, t61, t62, t121, t65, t91] },
  { site := 1493
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t95) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t96)]
    writerDomain := [t60, t61, t62, t121, t65, t97] },
  { site := 1495
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t98) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t102)]
    writerDomain := [t60, t61, t62, t121, t65, t103] },
  { site := 1497
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 256)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t106) (t117), t118, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t107) (t119)) (t120)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t108)]
    writerDomain := [t60, t61, t62, t121, t65, t109] },
  { site := 1499
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t59)]
    writerDomain := [t60, t61, t62, t127, t65, t67] },
  { site := 1501
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t68) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t70) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t72)]
    writerDomain := [t60, t61, t62, t127, t65, t73] },
  { site := 1503
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t76) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t77) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t78)]
    writerDomain := [t60, t61, t62, t127, t65, t79] },
  { site := 1505
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t83) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t84)]
    writerDomain := [t60, t61, t62, t127, t65, t85] },
  { site := 1507
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t90)]
    writerDomain := [t60, t61, t62, t127, t65, t91] },
  { site := 1509
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t95) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t96)]
    writerDomain := [t60, t61, t62, t127, t65, t97] },
  { site := 1511
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t98) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t102)]
    writerDomain := [t60, t61, t62, t127, t65, t103] },
  { site := 1513
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 384)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t24, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t106) (t123), t124, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t107) (t125)) (t126)] }
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidY), t43), (Var.sreg (SReg.ctaidZ), t46), (Var.sreg (SReg.ctaidX), t48)]
    writerThread := t58
    writerInst := [(Var.iter 0, SymTerm.const 0), (Var.iter 1, t108)]
    writerDomain := [t60, t61, t62, t127, t65, t109] },
  { site := 1915
    guard := t128
    addr := t134
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t154, t155] },
  { site := 1915
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t134) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t154, t160] },
  { site := 1916
    guard := t128
    addr := t161
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t154, t166] },
  { site := 1916
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t161) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t154, t171] },
  { site := 1919
    guard := t128
    addr := t173
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t175, t155] },
  { site := 1919
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t173) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t175, t160] },
  { site := 1920
    guard := t128
    addr := t176
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t175, t166] },
  { site := 1920
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t176) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t175, t171] },
  { site := 1922
    guard := t128
    addr := t177
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t179, t155] },
  { site := 1922
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t177) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t179, t160] },
  { site := 1923
    guard := t128
    addr := t180
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t179, t166] },
  { site := 1923
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t180) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t179, t171] },
  { site := 1925
    guard := t128
    addr := t181
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t183, t155] },
  { site := 1925
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t183, t160] },
  { site := 1926
    guard := t128
    addr := t184
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t183, t166] },
  { site := 1926
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t184) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t183, t171] },
  { site := 1935
    guard := t128
    addr := t186
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t154, t155] },
  { site := 1935
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t186) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t154, t160] },
  { site := 1936
    guard := t128
    addr := t187
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t154, t166] },
  { site := 1936
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t187) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t154, t171] },
  { site := 1939
    guard := t128
    addr := t189
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t175, t155] },
  { site := 1939
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t189) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t175, t160] },
  { site := 1940
    guard := t128
    addr := t190
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t175, t166] },
  { site := 1940
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t190) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t175, t171] },
  { site := 1942
    guard := t128
    addr := t191
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t179, t155] },
  { site := 1942
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t179, t160] },
  { site := 1943
    guard := t128
    addr := t192
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t179, t166] },
  { site := 1943
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t192) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t179, t171] },
  { site := 1945
    guard := t128
    addr := t193
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t150
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t151, t152, t183, t155] },
  { site := 1945
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t158
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t159, t152, t183, t160] },
  { site := 1946
    guard := t128
    addr := t194
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t164
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t165, t152, t183, t166] },
  { site := 1946
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t194) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167] }
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg (SReg.ctaidY), t145), (Var.sreg (SReg.ctaidZ), t146)]
    writerThread := t169
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))]
    writerDomain := [t170, t152, t183, t171] }
  ]
    reads := [
  { site := 21
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (t5))
    addr := t8
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .memory
    cells := [] },
  { site := 27
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (t4))
    addr := t10
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .memory
    cells := [] },
  { site := 208
    guard := t128
    addr := t196
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 210
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t196) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 214
    guard := t128
    addr := t200
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 216
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t200) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 217
    guard := t128
    addr := t203
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 220
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t203) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 225
    guard := t128
    addr := t205
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 228
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 236
    guard := t128
    addr := t212
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 64)] }) 1
    cells := [] },
  { site := 237
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 32)
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 56)] }) 1
    cells := [] },
  { site := 238
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 239
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 160)
    bytes := 4
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 24)] }) 1
    cells := [] },
  { site := 252
    guard := t128
    addr := t221
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t130] }) 8
    cells := [] },
  { site := 254
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t162] }) 8
    cells := [] },
  { site := 260
    guard := t128
    addr := t226
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t130] }) 8
    cells := [] },
  { site := 262
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t162] }) 8
    cells := [] },
  { site := 267
    guard := t128
    addr := t229
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t130] }) 8
    cells := [] },
  { site := 269
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t229) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t162] }) 8
    cells := [] },
  { site := 274
    guard := t128
    addr := t231
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t130] }) 8
    cells := [] },
  { site := 276
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t231) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t162] }) 8
    cells := [] },
  { site := 285
    guard := t128
    addr := t235
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t130] }) 8
    cells := [] },
  { site := 287
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t235) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t162] }) 8
    cells := [] },
  { site := 293
    guard := t128
    addr := t239
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t130] }) 8
    cells := [] },
  { site := 295
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t239) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t162] }) 8
    cells := [] },
  { site := 300
    guard := t128
    addr := t242
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t130] }) 8
    cells := [] },
  { site := 302
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t242) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t162] }) 8
    cells := [] },
  { site := 307
    guard := t128
    addr := t244
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t130] }) 8
    cells := [] },
  { site := 309
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t141, tripsHold := t142, site := 15, entry := t2 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t162] }) 8
    cells := [] },
  { site := 553
    guard := t13
    addr := t248
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 12, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 64)) (t250)] }) 1
    cells := [] },
  { site := 554
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t248) (SymTerm.const 32)
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 12, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 56)) (t250)] }) 1
    cells := [] },
  { site := 555
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t248) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 12, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 32)) (t250)] }) 1
    cells := [] },
  { site := 556
    guard := t13
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t248) (SymTerm.const 160)
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 12, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 24)) (t250)] }) 1
    cells := [] },
  { site := 1009
    guard := t252
    addr := t253
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t255, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 1012
    guard := t252
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t253) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t255, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 1016
    guard := t252
    addr := t256
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t257, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 1019
    guard := t252
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t256) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t257, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 1219
    guard := t252
    addr := t258
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t255, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 1221
    guard := t252
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t258) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t255, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 1224
    guard := t252
    addr := t259
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t257, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130] }) 8
    cells := [] },
  { site := 1226
    guard := t252
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t259) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 10, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t257, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162] }) 8
    cells := [] },
  { site := 1403
    guard := t260
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t261) (SymTerm.const (-256))
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 128)) (t250)] }) 1
    cells := [] },
  { site := 1404
    guard := t260
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t261) (SymTerm.const (-224))
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 120)) (t250)] }) 1
    cells := [] },
  { site := 1405
    guard := t260
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t261) (SymTerm.const (-128))
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 96)) (t250)] }) 1
    cells := [] },
  { site := 1406
    guard := t260
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t261) (SymTerm.const (-96))
    bytes := 4
    loop := some { depth := 1, trips := t41, tripsHold := t42, site := 465, entry := t12 }
    lift := .elems ({ view := 11, indices := [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t249) (SymTerm.const 88)) (t250)] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }
 := rfl

private theorem summary_ntid : summary.ntid = 256 := by
  rw [summary_eq]

private theorem summary_isAtomic0 : summary.isAtomicAccumView 0 = true := by
  unfold summary StructuralSummary.isAtomicAccumView; rfl

/-! ## 2. Decoupled Evaluation Helpers -/

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private def mustNeedIter0 : SymTerm → Bool
  | .var (.iter 0) => true
  | .app1 _ a => mustNeedIter0 a
  | .app2 _ a b => mustNeedIter0 a || mustNeedIter0 b
  | _ => false

private theorem evalVal_none_of_mustNeedIter0 {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (h0 : env (.iter 0) = none) :
    ∀ x : SymTerm, mustNeedIter0 x = true → x.evalVal env M = none
  | .var (.iter 0), _ => by simp [SymTerm.evalVal, h0]
  | .app1 f a, h => by
    simp only [mustNeedIter0] at h
    simp [SymTerm.evalVal, evalVal_none_of_mustNeedIter0 M h0 a h]
  | .app2 f a b, h => by
    simp only [mustNeedIter0, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [SymTerm.evalVal, evalVal_none_of_mustNeedIter0 M h0 a ha]
    · simp only [SymTerm.evalVal, Option.bind_eq_bind, evalVal_none_of_mustNeedIter0 M h0 b hb]
      cases a.evalVal env M <;> rfl
  | .const _, h | .unknown, h | .app3 _ _ _ _, h => by simp [mustNeedIter0] at h
  | .var .tid, h | .var (.sreg _), h | .var (.param _ _), h | .var (.outIndex _), h => by
    simp [mustNeedIter0] at h
  | .var (.iter (d + 1)), h => by simp [mustNeedIter0] at h

private theorem not_holdsIn_of_mustNeedIter0 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x : SymTerm}
    (h0 : env (.iter 0) = none) (hm : mustNeedIter0 x = true) : ¬ HoldsIn env M x := by
  simp [HoldsIn, evalVal_none_of_mustNeedIter0 M h0 x hm]

private def evalOutIdx3 (d : Nat) (x : SymTerm) : Option ℤ :=
  x.eval (fun v => if v == .outIndex 3 then some d else none)

private theorem evalInt_outIdx3_cond {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {d : Nat}
    (u : SymTerm) (q : Nat) (f : Nat → ℤ)
    (hall : ((List.range 128).all fun x =>
      (!(((if x < 64 then 0 else 2) + ((x % 8) / 4)) == q)) || evalOutIdx3 x u == some (f x)) = true)
    (hd_env : env (.outIndex 3) = some (.int d)) (hd : d < 128)
    (hq : (if d < 64 then 0 else 2) + ((d % 8) / 4) = q) :
    evalInt env M₀ u = some (f d) := by
  have hmem := List.all_eq_true.mp hall d (List.mem_range.mpr hd)
  simp only [hq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hmem
  have hv := SymTerm.evalVal_of_eval (env := fun v => if v == .outIndex 3 then some d else none)
    (envV := env) M₀
    (fun v z hvz => by
      by_cases h3 : v = .outIndex 3
      · subst h3; simp at hvz; subst hvz; exact hd_env
      · simp [beq_iff_eq, h3] at hvz)
    (fun _ _ _ hc => by simp at hc) u hmem
  simp [evalInt, hv]

private theorem signedBits_eq_of_nonneg {w : Width} {z v : ℤ}
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ w.bits) (hv0 : 0 ≤ v) (heq : signedBits w z = v) :
    z < 2 ^ (w.bits - 1) ∧ z = v := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem signedBits_w32_of_nonneg {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    signedBits .w32 x = x := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub]
  split_ifs <;> omega

private theorem signedBits_zero_iff_of_fits {w : Width} {z : ℤ}
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ w.bits) :
    signedBits w z = 0 ↔ z = 0 := by
  unfold signedBits
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs <;> omega

private theorem toSigned_zero_eq_zero_iff {w : Width} {z : ℤ}
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ w.bits) :
    toSigned w z = 0 ↔ z = 0 := by
  rw [← signedBits_eq_toSigned]; exact signedBits_zero_iff_of_fits hz0 hz1

private theorem dvd_signedBits_w32 {d z : ℤ} (hd : d ∣ 2 ^ 32) :
    d ∣ signedBits .w32 z ↔ d ∣ z := by
  rw [signedBits_eq_toSigned]; unfold toSigned; simp only [Width.bits, Nat.reduceSub]
  by_cases h : (2 : ℤ) ^ 31 ≤ z
  · simp only [h, ↓reduceIte]; exact dvd_sub_left hd
  · simp only [h, ↓reduceIte]

private theorem toSigned_w16_of_lt {x : ℤ} (hx : x < 32768) :
    toSigned .w16 x = x := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub]; split_ifs <;> omega

private theorem toSigned_w32_of_lt {x : ℤ} (hx : x < 2147483648) :
    toSigned .w32 x = x := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub]; split_ifs <;> omega

private theorem toSigned_w64_of_lt {x : ℤ} (hx : x < 9223372036854775808) :
    toSigned .w64 x = x := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub]; split_ifs <;> omega

private theorem add_m1_mod32 {n : ℤ} (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ 32) :
    (n + 4294967295) % 2 ^ 32 = n - 1 := by
  have heq : n + 4294967295 = (n - 1) + 1 * 2 ^ 32 := by ring
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem add_m64_mod32 {n : ℤ} (h1 : 64 ≤ n) (h2 : n < 2 ^ 32 + 64) :
    (n + 4294967232) % 2 ^ 32 = n - 64 := by
  have heq : n + 4294967232 = (n - 64) + 1 * 2 ^ 32 := by ring
  rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem nat_and_7_eq_mod (n : Nat) : (n &&& 7) = n % 8 := by
  change n &&& (2 ^ 3 - 1) = n % 2 ^ 3; exact Nat.and_two_pow_sub_one_eq_mod n 3

private theorem nat_and_31_eq_mod (n : Nat) : (n &&& 31) = n % 32 := by
  change n &&& (2 ^ 5 - 1) = n % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod n 5

private theorem or_eq_add_of_dvd {a b : Nat} (k : Nat) (ha : 2 ^ k ∣ a) (hb : b < 2 ^ k) :
    (a ||| b) = a + b := by
  obtain ⟨q, rfl⟩ := ha
  have hsh : 2 ^ k * q = q <<< k := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hadd : q <<< k + b = b + 2 ^ k * q := by rw [← hsh]; omega
  rw [hadd]
  by_cases hik : i < k
  · simp [Nat.testBit_shiftLeft, show ¬ (i ≥ k) by omega, hik]
    have hdiv : (b + 2 ^ k * q) / 2 ^ i = b / 2 ^ i + 2 ^ (k - i) * q := by
      have hk : 2 ^ k * q = 2 ^ i * (2 ^ (k - i) * q) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show i + (k - i) = k by omega]
      rw [hk, Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.testBit_eq_decide_div_mod_eq (x := b), Nat.testBit_eq_decide_div_mod_eq (x := b + 2 ^ k * q), hdiv]
    have h2 : 2 ∣ 2 ^ (k - i) * q := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q
    obtain ⟨m, hm⟩ := h2
    rw [hm, Nat.add_mul_mod_self_left]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hb0, Bool.or_false, Nat.testBit_shiftLeft, show i ≥ k by omega, decide_true, Bool.true_and]
    have hdiv : (b + 2 ^ k * q) / 2 ^ i = q / 2 ^ (i - k) := by
      have hi : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, show k + (i - k) = i by omega]
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.le_refl _)), Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem nat_and_mask64_eq {n : Nat} (hn : n < 2 ^ 32) :
    (n &&& 4294967232) = (n / 64) * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul : (n / 64) * 64 = (n >>> 6) <<< 6 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi6 : i < 6
  · have hall : ((List.range 6).all fun k => !Nat.testBit 4294967232 k) = true := by decide
    have hm : Nat.testBit 4294967232 i = false := by
      simpa using List.all_eq_true.mp hall i (List.mem_range.mpr hi6)
    simp [hm, show ¬ (i ≥ 6) by omega]
  · by_cases hi32 : i < 32
    · have hm : Nat.testBit 4294967232 i = true := by
        have hmem : i ∈ List.range 32 := List.mem_range.mpr hi32
        have hall : ((List.range 32).all fun k => decide (k < 6) || Nat.testBit 4294967232 k) = true := by decide
        have hk := List.all_eq_true.mp hall i hmem
        simpa [hi6] using hk
      simp [hm, show i ≥ 6 by omega, Nat.testBit_shiftRight, show 6 + (i - 6) = i by omega]
    · have hn0 : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hq0 : (n >>> 6).testBit (i - 6) = false := by
        rw [Nat.testBit_shiftRight, show 6 + (i - 6) = i by omega]; exact hn0
      simp [hn0, hq0]

private theorem qkv_addr_mod16 {ptr bt j sr h sh d : ℤ}
    (hp : ptr % 16 = 0) (hbt : (8 : ℤ) ∣ bt) (hsr : (8 : ℤ) ∣ sr)
    (hsh : (8 : ℤ) ∣ sh) (hd : (8 : ℤ) ∣ d) :
    (ptr + (bt + j * sr + h * sh + d) * 2) % 16 = 0 := by
  obtain ⟨k0, rfl⟩ := Int.dvd_of_emod_eq_zero hp
  obtain ⟨k1, rfl⟩ := hbt; obtain ⟨k2, rfl⟩ := hsr
  obtain ⟨k3, rfl⟩ := hsh; obtain ⟨k4, rfl⟩ := hd
  have heq : 16 * k0 + (8 * k1 + j * (8 * k2) + h * (8 * k3) + 8 * k4) * 2 =
      16 * (k0 + k1 + j * k2 + h * k3 + k4) := by ring
  rw [heq]; exact Int.mul_emod_right 16 _

private theorem dk_dv_addr_mod8 {ptr bt j sr h sh d : ℤ}
    (hp : ptr % 16 = 0) (hbt : (8 : ℤ) ∣ bt) (hsr : (8 : ℤ) ∣ sr)
    (hsh : (8 : ℤ) ∣ sh) (hd : (4 : ℤ) ∣ d) :
    (ptr + (bt + j * sr + h * sh + d) * 2) % 8 = 0 := by
  obtain ⟨k0, rfl⟩ := Int.dvd_of_emod_eq_zero hp
  obtain ⟨k1, rfl⟩ := hbt; obtain ⟨k2, rfl⟩ := hsr
  obtain ⟨k3, rfl⟩ := hsh; obtain ⟨k4, rfl⟩ := hd
  have heq : 16 * k0 + (8 * k1 + j * (8 * k2) + h * (8 * k3) + 4 * k4) * 2 =
      8 * (2 * k0 + 2 * k1 + 2 * j * k2 + 2 * h * k3 + k4) := by ring
  rw [heq]; exact Int.mul_emod_right 8 _

private theorem scratch_pred1_false_of_ne {va vb : Val 𝕜} (h : va ≠ .int 1) :
    (Scratch.regs [va, vb]).pred 1 = false := by
  simp only [Scratch.regs, show ¬ (1 = 0) by decide, ↓reduceIte, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  exact beq_eq_false_iff_ne.mpr h

private theorem scratch_pred2_false_of_ne {va vb : Val 𝕜} (h : vb ≠ .int 1) :
    (Scratch.regs [va, vb]).pred 2 = false := by
  simp only [Scratch.regs, show ¬ (2 = 0) by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  exact beq_eq_false_iff_ne.mpr h

private theorem fn2_pbin_and_eq_one_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  have hrun : ∀ u v : Val 𝕜,
      Scratch.run (.pbin .and ⟨0⟩ (.reg ⟨1⟩) (.reg ⟨2⟩)) .pred 0 [u, v] = some (.int 1) →
      u = .int 1 ∧ v = .int 1 := by
    intro u v hr
    refine ⟨?_, ?_⟩
    · by_contra hu
      simp [Scratch.run, Scratch.thread, exec, Thread.eval, RegFile.get, scratch_pred1_false_of_ne hu,
        Thread.set, Thread.next, RegFile.set, upd] at hr
    · by_contra hv
      simp [Scratch.run, Scratch.thread, exec, Thread.eval, RegFile.get, scratch_pred2_false_of_ne hv,
        Thread.set, Thread.next, RegFile.set, upd] at hr
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      split_ifs at h with hp
      · simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨congrArg Val.int hp.1, congrArg Val.int hp.2⟩
      · omega
    | num _ _ | pair _ _ => exact hrun _ _ h
  | num _ _ | pair _ _ =>
    cases vb <;> exact hrun _ _ h

private theorem holdsIn_and_left {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M a := by
  simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind] at h ⊢
  obtain ⟨va, ha, h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vb, _, hp⟩ := Option.bind_eq_some_iff.mp h'
  rw [ha]; exact congrArg some (fn2_pbin_and_eq_one_iff hp).1

private theorem holdsIn_and_right {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M b := by
  simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind] at h ⊢
  obtain ⟨va, _, h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vb, hb, hp⟩ := Option.bind_eq_some_iff.mp h'
  rw [hb]; exact congrArg some (fn2_pbin_and_eq_one_iff hp).2

private theorem idx_aligned_4_of_4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {vd : ℤ} {idx : List ℤ}
    (hd : evalInt env M₀ d = some vd) (hdvd : (4 : ℤ) ∣ vd)
    (h : (ViewElem.mk v [a, b, c, d]).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (4 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hb : evalInt env M₀ b with _ | vb <;> simp [hb] at h
  rcases hc : evalInt env M₀ c with _ | vc <;> simp [hc] at h
  simp only [hd, Option.bind_some, Option.some.injEq] at h
  subst h; exact ⟨List.cons_ne_nil _ _, hdvd⟩

end Helpers

/-! ## 3. `EnvAgrees`, Arithmetic Evaluators, `launch_fits_of_cuda`, `view_forms`, `cuts_hold`, & `output_places` -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private structure EnvAgrees' (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  htid   : env .tid = some (.int t)
  hcx_v  : env (.sreg .ctaidX) = some (.int cid.x)
  hcy_v  : env (.sreg .ctaidY) = some (.int cid.y)
  hcz_v  : env (.sreg .ctaidZ) = some (.int cid.z)
  hncx_v : env (.sreg .nctaidX) = some (.int L.nctaid.x)
  hpar   : ∀ off w, env (.param off w) = MemRead.load L.param off w

private abbrev EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop :=
  EnvAgrees' L cid t env

private theorem EnvAgrees'.hcx {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcx_v]

private theorem EnvAgrees'.hcy {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcy_v]

private theorem EnvAgrees'.hcz {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcz_v]

private theorem EnvAgrees'.hncx {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hncx_v]

private theorem envAgrees_cutThreadEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutThreadEnv cuts L cid t) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t l? iter) := by
  cases l? <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {w : Width} {z : ℤ}
    (hl : MemRead.load L.param off w = some (.int z)) :
    evalInt env M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, he.hpar off w, hl]

private theorem evalInt_setp_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w64⟩) a b) =
      some (if c.eval (toSigned .w64 x) (toSigned .w64 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (toSigned .w32 x) (toSigned .w32 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w16⟩) a b) =
      some (if c.eval (toSigned .w16 x) (toSigned .w16 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_eq0_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx : x < 32768) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w16⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w16_of_lt hx, show toSigned .w16 0 = 0 by decide] using
    evalInt_setp_s16 (c := .eq) ha (evalInt_const env M 0)

private theorem evalInt_setp_lt32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .lt ⟨.s, .w32⟩) a b) = some (if x < y then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] using evalInt_setp_s32 (c := .lt) ha hb

private theorem evalInt_setp_le32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .le ⟨.s, .w32⟩) a b) = some (if x ≤ y then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] using evalInt_setp_s32 (c := .le) ha hb

private theorem evalInt_setp_ge32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if x ≥ y then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .ge) ha hb
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] at h
  split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_cvt_u8_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 8) :
    evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u64_u32_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_cvt_u32_u64_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_shl64_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w64⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hc; exact evalInt_shl64 hk ha

private theorem evalInt_shl32_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w32⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 32) := by
  subst hc; exact evalInt_shl32 hk ha

private theorem evalInt_pnot {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 .pnot a) = some (1 - x) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_pnot, Fn1.eval, Option.map_some]

private theorem evalInt_pbin_and {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if x = 1 ∧ y = 1 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_pbin, Fn2.eval]

private theorem evalInt_pbin_or {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if x = 1 ∨ y = 1 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_pbin, Fn2.eval]

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) :
    evalInt env M (.app1 .pnot a) = some (if ¬ P then 1 else 0) := by
  have h := evalInt_pnot ha; split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_and_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  have h := evalInt_pbin_and ha hb; split_ifs at h ⊢ <;> first | simpa using h | tauto

private theorem evalInt_or_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if P ∨ Q then 1 else 0) := by
  have h := evalInt_pbin_or ha hb; split_ifs at h ⊢ <;> first | simpa using h | tauto

private theorem holdsIn_of_evalInt_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) (h : HoldsIn env M a) : P := by
  rw [holdsIn_iff_evalInt ha] at h; split_ifs at h with hp; exact hp; omega

private theorem holdsIn_mk_evalInt_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hp : P) : HoldsIn env M a := by
  rw [holdsIn_iff_evalInt ha]; simp [hp]

private theorem evalVal_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm}
    (hc : c.evalVal env M = some (.int 1)) :
    (SymTerm.app3 .selp c a b).evalVal env M = a.evalVal env M := by
  simp [SymTerm.evalVal, hc]

private theorem evalVal_selp_ne_one {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {z : ℤ}
    (hc : c.evalVal env M = some (.int z)) (hne : z ≠ 1) :
    (SymTerm.app3 .selp c a b).evalVal env M = b.evalVal env M := by
  simp [SymTerm.evalVal, hc, hne]

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a : SymTerm} {v : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some v) (b : SymTerm) :
    evalInt env M (.app3 .selp c a b) = some v := by
  rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc), ← evalInt]; exact ha

private theorem evalInt_selp_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {v : ℤ}
    (hc : evalInt env M c = some 0) (hb : evalInt env M b = some v) :
    evalInt env M (.app3 .selp c a b) = some v := by
  rw [evalInt, evalVal_selp_ne_one (evalVal_of_evalInt hc) (by decide), ← evalInt]; exact hb

private theorem evalInt_cvt_s32_64_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1,
      Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_add32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some]

private theorem evalInt_sub32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x - y) (h1 : x - y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_mulLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_and_b32_mask64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 4294967232)) = some ((x / 64) * 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), show (4294967232 : ℤ) % 2 ^ 32 = 4294967232 by decide]
  simp only [show (4294967232 : ℤ).toNat = 4294967232 by decide]
  rw [nat_and_mask64_eq (by omega : x.toNat < 2 ^ 32)]
  have heq : (((x.toNat / 64) * 64 : ℕ) : ℤ) = (x / 64) * 64 := by omega
  rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem evalInt_div_s32_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 < y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (32 - 1) ∧ y = -1) := by omega
  simp only [hne, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) (lt_trans hx1 (by decide)))

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 32) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_mulWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_sub64_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_div_s64_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 < y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w64_of_lt hx1, toSigned_w64_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (64 - 1) ∧ y = -1) := by omega
  simp only [hne, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) (lt_trans hx1 (by decide)))

private theorem evalInt_div_u64_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 < y) (hy1 : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt (le_of_lt hy0) hy1,
    show ¬ (y = 0) by omega, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) hx1)

private theorem evalInt_rem_u64_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 < y) (hy1 : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    Width.bits, Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt (le_of_lt hy0) hy1,
    show ¬ (y = 0) by omega, ↓reduceIte, Int.tmod_eq_emod_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by omega)) (lt_trans (Int.emod_lt_of_pos x hy0) hy1)

private theorem evalInt_div_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hd0 : 0 < d) (hd1 : d < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w64⟩) a (.const d)) = some (x / d) :=
  evalInt_div_u64_var ha (evalInt_const env M d) hx0 hx1 hd0 hd1

private theorem evalInt_rem_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hd0 : 0 < d) (hd1 : d < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a (.const d)) = some (x % d) :=
  evalInt_rem_u64_var ha (evalInt_const env M d) hx0 hx1 hd0 hd1

private theorem evalInt_shr_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : evalInt env M a = some x)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    evalInt env M (.app2 (.shr ⟨.u, .w64⟩) a (.const c)) = some (x / 2 ^ k) := by
  subst hc
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hpos)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1)

private theorem evalInt_and_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (m : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hm0 : 0 ≤ m) (hm1 : m < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .and ⟨.u, .w64⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hm0 hm1]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_zero_right {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hx : (x : ℤ) < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a (.const 0)) = some (x : ℤ) := by
  have hor := evalInt_or_u64 ha (evalInt_const env M 0) (Nat.cast_nonneg _) hx (by decide) (by decide)
  simpa only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] using hor

private theorem evalInt_max_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .max ⟨.s, .w64⟩) a b) = some (Max.max x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w64_of_lt hx1, toSigned_w64_of_lt hy1, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (le_max_of_le_left hx0) (max_lt (by omega) (by omega))

private theorem evalInt_initCell_w32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {p z : ℤ}
    (ha : evalInt env M a = some p) (hp0 : 0 ≤ p) (hl : MemRead.load M p.toNat .w32 = some (.int z)) :
    evalInt env M (.app1 (.initCell .w32) a) = some z := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_initCell, hp0, ↓reduceIte]
  have hl' : M.load p.toNat .w32 = some (.int z) := hl
  rw [hl']

private theorem evalInt_shr31_zero_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) = some 0 := by
  have ha_v := evalVal_of_evalInt ha
  have hc31 : SymTerm.evalVal env M (.const 31) = some (.int 31) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, ha_v, hc31,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [show min (31 : ℤ).toNat 32 = 31 by decide, Int.ediv_eq_zero_of_lt hx0 hx1]; rfl

private theorem evalInt_cdiv64_num_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) a
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 26))) = some x := by
  have hs31 := evalInt_shr31_zero_s32 ha hx0 hx1
  have hu : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 26)) = some 0 := by
    have hs31_v := evalVal_of_evalInt hs31
    have hc26 : SymTerm.evalVal env M (.const 26) = some (.int 26) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hs31_v, hc26,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      reduceCtorEq, ↓reduceIte, Int.zero_emod, Int.zero_ediv, Option.map_some]
  simpa [add_zero] using evalInt_add32_exact (bas := .s) ha hu (by omega) (by omega)

private theorem evalInt_shr6_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const 6)) = some (x / 64) := by
  have ha_v := evalVal_of_evalInt ha
  have hc6 : SymTerm.evalVal env M (.const 6) = some (.int 6) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, ha_v, hc6,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [show min (6 : ℤ).toNat 32 = 6 by decide, show (2 : ℤ) ^ 6 = 64 by decide]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by decide)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

private theorem evalInt_cdiv_128_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) a
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 25)))
      (.const 7)) = some (x / 128) := by
  have hs31 := evalInt_shr31_zero_s32 ha hx0 hx1
  have hu : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 25)) = some 0 := by
    have hs31_v := evalVal_of_evalInt hs31
    have hc_shr : SymTerm.evalVal env M (.const 25) = some (.int 25) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hs31_v, hc_shr,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      reduceCtorEq, ↓reduceIte, Int.zero_emod, Int.zero_ediv, Option.map_some]
  have hadd := evalInt_add32_exact (bas := .s) ha hu (by omega) (by omega)
  rw [add_zero] at hadd
  have hadd_v := evalVal_of_evalInt hadd
  have hc_sh : SymTerm.evalVal env M (.const 7) = some (.int 7) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, hadd_v, hc_sh,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [show min (7 : ℤ).toNat 32 = 7 by decide, show (2 : ℤ) ^ 7 = 128 by decide]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by decide)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

private def Eval64 (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (u : SymTerm) (x : ℤ) : Prop :=
  ∃ z, evalInt env M u = some z ∧ z % 2 ^ 64 = x % 2 ^ 64

private abbrev EvalMod64 (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (u : SymTerm) (x : ℤ) : Prop :=
  evalInt env M u = some (x % 2 ^ 64)

private theorem eval64_of_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x : ℤ}
    (h : EvalMod64 env M u x) : Eval64 env M u x :=
  ⟨x % 2 ^ 64, h, Int.emod_emod _ _⟩

private theorem eval64_of_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x : ℤ}
    (h : evalInt env M u = some x) : Eval64 env M u x :=
  ⟨x, h, rfl⟩

private theorem eval64_const (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : ℤ) :
    Eval64 env M (.const c) c :=
  ⟨c, rfl, rfl⟩

private theorem eval64_param {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {z : ℤ}
    (hl : MemRead.load L.param off .w64 = some (.int z)) :
    Eval64 env M (.var (.param off .w64)) z :=
  ⟨z, evalInt_env_param he M hl, rfl⟩

private theorem eval64_stride {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {z : ℤ}
    (hl : MemRead.load L.param off .w64 = some (.int z)) :
    Eval64 env M (.var (.param off .w64)) (signedBits .w64 z) :=
  ⟨z, evalInt_env_param he M hl, by rw [signedBits_eq_toSigned]; exact (toSigned_emod .w64 z).symm⟩

private theorem evalMod64_tid_of_check {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ntid t : Nat} {x : SymTerm} {f : Nat → ℤ}
    (htid : env .tid = some (.int t)) (ht : t < ntid)
    (honly : isTidOnlyIntTerm x = true)
    (hcheck : (List.range ntid).all (fun tid => evalTidOnly tid x == some ((f tid) % 2 ^ 64)) = true) :
    EvalMod64 env M₀ x (f t) :=
  evalInt_tid_of_check htid ht honly hcheck

private theorem evalMod64_add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) (x + y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_add64 (bas := bas) hza hzb, Int.add_emod, hma, hmb, ← Int.add_emod]

private theorem evalMod64_sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) (x - y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_sub64_mod (bas := bas) hza hzb, Int.sub_emod, hma, hmb, ← Int.sub_emod]

private theorem evalMod64_mulLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) (x * y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_mulLo64 (bas := bas) hza hzb, Int.mul_emod, hma, hmb, ← Int.mul_emod]

private theorem evalMod64_shl {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : Eval64 env M a x) :
    EvalMod64 env M (.app2 (.shl ⟨bas, .w64⟩) a (.const c)) (x * 2 ^ k) := by
  obtain ⟨za, hza, hma⟩ := ha
  rw [EvalMod64, evalInt_shl64_lit (bas := bas) c k hc hk hza, Int.mul_emod, hma, ← Int.mul_emod]

private theorem evalInt_setp_gt32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .gt ⟨.s, .w32⟩) a b) = some (if y < x then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .gt) ha hb
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] at h
  split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalMod64_or_b64_dvd64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y)
    (hx : (64 : ℤ) ∣ x) (hy0 : 0 ≤ y) (hy1 : y < 64) :
    EvalMod64 env M (.app2 (.ibin .or ⟨.b, .w64⟩) a b) (x + y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, evalVal_of_evalInt hzb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [hma, hmb, Int.emod_eq_of_lt hy0 (by omega)]
  have hx64 : (64 : ℤ) ∣ x % 2 ^ 64 := by
    obtain ⟨m, hm⟩ := hx
    have hdm := Int.mul_ediv_add_emod x (2 ^ 64)
    exact ⟨m - 2 ^ 58 * (x / 2 ^ 64), by omega⟩
  obtain ⟨k, hk⟩ := hx64
  have hnn : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg x (by decide)
  have hlt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by decide)
  have hdvd_nat : 2 ^ 6 ∣ (x % 2 ^ 64).toNat := ⟨k.toNat, by omega⟩
  rw [or_eq_add_of_dvd 6 hdvd_nat (by omega : y.toNat < 2 ^ 6)]
  have heq : (((x % 2 ^ 64).toNat + y.toNat : ℕ) : ℤ) = x % 2 ^ 64 + y := by omega
  rw [heq, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem evalInt_of_evalMod64_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x y : ℤ}
    (hm : EvalMod64 env M u x) (heq : x = y) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 64) :
    evalInt env M u = some y := by
  subst heq; rwa [EvalMod64, Int.emod_eq_of_lt hy0 hy1] at hm

private theorem indicesAt_3_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c : SymTerm} {va vb vc : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb) (hc : evalInt env M c = some vc) :
    (ViewElem.mk v [a, b, c]).indicesAt env M = some [va, vb, vc] := by
  simp [ViewElem.indicesAt, ha, hb, hc]

private theorem indicesAt_4_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {va vb vc vd : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb)
    (hc : evalInt env M c = some vc) (hd : evalInt env M d = some vd) :
    (ViewElem.mk v [a, b, c, d]).indicesAt env M = some [va, vb, vc, vd] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.seqlen_k", _, 184, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.leftpad_k", _, 240, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqused_k", _, 248, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_ptr", _, 264, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_knew", _, 188, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_ptr", _, 472, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_batch_stride", _, 528, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_row_stride", _, 536, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_head_stride", _, 544, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_ptr", _, 0, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_row_stride", _, 48, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_batch_stride", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_head_stride", _, 72, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.softmax_lse_ptr", _, 160, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.unpadded_lse", _, 464, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.total_q", _, 212, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_ptr", _, 8, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_row_stride", _, 56, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_batch_stride", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_head_stride", _, 80, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h_h_k_ratio", _, 104, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_ptr", _, 16, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_row_stride", _, 64, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_batch_stride", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_head_stride", _, 88, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dsoftmax_sum", _, 624, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q_rounded", _, 196, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_accum_ptr", _, 504, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d_rounded", _, 204, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_q", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.deterministic", _, 632, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_accum_split_stride", _, 640, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dk_ptr", _, 488, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dk_row_stride", _, 584, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dk_batch_stride", _, 560, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dk_head_stride", _, 608, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dv_ptr", _, 496, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dv_row_stride", _, 592, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dv_batch_stride", _, 568, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dv_head_stride", _, 616, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_k", _, 232, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.alibi_slopes_ptr", _, 448, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.alibi_slopes_batch_stride", _, 456, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

set_option maxHeartbeats 1600000 in
theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec,
    flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact ⟨rfl, by
        dsimp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withBuffer,
          Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all,
          Tolerance.elementMetByEqual]
        norm_num⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  cases hcl

set_option maxHeartbeats 4000000 in
private theorem write_view_pos_of_holds :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat),
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      w.elem.view = 1 ∨ w.elem.view = 2 := by
  intro w hw L M₀ cuts cid t iter hgd
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr rfl
  nomatch hw

private theorem hasBuffer_false_of_dk_dv (L : Launch 𝕜) {sz : Sizes} {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : Nat} (hk : k = 1 ∨ k = 2) {o} (ho : layout.outputs[k]? = some o) :
    o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hk with rfl | rfl <;> (
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho
    injection ho with ho'; subst ho'; rfl)

/-- Unconditional `output_places` (`OutputPlaces`): all `d = 1` (`dq_accum`) writes are vacuous,
and `dk`/`dv` (`view = 1, 2`) have `BufferCell = False`. -/
theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  apply summary.outputPlaces_of_paddingApart (memSpec (𝕜 := 𝕜))
  intro w hw L M₀ sz _ _ cuts _ _ _ _ _ layout hlay o ho _ _ _ _ _ cid t iter _ _ _ _ _ hgd _ _ hbcell
  rcases write_view_pos_of_holds w hw L M₀ cuts cid t iter hgd with hv | hv
  all_goals (
    dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
    injection hlay with hl; subst hl
    rw [hv] at ho
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho
    injection ho with ho'; subst ho'
    rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
    · injection hbuf with hn; subst hn; nomatch hdims
    · nomatch halloc)


/-! ## 4. Lowered Precondition Extraction, `BatchFacts`, & `Safe3162` -/

/-- Host-enforced launch, pointer-alignment, stride-divisibility, and varlen `cu_seqlens` invariants
guaranteed by `mha_bwd` / `mha_varlen_bwd` (`flash_api.cpp:83–97, :232–246, :855–869, :921–929, :954–970, :992, :1077–1106, :1188–1203`,
`flash_bwd_launch_template.h:77–80`, `flash_attn_interface.py:1435`; commit `f00238c14`). -/
def HostPreSafe (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  (0 < sz.Hk) ∧
  (0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31) ∧
  (0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ 31) ∧
  (paramInt L 632 .w8 ≤ 1) ∧
  (paramInt L 632 .w8 ≠ 0 → L.nctaid.x ≤ 132) ∧
  (paramInt L 224 .w64 = 0 ↔ paramInt L 232 .w64 = 0) ∧
  (paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧
   paramInt L 16 .w64 % 16 = 0 ∧ paramInt L 472 .w64 % 16 = 0 ∧
   paramInt L 488 .w64 % 16 = 0 ∧ paramInt L 496 .w64 % 16 = 0) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 24 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 48 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 72 .w64)) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 32 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 56 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 80 .w64)) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 40 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 64 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 88 .w64)) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 528 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 536 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 544 .w64)) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 560 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 584 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 608 .w64)) ∧
  ((8 : ℤ) ∣ signedBits .w64 (paramInt L 568 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 592 .w64) ∧
   (8 : ℤ) ∣ signedBits .w64 (paramInt L 616 .w64)) ∧
  (paramInt L 224 .w64 ≠ 0 →
    paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
    ∀ b : Fin sz.B, ∀ z0 z1 : ℤ,
      MemRead.intAt? M₀ (paramInt L 224 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some z0 →
      MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 = some z1 →
      0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1 ∧
      signedBits .w32 z1 ≤ paramInt L 212 .w32) ∧
  (paramInt L 232 .w64 ≠ 0 →
    paramInt L 232 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
    ∀ b : Fin sz.B, ∀ z0 z1 : ℤ,
      MemRead.intAt? M₀ (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some z0 →
      MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 = some z1 →
      0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1)

/-- Safe domain avoiding upstream Issue #3162 (`mulWide.s32` overflow on `softmax_lse`)
together with the host-enforced `mha_bwd` / `mha_varlen_bwd` launch invariants (`HostPreSafe`). -/
def Safe3162 (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 < 2 ^ 31 ∧
  (paramInt L 224 .w64 ≠ 0 → (sz.Hk * sz.G : ℤ) * paramInt L 212 .w32 < 2 ^ 31) ∧
  HostPreSafe L M₀ sz

private def batchCuQ0 (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 224 .w64 = 0 then 0
  else match MemRead.intAt? M₀ (paramInt L 224 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private def batchCuK0 (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 232 .w64 = 0 then 0
  else match MemRead.intAt? M₀ (paramInt L 232 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private structure BatchFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (b : Fin sz.B) : Prop where
  hq_cap     : sz.seqlen_q b ≤ 131072
  hlk_cap    : sz.seqlen_k b ≤ 131072
  hq_le      : (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32
  hlk_le     : (sz.seqlen_k b : ℤ) ≤ paramInt L 184 .w32
  hq_eq      : paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hlk_eq     : paramInt L 232 .w64 = 0 → (sz.seqlen_k b : ℤ) = paramInt L 184 .w32
  hcu_q_bnd  : 0 ≤ batchCuQ0 L M₀ b.1 ∧ batchCuQ0 L M₀ b.1 < 2 ^ 31
  hcu_q_full : paramInt L 224 .w64 ≠ 0 →
    ∃ cu1 : ℤ,
      paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
      batchCuQ0 L M₀ b.1 ≤ cu1 ∧ cu1 ≤ paramInt L 212 .w32 ∧
      0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ 31 ∧
      MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuQ0 L M₀ b.1)) ∧
      MemRead.load M₀ (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int cu1) ∧
      cu1 - batchCuQ0 L M₀ b.1 = (sz.seqlen_q b : ℤ)
  hcu_k_bnd  : 0 ≤ batchCuK0 L M₀ b.1 ∧ batchCuK0 L M₀ b.1 < 2 ^ 31
  hcu_k_full : paramInt L 232 .w64 ≠ 0 →
    ∃ ck1 : ℤ,
      paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
      batchCuK0 L M₀ b.1 ≤ ck1 ∧ ck1 < 2 ^ 31 ∧
      MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuK0 L M₀ b.1)) ∧
      MemRead.load M₀ (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int ck1) ∧
      ck1 - batchCuK0 L M₀ b.1 = (sz.seqlen_k b : ℤ)

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hcy_lim   : L.nctaid.y < 2 ^ 16
  hcz_lim   : L.nctaid.z < 2 ^ 16
  hgx       : (paramInt L 632 .w8 ≠ 0 → 0 < L.nctaid.x ∧ L.nctaid.x ≤ 132) ∧
              (paramInt L 632 .w8 = 0 → (L.nctaid.x : ℤ) = (paramInt L 184 .w32 + 127) / 128)
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.Hk * sz.G
  hload_0 : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0  : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hbnd_0  : 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ Width.w64.bits
  hload_8 : MemRead.load L.param 8 .w64 = some (.int (paramInt L 8 .w64))
  hint_8  : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64)
  hbnd_8  : 0 ≤ paramInt L 8 .w64 ∧ paramInt L 8 .w64 < 2 ^ Width.w64.bits
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (paramInt L 16 .w64))
  hint_16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  hbnd_16  : 0 ≤ paramInt L 16 .w64 ∧ paramInt L 16 .w64 < 2 ^ Width.w64.bits
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24  : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hbnd_24  : 0 ≤ paramInt L 24 .w64 ∧ paramInt L 24 .w64 < 2 ^ Width.w64.bits
  hload_32 : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32  : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hbnd_32  : 0 ≤ paramInt L 32 .w64 ∧ paramInt L 32 .w64 < 2 ^ Width.w64.bits
  hload_40 : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40  : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hbnd_40  : 0 ≤ paramInt L 40 .w64 ∧ paramInt L 40 .w64 < 2 ^ Width.w64.bits
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48  : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hbnd_48  : 0 ≤ paramInt L 48 .w64 ∧ paramInt L 48 .w64 < 2 ^ Width.w64.bits
  hload_56 : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hint_56  : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hbnd_56  : 0 ≤ paramInt L 56 .w64 ∧ paramInt L 56 .w64 < 2 ^ Width.w64.bits
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hbnd_64  : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hload_72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72  : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hbnd_72  : 0 ≤ paramInt L 72 .w64 ∧ paramInt L 72 .w64 < 2 ^ Width.w64.bits
  hload_80 : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80  : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hbnd_80  : 0 ≤ paramInt L 80 .w64 ∧ paramInt L 80 .w64 < 2 ^ Width.w64.bits
  hload_88 : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88  : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hbnd_88  : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hload_96 : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hint_96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hbnd_96  : 0 ≤ paramInt L 96 .w32 ∧ paramInt L 96 .w32 < 2 ^ Width.w32.bits
  hload_104 : MemRead.load L.param 104 .w32 = some (.int (paramInt L 104 .w32))
  hint_104  : MemRead.intAt? L.param 104 .w32 = some (paramInt L 104 .w32)
  hbnd_104  : 0 ≤ paramInt L 104 .w32 ∧ paramInt L 104 .w32 < 2 ^ Width.w32.bits
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hbnd_160  : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ Width.w64.bits
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hbnd_176  : 0 ≤ paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ Width.w32.bits
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hbnd_180  : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ Width.w32.bits
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hint_184  : MemRead.intAt? L.param 184 .w32 = some (paramInt L 184 .w32)
  hbnd_184  : 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ Width.w32.bits
  hload_188 : MemRead.load L.param 188 .w32 = some (.int (paramInt L 188 .w32))
  hint_188  : MemRead.intAt? L.param 188 .w32 = some (paramInt L 188 .w32)
  hbnd_188  : 0 ≤ paramInt L 188 .w32 ∧ paramInt L 188 .w32 < 2 ^ Width.w32.bits
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hint_196  : MemRead.intAt? L.param 196 .w32 = some (paramInt L 196 .w32)
  hbnd_196  : 0 ≤ paramInt L 196 .w32 ∧ paramInt L 196 .w32 < 2 ^ Width.w32.bits
  hload_204 : MemRead.load L.param 204 .w32 = some (.int (paramInt L 204 .w32))
  hint_204  : MemRead.intAt? L.param 204 .w32 = some (paramInt L 204 .w32)
  hbnd_204  : 0 ≤ paramInt L 204 .w32 ∧ paramInt L 204 .w32 < 2 ^ Width.w32.bits
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hint_212  : MemRead.intAt? L.param 212 .w32 = some (paramInt L 212 .w32)
  hbnd_212  : 0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ Width.w32.bits
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hbnd_224  : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ Width.w64.bits
  hload_232 : MemRead.load L.param 232 .w64 = some (.int (paramInt L 232 .w64))
  hint_232  : MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64)
  hbnd_232  : 0 ≤ paramInt L 232 .w64 ∧ paramInt L 232 .w64 < 2 ^ Width.w64.bits
  hload_240 : MemRead.load L.param 240 .w64 = some (.int (paramInt L 240 .w64))
  hint_240  : MemRead.intAt? L.param 240 .w64 = some (paramInt L 240 .w64)
  hbnd_240  : 0 ≤ paramInt L 240 .w64 ∧ paramInt L 240 .w64 < 2 ^ Width.w64.bits
  hload_248 : MemRead.load L.param 248 .w64 = some (.int (paramInt L 248 .w64))
  hint_248  : MemRead.intAt? L.param 248 .w64 = some (paramInt L 248 .w64)
  hbnd_248  : 0 ≤ paramInt L 248 .w64 ∧ paramInt L 248 .w64 < 2 ^ Width.w64.bits
  hload_264 : MemRead.load L.param 264 .w64 = some (.int (paramInt L 264 .w64))
  hint_264  : MemRead.intAt? L.param 264 .w64 = some (paramInt L 264 .w64)
  hbnd_264  : 0 ≤ paramInt L 264 .w64 ∧ paramInt L 264 .w64 < 2 ^ Width.w64.bits
  hload_464 : MemRead.load L.param 464 .w8 = some (.int (paramInt L 464 .w8))
  hint_464  : MemRead.intAt? L.param 464 .w8 = some (paramInt L 464 .w8)
  hbnd_464  : 0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 < 2 ^ Width.w8.bits
  hload_472 : MemRead.load L.param 472 .w64 = some (.int (paramInt L 472 .w64))
  hint_472  : MemRead.intAt? L.param 472 .w64 = some (paramInt L 472 .w64)
  hbnd_472  : 0 ≤ paramInt L 472 .w64 ∧ paramInt L 472 .w64 < 2 ^ Width.w64.bits
  hload_488 : MemRead.load L.param 488 .w64 = some (.int (paramInt L 488 .w64))
  hint_488  : MemRead.intAt? L.param 488 .w64 = some (paramInt L 488 .w64)
  hbnd_488  : 0 ≤ paramInt L 488 .w64 ∧ paramInt L 488 .w64 < 2 ^ Width.w64.bits
  hload_496 : MemRead.load L.param 496 .w64 = some (.int (paramInt L 496 .w64))
  hint_496  : MemRead.intAt? L.param 496 .w64 = some (paramInt L 496 .w64)
  hbnd_496  : 0 ≤ paramInt L 496 .w64 ∧ paramInt L 496 .w64 < 2 ^ Width.w64.bits
  hload_504 : MemRead.load L.param 504 .w64 = some (.int (paramInt L 504 .w64))
  hint_504  : MemRead.intAt? L.param 504 .w64 = some (paramInt L 504 .w64)
  hbnd_504  : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ Width.w64.bits
  hload_528 : MemRead.load L.param 528 .w64 = some (.int (paramInt L 528 .w64))
  hint_528  : MemRead.intAt? L.param 528 .w64 = some (paramInt L 528 .w64)
  hbnd_528  : 0 ≤ paramInt L 528 .w64 ∧ paramInt L 528 .w64 < 2 ^ Width.w64.bits
  hload_536 : MemRead.load L.param 536 .w64 = some (.int (paramInt L 536 .w64))
  hint_536  : MemRead.intAt? L.param 536 .w64 = some (paramInt L 536 .w64)
  hbnd_536  : 0 ≤ paramInt L 536 .w64 ∧ paramInt L 536 .w64 < 2 ^ Width.w64.bits
  hload_544 : MemRead.load L.param 544 .w64 = some (.int (paramInt L 544 .w64))
  hint_544  : MemRead.intAt? L.param 544 .w64 = some (paramInt L 544 .w64)
  hbnd_544  : 0 ≤ paramInt L 544 .w64 ∧ paramInt L 544 .w64 < 2 ^ Width.w64.bits
  hload_560 : MemRead.load L.param 560 .w64 = some (.int (paramInt L 560 .w64))
  hint_560  : MemRead.intAt? L.param 560 .w64 = some (paramInt L 560 .w64)
  hbnd_560  : 0 ≤ paramInt L 560 .w64 ∧ paramInt L 560 .w64 < 2 ^ Width.w64.bits
  hload_568 : MemRead.load L.param 568 .w64 = some (.int (paramInt L 568 .w64))
  hint_568  : MemRead.intAt? L.param 568 .w64 = some (paramInt L 568 .w64)
  hbnd_568  : 0 ≤ paramInt L 568 .w64 ∧ paramInt L 568 .w64 < 2 ^ Width.w64.bits
  hload_584 : MemRead.load L.param 584 .w64 = some (.int (paramInt L 584 .w64))
  hint_584  : MemRead.intAt? L.param 584 .w64 = some (paramInt L 584 .w64)
  hbnd_584  : 0 ≤ paramInt L 584 .w64 ∧ paramInt L 584 .w64 < 2 ^ Width.w64.bits
  hload_592 : MemRead.load L.param 592 .w64 = some (.int (paramInt L 592 .w64))
  hint_592  : MemRead.intAt? L.param 592 .w64 = some (paramInt L 592 .w64)
  hbnd_592  : 0 ≤ paramInt L 592 .w64 ∧ paramInt L 592 .w64 < 2 ^ Width.w64.bits
  hload_608 : MemRead.load L.param 608 .w64 = some (.int (paramInt L 608 .w64))
  hint_608  : MemRead.intAt? L.param 608 .w64 = some (paramInt L 608 .w64)
  hbnd_608  : 0 ≤ paramInt L 608 .w64 ∧ paramInt L 608 .w64 < 2 ^ Width.w64.bits
  hload_616 : MemRead.load L.param 616 .w64 = some (.int (paramInt L 616 .w64))
  hint_616  : MemRead.intAt? L.param 616 .w64 = some (paramInt L 616 .w64)
  hbnd_616  : 0 ≤ paramInt L 616 .w64 ∧ paramInt L 616 .w64 < 2 ^ Width.w64.bits
  hload_624 : MemRead.load L.param 624 .w64 = some (.int (paramInt L 624 .w64))
  hint_624  : MemRead.intAt? L.param 624 .w64 = some (paramInt L 624 .w64)
  hbnd_624  : 0 ≤ paramInt L 624 .w64 ∧ paramInt L 624 .w64 < 2 ^ Width.w64.bits
  hload_632 : MemRead.load L.param 632 .w8 = some (.int (paramInt L 632 .w8))
  hint_632  : MemRead.intAt? L.param 632 .w8 = some (paramInt L 632 .w8)
  hbnd_632  : 0 ≤ paramInt L 632 .w8 ∧ paramInt L 632 .w8 < 2 ^ Width.w8.bits
  hload_640 : MemRead.load L.param 640 .w64 = some (.int (paramInt L 640 .w64))
  hint_640  : MemRead.intAt? L.param 640 .w64 = some (paramInt L 640 .w64)
  hbnd_640  : 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ Width.w64.bits
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_g       : paramInt L 104 .w32 = (sz.G : ℤ) ∧ (sz.G : ℤ) < 2 ^ 31
  h_hk_pos  : 0 < sz.Hk
  h_d       : sz.D = 128
  h_p180    : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  h_p184    : paramInt L 184 .w32 = (sz.Lk : ℤ) ∧ 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ 31
  h_zeros   : paramInt L 248 .w64 = 0 ∧ paramInt L 240 .w64 = 0 ∧ paramInt L 264 .w64 = 0 ∧ paramInt L 188 .w32 = 0
  h_p464    : paramInt L 464 .w8 = (if paramInt L 224 .w64 ≠ 0 then 1 else 0)
  h_cu_iff  : paramInt L 224 .w64 = 0 ↔ paramInt L 232 .w64 = 0
  h_p632    : 0 ≤ paramInt L 632 .w8 ∧ paramInt L 632 .w8 ≤ 1
  hp_align  : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧
              paramInt L 16 .w64 % 16 = 0 ∧ paramInt L 472 .w64 % 16 = 0 ∧
              paramInt L 488 .w64 % 16 = 0 ∧ paramInt L 496 .w64 % 16 = 0
  hs_q      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 24 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 48 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 72 .w64)
  hs_k      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 32 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 56 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 80 .w64)
  hs_v      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 40 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 64 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 88 .w64)
  hs_do     : (8 : ℤ) ∣ signedBits .w64 (paramInt L 528 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 536 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 544 .w64)
  hs_dk     : (8 : ℤ) ∣ signedBits .w64 (paramInt L 560 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 584 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 608 .w64)
  hs_dv     : (8 : ℤ) ∣ signedBits .w64 (paramInt L 568 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 592 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 616 .w64)
  h_even_mn : paramInt L 224 .w64 = 0 ∧ paramInt L 232 .w64 = 0 ∧ paramInt L 180 .w32 % 64 = 0 ∧ paramInt L 184 .w32 % 128 = 0
  h_batch   : ∀ b : Fin sz.B, BatchFacts L M₀ sz b

set_option maxHeartbeats 16000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hHost : HostPreSafe L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  rcases hHost with ⟨h_hk_pos, h_p180, hp212_bnd, h_p632_le1, hgx_det_132, h_cu_iff,
    hp_align, hs_q, hs_k, hs_v, hs_do, hs_dk, hs_dv, hhost_cu_q, hhost_cu_k⟩
  have hntid : L.ntid = some ⟨256, 1, 1⟩ := hL.1
  have hcx_lim : L.nctaid.x < 2 ^ 31 := hL.2.2.1
  have hcy_lim : L.nctaid.y < 2 ^ 16 := hL.2.2.2.1
  have hcz_lim : L.nctaid.z < 2 ^ 16 := hL.2.2.2.2.1
  have p0 := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have p8 := hL.intParam_facts (off := 8) (w := .w64) (by decide) (by decide)
  have p16 := hL.intParam_facts (off := 16) (w := .w64) (by decide) (by decide)
  have p24 := hL.intParam_facts (off := 24) (w := .w64) (by decide) (by decide)
  have p32 := hL.intParam_facts (off := 32) (w := .w64) (by decide) (by decide)
  have p40 := hL.intParam_facts (off := 40) (w := .w64) (by decide) (by decide)
  have p48 := hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)
  have p56 := hL.intParam_facts (off := 56) (w := .w64) (by decide) (by decide)
  have p64 := hL.intParam_facts (off := 64) (w := .w64) (by decide) (by decide)
  have p72 := hL.intParam_facts (off := 72) (w := .w64) (by decide) (by decide)
  have p80 := hL.intParam_facts (off := 80) (w := .w64) (by decide) (by decide)
  have p88 := hL.intParam_facts (off := 88) (w := .w64) (by decide) (by decide)
  have p96 := hL.intParam_facts (off := 96) (w := .w32) (by decide) (by decide)
  have p104 := hL.intParam_facts (off := 104) (w := .w32) (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p184 := hL.intParam_facts (off := 184) (w := .w32) (by decide) (by decide)
  have p188 := hL.intParam_facts (off := 188) (w := .w32) (by decide) (by decide)
  have p196 := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p212 := hL.intParam_facts (off := 212) (w := .w32) (by decide) (by decide)
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p240 := hL.intParam_facts (off := 240) (w := .w64) (by decide) (by decide)
  have p248 := hL.intParam_facts (off := 248) (w := .w64) (by decide) (by decide)
  have p264 := hL.intParam_facts (off := 264) (w := .w64) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8) (by decide) (by decide)
  have p472 := hL.intParam_facts (off := 472) (w := .w64) (by decide) (by decide)
  have p488 := hL.intParam_facts (off := 488) (w := .w64) (by decide) (by decide)
  have p496 := hL.intParam_facts (off := 496) (w := .w64) (by decide) (by decide)
  have p504 := hL.intParam_facts (off := 504) (w := .w64) (by decide) (by decide)
  have p528 := hL.intParam_facts (off := 528) (w := .w64) (by decide) (by decide)
  have p536 := hL.intParam_facts (off := 536) (w := .w64) (by decide) (by decide)
  have p544 := hL.intParam_facts (off := 544) (w := .w64) (by decide) (by decide)
  have p560 := hL.intParam_facts (off := 560) (w := .w64) (by decide) (by decide)
  have p568 := hL.intParam_facts (off := 568) (w := .w64) (by decide) (by decide)
  have p584 := hL.intParam_facts (off := 584) (w := .w64) (by decide) (by decide)
  have p592 := hL.intParam_facts (off := 592) (w := .w64) (by decide) (by decide)
  have p608 := hL.intParam_facts (off := 608) (w := .w64) (by decide) (by decide)
  have p616 := hL.intParam_facts (off := 616) (w := .w64) (by decide) (by decide)
  have p624 := hL.intParam_facts (off := 624) (w := .w64) (by decide) (by decide)
  have p632 := hL.intParam_facts (off := 632) (w := .w8) (by decide) (by decide)
  have p640 := hL.intParam_facts (off := 640) (w := .w64) (by decide) (by decide)
  obtain ⟨hPre, hInputs⟩ := hpre
  have hq_cap_all := hPre.2.2.2.2.2.2.2.2.2.2.2.1
  have hlk_cap_all := hPre.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec,
    Spec.Lowering.lower] at hInputs
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hInputs
  rcases hInputs with ⟨_c0, _c1, _c2, c3, c4, _c5, _c6, _c7, _c8, _c9, _c10, _c11, _c12, _c13,
    _c14, _c15, c16, c17, c18, c19, c20, c21, c22, c23, _c24, _c25, c26, _c27, _c28, _c29,
    c30, c31, c32, c33, _c34, _c35, _c36, _c37, _c38, c39, c40, _c41⟩
  have h100_some : ∃ z, MemRead.intAt? L.param 100 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 100 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c19
    · exact ⟨z, rfl⟩
  obtain ⟨z100, h100⟩ := h100_some
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c21
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  have p232 : MemRead.load L.param 232 .w64 = some (.int (paramInt L 232 .w64)) ∧
      MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64) ∧
      0 ≤ paramInt L 232 .w64 ∧ paramInt L 232 .w64 < 2 ^ Width.w64.bits := by
    have hz : MemRead.intAt? L.param 232 .w64 = some 0 := by
      cases h : MemRead.intAt? L.param 232 .w64 with
      | none => exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h] at c40
      | some z =>
        suffices z = 0 by subst this; rfl
        by_contra hne
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h, hne] at c40
    have hp : paramInt L 232 .w64 = 0 := by simp [paramInt, Mem.intAt?, hz]
    have hi : MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64) := hp ▸ hz
    exact ⟨load_of_intAt? hi, hi, by omega, by rw [hp]; decide⟩
  have h442_some : ∃ z, MemRead.intAt? L.param 442 .w8 = some z := by
    rcases h : MemRead.intAt? L.param 442 .w8 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c31
    · exact ⟨z, rfl⟩
  obtain ⟨z442, h442⟩ := h442_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0.2.1, p8.2.1, p16.2.1, p24.2.1, p32.2.1, p40.2.1, p48.2.1, p56.2.1, p64.2.1, p72.2.1, p80.2.1, p88.2.1, p96.2.1, p104.2.1, p160.2.1, p176.2.1, p180.2.1, p184.2.1, p188.2.1, p196.2.1, p204.2.1, p212.2.1, p224.2.1, p240.2.1, p248.2.1, p264.2.1, p464.2.1, p472.2.1, p488.2.1, p496.2.1, p504.2.1, p528.2.1, p536.2.1, p544.2.1, p560.2.1, p568.2.1, p584.2.1, p592.2.1, p608.2.1, p616.2.1, p624.2.1, p632.2.1, p640.2.1, p232.2.1, h442, h100, h192] at c16 c17 c18 c19 c20 c21 c26 c30 c31 c32 c33 c39 c40
  have c18' : signedBits .w32 (paramInt L 96 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    push_cast at c18 ⊢; exact c18
  obtain ⟨h_lk_31, h_lk_eq⟩ := signedBits_eq_of_nonneg p184.2.2.1 p184.2.2.2 (Nat.cast_nonneg sz.Lk) c16
  obtain ⟨h_b_31, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (Nat.cast_nonneg sz.B) c17
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (Nat.cast_nonneg (sz.Hk * sz.G)) c18'
  obtain ⟨_, h_g_eq⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg sz.G) c20
  have h_d : sz.D = 128 := by omega
  have h_p180_sb : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 :=
    signedBits_w32_of_lt h_p180.2
  have h_p184 : paramInt L 184 .w32 = (sz.Lk : ℤ) ∧ 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ 31 := by
    simp only [Width.bits, Nat.reduceSub] at h_lk_31; exact ⟨h_lk_eq, by omega, h_lk_31⟩
  have h_p188_0 : paramInt L 188 .w32 = 0 :=
    (signedBits_zero_iff_of_fits p188.2.2.1 p188.2.2.2).mp c30.2.2.2
  have h_zeros : paramInt L 248 .w64 = 0 ∧ paramInt L 240 .w64 = 0 ∧ paramInt L 264 .w64 = 0 ∧ paramInt L 188 .w32 = 0 :=
    ⟨c30.1, c30.2.1, c30.2.2.1, h_p188_0⟩
  have h_p464 : paramInt L 464 .w8 = (if paramInt L 224 .w64 ≠ 0 then 1 else 0) := by
    split_ifs at c26 ⊢ <;> omega
  have h_p632 : 0 ≤ paramInt L 632 .w8 ∧ paramInt L 632 .w8 ≤ 1 := ⟨p632.2.2.1, h_p632_le1⟩
  have hgy : L.nctaid.y = sz.B := by omega
  have hgz : L.nctaid.z = sz.Hk * sz.G := by omega
  have h_lk_sb : signedBits .w32 (paramInt L 184 .w32) = paramInt L 184 .w32 :=
    signedBits_w32_of_lt h_p184.2.2
  have hgx : (paramInt L 632 .w8 ≠ 0 → 0 < L.nctaid.x ∧ L.nctaid.x ≤ 132) ∧
      (paramInt L 632 .w8 = 0 → (L.nctaid.x : ℤ) = (paramInt L 184 .w32 + 127) / 128) := by
    refine ⟨fun h632 => ⟨?_, hgx_det_132 h632⟩, fun h632 => ?_⟩
    · rcases c32 with ⟨_, hpos⟩ | h0
      · exact Nat.cast_pos.mp hpos
      · exact absurd h0 h632
    · rcases c33.1 with hne | ⟨_, heq⟩
      · exact absurd h632 hne
      · rw [h_lk_sb, show paramInt L 184 .w32 + 128 - 1 = paramInt L 184 .w32 + 127 by ring,
            Int.tdiv_eq_ediv_of_nonneg (by omega)] at heq
        exact heq
  have hp212_31 : paramInt L 212 .w32 < 2 ^ 31 := hp212_bnd.2
  have hp212_sb : signedBits .w32 (paramInt L 212 .w32) = paramInt L 212 .w32 :=
    signedBits_w32_of_lt hp212_bnd.2
  have h_emn : paramInt L 224 .w64 = 0 ∧ paramInt L 232 .w64 = 0 ∧
      paramInt L 180 .w32 % 64 = 0 ∧ paramInt L 184 .w32 % 128 = 0 := by
    rcases c40 with ⟨hcq, hck, hmk, hmq⟩
    have hm_q : paramInt L 180 .w32 % 64 = 0 :=
      Int.emod_eq_zero_of_dvd ((dvd_signedBits_w32 (by decide)).mp hmq)
    have hm_k : paramInt L 184 .w32 % 128 = 0 :=
      Int.emod_eq_zero_of_dvd ((dvd_signedBits_w32 (by decide)).mp hmk)
    exact ⟨hcq, hck, hm_q, hm_k⟩
  have h_batch : ∀ b : Fin sz.B, BatchFacts L M₀ sz b := by
    intro b
    have hq_cap : sz.seqlen_q b ≤ 131072 := (hq_cap_all b).2
    have hlk_cap : sz.seqlen_k b ≤ 131072 := (hlk_cap_all b).2
    have hc3_b := c3 ⟨b, ⟨⟩⟩
    have hc4_b := c4 ⟨b, ⟨⟩⟩
    have hc22_b := c22 ⟨b, ⟨⟩⟩
    have hc23_b := c23 ⟨b, ⟨⟩⟩
    have hcu_q_mem : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 := by
      intro h224; have := (hhost_cu_q h224).1; have := b.isLt; omega
    have hcu_k_mem : paramInt L 232 .w64 ≠ 0 → paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 := by
      intro h232; have := (hhost_cu_k h232).1; have := b.isLt; omega
    have hcu_q_data : (paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
        (paramInt L 224 .w64 ≠ 0 →
          ∃ cu1 : ℤ,
            paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
            0 ≤ batchCuQ0 L M₀ b.1 ∧ batchCuQ0 L M₀ b.1 ≤ cu1 ∧ cu1 ≤ paramInt L 212 .w32 ∧
            MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuQ0 L M₀ b.1)) ∧
            MemRead.load M₀ (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int cu1) ∧
            cu1 - batchCuQ0 L M₀ b.1 = (sz.seqlen_q b : ℤ) ∧
            (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32) := by
      by_cases h224 : paramInt L 224 .w64 = 0
      · refine ⟨fun _ => ?_, fun h => absurd h224 h⟩
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, h224, h_p180_sb] at hc3_b
        omega
      · refine ⟨fun h => absurd h h224, fun _ => ?_⟩
        have hm := hcu_q_mem h224
        have hp0_nn : ¬ (paramInt L 224 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p224.2.2.1; omega
        have hp1_nn : ¬ (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by have := p224.2.2.1; push_cast; omega
        have heq_p1 : (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
        rcases hi0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | z0
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h224, hp0_nn, hp1_nn, heq_p1, hi0] at hc3_b
          rcases hi1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1 <;> simp [hi1] at hc3_b
        · rcases hi1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1
          · exfalso
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h224, hp0_nn, hp1_nn, heq_p1, hi0, hi1] at hc3_b
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p212.2.1, p180.2.1, h224, hp0_nn, hp1_nn, heq_p1, hi0, hi1, h_p180_sb, hp212_sb] at hc3_b hc22_b
            have h22_sub : signedBits .w32 z1 - signedBits .w32 z0 ≤ paramInt L 180 .w32 := hc22_b
            obtain ⟨hz0_nn, hz01, hz1_212⟩ := (hhost_cu_q h224).2 b z0 z1 hi0 hi1
            have h22_ineq : 0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1 ∧
                signedBits .w32 z1 ≤ paramInt L 212 .w32 ∧
                signedBits .w32 z1 - signedBits .w32 z0 ≤ paramInt L 180 .w32 :=
              ⟨hz0_nn, hz01, hz1_212, h22_sub⟩
            obtain ⟨hl0, hz0_0, hz0_32⟩ := load_of_intAt?_fits hM hi0
            obtain ⟨hl1, hz1_0, hz1_32⟩ := load_of_intAt?_fits hM hi1
            obtain ⟨hz0_31, hsb0⟩ := (signedBits_nonneg_iff_of_fits hz0_0 hz0_32).mp h22_ineq.1
            obtain ⟨hz1_31, hsb1⟩ := (signedBits_nonneg_iff_of_fits hz1_0 hz1_32).mp (le_trans h22_ineq.1 h22_ineq.2.1)
            have hmul_eq0 : (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 224 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
            have hmul_eq1 : (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat = (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by congr 1; ring
            have hbcu0 : batchCuQ0 L M₀ b.1 = z0 := by simp [batchCuQ0, h224, hmul_eq0, hi0, hsb0]
            exact ⟨z1, hm, by omega, by omega, by omega, by rwa [hmul_eq0, hbcu0], by rwa [hmul_eq1], by omega, by omega⟩
    have hcu_k_data : (paramInt L 232 .w64 = 0 → (sz.seqlen_k b : ℤ) = paramInt L 184 .w32) ∧
        (paramInt L 232 .w64 ≠ 0 →
          ∃ ck1 : ℤ,
            paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
            0 ≤ batchCuK0 L M₀ b.1 ∧ batchCuK0 L M₀ b.1 ≤ ck1 ∧ ck1 < 2 ^ 31 ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuK0 L M₀ b.1)) ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int ck1) ∧
            ck1 - batchCuK0 L M₀ b.1 = (sz.seqlen_k b : ℤ) ∧
            (sz.seqlen_k b : ℤ) ≤ paramInt L 184 .w32) := by
      by_cases h232 : paramInt L 232 .w64 = 0
      · refine ⟨fun _ => ?_, fun h => absurd h232 h⟩
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, p184.2.1, h232, h_lk_sb] at hc4_b
        omega
      · refine ⟨fun h => absurd h h232, fun _ => ?_⟩
        have hm := hcu_k_mem h232
        have hp0_nn : ¬ (paramInt L 232 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p232.2.2.1; omega
        have hp1_nn : ¬ (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by have := p232.2.2.1; push_cast; omega
        have heq_p1 : (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
        rcases hi0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | z0
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, h232, hp0_nn, hp1_nn, heq_p1, hi0] at hc4_b
          rcases hi1 : MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1 <;> simp [hi1] at hc4_b
        · rcases hi1 : MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1
          · exfalso
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, h232, hp0_nn, hp1_nn, heq_p1, hi0, hi1] at hc4_b
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, p184.2.1, h232, hp0_nn, hp1_nn, heq_p1, hi0, hi1, h_lk_sb] at hc4_b hc23_b
            have h23_sub : signedBits .w32 z1 - signedBits .w32 z0 ≤ paramInt L 184 .w32 := hc23_b
            obtain ⟨hz0_nn, hz01⟩ := (hhost_cu_k h232).2 b z0 z1 hi0 hi1
            have h23_ineq : 0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1 ∧
                signedBits .w32 z1 - signedBits .w32 z0 ≤ paramInt L 184 .w32 :=
              ⟨hz0_nn, hz01, h23_sub⟩
            obtain ⟨hl0, hz0_0, hz0_32⟩ := load_of_intAt?_fits hM hi0
            obtain ⟨hl1, hz1_0, hz1_32⟩ := load_of_intAt?_fits hM hi1
            obtain ⟨hz0_31, hsb0⟩ := (signedBits_nonneg_iff_of_fits hz0_0 hz0_32).mp h23_ineq.1
            obtain ⟨hz1_31, hsb1⟩ := (signedBits_nonneg_iff_of_fits hz1_0 hz1_32).mp (le_trans h23_ineq.1 h23_ineq.2.1)
            simp only [Width.bits, Nat.reduceSub] at hz1_31
            have hmul_eq0 : (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
            have hmul_eq1 : (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by congr 1; ring
            have hbck0 : batchCuK0 L M₀ b.1 = z0 := by simp [batchCuK0, h232, hmul_eq0, hi0, hsb0]
            exact ⟨z1, hm, by omega, by omega, hz1_31, by rwa [hmul_eq0, hbck0], by rwa [hmul_eq1], by omega, by omega⟩
    have hq_le : (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 := by
      by_cases h224 : paramInt L 224 .w64 = 0
      · rw [hcu_q_data.1 h224]
      · obtain ⟨_, _, _, _, _, _, _, _, hle⟩ := hcu_q_data.2 h224; exact hle
    have hlk_le : (sz.seqlen_k b : ℤ) ≤ paramInt L 184 .w32 := by
      by_cases h232 : paramInt L 232 .w64 = 0
      · rw [hcu_k_data.1 h232]
      · obtain ⟨_, _, _, _, _, _, _, _, hle⟩ := hcu_k_data.2 h232; exact hle
    have hcu_q_bnd : 0 ≤ batchCuQ0 L M₀ b.1 ∧ batchCuQ0 L M₀ b.1 < 2 ^ 31 := by
      by_cases h224 : paramInt L 224 .w64 = 0
      · simp [batchCuQ0, h224]
      · obtain ⟨_, _, h0, hle, hle212, _, _, _, _⟩ := hcu_q_data.2 h224; exact ⟨h0, by omega⟩
    have hcu_k_bnd : 0 ≤ batchCuK0 L M₀ b.1 ∧ batchCuK0 L M₀ b.1 < 2 ^ 31 := by
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp [batchCuK0, h232]
      · obtain ⟨_, _, h0, hle, hlt, _, _, _, _⟩ := hcu_k_data.2 h232; exact ⟨h0, by omega⟩
    exact {
      hq_cap := hq_cap, hlk_cap := hlk_cap, hq_le := hq_le, hlk_le := hlk_le,
      hq_eq := hcu_q_data.1, hlk_eq := hcu_k_data.1,
      hcu_q_bnd := hcu_q_bnd,
      hcu_q_full := fun h224 => by
        obtain ⟨cu1, hm, _, hle, hle212, hl0, hl1, hd, _⟩ := hcu_q_data.2 h224
        exact ⟨cu1, hm, hle, hle212, p212.2.2.1, hp212_31, hl0, hl1, hd⟩,
      hcu_k_bnd := hcu_k_bnd,
      hcu_k_full := fun h232 => by
        obtain ⟨ck1, hm, _, hle, hlt, hl0, hl1, hd, _⟩ := hcu_k_data.2 h232
        exact ⟨ck1, hm, hle, hlt, hl0, hl1, hd⟩
    }
  exact {
    hntid := hntid, hcx_lim := hcx_lim, hcy_lim := hcy_lim, hcz_lim := hcz_lim,
    hgx := hgx, hgy := hgy, hgz := hgz,
    hload_0 := p0.1, hint_0 := p0.2.1, hbnd_0 := p0.2.2,
    hload_8 := p8.1, hint_8 := p8.2.1, hbnd_8 := p8.2.2,
    hload_16 := p16.1, hint_16 := p16.2.1, hbnd_16 := p16.2.2,
    hload_24 := p24.1, hint_24 := p24.2.1, hbnd_24 := p24.2.2,
    hload_32 := p32.1, hint_32 := p32.2.1, hbnd_32 := p32.2.2,
    hload_40 := p40.1, hint_40 := p40.2.1, hbnd_40 := p40.2.2,
    hload_48 := p48.1, hint_48 := p48.2.1, hbnd_48 := p48.2.2,
    hload_56 := p56.1, hint_56 := p56.2.1, hbnd_56 := p56.2.2,
    hload_64 := p64.1, hint_64 := p64.2.1, hbnd_64 := p64.2.2,
    hload_72 := p72.1, hint_72 := p72.2.1, hbnd_72 := p72.2.2,
    hload_80 := p80.1, hint_80 := p80.2.1, hbnd_80 := p80.2.2,
    hload_88 := p88.1, hint_88 := p88.2.1, hbnd_88 := p88.2.2,
    hload_96 := p96.1, hint_96 := p96.2.1, hbnd_96 := p96.2.2,
    hload_104 := p104.1, hint_104 := p104.2.1, hbnd_104 := p104.2.2,
    hload_160 := p160.1, hint_160 := p160.2.1, hbnd_160 := p160.2.2,
    hload_176 := p176.1, hint_176 := p176.2.1, hbnd_176 := p176.2.2,
    hload_180 := p180.1, hint_180 := p180.2.1, hbnd_180 := p180.2.2,
    hload_184 := p184.1, hint_184 := p184.2.1, hbnd_184 := p184.2.2,
    hload_188 := p188.1, hint_188 := p188.2.1, hbnd_188 := p188.2.2,
    hload_196 := p196.1, hint_196 := p196.2.1, hbnd_196 := p196.2.2,
    hload_204 := p204.1, hint_204 := p204.2.1, hbnd_204 := p204.2.2,
    hload_212 := p212.1, hint_212 := p212.2.1, hbnd_212 := p212.2.2,
    hload_224 := p224.1, hint_224 := p224.2.1, hbnd_224 := p224.2.2,
    hload_232 := p232.1, hint_232 := p232.2.1, hbnd_232 := p232.2.2,
    hload_240 := p240.1, hint_240 := p240.2.1, hbnd_240 := p240.2.2,
    hload_248 := p248.1, hint_248 := p248.2.1, hbnd_248 := p248.2.2,
    hload_264 := p264.1, hint_264 := p264.2.1, hbnd_264 := p264.2.2,
    hload_464 := p464.1, hint_464 := p464.2.1, hbnd_464 := p464.2.2,
    hload_472 := p472.1, hint_472 := p472.2.1, hbnd_472 := p472.2.2,
    hload_488 := p488.1, hint_488 := p488.2.1, hbnd_488 := p488.2.2,
    hload_496 := p496.1, hint_496 := p496.2.1, hbnd_496 := p496.2.2,
    hload_504 := p504.1, hint_504 := p504.2.1, hbnd_504 := p504.2.2,
    hload_528 := p528.1, hint_528 := p528.2.1, hbnd_528 := p528.2.2,
    hload_536 := p536.1, hint_536 := p536.2.1, hbnd_536 := p536.2.2,
    hload_544 := p544.1, hint_544 := p544.2.1, hbnd_544 := p544.2.2,
    hload_560 := p560.1, hint_560 := p560.2.1, hbnd_560 := p560.2.2,
    hload_568 := p568.1, hint_568 := p568.2.1, hbnd_568 := p568.2.2,
    hload_584 := p584.1, hint_584 := p584.2.1, hbnd_584 := p584.2.2,
    hload_592 := p592.1, hint_592 := p592.2.1, hbnd_592 := p592.2.2,
    hload_608 := p608.1, hint_608 := p608.2.1, hbnd_608 := p608.2.2,
    hload_616 := p616.1, hint_616 := p616.2.1, hbnd_616 := p616.2.2,
    hload_624 := p624.1, hint_624 := p624.2.1, hbnd_624 := p624.2.2,
    hload_632 := p632.1, hint_632 := p632.2.1, hbnd_632 := p632.2.2,
    hload_640 := p640.1, hint_640 := p640.2.1, hbnd_640 := p640.2.2,
    h_b := ⟨h_b_eq, by simp only [Width.bits, Nat.reduceSub] at h_b_31; omega⟩,
    h_h := ⟨h_h_eq, by simp only [Width.bits, Nat.reduceSub] at h_h_31; omega⟩,
    h_g := ⟨h_g_eq, by have := Nat.le_mul_of_pos_left sz.G h_hk_pos; simp only [Width.bits, Nat.reduceSub] at h_h_31; omega⟩,
    h_hk_pos := h_hk_pos, h_d := h_d, h_p180 := h_p180, h_p184 := h_p184,
    h_zeros := h_zeros, h_p464 := h_p464, h_cu_iff := h_cu_iff, h_p632 := h_p632,
    hp_align := hp_align,
    hs_q := hs_q, hs_k := hs_k, hs_v := hs_v, hs_do := hs_do, hs_dk := hs_dk, hs_dv := hs_dv,
    h_even_mn := h_emn,
    h_batch := h_batch
  }


/-! ## 5. Unconditional `t2`, `outerLoop` (`TripsCounted`), & Shared Spine / W64 DAGs -/

private theorem eval_t2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hcx : cid.x < L.nctaid.x) :
    (paramInt L 184 .w32 + 127 < 2 ^ 31 →
      evalInt env M₀ t1 = some ((paramInt L 184 .w32 + 127) / 128) ∧
      evalInt env M₀ t2 = some (if (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128 then 1 else 0)) ∧
    (HoldsIn env M₀ t2 →
      paramInt L 184 .w32 + 127 < 2 ^ 31 ∧
      evalInt env M₀ t1 = some ((paramInt L 184 .w32 + 127) / 128) ∧
      (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128) := by
  have hp184 := evalInt_env_param he M₀ F.hload_184
  have hp184_b := F.h_p184
  have hcx_lim := F.hcx_lim
  have ht0 : evalInt env M₀ t0 = some (paramInt L 184 .w32 + 127) := by
    unfold t0; exact evalInt_add32_exact (bas := .s) hp184 (evalInt_const env M₀ 127) (by omega) (by omega)
  have hlt_case : paramInt L 184 .w32 + 127 < 2 ^ 31 →
      evalInt env M₀ t1 = some ((paramInt L 184 .w32 + 127) / 128) ∧
      evalInt env M₀ t2 = some (if (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128 then 1 else 0) := by
    intro hlt
    have ht1 : evalInt env M₀ t1 = some ((paramInt L 184 .w32 + 127) / 128) := by
      unfold t1; exact evalInt_cdiv_128_s32 ht0 (by omega) hlt
    have ht2 : evalInt env M₀ t2 = some (if (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128 then 1 else 0) := by
      unfold t2
      have hsp := evalInt_setp_ge32 he.hcx ht1 (by omega) (by omega)
      rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
    exact ⟨ht1, ht2⟩
  refine ⟨hlt_case, fun h2 => ?_⟩
  by_cases hlt : paramInt L 184 .w32 + 127 < 2 ^ 31
  · obtain ⟨ht1, ht2⟩ := hlt_case hlt
    exact ⟨hlt, ht1, by have := holdsIn_of_evalInt_ite ht2 h2; omega⟩
  · exfalso
    let z0 : ℤ := paramInt L 184 .w32 + 127
    have hz0_lo : 2 ^ 31 ≤ z0 := by dsimp only [z0]; omega
    have hz0_hi : z0 < 2 ^ 31 + 127 := by dsimp only [z0]; omega
    have hs31 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) = some 4294967295 := by
      have ht0_v := evalVal_of_evalInt ht0
      have hc31 : SymTerm.evalVal env M₀ (.const 31) = some (.int 31) := rfl
      dsimp only [evalInt]; rw [SymTerm.evalVal]
      simp only [Option.bind_eq_bind, ht0_v, hc31, Option.bind_some, fn2_evalVal_shr,
        Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hts : toSigned .w32 z0 = z0 - 2 ^ 32 := by
        unfold toSigned; simp only [Width.bits, Nat.reduceSub]; split_ifs <;> omega
      change ((toSigned .w32 z0 / 2 ^ (min (31 : ℤ).toNat 32)) % 2 ^ 32) = 4294967295
      rw [hts, show min (31 : ℤ).toNat 32 = 31 by decide]
      have hq : (z0 - 2 ^ 32) / 2 ^ 31 = -1 := by omega
      rw [hq]; decide
    have hu : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) (.const 25)) = some 127 := by
      have hs_v := evalVal_of_evalInt hs31
      have hc_s : SymTerm.evalVal env M₀ (.const 25) = some (.int 25) := rfl
      dsimp only [evalInt]; rw [SymTerm.evalVal]
      simp only [Option.bind_eq_bind, hs_v, hc_s, Option.bind_some, fn2_evalVal_shr,
        Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
      decide
    have hadd := evalInt_add32_exact (bas := .s) ht0 hu (by omega) (by omega)
    have ht1_neg : ∃ z1, evalInt env M₀ t1 = some z1 ∧ toSigned .w32 z1 < 0 := by
      unfold t1
      have ha_v := evalVal_of_evalInt hadd
      have hc_sh : SymTerm.evalVal env M₀ (.const 7) = some (.int 7) := rfl
      let q1 : ℤ := (z0 + 127 - 2 ^ 32) / 128
      refine ⟨(q1 % 2 ^ 32), ?_, ?_⟩
      · dsimp only [evalInt]; rw [SymTerm.evalVal]
        simp only [Option.bind_eq_bind, ha_v, hc_sh, Option.bind_some, fn2_evalVal_shr,
          Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        have hts : toSigned .w32 (z0 + 127) = z0 + 127 - 2 ^ 32 := by
          unfold toSigned; simp only [Width.bits, Nat.reduceSub]; split_ifs <;> omega
        change ((toSigned .w32 (z0 + 127) / 2 ^ (min (7 : ℤ).toNat 32)) % 2 ^ 32) = q1 % 2 ^ 32
        rw [hts, show min (7 : ℤ).toNat 32 = 7 by decide, show (2 : ℤ) ^ 7 = 128 by decide]
      · unfold toSigned; simp only [Width.bits, Nat.reduceSub]
        have hq1_b : -33554432 ≤ q1 ∧ q1 ≤ -1 := by dsimp only [q1]; omega
        have hmod_q : q1 % 2 ^ 32 = q1 + 2 ^ 32 := by
          have : q1 = (q1 + 2 ^ 32) + (-1) * 2 ^ 32 := by ring
          conv_lhs => rw [this]
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod_q]; split_ifs <;> omega
    obtain ⟨z1, hz1_ev, hz1_neg⟩ := ht1_neg
    have hsp := evalInt_setp_s32 (c := .ge) he.hcx hz1_ev
    rw [toSigned_w32_of_lt (by omega)] at hsp
    have hge_true : Cmp.eval .ge (cid.x : ℤ) (toSigned .w32 z1) = true := by
      simp only [Cmp.eval, decide_eq_true_eq]; omega
    rw [hge_true] at hsp; simp only [↓reduceIte] at hsp
    have ht2_0 : evalInt env M₀ t2 = some 0 := by unfold t2; simpa using evalInt_pnot hsp
    rw [holdsIn_iff_evalInt ht2_0] at h2; omega

private theorem holdsIn_t2_thread_of_iter {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} (hcx : cid.x < L.nctaid.x)
    (h2 : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ t2) :
    HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 := by
  obtain ⟨hlt31, _, hcx_nb⟩ := (eval_t2 F (envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter) hcx).2 h2
  exact holdsIn_mk_evalInt_ite ((eval_t2 F (envAgrees_cutThreadEnv cuts L cid t) hcx).1 hlt31).2 hcx_nb

set_option maxHeartbeats 8000000 in
private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hgrid : InGrid L summary.ntid cid t) :
    LoopSummary.TripsCounted (some outerLoop) (cutThreadEnv cuts L cid t) M₀ ∧
    (HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 →
      1 ≤ L.nctaid.x ∧ L.nctaid.x ≤ 33554432 ∧
      paramInt L 184 .w32 + 127 < 2 ^ 31 ∧
      (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128 ∧
      evalInt (cutThreadEnv cuts L cid t) M₀ t141 =
        some ((((paramInt L 184 .w32 + 127) / 128 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) + 1)) := by
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let env := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutThreadEnv cuts L cid t
  have hncx_pos : 1 ≤ L.nctaid.x := by omega
  have hcore : HoldsIn env M₀ t2 →
      L.nctaid.x ≤ 33554432 ∧
      paramInt L 184 .w32 + 127 < 2 ^ 31 ∧
      (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128 ∧
      evalInt env M₀ t141 =
        some ((((paramInt L 184 .w32 + 127) / 128 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) + 1) ∧
      HoldsIn env M₀ t142 := by
    intro hent
    obtain ⟨hlt31, ht1_ev, hcx_nb⟩ := (eval_t2 F he hcx).2 hent
    let nb : ℤ := (paramInt L 184 .w32 + 127) / 128
    have hnb_b : 1 ≤ nb ∧ nb ≤ 33554432 := by dsimp only [nb] at *; omega
    have hncx_le : L.nctaid.x ≤ 33554432 := by
      by_cases h632 : paramInt L 632 .w8 = 0
      · have := F.hgx.2 h632; dsimp only [nb] at *; omega
      · have := (F.hgx.1 h632).2; omega
    have ht1_64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) t1) = some nb :=
      evalInt_cvt_s32_64_nonneg (sd := true) ht1_ev (by omega) (by omega)
    have hcadd32 := evalInt_add32_exact (bas := .s) (he.hcx (M := M₀)) (he.hncx (M := M₀)) (by omega) (by omega)
    have hcadd64 : evalInt env M₀ t139 = some ((cid.x : ℤ) + (L.nctaid.x : ℤ)) :=
      evalInt_cvt_s32_64_nonneg (sd := true) hcadd32 (by omega) (by omega)
    have hm_sub1 := evalMod64_sub (bas := .s) (eval64_of_evalInt ht1_64) (eval64_of_evalInt hcadd64)
    have hm_sub2 := evalMod64_sub (bas := .s) (eval64_of_evalInt he.hncx) (eval64_const env M₀ 1)
    have hm_num := evalMod64_add (bas := .s) (eval64_of_mod hm_sub1) (eval64_of_mod hm_sub2)
    have hnum_ev : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt true .w32 true .w64 .w64) t1) t139)
        (.app2 (.ibin .sub ⟨.s, .w64⟩) (.var (.sreg .nctaidX)) (.const 1))) =
        some (nb - 1 - (cid.x : ℤ)) :=
      evalInt_of_evalMod64_eq hm_num (by ring) (by omega) (by omega)
    let qd : ℤ := (nb - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)
    have hqd_b : 0 ≤ qd ∧ qd ≤ 33554431 := by
      refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
      exact le_trans (Int.ediv_le_self _ (by omega)) (by omega)
    have hdiv_ev : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt true .w32 true .w64 .w64) t1) t139)
          (.app2 (.ibin .sub ⟨.s, .w64⟩) (.var (.sreg .nctaidX)) (.const 1)))
        (.var (.sreg .nctaidX))) = some qd :=
      evalInt_div_s64_var hnum_ev he.hncx (by omega) (by omega) (by omega) (by omega)
    have hmax_ev : evalInt env M₀ t140 = some qd := by
      unfold t140
      rw [evalInt_max_s64 (evalInt_const env M₀ 0) hdiv_ev (by decide) (by decide) hqd_b.1 (by omega)]
      exact congrArg some (max_eq_right hqd_b.1)
    have htr_ev : evalInt env M₀ t141 = some (qd + 1) := by
      unfold t141
      rw [evalInt_add64 (bas := .s) hmax_ev (evalInt_const env M₀ 1), Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul_qd : (L.nctaid.x : ℤ) * qd ≤ nb - 1 - (cid.x : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (nb - 1 - (cid.x : ℤ)) (L.nctaid.x : ℤ)
      have h2 := Int.emod_nonneg (nb - 1 - (cid.x : ℤ)) (by omega : (L.nctaid.x : ℤ) ≠ 0)
      dsimp only [qd]; omega
    have hthold : HoldsIn env M₀ t142 := by
      unfold t142
      have hqd_nn : 0 ≤ (L.nctaid.x : ℤ) * qd := mul_nonneg (Nat.cast_nonneg _) hqd_b.1
      have hm := evalInt_mulLo64 (bas := .s) he.hncx hmax_ev
      rw [Int.emod_eq_of_lt hqd_nn (by omega)] at hm
      have ha := evalInt_add64 (bas := .s) hcadd64 hm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha
      have hsp := evalInt_setp_s64 (c := .le) ha (evalInt_const env M₀ 2147483647)
      rw [holdsIn_iff_evalInt hsp]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt (by omega : ((cid.x : ℤ) + (L.nctaid.x : ℤ)) + (L.nctaid.x : ℤ) * qd < 9223372036854775808),
        show toSigned .w64 2147483647 = 2147483647 by decide]
      split_ifs <;> omega
    exact ⟨hncx_le, hlt31, hcx_nb, htr_ev, hthold⟩
  exact ⟨fun hent => (hcore hent).2.2.2.2,
    fun hent => ⟨hncx_pos, (hcore hent).1, (hcore hent).2.1, (hcore hent).2.2.1, (hcore hent).2.2.2.1⟩⟩

private theorem qblk_lt_p184 {nb ncx cx iter : ℤ} {p184 : ℤ}
    (hnb : nb = (p184 + 127) / 128) (hp184 : p184 < 2 ^ 31)
    (hncx : 1 ≤ ncx) (hcx0 : 0 ≤ cx) (hcx : cx < nb)
    (hit0 : 0 ≤ iter) (hit : iter < ((nb - 1 - cx) / ncx) + 1) :
    0 ≤ cx + iter * ncx ∧ (cx + iter * ncx) * 128 < p184 ∧ iter < 2 ^ 31 := by
  have hit_le : iter ≤ (nb - 1 - cx) / ncx := by omega
  have hmul : ncx * iter ≤ nb - 1 - cx := by
    have h1 : ncx * iter ≤ ncx * ((nb - 1 - cx) / ncx) := mul_le_mul_of_nonneg_left hit_le (by omega)
    have h2 : ncx * ((nb - 1 - cx) / ncx) ≤ nb - 1 - cx := by
      have ha := Int.mul_ediv_add_emod (nb - 1 - cx) ncx
      have hb := Int.emod_nonneg (nb - 1 - cx) (by omega : ncx ≠ 0)
      omega
    omega
  have hcomm : iter * ncx = ncx * iter := mul_comm iter ncx
  have hqb_le : cx + iter * ncx ≤ nb - 1 := by nlinarith
  have hle_it : iter ≤ ncx * iter := le_mul_of_one_le_left hit0 hncx
  have hqb_lt_p : (cx + iter * ncx) * 128 < p184 := by
    have h1 : (cx + iter * ncx) * 128 ≤ (nb - 1) * 128 := mul_le_mul_of_nonneg_right hqb_le (by decide)
    have h2 : (nb - 1) * 128 < p184 := by subst hnb; omega
    exact lt_of_le_of_lt h1 h2
  have hit_31 : iter < 2 ^ 31 := by
    have h1 : iter ≤ nb - 1 - cx := le_trans hle_it hmul
    have h2 : nb - 1 - cx < 2 ^ 31 := by subst hnb; omega
    exact lt_of_le_of_lt h1 h2
  exact ⟨by nlinarith, hqb_lt_p, hit_31⟩


private structure SpineFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t iter : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hq_ge64   : 64 ≤ sz.seqlen_q b ∧ sz.seqlen_q b % 64 = 0
  hlk_mod   : sz.seqlen_k b % 128 = 0
  h_t128    : evalInt env M₀ t128 = some (if ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < sz.seqlen_k b then 1 else 0)
  h_cy_f64  : evalInt env M₀ t6 = some (cid.y : ℤ)
  h_cy_u64  : evalInt env M₀ t213 = some (cid.y : ℤ)
  h_cz_f64  : evalInt env M₀ t131 = some (cid.z : ℤ)
  h_cz_u64  : evalInt env M₀ t33 = some (cid.z : ℤ)
  h_ncx_u64 : evalInt env M₀ t135 = some (L.nctaid.x : ℤ)
  h_g_s64   : evalInt env M₀ t217 = some ((cid.z / sz.G : ℕ) : ℤ)
  h_g_u64   : evalInt env M₀ t222 = some ((cid.z / sz.G : ℕ) : ℤ)
  h64_cx    : Eval64 env M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (cid.x : ℤ)
  h64_iter  : Eval64 env M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (iter : ℤ)
  h_t129    : evalInt env M₀ t129 = some (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)
  h_t17     : evalInt env M₀ t17 = some ((sz.seqlen_q b - 64 : ℕ) : ℤ)
  h_t27     : evalInt env M₀ t27 = some ((sz.seqlen_q b / 64 : ℕ) : ℤ)
  h_t38     : evalInt env M₀ t38 = some ((sz.seqlen_q b / 64 - 1 : ℕ) : ℤ)

set_option maxHeartbeats 8000000 in
private theorem eval_spine_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ))
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (hcx_nb : (cid.x : ℤ) < (paramInt L 184 .w32 + 127) / 128)
    (hqb_lt : ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < paramInt L 184 .w32)
    (hit_lt : iter < 2 ^ 31) :
    SpineFacts L M₀ sz cid t iter b env := by
  have bf := F.h_batch b
  have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := bf.hq_eq F.h_even_mn.1
  have hlk_eq : (sz.seqlen_k b : ℤ) = paramInt L 184 .w32 := bf.hlk_eq F.h_even_mn.2.1
  have hq_cap := bf.hq_cap; have hlk_cap := bf.hlk_cap
  have hq_mod : sz.seqlen_q b % 64 = 0 := by have := F.h_even_mn.2.2.1; omega
  have hq_ge64 : 64 ≤ sz.seqlen_q b := by have := F.h_p180.1; omega
  have hlk_mod : sz.seqlen_k b % 128 = 0 := by have := F.h_even_mn.2.2.2; omega
  have hp184_31 : paramInt L 184 .w32 + 127 < 2 ^ 31 := by omega
  obtain ⟨_, ht2_ev⟩ := (eval_t2 F he hcx).1 hp184_31
  simp only [hcx_nb, ↓reduceIte] at ht2_ev
  have hmul_it := evalInt_mulLo32_exact (bas := .s) hit_ev he.hncx (by positivity) (by omega)
  have hadd_qb := evalInt_add32_exact (bas := .s) he.hcx hmul_it (by positivity) (by omega)
  have ht3 : evalInt env M₀ t3 = some (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ) := by
    unfold t3
    rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) hadd_qb,
        show ((cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)) * 2 ^ 7 = (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht4 : evalInt env M₀ t4 = some 1 := by
    unfold t4; have hp := evalInt_env_param he M₀ F.hload_248; rw [F.h_zeros.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have ht5 : evalInt env M₀ t5 = some 1 := by
    unfold t5; have hp := evalInt_env_param he M₀ F.hload_240; rw [F.h_zeros.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have ht9 : evalInt env M₀ t9 = some 0 := by
    unfold t9; exact evalInt_selp_true ht5 (evalInt_const env M₀ 0) _
  have hp264_0 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 264 .w64)) (.const 0)) = some 1 := by
    have hp := evalInt_env_param he M₀ F.hload_264; rw [F.h_zeros.2.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have hp184 := evalInt_env_param he M₀ F.hload_184
  have hlk_sel : evalInt env M₀ (.app3 .selp t4
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 184 .w32)) t9)
        (.app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 264 .w64)) (.const 0)) (.const 0) (.var (.param 188 .w32))))
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app1 (.initCell .w32) t10) t9)) = some (sz.seqlen_k b : ℤ) := by
    have hsub := evalInt_sub32_exact (bas := .s) hp184 ht9 (by omega) (by omega)
    have hkn := evalInt_selp_true hp264_0 (evalInt_const env M₀ 0) (.var (.param 188 .w32))
    have hadd := evalInt_add32_exact (bas := .s) hsub hkn (by omega) (by omega)
    rw [sub_zero, add_zero, ← hlk_eq] at hadd
    exact evalInt_selp_true ht4 hadd _
  have ht11 : evalInt env M₀ t11 = some (if ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < sz.seqlen_k b then 1 else 0) := by
    unfold t11
    have hsp := evalInt_setp_ge32 ht3 hlk_sel (by omega) (by omega)
    rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
  have ht128 : evalInt env M₀ t128 = some (if ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < sz.seqlen_k b then 1 else 0) := by
    unfold t128; rw [evalInt_pbin_and ht2_ev ht11]; congr 1; split_ifs <;> omega
  have hcy_f64 := evalInt_cvt_u32_u64_nonneg (he.hcy (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have hcy_u64 := evalInt_cvt_s32_64_nonneg (sd := false) (he.hcy (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have hcz_f64 := evalInt_cvt_u32_u64_nonneg (he.hcz (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have hcz_u64 := evalInt_cvt_s32_64_nonneg (sd := false) (he.hcz (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have hncx_u64 := evalInt_cvt_s32_64_nonneg (sd := false) (he.hncx (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
  have hG_pos : 0 < sz.G := by have := F.hgz; nlinarith
  have hg32 : evalInt env M₀ t216 = some ((cid.z / sz.G : ℕ) : ℤ) := by
    unfold t216
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      rw [← F.h_g.1]; exact evalInt_env_param he M₀ F.hload_104
    rw [evalInt_div_s32_var he.hcz hp104 (Nat.cast_nonneg _) (by have := F.hcz_lim; omega) (by exact_mod_cast hG_pos) F.h_g.2]
    congr 1
  have hg_s64 := evalInt_cvt_s32_64_nonneg (sd := true) hg32 (Nat.cast_nonneg _) (by have := Nat.div_le_self cid.z sz.G; have := F.hcz_lim; omega)
  have hg_u64 := evalInt_cvt_s32_64_nonneg (sd := false) hg32 (Nat.cast_nonneg _) (by have := Nat.div_le_self cid.z sz.G; have := F.hcz_lim; omega)
  have h64_cx := eval64_of_evalInt (evalInt_cvt_s32_64_nonneg (sd := false) (he.hcx (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega))
  have h64_iter := eval64_of_evalInt (evalInt_cvt_s32_64_nonneg (sd := false) hit_ev (Nat.cast_nonneg _) (by omega))
  have ht129 : evalInt env M₀ t129 = some (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ) := by
    unfold t129
    have hc9 := evalInt_cvt_s32_64_nonneg (sd := true) ht9 (by decide) (by decide)
    have hc3 := evalInt_cvt_s32_64_nonneg (sd := true) ht3 (Nat.cast_nonneg _) (by omega)
    rw [evalInt_add64 (bas := .s) hc9 hc3, zero_add, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hp180 := evalInt_env_param he M₀ F.hload_180
  have ht15 : evalInt env M₀ t15 = some ((sz.seqlen_q b : ℤ) + 63) := by
    unfold t15; rw [← hq_eq] at hp180
    exact evalInt_add32_exact (bas := .s) hp180 (evalInt_const env M₀ 63) (by omega) (by omega)
  have ht16 : evalInt env M₀ t16 = some ((sz.seqlen_q b / 64 : ℕ) : ℤ) := by
    unfold t16
    exact (evalInt_shr6_s32 (evalInt_cdiv64_num_s32 ht15 (by omega) (by omega)) (by omega) (by omega)).trans (congrArg some (by omega))
  have ht17 : evalInt env M₀ t17 = some ((sz.seqlen_q b - 64 : ℕ) : ℤ) := by
    unfold t17
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t16 (.const 6)) = some (sz.seqlen_q b : ℤ) := by
      rw [evalInt_shl32_lit (bas := .b) 6 6 rfl (by decide) ht16,
          show ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 2 ^ 6 = (sz.seqlen_q b : ℤ) by omega,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    have hadd := evalInt_add32_mod (bas := .s) hshl (evalInt_const env M₀ 4294967232)
    rw [add_m64_mod32 (by omega) (by omega)] at hadd
    exact (evalInt_cvt_s32_64_nonneg (sd := true) hadd (by omega) (by omega)).trans (by congr 1; omega)
  have ht27 : evalInt env M₀ t27 = some ((sz.seqlen_q b / 64 : ℕ) : ℤ) := by
    unfold t27
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) t15 (.const 64)) = some ((sz.seqlen_q b / 64 : ℕ) : ℤ) :=
      (evalInt_div_s32_var ht15 (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide)).trans (by congr 1; omega)
    exact evalInt_cvt_s32_64_nonneg (sd := false) hdiv (Nat.cast_nonneg _) (by omega)
  have ht38 : evalInt env M₀ t38 = some ((sz.seqlen_q b / 64 - 1 : ℕ) : ℤ) := by
    unfold t38
    have hadd := evalInt_add32_mod (bas := .s) ht16 (evalInt_const env M₀ 4294967295)
    rw [add_m1_mod32 (by omega) (by omega)] at hadd
    exact hadd.trans (by congr 1; omega)
  exact ⟨⟨hq_ge64, hq_mod⟩, hlk_mod, ht128, hcy_f64, hcy_u64, hcz_f64, hcz_u64, hncx_u64,
    hg_s64, hg_u64, h64_cx, h64_iter, ht129, ht17, ht27, ht38⟩

set_option maxHeartbeats 8000000 in
private theorem eval_lse_base_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    {cid : Dim3} {t iter : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (S : SpineFacts L M₀ sz cid t iter b env) :
    EvalMod64 env M₀ t209
      (paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) := by
  have hp464_0 : paramInt L 464 .w8 = 0 := by rw [F.h_p464]; simp [F.h_even_mn.1]
  have hunp0 : evalInt env M₀ t206 = some 1 := by
    unfold t206
    have hp := evalInt_env_param he M₀ F.hload_464; rw [hp464_0] at hp
    simpa using evalInt_setp_eq0_s16 (evalInt_cvt_u8_u16 hp (by decide) (by decide)) (by decide)
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_env_param he M₀ F.hload_96
  have hcy_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hcz_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  have hcy_z : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hcy_lt
  have hcz_z : (cid.z : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast hcz_lt
  have hH_pos : 1 ≤ (sz.Hk * sz.G : ℤ) := by omega
  have hp180_1 : 1 ≤ paramInt L 180 .w32 := F.h_p180.1
  have hbh_lt : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by nlinarith
  have hbh_31 : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by
    have : (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * 1 ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 :=
      mul_le_mul_of_nonneg_left hp180_1 (by positivity)
    linarith [hSafe.1]
  have hmad : evalInt env M₀ t207 = some ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) := by
    unfold t207
    exact evalInt_madLo32_exact (bas := .s) hp96 he.hcy he.hcz (by positivity) (by omega)
  have h_mul_lt : ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ) < 2 ^ 31 := by
    have hq_le : ((sz.seqlen_q b - 64 : ℕ) : ℤ) < paramInt L 180 .w32 := by
      have := (F.h_batch b).hq_le; have := S.hq_ge64.1; omega
    have hprod : (((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) + 1) * paramInt L 180 .w32 ≤
        ((sz.B : ℤ) * (sz.Hk * sz.G : ℤ)) * paramInt L 180 .w32 :=
      mul_le_mul_of_nonneg_right hbh_lt (by omega)
    linarith [hSafe.1]
  have hmul32 := evalInt_mulLo32_exact (bas := .s) hmad (evalInt_env_param he M₀ F.hload_180) (by positivity) (by omega)
  have hq32 : evalInt env M₀ t208 = some ((sz.seqlen_q b - 64 : ℕ) : ℤ) := by
    unfold t208
    have hq_cap := (F.h_batch b).hq_cap; have := S.hq_ge64.1; have := S.hq_ge64.2
    rw [evalInt_shl32_lit (bas := .b) 6 6 rfl (by decide) S.h_t38,
        show ((sz.seqlen_q b / 64 - 1 : ℕ) : ℤ) * 2 ^ 6 = ((sz.seqlen_q b - 64 : ℕ) : ℤ) by omega,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  unfold t209
  exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_160)
    (eval64_of_evalInt (evalInt_mulWide_s32 (evalInt_add32_exact (bas := .s) (evalInt_selp_true hunp0 hmul32 _) hq32 (by positivity) (by omega))
      (evalInt_const env M₀ 4) (by positivity) h_mul_lt (by decide) (by decide)))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); ring)

private structure W64All (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t iter : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hm_t136 : EvalMod64 env M₀ t136 (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))
  hm_t137 : EvalMod64 env M₀ t137 ((cid.x : ℤ) * (128 : ℤ))
  hm_t138 : EvalMod64 env M₀ t138 (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t133 : EvalMod64 env M₀ t133 ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t134 : EvalMod64 env M₀ t134 ((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t161 : EvalMod64 env M₀ t161 (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ))
  hm_t174 : EvalMod64 env M₀ t174 ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t172 : EvalMod64 env M₀ t172 ((signedBits .w64 (paramInt L 584 .w64)) * 64)
  hm_t173 : EvalMod64 env M₀ t173 (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64))
  hm_t176 : EvalMod64 env M₀ t176 ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ))
  hm_t178 : EvalMod64 env M₀ t178 ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t177 : EvalMod64 env M₀ t177 ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64))
  hm_t180 : EvalMod64 env M₀ t180 (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ))
  hm_t182 : EvalMod64 env M₀ t182 ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t181 : EvalMod64 env M₀ t181 (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64))
  hm_t184 : EvalMod64 env M₀ t184 ((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ))
  hm_t185 : EvalMod64 env M₀ t185 ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t186 : EvalMod64 env M₀ t186 ((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t187 : EvalMod64 env M₀ t187 (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ))
  hm_t188 : EvalMod64 env M₀ t188 ((signedBits .w64 (paramInt L 592 .w64)) * 64)
  hm_t189 : EvalMod64 env M₀ t189 (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64))
  hm_t190 : EvalMod64 env M₀ t190 ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ))
  hm_t191 : EvalMod64 env M₀ t191 ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64))
  hm_t192 : EvalMod64 env M₀ t192 (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ))
  hm_t193 : EvalMod64 env M₀ t193 (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64))
  hm_t194 : EvalMod64 env M₀ t194 ((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ))
  hm_t197 : EvalMod64 env M₀ t197 (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))
  hm_t198 : EvalMod64 env M₀ t198 (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t195 : EvalMod64 env M₀ t195 ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t196 : EvalMod64 env M₀ t196 ((paramInt L 472 .w64) + (((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t201 : EvalMod64 env M₀ t201 (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t199 : EvalMod64 env M₀ t199 (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))))
  hm_t200 : EvalMod64 env M₀ t200 ((paramInt L 472 .w64) + ((((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))))))
  hm_t202 : EvalMod64 env M₀ t202 ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t203 : EvalMod64 env M₀ t203 ((paramInt L 0 .w64) + (((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t204 : EvalMod64 env M₀ t204 (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))))
  hm_t205 : EvalMod64 env M₀ t205 ((paramInt L 0 .w64) + ((((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))))))
  hm_t215 : EvalMod64 env M₀ t215 ((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ))
  hm_t218 : EvalMod64 env M₀ t218 (((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))
  hm_t219 : EvalMod64 env M₀ t219 ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))
  hm_t220 : EvalMod64 env M₀ t220 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t221 : EvalMod64 env M₀ t221 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t223 : EvalMod64 env M₀ t223 ((signedBits .w64 (paramInt L 56 .w64)) * 32)
  hm_t224 : EvalMod64 env M₀ t224 (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))
  hm_t225 : EvalMod64 env M₀ t225 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))
  hm_t226 : EvalMod64 env M₀ t226 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))))
  hm_t227 : EvalMod64 env M₀ t227 ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))
  hm_t228 : EvalMod64 env M₀ t228 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))
  hm_t229 : EvalMod64 env M₀ t229 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))))
  hm_t230 : EvalMod64 env M₀ t230 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))
  hm_t231 : EvalMod64 env M₀ t231 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)))))
  hm_t232 : EvalMod64 env M₀ t232 (((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))
  hm_t233 : EvalMod64 env M₀ t233 ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))
  hm_t234 : EvalMod64 env M₀ t234 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)))
  hm_t235 : EvalMod64 env M₀ t235 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)))))
  hm_t236 : EvalMod64 env M₀ t236 ((signedBits .w64 (paramInt L 64 .w64)) * 32)
  hm_t237 : EvalMod64 env M₀ t237 (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))
  hm_t238 : EvalMod64 env M₀ t238 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))
  hm_t239 : EvalMod64 env M₀ t239 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))))
  hm_t240 : EvalMod64 env M₀ t240 ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))
  hm_t241 : EvalMod64 env M₀ t241 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))
  hm_t242 : EvalMod64 env M₀ t242 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))))
  hm_t243 : EvalMod64 env M₀ t243 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))
  hm_t244 : EvalMod64 env M₀ t244 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)))))

set_option maxHeartbeats 8000000 in
private theorem eval_w64all {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 256)
    (S : SpineFacts L M₀ sz cid t iter b env) :
    W64All L M₀ sz cid t iter b env := by
  have ht_t19 : evalInt env M₀ t19 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t19) (ntid := 256) (f := fun u => ((u / 32 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t130 : evalInt env M₀ t130 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t132 : evalInt env M₀ t132 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t132) (ntid := 256) (f := fun u => ((u / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t156 : evalInt env M₀ t156 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t162 : evalInt env M₀ t162 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t167 : evalInt env M₀ t167 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t210 : evalInt env M₀ t210 = some ((((t / 32) % 2) * 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t210) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t211 : evalInt env M₀ t211 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t211) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t214 : evalInt env M₀ t214 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t214) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hm_t136 : EvalMod64 env M₀ t136 (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) := by unfold t136; exact (evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt S.h_ncx_u64) S.h64_iter)) (eval64_const env M₀ 128))
  have hm_t137 : EvalMod64 env M₀ t137 ((cid.x : ℤ) * (128 : ℤ)) := by unfold t137; exact (evalMod64_mulLo (bas := .s) S.h64_cx (eval64_const env M₀ 128))
  have hm_t138 : EvalMod64 env M₀ t138 (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t138; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t136) (eval64_of_mod hm_t137))) (eval64_of_evalInt ht_t132))
  have hm_t133 : EvalMod64 env M₀ t133 ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t133; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_584) (eval64_of_evalInt S.h_t129))) (eval64_of_evalInt ht_t130))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_560) (eval64_of_evalInt S.h_cy_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_608) (eval64_of_evalInt S.h_cz_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_584) (eval64_of_evalInt ht_t132))))
  have hm_t134 : EvalMod64 env M₀ t134 ((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t134; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_488) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t133) (eval64_of_mod hm_t133))))
  have hm_t161 : EvalMod64 env M₀ t161 (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := by unfold t161; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t134) (eval64_const env M₀ 128))
  have hm_t174 : EvalMod64 env M₀ t174 ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t174; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_mod hm_t136))) (eval64_of_mod hm_t137))) (eval64_of_evalInt ht_t132))
  have hm_t172 : EvalMod64 env M₀ t172 ((signedBits .w64 (paramInt L 584 .w64)) * 64) := by unfold t172; exact (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_stride he M₀ F.hload_584))
  have hm_t173 : EvalMod64 env M₀ t173 (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := by unfold t173; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t134) (eval64_of_mod hm_t172))
  have hm_t176 : EvalMod64 env M₀ t176 ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := by unfold t176; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t173) (eval64_const env M₀ 128))
  have hm_t178 : EvalMod64 env M₀ t178 ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t178; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 64) (eval64_of_mod hm_t136))) (eval64_of_mod hm_t137))) (eval64_of_evalInt ht_t132))
  have hm_t177 : EvalMod64 env M₀ t177 ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := by unfold t177; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t173) (eval64_of_mod hm_t172))
  have hm_t180 : EvalMod64 env M₀ t180 (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := by unfold t180; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t177) (eval64_const env M₀ 128))
  have hm_t182 : EvalMod64 env M₀ t182 ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t182; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 96) (eval64_of_mod hm_t136))) (eval64_of_mod hm_t137))) (eval64_of_evalInt ht_t132))
  have hm_t181 : EvalMod64 env M₀ t181 (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := by unfold t181; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t177) (eval64_of_mod hm_t172))
  have hm_t184 : EvalMod64 env M₀ t184 ((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := by unfold t184; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t181) (eval64_const env M₀ 128))
  have hm_t185 : EvalMod64 env M₀ t185 ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t185; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_592) (eval64_of_evalInt S.h_t129))) (eval64_of_evalInt ht_t130))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_568) (eval64_of_evalInt S.h_cy_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_616) (eval64_of_evalInt S.h_cz_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_592) (eval64_of_evalInt ht_t132))))
  have hm_t186 : EvalMod64 env M₀ t186 ((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t186; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_496) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t185) (eval64_of_mod hm_t185))))
  have hm_t187 : EvalMod64 env M₀ t187 (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := by unfold t187; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t186) (eval64_const env M₀ 128))
  have hm_t188 : EvalMod64 env M₀ t188 ((signedBits .w64 (paramInt L 592 .w64)) * 64) := by unfold t188; exact (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_stride he M₀ F.hload_592))
  have hm_t189 : EvalMod64 env M₀ t189 (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := by unfold t189; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t186) (eval64_of_mod hm_t188))
  have hm_t190 : EvalMod64 env M₀ t190 ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := by unfold t190; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t189) (eval64_const env M₀ 128))
  have hm_t191 : EvalMod64 env M₀ t191 ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := by unfold t191; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t189) (eval64_of_mod hm_t188))
  have hm_t192 : EvalMod64 env M₀ t192 (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := by unfold t192; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t191) (eval64_const env M₀ 128))
  have hm_t193 : EvalMod64 env M₀ t193 (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := by unfold t193; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t191) (eval64_of_mod hm_t188))
  have hm_t194 : EvalMod64 env M₀ t194 ((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := by unfold t194; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t193) (eval64_const env M₀ 128))
  have hm_t197 : EvalMod64 env M₀ t197 (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ)) := by unfold t197; exact (evalMod64_mulLo (bas := .s) (eval64_of_evalInt S.h_t27) (eval64_const env M₀ 64))
  have hm_t198 : EvalMod64 env M₀ t198 (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t198; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-64)) (eval64_of_mod hm_t197))) (eval64_of_evalInt ht_t132))
  have hm_t195 : EvalMod64 env M₀ t195 ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t195; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_528) (eval64_of_evalInt S.h_cy_f64))) (eval64_of_evalInt ht_t130))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_536) (eval64_of_evalInt S.h_t17))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_544) (eval64_of_evalInt S.h_cz_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_536) (eval64_of_evalInt ht_t132))))
  have hm_t196 : EvalMod64 env M₀ t196 ((paramInt L 472 .w64) + (((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t196; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_472) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t195) (eval64_of_mod hm_t195))))
  have hm_t201 : EvalMod64 env M₀ t201 (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t201; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-32)) (eval64_of_mod hm_t197))) (eval64_of_evalInt ht_t132))
  have hm_t199 : EvalMod64 env M₀ t199 (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))) := by unfold t199; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_536))) (eval64_of_mod hm_t195))
  have hm_t200 : EvalMod64 env M₀ t200 ((paramInt L 472 .w64) + ((((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))))) := by unfold t200; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_472) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t199) (eval64_of_mod hm_t199))))
  have hm_t202 : EvalMod64 env M₀ t202 ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t202; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_or_b64_dvd64 (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_48) (eval64_of_evalInt S.h_t17))) (eval64_of_evalInt ht_t130) (dvd_mul_of_dvd_right (by have := S.hq_ge64.1; have := S.hq_ge64.2; exact ⟨(((sz.seqlen_q b - 64) / 64 : ℕ) : ℤ), by omega⟩) _) (by omega) (by omega))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_24) (eval64_of_evalInt S.h_cy_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_72) (eval64_of_evalInt S.h_cz_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_48) (eval64_of_evalInt ht_t132))))
  have hm_t203 : EvalMod64 env M₀ t203 ((paramInt L 0 .w64) + (((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t203; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t202) (eval64_of_mod hm_t202))))
  have hm_t204 : EvalMod64 env M₀ t204 (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))) := by unfold t204; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_48))) (eval64_of_mod hm_t202))
  have hm_t205 : EvalMod64 env M₀ t205 ((paramInt L 0 .w64) + ((((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))))) := by unfold t205; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t204) (eval64_of_mod hm_t204))))
  have hm_t215 : EvalMod64 env M₀ t215 ((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) := by unfold t215; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt (evalInt_tid_of_check (x := SymTerm.app1 (Fn1.cvt false Width.w32 false Width.w64 Width.w64) (t210)) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl)) (eval64_of_mod hm_t197))) (eval64_of_evalInt ht_t214))
  have hm_t218 : EvalMod64 env M₀ t218 (((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) := by unfold t218; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt S.h_t129))) (eval64_of_evalInt ht_t130))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt S.h_cy_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_80) (eval64_of_evalInt S.h_g_s64))))
  have hm_t219 : EvalMod64 env M₀ t219 ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) := by unfold t219; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht_t132))
  have hm_t220 : EvalMod64 env M₀ t220 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t220; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t218) (eval64_of_mod hm_t219))
  have hm_t221 : EvalMod64 env M₀ t221 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t221; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t220) (eval64_of_mod hm_t220))))
  have hm_t223 : EvalMod64 env M₀ t223 ((signedBits .w64 (paramInt L 56 .w64)) * 32) := by unfold t223; exact (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t224 : EvalMod64 env M₀ t224 (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) := by unfold t224; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t219) (eval64_of_mod hm_t223))
  have hm_t225 : EvalMod64 env M₀ t225 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) := by unfold t225; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t218) (eval64_of_mod hm_t224))
  have hm_t226 : EvalMod64 env M₀ t226 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := by unfold t226; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t225) (eval64_of_mod hm_t225))))
  have hm_t227 : EvalMod64 env M₀ t227 ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) := by unfold t227; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t224) (eval64_of_mod hm_t223))
  have hm_t228 : EvalMod64 env M₀ t228 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) := by unfold t228; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t218) (eval64_of_mod hm_t227))
  have hm_t229 : EvalMod64 env M₀ t229 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := by unfold t229; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t228) (eval64_of_mod hm_t228))))
  have hm_t230 : EvalMod64 env M₀ t230 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) := by unfold t230; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t218) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t227) (eval64_of_mod hm_t223))))
  have hm_t231 : EvalMod64 env M₀ t231 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := by unfold t231; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t230) (eval64_of_mod hm_t230))))
  have hm_t232 : EvalMod64 env M₀ t232 (((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) := by unfold t232; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt S.h_t129))) (eval64_of_evalInt ht_t130))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt S.h_cy_f64))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_88) (eval64_of_evalInt S.h_g_s64))))
  have hm_t233 : EvalMod64 env M₀ t233 ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) := by unfold t233; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht_t132))
  have hm_t234 : EvalMod64 env M₀ t234 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) := by unfold t234; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t232) (eval64_of_mod hm_t233))
  have hm_t235 : EvalMod64 env M₀ t235 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))))) := by unfold t235; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t234) (eval64_of_mod hm_t234))))
  have hm_t236 : EvalMod64 env M₀ t236 ((signedBits .w64 (paramInt L 64 .w64)) * 32) := by unfold t236; exact (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64))
  have hm_t237 : EvalMod64 env M₀ t237 (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) := by unfold t237; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t233) (eval64_of_mod hm_t236))
  have hm_t238 : EvalMod64 env M₀ t238 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) := by unfold t238; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t232) (eval64_of_mod hm_t237))
  have hm_t239 : EvalMod64 env M₀ t239 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := by unfold t239; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t238) (eval64_of_mod hm_t238))))
  have hm_t240 : EvalMod64 env M₀ t240 ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) := by unfold t240; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t237) (eval64_of_mod hm_t236))
  have hm_t241 : EvalMod64 env M₀ t241 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) := by unfold t241; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t232) (eval64_of_mod hm_t240))
  have hm_t242 : EvalMod64 env M₀ t242 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := by unfold t242; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t241) (eval64_of_mod hm_t241))))
  have hm_t243 : EvalMod64 env M₀ t243 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) := by unfold t243; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t232) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t240) (eval64_of_mod hm_t236))))
  have hm_t244 : EvalMod64 env M₀ t244 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := by unfold t244; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t243) (eval64_of_mod hm_t243))))
  exact ⟨hm_t136, hm_t137, hm_t138, hm_t133, hm_t134, hm_t161, hm_t174, hm_t172, hm_t173, hm_t176, hm_t178, hm_t177, hm_t180, hm_t182, hm_t181, hm_t184, hm_t185, hm_t186, hm_t187, hm_t188, hm_t189, hm_t190, hm_t191, hm_t192, hm_t193, hm_t194, hm_t197, hm_t198, hm_t195, hm_t196, hm_t201, hm_t199, hm_t200, hm_t202, hm_t203, hm_t204, hm_t205, hm_t215, hm_t218, hm_t219, hm_t220, hm_t221, hm_t223, hm_t224, hm_t225, hm_t226, hm_t227, hm_t228, hm_t229, hm_t230, hm_t231, hm_t232, hm_t233, hm_t234, hm_t235, hm_t236, hm_t237, hm_t238, hm_t239, hm_t240, hm_t241, hm_t242, hm_t243, hm_t244⟩


/-! ## 6. Spec Layout Evaluators & Per-View Landing Wrappers -/

set_option maxHeartbeats 8000000 in
private theorem eval_dk_dv_out_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 1 ∨ vw = 2) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b j h d : ℤ),
        view.shape.InShape [b, j, h, d] ↔
          ∃ (hb : 0 ≤ b ∧ b < sz.B),
            (0 ≤ j ∧ j < sz.seqlen_k ⟨b.toNat, by omega⟩) ∧
            (0 ≤ h ∧ h < sz.Hk * sz.G) ∧ (0 ≤ d ∧ d < sz.D)) ∧
      (∀ (e : view.shape.Index) (b j h d : ℤ),
        e.toInts = [b, j, h, d] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer
            (paramInt L (if vw = 1 then 488 else 496) .w64 +
              ((if paramInt L 232 .w64 = 0 then b * signedBits .w64 (paramInt L (if vw = 1 then 560 else 568) .w64)
                else batchCuK0 L M₀ b.toNat * signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64)) +
               j * signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64) +
               h * signedBits .w64 (paramInt L (if vw = 1 then 608 else 616) .w64) + d) * 2)
            (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hvw with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_⟩
    · intro b j h d
      simp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hh, hd⟩ => ⟨hb, hj, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hh, hd⟩ => ⟨hb, hj, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, jf, hf, df, ⟨⟩⟩ b j h d he
      simp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [Spec.TensorLayout.withTolerance]
      simp only [Int.toNat_natCast, ↓reduceIte]
      have bf_k := F.h_batch bf
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp only [h232, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_488, F.hint_232, F.hint_560, F.hint_584, F.hint_608, h232]
      · simp only [h232, ↓reduceIte]
        obtain ⟨_, _, _, _, hl0, _, _⟩ := bf_k.hcu_k_full h232
        have hi0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ bf.1) := by
          have hm : (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have hsb := signedBits_w32_of_nonneg bf_k.hcu_k_bnd.1 bf_k.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_488, F.hint_232, F.hint_560, F.hint_584, F.hint_608, h232, hp_nn, hi0, hsb]
  · refine ⟨_, rfl, _, rfl, ?_, ?_⟩
    · intro b j h d
      simp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hh, hd⟩ => ⟨hb, hj, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hh, hd⟩ => ⟨hb, hj, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, jf, hf, df, ⟨⟩⟩ b j h d he
      simp only [Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [Spec.TensorLayout.withTolerance]
      simp only [Int.toNat_natCast, show ¬ (2 = 1) by decide, ↓reduceIte]
      have bf_k := F.h_batch bf
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp only [h232, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_496, F.hint_232, F.hint_568, F.hint_592, F.hint_616, h232]
      · simp only [h232, ↓reduceIte]
        obtain ⟨_, _, _, _, hl0, _, _⟩ := bf_k.hcu_k_full h232
        have hi0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ bf.1) := by
          have hm : (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have hsb := signedBits_w32_of_nonneg bf_k.hcu_k_bnd.1 bf_k.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_496, F.hint_232, F.hint_568, F.hint_592, F.hint_616, h232, hp_nn, hi0, hsb]

set_option maxHeartbeats 8000000 in
private theorem eval_q_do_in_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 0 ∨ vw = 10) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b r h d : ℤ),
        view.shape.InShape [b, r, h, d] ↔
          ∃ (hb : 0 ≤ b ∧ b < sz.B),
            (0 ≤ r ∧ r < sz.seqlen_q ⟨b.toNat, by omega⟩) ∧
            (0 ≤ h ∧ h < sz.Hk * sz.G) ∧ (0 ≤ d ∧ d < sz.D)) ∧
      (∀ (e : view.shape.Index) (b r h d : ℤ),
        e.toInts = [b, r, h, d] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer
            (paramInt L (if vw = 0 then 0 else 472) .w64 +
              ((if paramInt L 224 .w64 = 0 then b * signedBits .w64 (paramInt L (if vw = 0 then 24 else 528) .w64)
                else batchCuQ0 L M₀ b.toNat * signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64)) +
               r * signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64) +
               h * signedBits .w64 (paramInt L (if vw = 0 then 72 else 544) .w64) + d) * 2)
            (.float .bf16))) ∧
      (∀ e : view.shape.Index, ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hvw with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro b r h d
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hr, hh, hd⟩ => ⟨hb, hr, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hr, hh, hd⟩ => ⟨hb, hr, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, rf, hf, df, ⟨⟩⟩ b r h d he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Int.toNat_natCast, ↓reduceIte]
      have bf_q := F.h_batch bf
      by_cases h224 : paramInt L 224 .w64 = 0
      · simp only [h224, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_0, F.hint_224, F.hint_24, F.hint_48, F.hint_72, h224]
      · simp only [h224, ↓reduceIte]
        obtain ⟨_, _, _, _, _, _, hl0, _, _⟩ := bf_q.hcu_q_full h224
        have hi0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ bf.1) := by
          have hm : (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
        have hsb := signedBits_w32_of_nonneg bf_q.hcu_q_bnd.1 bf_q.hcu_q_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_0, F.hint_224, F.hint_24, F.hint_48, F.hint_72, h224, hp_nn, hi0, hsb]
    · rintro ⟨bf, rf, hf, df, ⟨⟩⟩
      exact ⟨((i.q bf rf hf df : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro b r h d
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hr, hh, hd⟩ => ⟨hb, hr, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hr, hh, hd⟩ => ⟨hb, hr, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, rf, hf, df, ⟨⟩⟩ b r h d he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Int.toNat_natCast, show ¬ (10 = 0) by decide, ↓reduceIte]
      have bf_q := F.h_batch bf
      by_cases h224 : paramInt L 224 .w64 = 0
      · simp only [h224, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_472, F.hint_224, F.hint_528, F.hint_536, F.hint_544, h224]
      · simp only [h224, ↓reduceIte]
        obtain ⟨_, _, _, _, _, _, hl0, _, _⟩ := bf_q.hcu_q_full h224
        have hi0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ bf.1) := by
          have hm : (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
        have hsb := signedBits_w32_of_nonneg bf_q.hcu_q_bnd.1 bf_q.hcu_q_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_472, F.hint_224, F.hint_528, F.hint_536, F.hint_544, h224, hp_nn, hi0, hsb]
    · rintro ⟨bf, rf, hf, df, ⟨⟩⟩
      exact ⟨((i.dout bf rf hf df : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩

set_option maxHeartbeats 8000000 in
private theorem eval_kv_in_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 1 ∨ vw = 2) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b j g d : ℤ),
        view.shape.InShape [b, j, g, d] ↔
          ∃ (hb : 0 ≤ b ∧ b < sz.B),
            (0 ≤ j ∧ j < sz.seqlen_k ⟨b.toNat, by omega⟩) ∧
            (0 ≤ g ∧ g < sz.Hk) ∧ (0 ≤ d ∧ d < sz.D)) ∧
      (∀ (e : view.shape.Index) (b j g d : ℤ),
        e.toInts = [b, j, g, d] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer
            (paramInt L (if vw = 1 then 8 else 16) .w64 +
              ((if paramInt L 232 .w64 = 0 then b * signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64)
                else batchCuK0 L M₀ b.toNat * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64)) +
               j * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64) +
               g * signedBits .w64 (paramInt L (if vw = 1 then 80 else 88) .w64) + d) * 2)
            (.float .bf16))) ∧
      (∀ e : view.shape.Index, ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hvw with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro b j g d
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, jf, gf, df, ⟨⟩⟩ b j g d he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Int.toNat_natCast, ↓reduceIte]
      have bf_k := F.h_batch bf
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp only [h232, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_32, F.hint_56, F.hint_80, h232]
      · simp only [h232, ↓reduceIte]
        obtain ⟨_, _, _, _, hl0, _, _⟩ := bf_k.hcu_k_full h232
        have hi0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ bf.1) := by
          have hm : (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have hsb := signedBits_w32_of_nonneg bf_k.hcu_k_bnd.1 bf_k.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_32, F.hint_56, F.hint_80, h232, hp_nn, hi0, hsb]
    · rintro ⟨bf, jf, gf, df, ⟨⟩⟩
      exact ⟨((i.k bf jf gf df : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro b j g d
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · rintro ⟨bf, jf, gf, df, ⟨⟩⟩ b j g d he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Int.toNat_natCast, show ¬ (2 = 1) by decide, ↓reduceIte]
      have bf_k := F.h_batch bf
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp only [h232, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_40, F.hint_64, F.hint_88, h232]
      · simp only [h232, ↓reduceIte]
        obtain ⟨_, _, _, _, hl0, _, _⟩ := bf_k.hcu_k_full h232
        have hi0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ bf.1) := by
          have hm : (paramInt L 232 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
          rw [hm]; simp [MemRead.intAt?, hl0]
        have hp_nn : ¬ (paramInt L 232 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have hsb := signedBits_w32_of_nonneg bf_k.hcu_k_bnd.1 bf_k.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_40, F.hint_64, F.hint_88, h232, hp_nn, hi0, hsb]
    · rintro ⟨bf, jf, gf, df, ⟨⟩⟩
      exact ⟨((i.v bf jf gf df : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩

set_option maxHeartbeats 8000000 in
private theorem eval_lse_in_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[11]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b h r : ℤ),
        view.shape.InShape [b, h, r] ↔
          ∃ (hb : 0 ≤ b ∧ b < sz.B),
            (0 ≤ h ∧ h < sz.Hk * sz.G) ∧
            (0 ≤ r ∧ r < sz.seqlen_q ⟨b.toNat, by omega⟩)) ∧
      (∀ (e : view.shape.Index) (b h r : ℤ),
        e.toInts = [b, h, r] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer
            (paramInt L 160 .w64 +
              (if paramInt L 224 .w64 ≠ 0 then
                 h * paramInt L 212 .w32 + r + batchCuQ0 L M₀ b.toNat
               else
                 (b * (sz.Hk * sz.G : ℤ) + h) * paramInt L 180 .w32 + r) * 4)
            (.float .fp32))) ∧
      (∀ e : view.shape.Index, ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
  · intro b h r
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hh, hr⟩ => ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hr⟩,
           fun ⟨hb, hh, hr⟩ => ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hr⟩⟩
  · rintro ⟨bf, hf, rf, ⟨⟩⟩ b h r he
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    simp only [Int.toNat_natCast]
    have bf_q := F.h_batch bf
    have h180_sb := signedBits_w32_of_nonneg F.hbnd_180.1 F.h_p180.2
    have h96_sb : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
      rw [signedBits_w32_of_nonneg F.hbnd_96.1 (F.h_h.1 ▸ F.h_h.2), F.h_h.1]
    by_cases h224 : paramInt L 224 .w64 = 0
    · have h464 : paramInt L 464 .w8 = 0 := by rw [F.h_p464]; simp [h224]
      simp only [h224, ne_eq, not_true_eq_false, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_160, F.hint_464, F.hint_224, F.hint_96, F.hint_180, h224, h464, h96_sb, h180_sb]
    · have h464 : paramInt L 464 .w8 = 1 := by rw [F.h_p464]; simp [h224]
      obtain ⟨_, _, _, _, hp212_0, hp212_31, hl0, _, _⟩ := bf_q.hcu_q_full h224
      have h212_sb := signedBits_w32_of_nonneg hp212_0 hp212_31
      have hi0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ bf.1) := by
        have hm : (paramInt L 224 .w64 + (bf.1 : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (bf.1 : ℤ)).toNat := by congr 1; ring
        rw [hm]; simp [MemRead.intAt?, hl0]
      have hp_nn : ¬ (paramInt L 224 .w64 + (bf.1 : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
      have hsb0 := signedBits_w32_of_nonneg bf_q.hcu_q_bnd.1 bf_q.hcu_q_bnd.2
      simp only [h224, ne_eq, not_false_eq_true, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_160, F.hint_464, F.hint_224, F.hint_212, h224, h464, h212_sb, hp_nn, hi0, hsb0]
  · rintro ⟨bf, hf, rf, ⟨⟩⟩
    exact ⟨((i.softmax_lse bf hf rf : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩

private theorem dk_dv_write_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 1 ∨ vw = 2) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {cid : Dim3} {t iter : Nat} (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {row_val d_off : Nat} (hd_div4 : d_off % 4 = 0)
    {ad i0 i1 i2 i3 : SymTerm}
    (hrow_lt : row_val < sz.seqlen_k ⟨cid.y, by rw [← F.hgy]; exact hcy⟩)
    (hcol_le : (t % 8) * 8 + d_off + 4 ≤ sz.D)
    (hidx : (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (row_val : ℤ), (cid.z : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)])
    (haddr : evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad =
      some ((paramInt L (if vw = 1 then 488 else 496) .w64 +
        ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 560 else 568) .w64)
          else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64)) +
         (row_val : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 608 else 616) .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    ∃ view, layout.outputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      ∃ idx, (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad = some start ∧ 0 < 4 ∧
        (widthOfBytes 8).isSome ∧
        ((∀ (k : ℕ), k < 4 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 8 ∧ start = (p - (k : ℤ) * w_t.bytes) % 2 ^ 64 ∧
            (4 = 1 ∨ (p - (k : ℤ) * w_t.bytes) % 8 = 0)) ∨
        (view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧ ∀ (k : ℕ), k < 4 → ¬ view.shape.InShape (bumpLast idx k) ∧
          ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 4 * w_t.bytes = 8 ∧
            start = (p - (k : ℤ) * w_t.bytes) % 2 ^ 64 ∧ (4 = 1 ∨ (p - (k : ℤ) * w_t.bytes) % 8 = 0) ∧
            ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))), layout.outputs[k']? = some o →
              ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ e q wo →
                p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  obtain ⟨view, hvw_some, f_layout, hfl, hin_iff, heval_e⟩ := eval_dk_dv_out_view F hvw hlay
  refine ⟨view, hvw_some, f_layout, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl fun k hk => ⟨?_, ?_⟩⟩
  · simp only [bumpLast, List.cons.injEq]; rw [hin_iff]
    refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgy ▸ hcy)⟩,
      ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using (Nat.cast_lt.mpr hrow_lt : (row_val : ℤ) < _)⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgz ▸ hcz)⟩,
      ⟨by positivity, by omega⟩⟩
  · intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    simp only [Int.toNat_natCast] at hev
    have hp_al : paramInt L (if vw = 1 then 488 else 496) .w64 % 16 = 0 := by
      rcases hvw with rfl | rfl <;> [exact F.hp_align.2.2.2.2.1; exact F.hp_align.2.2.2.2.2]
    have hs_b : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 560 else 568) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_dk.1; exact F.hs_dv.1]
    have hs_r : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_dk.2.1; exact F.hs_dv.2.1]
    have hs_h : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 608 else 616) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_dk.2.2; exact F.hs_dv.2.2]
    have hbt_dvd : (8 : ℤ) ∣ (if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 560 else 568) .w64)
        else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 584 else 592) .w64)) := by
      by_cases h232 : paramInt L 232 .w64 = 0 <;> simp only [h232, ↓reduceIte] <;>
        [exact dvd_mul_of_dvd_right hs_b _; exact dvd_mul_of_dvd_right hs_r _]
    refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ?_⟩
    · apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · convert dk_dv_addr_mod8 (j := (row_val : ℤ)) (h := (cid.z : ℤ)) (d := (((t % 8) * 8 + d_off : ℕ) : ℤ)) hp_al hbt_dvd hs_r hs_h ⟨(((t % 8) * 2 + d_off / 4 : ℕ) : ℤ), by omega⟩ using 2
      dsimp only [Width.bytes]; push_cast; ring

private theorem q_do_read_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 0 ∨ vw = 10) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {cid : Dim3} {t iter : Nat} (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {row_val d_off : Nat} (hd_div8 : d_off % 8 = 0)
    {ad i0 i1 i2 i3 : SymTerm}
    (hrow_lt : row_val < sz.seqlen_q ⟨cid.y, by rw [← F.hgy]; exact hcy⟩)
    (hcol_le : (t % 8) * 8 + d_off + 8 ≤ sz.D)
    (hidx : (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (row_val : ℤ), (cid.z : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)])
    (haddr : evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad =
      some ((paramInt L (if vw = 0 then 0 else 472) .w64 +
        ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 0 then 24 else 528) .w64)
          else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64)) +
         (row_val : ℤ) * signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L (if vw = 0 then 72 else 544) .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    ∃ view, layout.inputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      ∃ idx, (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad = some start ∧ 0 < 8 ∧
        ∀ (j : ℕ), j < 8 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 8 * w_t.bytes = 16 ∧
              start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 8 * w_t.bytes = 16 ∧ start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64 ∧
            (8 = 1 ∨ (p - (j : ℤ) * w_t.bytes) % 16 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hvw_some, f_layout, hfl, hin_iff, heval_e, hval_e⟩ := eval_q_do_in_view (s := s) (i := i) F hvw hlay
  refine ⟨view, hvw_some, f_layout, hfl, _, hidx, _, haddr, by decide, fun j hj => ⟨Or.inr ?_, ?_⟩⟩
  · simp only [bumpLast, List.cons.injEq]; rw [hin_iff]
    refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgy ▸ hcy)⟩,
      ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using (Nat.cast_lt.mpr hrow_lt : (row_val : ℤ) < _)⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgz ▸ hcz)⟩,
      ⟨by positivity, by omega⟩⟩
  · intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    simp only [Int.toNat_natCast] at hev
    have hp_al : paramInt L (if vw = 0 then 0 else 472) .w64 % 16 = 0 := by
      rcases hvw with rfl | rfl <;> [exact F.hp_align.1; exact F.hp_align.2.2.2.1]
    have hs_b : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 0 then 24 else 528) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_q.1; exact F.hs_do.1]
    have hs_r : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_q.2.1; exact F.hs_do.2.1]
    have hs_h : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 0 then 72 else 544) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_q.2.2; exact F.hs_do.2.2]
    have hbt_dvd : (8 : ℤ) ∣ (if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 0 then 24 else 528) .w64)
        else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 0 then 48 else 536) .w64)) := by
      by_cases h224 : paramInt L 224 .w64 = 0 <;> simp only [h224, ↓reduceIte] <;>
        [exact dvd_mul_of_dvd_right hs_b _; exact dvd_mul_of_dvd_right hs_r _]
    refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
    · apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · convert qkv_addr_mod16 (j := (row_val : ℤ)) (h := (cid.z : ℤ)) (d := (((t % 8) * 8 + d_off : ℕ) : ℤ)) hp_al hbt_dvd hs_r hs_h ⟨((t % 8 + d_off / 8 : ℕ) : ℤ), by omega⟩ using 2
      dsimp only [Width.bytes]; push_cast; ring

private theorem kv_read_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 1 ∨ vw = 2) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {cid : Dim3} {t iter : Nat} (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {row_val d_off : Nat} (hd_div8 : d_off % 8 = 0)
    {ad i0 i1 i2 i3 : SymTerm}
    (hrow_lt : row_val < sz.seqlen_k ⟨cid.y, by rw [← F.hgy]; exact hcy⟩)
    (hcol_le : (t % 8) * 8 + d_off + 8 ≤ sz.D)
    (hidx : (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (row_val : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)])
    (haddr : evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad =
      some ((paramInt L (if vw = 1 then 8 else 16) .w64 +
        ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64)
          else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64)) +
         (row_val : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64) +
         ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 80 else 88) .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    ∃ view, layout.inputs[vw]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      ∃ idx, (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad = some start ∧ 0 < 8 ∧
        ∀ (j : ℕ), j < 8 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 8 * w_t.bytes = 16 ∧
              start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 8 * w_t.bytes = 16 ∧ start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64 ∧
            (8 = 1 ∨ (p - (j : ℤ) * w_t.bytes) % 16 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hvw_some, f_layout, hfl, hin_iff, heval_e, hval_e⟩ := eval_kv_in_view (s := s) (i := i) F hvw hlay
  have hg_lt : cid.z / sz.G < sz.Hk := by
    have hcz' : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
    have hG_pos : 0 < sz.G := by nlinarith
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcz')
  refine ⟨view, hvw_some, f_layout, hfl, _, hidx, _, haddr, by decide, fun j hj => ⟨Or.inr ?_, ?_⟩⟩
  · simp only [bumpLast, List.cons.injEq]; rw [hin_iff]
    refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgy ▸ hcy)⟩,
      ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using (Nat.cast_lt.mpr hrow_lt : (row_val : ℤ) < _)⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast hg_lt⟩,
      ⟨by positivity, by omega⟩⟩
  · intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    simp only [Int.toNat_natCast] at hev
    have hp_al : paramInt L (if vw = 1 then 8 else 16) .w64 % 16 = 0 := by
      rcases hvw with rfl | rfl <;> [exact F.hp_align.2.1; exact F.hp_align.2.2.1]
    have hs_b : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_k.1; exact F.hs_v.1]
    have hs_r : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_k.2.1; exact F.hs_v.2.1]
    have hs_h : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 80 else 88) .w64) := by
      rcases hvw with rfl | rfl <;> [exact F.hs_k.2.2; exact F.hs_v.2.2]
    have hbt_dvd : (8 : ℤ) ∣ (if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64)
        else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64)) := by
      by_cases h232 : paramInt L 232 .w64 = 0 <;> simp only [h232, ↓reduceIte] <;>
        [exact dvd_mul_of_dvd_right hs_b _; exact dvd_mul_of_dvd_right hs_r _]
    refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
    · apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · convert qkv_addr_mod16 (j := (row_val : ℤ)) (h := ((cid.z / sz.G : ℕ) : ℤ)) (d := (((t % 8) * 8 + d_off : ℕ) : ℤ)) hp_al hbt_dvd hs_r hs_h ⟨((t % 8 + d_off / 8 : ℕ) : ℤ), by omega⟩ using 2
      dsimp only [Width.bytes]; push_cast; ring

private theorem lse_read_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {cid : Dim3} {t iter : Nat} (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {row_val : Nat} {ad i0 i1 i2 : SymTerm}
    (hrow_lt : row_val < sz.seqlen_q ⟨cid.y, by rw [← F.hgy]; exact hcy⟩)
    (hidx : (ViewElem.mk 11 [i0, i1, i2]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), (row_val : ℤ)])
    (haddr : evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad =
      some ((paramInt L 160 .w64 +
        (if paramInt L 224 .w64 ≠ 0 then
           (cid.z : ℤ) * paramInt L 212 .w32 + (row_val : ℤ) + batchCuQ0 L M₀ cid.y
         else
           ((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (row_val : ℤ)) * 4) % 2 ^ 64)) :
    ∃ view, layout.inputs[11]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      ∃ idx, (ViewElem.mk 11 [i0, i1, i2]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ = some idx ∧
      ∃ start, evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ ad = some start ∧ 0 < 1 ∧
        ∀ (j : ℕ), j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
              start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - (j : ℤ) * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - (j : ℤ) * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s, i)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hvw_some, f_layout, hfl, hin_iff, heval_e, _⟩ := eval_lse_in_view (s := s) (i := i) F hlay
  refine ⟨view, hvw_some, f_layout, hfl, _, hidx, _, haddr, by decide, fun j hj => ⟨Or.inr ?_, ?_⟩⟩
  · have hj0 : j = 0 := by omega
    subst hj0; simp only [bumpLast, Nat.cast_zero, add_zero]; rw [hin_iff]
    exact ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgy ▸ hcy)⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast (F.hgz ▸ hcz)⟩,
      ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using (Nat.cast_lt.mpr hrow_lt : (row_val : ℤ) < _)⟩⟩
  · intro e he_idx
    have hj0 : j = 0 := by omega
    subst hj0; simp only [bumpLast, Nat.cast_zero, add_zero] at he_idx
    have hev := heval_e e _ _ _ he_idx
    simp only [Int.toNat_natCast] at hev
    refine ⟨_, .float .fp32, .w32, hev, rfl, rfl, ?_, Or.inl rfl⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero]


/-! ## 6. Per-Site Write & Read Step Lemmas -/

private theorem w_step_32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t134) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t134) ((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t134
  have had : evalInt env M₀ (t134) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_33 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t134) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t134) (SymTerm.const 8)) (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t134) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t134) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_34 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t161) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t161) (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := W.hm_t161
  have had : evalInt env M₀ (t161) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_35 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t161) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t161) (SymTerm.const 8)) ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t161) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t161) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_36 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t173) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t173) (((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := W.hm_t173
  have had : evalInt env M₀ (t173) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_37 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t173) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t173) (SymTerm.const 8)) ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t173) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t173) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_38 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t176) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t176) ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := W.hm_t176
  have had : evalInt env M₀ (t176) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_39 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t176) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t176) (SymTerm.const 8)) (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t176) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t176) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_40 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t177) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t177) ((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := W.hm_t177
  have had : evalInt env M₀ (t177) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_41 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t177) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t177) (SymTerm.const 8)) (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t177) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t177) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_42 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t180) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t180) (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := W.hm_t180
  have had : evalInt env M₀ (t180) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_43 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t180) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t180) (SymTerm.const 8)) ((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t180) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t180) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_44 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t181) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t181) (((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) := W.hm_t181
  have had : evalInt env M₀ (t181) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_45 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 8)) ((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t181) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_46 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t184) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t184) ((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) := W.hm_t184
  have had : evalInt env M₀ (t184) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_47 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t184) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t184) (SymTerm.const 8)) (((((((paramInt L 488 .w64) + (((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 584 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 560 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 608 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 584 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + ((signedBits .w64 (paramInt L 584 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t184) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t184) (SymTerm.const 8)) = some ((paramInt L 488 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 560 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 584 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 584 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 608 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_48 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t186) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t186) ((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t186
  have had : evalInt env M₀ (t186) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_49 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t186) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t186) (SymTerm.const 8)) (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t186) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t186) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_50 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t187) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t187) (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := W.hm_t187
  have had : evalInt env M₀ (t187) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_51 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t187) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t187) (SymTerm.const 8)) ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t187) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t187) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_52 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t189) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t189) (((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := W.hm_t189
  have had : evalInt env M₀ (t189) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_53 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t189) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t189) (SymTerm.const 8)) ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t189) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t189) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_54 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t190) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t190) ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := W.hm_t190
  have had : evalInt env M₀ (t190) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_55 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t190) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t190) (SymTerm.const 8)) (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t190) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t190) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_56 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t191) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t191) ((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := W.hm_t191
  have had : evalInt env M₀ (t191) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_57 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 8)) (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t191) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_58 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t192) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t192) (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := W.hm_t192
  have had : evalInt env M₀ (t192) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_59 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t192) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t192) (SymTerm.const 8)) ((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t192) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t192) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_60 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t193) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t193) (((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) := W.hm_t193
  have had : evalInt env M₀ (t193) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_61 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t156]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 8)) ((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t193) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_62 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t194) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t194) ((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) := W.hm_t194
  have had : evalInt env M₀ (t194) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_63 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} {n_tr : ℤ}
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 256)
    (htr : evalInt (cutThreadEnv cuts L cid t) M₀ t141 = some n_tr) (hit : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (t128)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, SymTerm.var (Var.sreg (SReg.ctaidZ)), t167]).indicesAt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ =
      some [(cid.y : ℤ), (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some outerLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t194) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  intro b
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t2 :=
    holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd))
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2 ht2_th
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by
    have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t194) (SymTerm.const 8)) (((((((paramInt L 496 .w64) + (((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 592 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 568 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 616 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 592 .w64)) * ((t / 8 : ℕ) : ℤ))))) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + ((signedBits .w64 (paramInt L 592 .w64)) * 64)) + (128 : ℤ)) + (8 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t194) (eval64_const env M₀ 8))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t194) (SymTerm.const 8)) = some ((paramInt L 496 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 568 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 592 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 592 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 616 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 208, guard := t128, addr := t196, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 10 [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 10) he.hcy (evalInt_of_evalMod64_eq W.hm_t198 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t196) ((paramInt L 472 .w64) + (((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t196
  have had : evalInt env M₀ (t196) = some ((paramInt L 472 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 528 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 536 .w64)) + ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 536 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 544 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 210, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t196) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 10 [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 10) he.hcy (evalInt_of_evalMod64_eq W.hm_t198 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t196) (SymTerm.const 128)) (((paramInt L 472 .w64) + (((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t196) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t196) (SymTerm.const 128)) = some ((paramInt L 472 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 528 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 536 .w64)) + ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 536 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 544 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 214, guard := t128, addr := t200, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 10 [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 10) he.hcy (evalInt_of_evalMod64_eq W.hm_t201 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t200) ((paramInt L 472 .w64) + ((((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))))) := W.hm_t200
  have had : evalInt env M₀ (t200) = some ((paramInt L 472 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 528 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 536 .w64)) + ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 536 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 544 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_5 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 216, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t200) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 10 [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 10) he.hcy (evalInt_of_evalMod64_eq W.hm_t201 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t200) (SymTerm.const 128)) (((paramInt L 472 .w64) + ((((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 536 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 528 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 536 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 544 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 536 .w64)) * ((t / 8 : ℕ) : ℤ)))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t200) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t200) (SymTerm.const 128)) = some ((paramInt L 472 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 528 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 536 .w64)) + ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 536 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 544 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 217, guard := t128, addr := t203, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t198 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t203) ((paramInt L 0 .w64) + (((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t203
  have had : evalInt env M₀ (t203) = some ((paramInt L 0 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 48 .w64)) + ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_7 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 220, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t203) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t198 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-64 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t203) (SymTerm.const 128)) (((paramInt L 0 .w64) + (((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t203) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t203) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 48 .w64)) + ((sz.seqlen_q b - 64 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_8 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 225, guard := t128, addr := t205, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t201 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t205) ((paramInt L 0 .w64) + ((((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))))) := W.hm_t205
  have had : evalInt env M₀ (t205) = some ((paramInt L 0 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 48 .w64)) + ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_9 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 228, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t201, SymTerm.var (Var.sreg (SReg.ctaidZ)), t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hrow_lt : sz.seqlen_q b - 64 + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t201 (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((-32 : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)) (((paramInt L 0 .w64) + ((((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))) + (((signedBits .w64 (paramInt L 48 .w64)) * 32) + ((((((signedBits .w64 (paramInt L 48 .w64)) * ((sz.seqlen_q b - 64 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((signedBits .w64 (paramInt L 48 .w64)) * ((t / 8 : ℕ) : ℤ)))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t205) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + ((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 48 .w64)) + ((sz.seqlen_q b - 64 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ↓reduceIte]; have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact q_do_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_10 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 236, guard := t128, addr := t212, bytes := 4, loop := some outerLoop,
        lift := .elems (ViewElem.mk 11 [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 64)]) 1, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have ht_t19 : evalInt env M₀ t19 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t19) (ntid := 256) (f := fun u => ((u / 32 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t130 : evalInt env M₀ t130 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t132 : evalInt env M₀ t132 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t132) (ntid := 256) (f := fun u => ((u / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t156 : evalInt env M₀ t156 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t162 : evalInt env M₀ t162 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t167 : evalInt env M₀ t167 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t210 : evalInt env M₀ t210 = some ((((t / 32) % 2) * 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t210) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t211 : evalInt env M₀ t211 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t211) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t214 : evalInt env M₀ t214 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t214) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hm_lse_base := eval_lse_base_emn F hSafe b he hcy hcz S
  have hrow_lt : (sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 0) < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hidx := indicesAt_3_eq (v := 11) S.h_cy_u64 S.h_cz_u64 (evalInt_of_evalMod64_eq (evalMod64_sub (bas := .s) (eval64_of_mod W.hm_t215) (eval64_const env M₀ 64)) (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) - (64 : ℤ)) = (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 0) : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega))
  have hm_t212 : EvalMod64 env M₀ t212 ((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) := by unfold t212; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_lse_base) (eval64_of_evalInt (evalInt_tid_of_check (x := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.b, width := Width.w32 }) (t210) (t211)) (SymTerm.const 4)) (ntid := 256) (f := fun u => ((4 * (((u / 32) % 2) * 16 + (u % 32) / 4) : ℕ) : ℤ)) he.htid ht rfl rfl)))
  have had_raw : EvalMod64 env M₀ (t212) ((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) := hm_t212
  have had : evalInt env M₀ (t212) = some ((paramInt L 160 .w64 + (if paramInt L 224 .w64 ≠ 0 then (cid.z : ℤ) * paramInt L 212 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 0) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y else ((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 0) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ne_eq, not_true_eq_false, ↓reduceIte]
    have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact lse_read_lands_core F hlay hcy hcz hrow_lt hidx had

private theorem r_step_11 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 237, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 32), bytes := 4, loop := some outerLoop,
        lift := .elems (ViewElem.mk 11 [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 56)]) 1, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have ht_t19 : evalInt env M₀ t19 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t19) (ntid := 256) (f := fun u => ((u / 32 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t130 : evalInt env M₀ t130 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t132 : evalInt env M₀ t132 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t132) (ntid := 256) (f := fun u => ((u / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t156 : evalInt env M₀ t156 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t162 : evalInt env M₀ t162 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t167 : evalInt env M₀ t167 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t210 : evalInt env M₀ t210 = some ((((t / 32) % 2) * 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t210) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t211 : evalInt env M₀ t211 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t211) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t214 : evalInt env M₀ t214 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t214) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hm_lse_base := eval_lse_base_emn F hSafe b he hcy hcz S
  have hrow_lt : (sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 8) < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hidx := indicesAt_3_eq (v := 11) S.h_cy_u64 S.h_cz_u64 (evalInt_of_evalMod64_eq (evalMod64_sub (bas := .s) (eval64_of_mod W.hm_t215) (eval64_const env M₀ 56)) (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) - (56 : ℤ)) = (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega))
  have hm_t212 : EvalMod64 env M₀ t212 ((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) := by unfold t212; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_lse_base) (eval64_of_evalInt (evalInt_tid_of_check (x := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.b, width := Width.w32 }) (t210) (t211)) (SymTerm.const 4)) (ntid := 256) (f := fun u => ((4 * (((u / 32) % 2) * 16 + (u % 32) / 4) : ℕ) : ℤ)) he.htid ht rfl rfl)))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 32)) (((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) + (32 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod hm_t212) (eval64_const env M₀ 32))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 32)) = some ((paramInt L 160 .w64 + (if paramInt L 224 .w64 ≠ 0 then (cid.z : ℤ) * paramInt L 212 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y else ((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ne_eq, not_true_eq_false, ↓reduceIte]
    have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact lse_read_lands_core F hlay hcy hcz hrow_lt hidx had

private theorem r_step_12 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 238, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 128), bytes := 4, loop := some outerLoop,
        lift := .elems (ViewElem.mk 11 [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 32)]) 1, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have ht_t19 : evalInt env M₀ t19 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t19) (ntid := 256) (f := fun u => ((u / 32 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t130 : evalInt env M₀ t130 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t132 : evalInt env M₀ t132 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t132) (ntid := 256) (f := fun u => ((u / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t156 : evalInt env M₀ t156 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t162 : evalInt env M₀ t162 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t167 : evalInt env M₀ t167 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t210 : evalInt env M₀ t210 = some ((((t / 32) % 2) * 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t210) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t211 : evalInt env M₀ t211 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t211) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t214 : evalInt env M₀ t214 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t214) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hm_lse_base := eval_lse_base_emn F hSafe b he hcy hcz S
  have hrow_lt : (sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 32) < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hidx := indicesAt_3_eq (v := 11) S.h_cy_u64 S.h_cz_u64 (evalInt_of_evalMod64_eq (evalMod64_sub (bas := .s) (eval64_of_mod W.hm_t215) (eval64_const env M₀ 32)) (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) - (32 : ℤ)) = (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 32) : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega))
  have hm_t212 : EvalMod64 env M₀ t212 ((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) := by unfold t212; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_lse_base) (eval64_of_evalInt (evalInt_tid_of_check (x := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.b, width := Width.w32 }) (t210) (t211)) (SymTerm.const 4)) (ntid := 256) (f := fun u => ((4 * (((u / 32) % 2) * 16 + (u % 32) / 4) : ℕ) : ℤ)) he.htid ht rfl rfl)))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 128)) (((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) + (128 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod hm_t212) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 128)) = some ((paramInt L 160 .w64 + (if paramInt L 224 .w64 ≠ 0 then (cid.z : ℤ) * paramInt L 212 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 32) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y else ((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 32) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ne_eq, not_true_eq_false, ↓reduceIte]
    have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact lse_read_lands_core F hlay hcy hcz hrow_lt hidx had

private theorem r_step_13 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 239, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 160), bytes := 4, loop := some outerLoop,
        lift := .elems (ViewElem.mk 11 [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 24)]) 1, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have ht_t19 : evalInt env M₀ t19 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t19) (ntid := 256) (f := fun u => ((u / 32 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t130 : evalInt env M₀ t130 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t132 : evalInt env M₀ t132 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t132) (ntid := 256) (f := fun u => ((u / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t156 : evalInt env M₀ t156 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t162 : evalInt env M₀ t162 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t167 : evalInt env M₀ t167 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t210 : evalInt env M₀ t210 = some ((((t / 32) % 2) * 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t210) (ntid := 256) (f := fun u => ((((u / 32) % 2) * 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t211 : evalInt env M₀ t211 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t211) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht_t214 : evalInt env M₀ t214 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tid_of_check (x := t214) (ntid := 256) (f := fun u => (((u % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hm_lse_base := eval_lse_base_emn F hSafe b he hcy hcz S
  have hrow_lt : (sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 40) < sz.seqlen_q b := by have := S.hq_ge64.1; omega
  have hidx := indicesAt_3_eq (v := 11) S.h_cy_u64 S.h_cz_u64 (evalInt_of_evalMod64_eq (evalMod64_sub (bas := .s) (eval64_of_mod W.hm_t215) (eval64_const env M₀ 24)) (by have hq_d : ((sz.seqlen_q b / 64 : ℕ) : ℤ) * 64 = (sz.seqlen_q b : ℤ) := (by have := S.hq_ge64.2; omega); have := S.hq_ge64.1; omega : (((((((t / 32) % 2) * 16 : ℕ) : ℤ) + (((sz.seqlen_q b / 64 : ℕ) : ℤ) * (64 : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) - (24 : ℤ)) = (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 40) : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega))
  have hm_t212 : EvalMod64 env M₀ t212 ((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) := by unfold t212; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_lse_base) (eval64_of_evalInt (evalInt_tid_of_check (x := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.b, width := Width.w32 }) (t210) (t211)) (SymTerm.const 4)) (ntid := 256) (f := fun u => ((4 * (((u / 32) % 2) * 16 + (u % 32) / 4) : ℕ) : ℤ)) he.htid ht rfl rfl)))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 160)) (((paramInt L 160 .w64 + (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((sz.seqlen_q b - 64 : ℕ) : ℤ)) * 4) + ((4 * (((t / 32) % 2) * 16 + (t % 32) / 4) : ℕ) : ℤ)) + (160 : ℤ)) := (evalMod64_add (bas := .b) (eval64_of_mod hm_t212) (eval64_const env M₀ 160))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t212) (SymTerm.const 160)) = some ((paramInt L 160 .w64 + (if paramInt L 224 .w64 ≠ 0 then (cid.z : ℤ) * paramInt L 212 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 40) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y else ((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (((sz.seqlen_q b - 64 + ((t / 32) % 2) * 16 + (t % 32) / 4 + 40) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.1, ne_eq, not_true_eq_false, ↓reduceIte]
    have := S.hq_ge64.1; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact lse_read_lands_core F hlay hcy hcz hrow_lt hidx had

private theorem r_step_14 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 252, guard := t128, addr := t221, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t221) ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t221
  have had : evalInt env M₀ (t221) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_15 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 254, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)) (((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t221) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_16 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 260, guard := t128, addr := t226, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t226) ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := W.hm_t226
  have had : evalInt env M₀ (t226) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_17 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 262, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 128)) (((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t226) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_18 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 267, guard := t128, addr := t229, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t229) ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := W.hm_t229
  have had : evalInt env M₀ (t229) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_19 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 269, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t229) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t229) (SymTerm.const 128)) (((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t229) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t229) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_20 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 274, guard := t128, addr := t231, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t231) ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) := W.hm_t231
  have had : evalInt env M₀ (t231) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_21 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 276, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t231) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t231) (SymTerm.const 128)) (((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32)) + ((signedBits .w64 (paramInt L 56 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t231) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t231) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 56 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_22 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 285, guard := t128, addr := t235, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t235) ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))))) := W.hm_t235
  have had : evalInt env M₀ (t235) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_23 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 287, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t235) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t138, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t235) (SymTerm.const 128)) (((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t235) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t235) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_24 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 293, guard := t128, addr := t239, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t239) ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := W.hm_t239
  have had : evalInt env M₀ (t239) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_25 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 295, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t239) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t174, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t239) (SymTerm.const 128)) (((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t239) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t239) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_26 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 300, guard := t128, addr := t242, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t242) ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := W.hm_t242
  have had : evalInt env M₀ (t242) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_27 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 302, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t242) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t242) (SymTerm.const 128)) (((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t242) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t242) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_28 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 307, guard := t128, addr := t244, bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t130]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (t244) ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) := W.hm_t244
  have had : evalInt env M₀ (t244) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

private theorem r_step_29 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 309, guard := t128, addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (SymTerm.const 128), bytes := 16, loop := some outerLoop,
        lift := .elems (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t182, t222, t162]) 8, cells := [] } := by
  intro cid t hgrid
  refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  obtain ⟨hncx1, _, _, hcx_nb, htr_eq⟩ := (eval_outer_loop F ⟨hcx, hcy, hcz, ht⟩).2
    (holdsIn_t2_thread_of_iter F hcx (holdsIn_and_left (show HoldsIn env M₀ (.app2 (.pbin .and) t2 t11) from hgd)))
  try dsimp only [outerLoop] at htr
  rw [htr_eq, Option.some.injEq] at htr; subst htr
  obtain ⟨_, hqb_lt, hit_31⟩ := qblk_lt_p184 rfl F.h_p184.2.2 (by exact_mod_cast hncx1) (Nat.cast_nonneg _) hcx_nb (Nat.cast_nonneg _) hit
  have S := eval_spine_emn F b rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by exact_mod_cast hit_31)
  have W := eval_w64all F b he ht S
  have hlk_lt := holdsIn_of_evalInt_ite S.h_t128 hgd
  have hrow_lt : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 < sz.seqlen_k b := by have := S.hlk_mod; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d; omega
  have hidx := indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := (F.h_batch b).hq_cap; omega)) S.h_g_u64 ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had_raw : EvalMod64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (SymTerm.const 128)) (((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((cid.x + iter * L.nctaid.x) * 128 : ℕ) : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32)) + ((signedBits .w64 (paramInt L 64 .w64)) * 32))))) + (128 : ℤ)) := (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t244) (eval64_const env M₀ 128))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64) else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L 64 .w64)) + (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    rw [had_raw]; simp only [F.h_even_mn.2.1, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring
  exact kv_read_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hrow_lt hcol_le hidx had

/-! ## 7. `writes_land`, `one_writer`, `non_lse_reads_land`, & `read_events_land_under_safe` -/

set_option maxHeartbeats 8000000 in
/-- `writes_land` under `Safe3162` across all write sites. -/
theorem writes_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ w hw
  have F := launch_pre_facts hSafe.2.2 hL hM hpre
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_32 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_33 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_34 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_35 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_36 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_37 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_38 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_39 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_40 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_41 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_42 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_43 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_44 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_45 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_46 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_47 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inl rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_48 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_49 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_50 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_51 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_52 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_53 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_54 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_55 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_56 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_57 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_58 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_59 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_60 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_61 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_62 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  rcases List.mem_cons.mp hw with rfl | hw
  · intro cid t hgrid
    refine ⟨(eval_outer_loop F hgrid).1, fun iter ⟨n_tr, htr, hit⟩ hgd layout hlay => ?_⟩
    rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
    obtain ⟨hr, hc, hi, ha⟩ := w_step_63 F hcx hcy hcz ht htr hit hgd
    exact dk_dv_write_lands_core F (Or.inr rfl) hlay hcy hcz (by decide) hr hc hi ha
  nomatch hw

private def WriteAligned (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (w : WriteEventSummary) (vw sp byts : Nat) : Prop :=
  w.elem.view = vw ∧ w.span = sp ∧ w.bytes = byts ∧
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
      InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
      LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
      HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
      w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
      idx ≠ [] ∧ (sp : ℤ) ∣ idx.getLastD 0

set_option maxHeartbeats 8000000 in
private theorem write_aligned :
    ∀ w ∈ summary.writes,
      WriteAligned 𝕜 w 0 1 4 ∨ WriteAligned 𝕜 w 1 4 8 ∨ WriteAligned 𝕜 w 2 4 8 := by
  intro w hw
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hgd _ => False.elim (not_holdsIn_of_mustNeedIter0 (x := t13) rfl rfl hgd)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 0 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 1 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 16 : ℕ), by push_cast; ring⟩ hidx⟩)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx =>
      idx_aligned_4_of_4 (evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rw [summary_ntid] at hg; exact hg.2.2.2) rfl rfl)
        ⟨((t % 8) * 2 + 17 : ℕ), by push_cast; ring⟩ hidx⟩)
  nomatch hw

/-- Unconditional `one_writer` (`OneWriter`). -/
theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.oneWriter_of_elems (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ ?_
  · intro n₁ n₂ h₁ h₂ _
    have ha₁ := write_aligned (𝕜 := 𝕜) summary.writes[n₁] (List.getElem_mem h₁)
    have ha₂ := write_aligned (𝕜 := 𝕜) summary.writes[n₂] (List.getElem_mem h₂)
    rcases ha₁ with ⟨hv₁, hsp₁, hb₁, hd₁⟩ | ⟨hv₁, hsp₁, hb₁, hd₁⟩ | ⟨hv₁, hsp₁, hb₁, hd₁⟩ <;>
      rcases ha₂ with ⟨hv₂, hsp₂, hb₂, hd₂⟩ | ⟨hv₂, hsp₂, hb₂, hd₂⟩ | ⟨hv₂, hsp₂, hb₂, hd₂⟩
    all_goals first
      | exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) hsp₁ hsp₂ hb₁ hb₂ hd₁ hd₂
      | (intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; rw [hv₁, hv₂] at hview; nomatch hview)
  · intro n₁ _ h₁ _ _ L M₀ sz s i cuts _ _ _ _ _ hplaced layout hl o₁ ho₁ _ _
      cid _ t _ iter₁ _ _ _ hg _ hit₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
    have hw₁_mem : summary.writes[n₁] ∈ summary.writes := List.getElem_mem h₁
    have hv := write_view_pos_of_holds summary.writes[n₁] hw₁_mem L M₀ cuts cid t iter₁ hg₁
    have hbuf_f := hasBuffer_false_of_dk_dv L hl hv ho₁
    obtain ⟨_, _, _, hwl⟩ := hplaced
    obtain ⟨-, hland₁⟩ := hwl summary.writes[n₁] hw₁_mem cid t hg
    obtain ⟨o', ho', _, _, idx', hidx', _, _, hsp₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
    rw [ho₁, Option.some.injEq] at ho'; subst ho'
    rw [hi₁, Option.some.injEq] at hidx'; subst hidx'
    rcases hrun₁ with hrun₁ | ⟨hbuf_t, -⟩
    · exact absurd (hrun₁ 0 hsp₁).1 (hpad₁ 0 hsp₁)
    · rw [hbuf_f] at hbuf_t; exact Bool.noConfusion hbuf_t

set_option maxHeartbeats 8000000 in
/-- `ReadEventLands` on all reads except `d = 0` `softmax_lse` (`view = 11`) under `Safe3162`. -/
theorem non_lse_reads_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads,
        (∀ el sp, r.lift = .elems el sp → r.loop = some outerLoop → el.view ≠ 11) →
        summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ r hr
  have F := launch_pre_facts hSafe.2.2 hL hM hpre
  rw [summary_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact trivial
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact trivial
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_2 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_3 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_4 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_5 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_6 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_7 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_8 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_9 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro hno; exact absurd rfl (hno _ _ rfl rfl)
  rcases List.mem_cons.mp hr with rfl | hr
  · intro hno; exact absurd rfl (hno _ _ rfl rfl)
  rcases List.mem_cons.mp hr with rfl | hr
  · intro hno; exact absurd rfl (hno _ _ rfl rfl)
  rcases List.mem_cons.mp hr with rfl | hr
  · intro hno; exact absurd rfl (hno _ _ rfl rfl)
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_14 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_15 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_16 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_17 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_18 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_19 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_20 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_21 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_22 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_23 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_24 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_25 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_26 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_27 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_28 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _; exact r_step_29 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro _ cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  nomatch hr

set_option maxHeartbeats 8000000 in
/-- Full `ReadEventLands` across all reads under `Safe3162`. -/
theorem read_events_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ r hr
  have F := launch_pre_facts hSafe.2.2 hL hM hpre
  rw [summary_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact trivial
  rcases List.mem_cons.mp hr with rfl | hr
  · exact trivial
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_2 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_3 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_4 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_5 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_6 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_7 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_8 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_9 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_10 F hSafe
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_11 F hSafe
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_12 F hSafe
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_13 F hSafe
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_14 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_15 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_16 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_17 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_18 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_19 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_20 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_21 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_22 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_23 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_24 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_25 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_26 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_27 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_28 F
  rcases List.mem_cons.mp hr with rfl | hr
  · exact r_step_29 F
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t _
    exact ⟨fun hent => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hent),
           fun iter _ hgd => False.elim (not_holdsIn_of_mustNeedIter0 rfl rfl hgd)⟩
  nomatch hr

/-! ## 8. `writerAt` Evaluators & `ElementsWritten` (`dk`, `dv`, and Master Bundle) -/

private theorem eval_wth_row {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hj : j ≤ 131072) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ t149 = some ((((j % 32) * 8 : ℕ) : ℤ)) := by
  intro wenv
  have hj_ev : evalInt wenv M₀ (.var (.outIndex 1)) = some (j : ℤ) := rfl
  have hj2 : evalInt wenv M₀ t143 = some ((2 * j : ℕ) : ℤ) := by
    unfold t143
    exact evalInt_of_evalMod64_eq
      (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hj_ev) (eval64_const wenv M₀ 2))
      (by push_cast; ring) (Nat.cast_nonneg _) (by omega)
  have hrem : evalInt wenv M₀ t148 = some (((2 * (j % 128) : ℕ) : ℤ)) := by
    unfold t148
    exact (evalInt_rem_u64 256 hj2 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)).trans
      (by congr 1; omega)
  have hshr : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w64⟩) t148 (.const 1)) = some (((j % 128 : ℕ) : ℤ)) :=
    (evalInt_shr_u64 1 1 rfl (by decide) hrem (Nat.cast_nonneg _) (by omega)).trans (by congr 1; omega)
  have hand : evalInt wenv M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t148 (.const 1)) (.const 31)) =
      some (((j % 32 : ℕ) : ℤ)) := by
    have h := evalInt_and_u64 31 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 31 by decide, nat_and_31_eq_mod] at h
    exact h.trans (by congr 1; omega)
  unfold t149
  rw [evalInt_shl64_lit (bas := .u) 3 3 rfl (by decide) hand,
      show (((j % 32 : ℕ) : ℤ) * 2 ^ 3) = (((j % 32) * 8 : ℕ) : ℤ) by push_cast; ring,
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]

private theorem eval_wth_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hj : j ≤ 131072) (hd : d < 128)
    (hqd : (if d < 64 then 0 else 2) + ((d % 8) / 4) = 0) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ t150 = some ((((j % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) := by
  intro wenv
  have hrow := eval_wth_row (L := L) (M₀ := M₀) (cuts := cuts) (b := b) (j := j) (h := h) (d := d) hj
  have hcol : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) = some ((((d % 64) / 8 : ℕ) : ℤ)) :=
    evalInt_outIdx3_cond (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) 0 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) rfl rfl hd hqd
  unfold t150
  have hor := evalInt_or_u64 hcol hrow (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hor_eq : ((d % 64) / 8 ||| (j % 32) * 8) = (j % 32) * 8 + (d % 64) / 8 := by
    rw [Nat.or_comm]
    exact or_eq_add_of_dvd 3 ⟨j % 32, by ring⟩ (by omega)
  rw [hor_eq] at hor
  exact evalInt_or_zero_right hor (by omega)

private theorem eval_wth_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hj : j ≤ 131072) (hd : d < 128)
    (hqd : (if d < 64 then 0 else 2) + ((d % 8) / 4) = 1) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ t158 = some ((((j % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) := by
  intro wenv
  have hrow := eval_wth_row (L := L) (M₀ := M₀) (cuts := cuts) (b := b) (j := j) (h := h) (d := d) hj
  have hcol : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t157) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) = some ((((d % 64) / 8 : ℕ) : ℤ)) :=
    evalInt_outIdx3_cond (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t157) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) 1 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) rfl rfl hd hqd
  unfold t158
  have hor := evalInt_or_u64 hcol hrow (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hor_eq : ((d % 64) / 8 ||| (j % 32) * 8) = (j % 32) * 8 + (d % 64) / 8 := by
    rw [Nat.or_comm]
    exact or_eq_add_of_dvd 3 ⟨j % 32, by ring⟩ (by omega)
  rw [hor_eq] at hor
  exact evalInt_or_zero_right hor (by omega)

private theorem eval_wth_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hj : j ≤ 131072) (hd : d < 128)
    (hqd : (if d < 64 then 0 else 2) + ((d % 8) / 4) = 2) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ t164 = some ((((j % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) := by
  intro wenv
  have hrow := eval_wth_row (L := L) (M₀ := M₀) (cuts := cuts) (b := b) (j := j) (h := h) (d := d) hj
  have hcol : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t163) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) = some ((((d % 64) / 8 : ℕ) : ℤ)) :=
    evalInt_outIdx3_cond (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t163) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) 2 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) rfl rfl hd hqd
  unfold t164
  have hor := evalInt_or_u64 hcol hrow (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hor_eq : ((d % 64) / 8 ||| (j % 32) * 8) = (j % 32) * 8 + (d % 64) / 8 := by
    rw [Nat.or_comm]
    exact or_eq_add_of_dvd 3 ⟨j % 32, by ring⟩ (by omega)
  rw [hor_eq] at hor
  exact evalInt_or_zero_right hor (by omega)

private theorem eval_wth_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hj : j ≤ 131072) (hd : d < 128)
    (hqd : (if d < 64 then 0 else 2) + ((d % 8) / 4) = 3) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ t169 = some ((((j % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) := by
  intro wenv
  have hrow := eval_wth_row (L := L) (M₀ := M₀) (cuts := cuts) (b := b) (j := j) (h := h) (d := d) hj
  have hcol : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t168) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) = some ((((d % 64) / 8 : ℕ) : ℤ)) :=
    evalInt_outIdx3_cond (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t168) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) 3 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) rfl rfl hd hqd
  unfold t169
  have hor := evalInt_or_u64 hcol hrow (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hor_eq : ((d % 64) / 8 ||| (j % 32) * 8) = (j % 32) * 8 + (d % 64) / 8 := by
    rw [Nat.or_comm]
    exact or_eq_add_of_dvd 3 ⟨j % 32, by ring⟩ (by omega)
  rw [hor_eq] at hor
  exact evalInt_or_zero_right hor (by omega)

private theorem eval_wcta_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {b j h d : Nat} (hncx1 : 1 ≤ L.nctaid.x) (hncx_le : L.nctaid.x ≤ 33554432)
    (hj : j ≤ 131072) (hb : b < 2 ^ 16) (hh : h < 2 ^ 16) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])
    evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)) = some ((((j / 128) % L.nctaid.x : ℕ) : ℤ)) ∧
    evalInt wenv M₀ t145 = some (b : ℤ) ∧
    evalInt wenv M₀ t146 = some (h : ℤ) ∧
    evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)) = some ((((j / 128) / L.nctaid.x : ℕ) : ℤ)) := by
  intro wenv
  have hncx_ev : evalInt wenv M₀ (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) := rfl
  have ht_ncx : evalInt wenv M₀ t135 = some (L.nctaid.x : ℤ) := by
    unfold t135; exact evalInt_cvt_s32_64_nonneg (sd := false) hncx_ev (Nat.cast_nonneg _) (by omega)
  have hj_ev : evalInt wenv M₀ (.var (.outIndex 1)) = some (j : ℤ) := rfl
  have hjblk : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.outIndex 1)) (.const 128)) =
      some (((j / 128 : ℕ) : ℤ)) :=
    evalInt_div_u64 128 hj_ev (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
  have hcx_ev : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)) = some ((((j / 128) % L.nctaid.x : ℕ) : ℤ)) :=
    evalInt_rem_u64_var hjblk ht_ncx (Nat.cast_nonneg _) (by omega) (by exact_mod_cast hncx1) (by omega)
  have hwin_ev : evalInt wenv M₀ (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)) = some ((((j / 128) / L.nctaid.x : ℕ) : ℤ)) :=
    evalInt_div_u64_var hjblk ht_ncx (Nat.cast_nonneg _) (by omega) (by exact_mod_cast hncx1) (by omega)
  have hb_ev : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have hb2 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) = some ((2 * b : ℕ) : ℤ) :=
    evalInt_of_evalMod64_eq (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hb_ev) (eval64_const wenv M₀ 2))
      (by push_cast; ring) (Nat.cast_nonneg _) (by omega)
  have hcy_ev : evalInt wenv M₀ t145 = some (b : ℤ) := by
    unfold t145
    exact (evalInt_div_u64 2 hb2 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)).trans (by congr 1; omega)
  have hh_ev : evalInt wenv M₀ (.var (.outIndex 2)) = some (h : ℤ) := rfl
  have hh2 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 2)) = some ((2 * h : ℕ) : ℤ) :=
    evalInt_of_evalMod64_eq (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hh_ev) (eval64_const wenv M₀ 2))
      (by push_cast; ring) (Nat.cast_nonneg _) (by omega)
  have hcz_ev : evalInt wenv M₀ t146 = some (h : ℤ) := by
    unfold t146
    exact (evalInt_div_u64 2 hh2 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)).trans (by congr 1; omega)
  exact ⟨hcx_ev, hcy_ev, hcz_ev, hwin_ev⟩

private theorem eval_writerAt_dk {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {st : Nat} {gd ad : SymTerm} {el : ViewElem} {wth : SymTerm} {wdom : List SymTerm}
    {b j h d t_val : Nat}
    (hncx1 : 1 ≤ L.nctaid.x) (hncx_le : L.nctaid.x ≤ 33554432)
    (hj : j ≤ 131072) (hb : b < 2 ^ 16) (hh : h < 2 ^ 16)
    (hth : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])) M₀ wth = some (t_val : ℤ)) :
    (WriteEventSummary.mk st gd ad 8 4 el (some outerLoop) none false
      [(Var.sreg SReg.ctaidX, SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg SReg.ctaidY, t145), (Var.sreg SReg.ctaidZ, t146)]
      wth [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))] wdom).writerAt L M₀ cuts [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)] =
      some (⟨(j / 128) % L.nctaid.x, b, h⟩, t_val, (j / 128) / L.nctaid.x) := by
  obtain ⟨hcx_e, hcy_e, hcz_e, hwin_e⟩ := eval_wcta_common (L := L) (M₀ := M₀) (cuts := cuts)
    (b := b) (j := j) (h := h) (d := d) hncx1 hncx_le hj hb hh
  simp only [WriteEventSummary.writerAt, outerLoop, List.lookup,
    show (Var.sreg .ctaidX == Var.sreg .ctaidX) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidY) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidY) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true by decide,
    show (Var.iter 0 == Var.iter 0) = true by decide,
    hcx_e, hcy_e, hcz_e, hwin_e, hth,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, pure, Option.pure_def, Int.toNat_natCast]

private theorem eval_writerAt_dv {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {st : Nat} {gd ad : SymTerm} {el : ViewElem} {wth : SymTerm} {wdom : List SymTerm}
    {b j h d t_val : Nat}
    (hncx1 : 1 ≤ L.nctaid.x) (hncx_le : L.nctaid.x ≤ 33554432)
    (hj : j ≤ 131072) (hb : b < 2 ^ 16) (hh : h < 2 ^ 16)
    (hth : evalInt (withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)])) M₀ wth = some (t_val : ℤ)) :
    (WriteEventSummary.mk st gd ad 8 4 el (some outerLoop) none false
      [(Var.sreg SReg.ctaidX, SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135)), (Var.sreg SReg.ctaidY, t145), (Var.sreg SReg.ctaidZ, t146)]
      wth [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 128)) (t135))] wdom).writerAt L M₀ cuts [(b : ℤ), (j : ℤ), (h : ℤ), (d : ℤ)] =
      some (⟨(j / 128) % L.nctaid.x, b, h⟩, t_val, (j / 128) / L.nctaid.x) := by
  obtain ⟨hcx_e, hcy_e, hcz_e, hwin_e⟩ := eval_wcta_common (L := L) (M₀ := M₀) (cuts := cuts)
    (b := b) (j := j) (h := h) (d := d) hncx1 hncx_le hj hb hh
  simp only [WriteEventSummary.writerAt, outerLoop, List.lookup,
    show (Var.sreg .ctaidX == Var.sreg .ctaidX) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidY) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidY) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true by decide,
    show (Var.iter 0 == Var.iter 0) = true by decide,
    hcx_e, hcy_e, hcz_e, hwin_e, hth,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, pure, Option.pure_def, Int.toNat_natCast]

set_option maxHeartbeats 16000000 in
theorem dk_elements_written :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ view, layout.outputs[1]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid t iter,
        w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ layout hlay view hvw idx
  have F := launch_pre_facts hSafe.2.2 hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hvw
  injection hvw with hv'; subst hv'
  rcases idx with ⟨bf, jf, hf, df, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have bf_k := F.h_batch bf
  have hd128 : df.1 < 128 := F.h_d ▸ df.2
  have hlk_pos : 1 ≤ sz.seqlen_k bf := by have := jf.2; omega
  have hp184_pos : 1 ≤ paramInt L 184 .w32 := by have := bf_k.hlk_le; omega
  have hp184_31 : paramInt L 184 .w32 + 127 < 2 ^ 31 := by have := bf_k.hlk_eq F.h_even_mn.2.1; have := bf_k.hlk_cap; omega
  let nb : ℤ := (paramInt L 184 .w32 + 127) / 128
  have hncx_bounds : 1 ≤ L.nctaid.x ∧ L.nctaid.x ≤ 33554432 := by
    by_cases h632 : paramInt L 632 .w8 = 0
    · have hgx0 := F.hgx.2 h632; have := F.h_p184.2.2; omega
    · have hgx1 := F.hgx.1 h632; omega
  obtain ⟨hncx1, hncx_le⟩ := hncx_bounds
  let jblk : ℕ := jf.1 / 128
  let cid : Dim3 := ⟨jblk % L.nctaid.x, bf.1, hf.1⟩
  let iter : ℕ := jblk / L.nctaid.x
  let t : ℕ := (jf.1 % 32) * 8 + (df.1 % 64) / 8
  let qr : ℕ := (jf.1 % 128) / 32
  let qd : ℕ := (if df.1 < 64 then 0 else 2) + (df.1 % 8) / 4
  have hjb_eq : cid.x + iter * L.nctaid.x = jblk := by
    dsimp only [cid, iter]; rw [Nat.mul_comm, Nat.mod_add_div]
  have ht_lt : t < 256 := by dsimp only [t]; omega
  have ht_div8 : t / 8 = jf.1 % 32 := by dsimp only [t]; omega
  have ht_mod8 : t % 8 = (df.1 % 64) / 8 := by dsimp only [t]; omega
  have hcx : cid.x < L.nctaid.x := Nat.mod_lt jblk hncx1
  have hcy : cid.y < L.nctaid.y := by rw [F.hgy]; exact bf.2
  have hcz : cid.z < L.nctaid.z := by rw [F.hgz]; exact hf.2
  have ht : t < 256 := ht_lt
  have hgrid : InGrid L summary.ntid cid t := by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩
  have hjb_nb : (jblk : ℤ) < nb := by
    dsimp only [jblk, nb]; have := jf.2; have := bf_k.hlk_le; omega
  have hcx_nb : (cid.x : ℤ) < nb := by
    have : cid.x ≤ jblk := Nat.mod_le jblk L.nctaid.x
    omega
  have hqb_lt : ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < paramInt L 184 .w32 := by
    rw [hjb_eq]; dsimp only [jblk]; have := jf.2; have := bf_k.hlk_le; omega
  let tenv := cutThreadEnv cuts L cid t
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he_th : EnvAgrees L cid t tenv := envAgrees_cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn tenv M₀ t2 :=
    holdsIn_mk_evalInt_ite ((eval_t2 F he_th hcx).1 hp184_31).2 hcx_nb
  obtain ⟨_, _, _, _, htr_ev⟩ := (eval_outer_loop F hgrid).2 ht2_th
  have hit_lt : (iter : ℤ) < ((nb - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) + 1 := by
    have hjb_z : (cid.x : ℤ) + (L.nctaid.x : ℤ) * (iter : ℤ) ≤ nb - 1 := by
      have : (cid.x + iter * L.nctaid.x : ℕ) = jblk := hjb_eq
      have : ((cid.x + iter * L.nctaid.x : ℕ) : ℤ) ≤ nb - 1 := by omega
      push_cast at this; linarith
    have hle_q : (iter : ℤ) ≤ (nb - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
      Int.le_ediv_of_mul_le (by exact_mod_cast hncx1) (by linarith)
    omega
  have hit_in : LoopSummary.InIteration (some outerLoop) tenv M₀ iter :=
    ⟨_, htr_ev, hit_lt⟩
  have S := eval_spine_emn F bf rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by dsimp only [iter, jblk]; have := jf.2; have := bf_k.hlk_cap; have := Nat.div_le_self (jf.1 / 128) L.nctaid.x; omega)
  have W := eval_w64all F bf he ht S
  have hqr_lt : qr < 4 := by dsimp only [qr]; omega
  rcases (by omega : qr = 0 ∨ qr = 1 ∨ qr = 2 ∨ qr = 3) with hqr | hqr | hqr | hqr
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 32) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 33) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 34) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 35) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 36) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 37) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 38) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 39) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 40) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 41) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 42) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 43) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 44) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 45) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 46) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 47) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dk (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 1) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩

set_option maxHeartbeats 16000000 in
theorem dv_elements_written :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ view, layout.outputs[2]? = some view →
      ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 2 ∧ ∃ cid t iter,
        w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
        LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
        runPos idx.toInts w.span < w.span ∧
        (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
          (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ layout hlay view hvw idx
  have F := launch_pre_facts hSafe.2.2 hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
  injection hlay with hl; subst hl
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hvw
  injection hvw with hv'; subst hv'
  rcases idx with ⟨bf, jf, hf, df, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have bf_k := F.h_batch bf
  have hd128 : df.1 < 128 := F.h_d ▸ df.2
  have hlk_pos : 1 ≤ sz.seqlen_k bf := by have := jf.2; omega
  have hp184_pos : 1 ≤ paramInt L 184 .w32 := by have := bf_k.hlk_le; omega
  have hp184_31 : paramInt L 184 .w32 + 127 < 2 ^ 31 := by have := bf_k.hlk_eq F.h_even_mn.2.1; have := bf_k.hlk_cap; omega
  let nb : ℤ := (paramInt L 184 .w32 + 127) / 128
  have hncx_bounds : 1 ≤ L.nctaid.x ∧ L.nctaid.x ≤ 33554432 := by
    by_cases h632 : paramInt L 632 .w8 = 0
    · have hgx0 := F.hgx.2 h632; have := F.h_p184.2.2; omega
    · have hgx1 := F.hgx.1 h632; omega
  obtain ⟨hncx1, hncx_le⟩ := hncx_bounds
  let jblk : ℕ := jf.1 / 128
  let cid : Dim3 := ⟨jblk % L.nctaid.x, bf.1, hf.1⟩
  let iter : ℕ := jblk / L.nctaid.x
  let t : ℕ := (jf.1 % 32) * 8 + (df.1 % 64) / 8
  let qr : ℕ := (jf.1 % 128) / 32
  let qd : ℕ := (if df.1 < 64 then 0 else 2) + (df.1 % 8) / 4
  have hjb_eq : cid.x + iter * L.nctaid.x = jblk := by
    dsimp only [cid, iter]; rw [Nat.mul_comm, Nat.mod_add_div]
  have ht_lt : t < 256 := by dsimp only [t]; omega
  have ht_div8 : t / 8 = jf.1 % 32 := by dsimp only [t]; omega
  have ht_mod8 : t % 8 = (df.1 % 64) / 8 := by dsimp only [t]; omega
  have hcx : cid.x < L.nctaid.x := Nat.mod_lt jblk hncx1
  have hcy : cid.y < L.nctaid.y := by rw [F.hgy]; exact bf.2
  have hcz : cid.z < L.nctaid.z := by rw [F.hgz]; exact hf.2
  have ht : t < 256 := ht_lt
  have hgrid : InGrid L summary.ntid cid t := by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩
  have hjb_nb : (jblk : ℤ) < nb := by
    dsimp only [jblk, nb]; have := jf.2; have := bf_k.hlk_le; omega
  have hcx_nb : (cid.x : ℤ) < nb := by
    have : cid.x ≤ jblk := Nat.mod_le jblk L.nctaid.x
    omega
  have hqb_lt : ((cid.x + iter * L.nctaid.x) * 128 : ℕ) < paramInt L 184 .w32 := by
    rw [hjb_eq]; dsimp only [jblk]; have := jf.2; have := bf_k.hlk_le; omega
  let tenv := cutThreadEnv cuts L cid t
  let env := cutIterEnv cuts L cid t (some outerLoop) iter
  have he_th : EnvAgrees L cid t tenv := envAgrees_cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some outerLoop) iter
  have ht2_th : HoldsIn tenv M₀ t2 :=
    holdsIn_mk_evalInt_ite ((eval_t2 F he_th hcx).1 hp184_31).2 hcx_nb
  obtain ⟨_, _, _, _, htr_ev⟩ := (eval_outer_loop F hgrid).2 ht2_th
  have hit_lt : (iter : ℤ) < ((nb - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) + 1 := by
    have hjb_z : (cid.x : ℤ) + (L.nctaid.x : ℤ) * (iter : ℤ) ≤ nb - 1 := by
      have : (cid.x + iter * L.nctaid.x : ℕ) = jblk := hjb_eq
      have : ((cid.x + iter * L.nctaid.x : ℕ) : ℤ) ≤ nb - 1 := by omega
      push_cast at this; linarith
    have hle_q : (iter : ℤ) ≤ (nb - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
      Int.le_ediv_of_mul_le (by exact_mod_cast hncx1) (by linarith)
    omega
  have hit_in : LoopSummary.InIteration (some outerLoop) tenv M₀ iter :=
    ⟨_, htr_ev, hit_lt⟩
  have S := eval_spine_emn F bf rfl he rfl hcx hcy hcz hcx_nb (by exact_mod_cast hqb_lt) (by dsimp only [iter, jblk]; have := jf.2; have := bf_k.hlk_cap; have := Nat.div_le_self (jf.1 / 128) L.nctaid.x; omega)
  have W := eval_w64all F bf he ht S
  have hqr_lt : qr < 4 := by dsimp only [qr]; omega
  rcases (by omega : qr = 0 ∨ qr = 1 ∨ qr = 2 ∨ qr = 3) with hqr | hqr | hqr | hqr
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 48) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 49) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 50) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 51) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t138 (by push_cast; ring : (((((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ)) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 0 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 52) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 53) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 54) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 55) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t174 (by push_cast; ring : ((((32 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 32 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 56) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 57) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 58) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 59) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t178 (by push_cast; ring : ((((64 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 64 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
  ·
    have hqd_lt : qd < 4 := by dsimp only [qd]; split_ifs <;> omega
    rcases (by omega : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3) with hqd | hqd | hqd | hqd
    ·
      refine ⟨_, List.mem_of_getElem? (i := 60) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_0 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t130) (ntid := 256) (f := fun u => (((u % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 0 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 61) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_1 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t156) (ntid := 256) (f := fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 4 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 62) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_2 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t162) (ntid := 256) (f := fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 64 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩
    ·
      refine ⟨_, List.mem_of_getElem? (i := 63) (by rw [summary_eq]; rfl), rfl, cid, t, iter, ?_, hgrid, hit_in, ?_, ?_, ?_⟩
      · exact eval_writerAt_dv (cuts := cuts) (M₀ := M₀) hncx1 hncx_le
          (by have := jf.2; have := bf_k.hlk_cap; omega) (by have := bf.2; have := F.hgy; have := F.hcy_lim; omega) (by have := hf.2; have := F.hgz; have := F.hcz_lim; omega)
          (eval_wth_3 (by have := jf.2; have := bf_k.hlk_cap; omega) hd128 hqd)
      · exact (holdsIn_mk_evalInt_ite S.h_t128 (by rw [hjb_eq]; dsimp only [jblk]; omega))
      · simp only [runPos, List.getLastD_cons, List.getLastD_nil]
        omega
      · have hidx_ev := (indicesAt_4_eq (v := 2) he.hcy (evalInt_of_evalMod64_eq W.hm_t182 (by push_cast; ring : ((((96 : ℤ) + (((L.nctaid.x : ℤ) * (iter : ℤ)) * (128 : ℤ))) + ((cid.x : ℤ) * (128 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = (((cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 : ℕ) : ℤ)) (Nat.cast_nonneg _) (by have := hqb_lt; have := F.h_p184.2.2; have := bf_k.hq_cap; omega)) he.hcz ((evalInt_tid_of_check (x := t167) (ntid := 256) (f := fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ)))))
        change (ViewElem.indicesAt _ env M₀).map _ = _
        rw [hidx_ev]
        simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil,
          List.cons.injEq, and_true]
        have hrow_eq : (cid.x + iter * L.nctaid.x) * 128 + 96 + t / 8 = jf.1 := by
          have hqr_v : qr = (jf.1 % 128) / 32 := rfl
          rw [hjb_eq, ht_div8]; omega
        have hcol_eq : (((t % 8) * 8 + 68 : ℕ) : ℤ) + (((df.1 : ℤ) % 4).toNat : ℤ) = (df.1 : ℤ) := by
          have hmod4 : ((df.1 : ℤ) % 4).toNat = df.1 % 4 := by omega
          rw [ht_mod8, hmod4]; dsimp only [qd] at hqd; split_ifs at hqd <;> omega
        exact ⟨rfl, by exact_mod_cast hrow_eq, rfl, hcol_eq⟩

/-! ## 9. Master `ElementsWritten` & `AllStructuralUnder` Bundle -/

theorem elements_written :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
        (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
        Safe3162 L M₀ sz →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfies L M₀ cuts →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k hk L M₀ sz s i cuts hSafe hL hM hS hpre hcuts layout hlay view hvw
  rcases k with _ | _ | _ | k
  · rw [summary_isAtomic0] at hk; exact Bool.noConfusion hk
  · exact dk_elements_written L M₀ sz s i cuts hSafe hL hM hS hpre hcuts layout hlay view hvw
  · exact dv_elements_written L M₀ sz s i cuts hSafe hL hM hS hpre hcuts layout hlay view hvw
  · dsimp only [MemSpec.of, memSpec, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at hlay
    injection hlay with hl; subst hl
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at hvw
    nomatch hvw

/-- Complete Structural bundle under `Safe3162`. -/
theorem all_structural_under_safe : summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) Safe3162 where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := writes_land
  read_events_land := read_events_land_under_safe
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := elements_written

end StructuralProofs


/-! ## 10. Concrete Upstream Bug #3162 Disproof (`not_read_events_land_issue3162`) -/

section Issue3162Counterexample

private def writeRange (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) : Nat → Mem ℝ
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

private theorem rd_writeRange_hit (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ (n k : Nat), k < n → (writeRange m base step c n).rd (base + k * step) = some c
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    dsimp only [writeRange]
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · rw [Mem.rd_wr_ne _ _ (by intro heq; have : n = k := Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq); exact hkn this.symm)]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

private theorem rd_writeRange_outside (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ (n a : Nat), a < base ∨ base + n * step ≤ a → (writeRange m base step c n).rd a = m.rd a
  | 0, _, _ => rfl
  | n + 1, a, h => by
    dsimp only [writeRange]
    have hne : base + n * step ≠ a := by
      rcases h with h1 | h2
      · omega
      · have hsn : n * step < (n + 1) * step := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hstep
        omega
    rw [Mem.rd_wr_ne _ _ hne]
    exact rd_writeRange_outside m base step c hstep n a (by
      rcases h with h1 | h2
      · exact Or.inl h1
      · right; rw [Nat.succ_mul] at h2; omega)

private theorem rd_writeRange_cases (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) :
    ∀ (n a : Nat), (writeRange m base step c n).rd a = some c ∨ (writeRange m base step c n).rd a = m.rd a
  | 0, _ => Or.inr rfl
  | n + 1, a => by
    dsimp only [writeRange]
    by_cases heq : base + n * step = a
    · subst heq; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ heq]; exact rd_writeRange_cases m base step c n a

private theorem load_of_rd_some {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?; rw [Mem.memRead_rd, h]; simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h; exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private noncomputable def writeParams : List (Addr × Cell ℝ) → Mem ℝ
  | [] => Mem.empty
  | (a, c) :: rest => (writeParams rest).wr a (some c)

private theorem rd_writeParams_lookup : ∀ (l : List (Addr × Cell ℝ)) (a : Addr),
    (writeParams l).rd a = l.lookup a
  | [], a => Mem.rd_empty a
  | (b, c) :: rest, a => by
    dsimp only [writeParams, List.lookup]
    by_cases h : (a == b) = true
    · have hab : b = a := (beq_iff_eq.mp h).symm
      subst hab; rw [h, Mem.rd_wr_eq]
    · have hf : (a == b) = false := Bool.eq_false_iff.mpr h
      have hne : b ≠ a := fun heq => h (beq_iff_eq.mpr heq.symm)
      rw [hf, Mem.rd_wr_ne _ _ hne, rd_writeParams_lookup rest a]

private noncomputable def paramList3162 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 4096⟩),
  (16,  ⟨.w64, .int 4096⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 0⟩),
  (88,  ⟨.w64, .int 0⟩),
  (96,  ⟨.w32, .int 32768⟩),
  (100, ⟨.w32, .int 32768⟩),
  (104, ⟨.w32, .int 1⟩),
  (160, ⟨.w64, .int 32768⟩),
  (176, ⟨.w32, .int 2⟩),
  (180, ⟨.w32, .int 65536⟩),
  (184, ⟨.w32, .int 128⟩),
  (188, ⟨.w32, .int 0⟩),
  (192, ⟨.w32, .int 128⟩),
  (196, ⟨.w32, .int 65536⟩),
  (204, ⟨.w32, .int 128⟩),
  (212, ⟨.w32, .int 131072⟩),
  (216, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (220, ⟨.w32, .num .fp32 (((1 : ℝ) / Spec.Transcendental.log (2 : ℝ) : ℝ) : ExtReal ℝ)⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 0⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 0⟩),
  (384, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (388, ⟨.w32, .int 4294967295⟩),
  (392, ⟨.w32, .int 4294967295⟩),
  (396, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (442, ⟨.w8,  .int 1⟩),
  (448, ⟨.w64, .int 0⟩),
  (456, ⟨.w64, .int 0⟩),
  (464, ⟨.w8,  .int 0⟩),
  (472, ⟨.w64, .int 4096⟩),
  (488, ⟨.w64, .int 8192⟩),
  (496, ⟨.w64, .int 12288⟩),
  (504, ⟨.w64, .int 4398046511104⟩),
  (528, ⟨.w64, .int 0⟩),
  (536, ⟨.w64, .int 0⟩),
  (544, ⟨.w64, .int 0⟩),
  (560, ⟨.w64, .int 0⟩),
  (568, ⟨.w64, .int 0⟩),
  (584, ⟨.w64, .int 0⟩),
  (592, ⟨.w64, .int 0⟩),
  (608, ⟨.w64, .int 0⟩),
  (616, ⟨.w64, .int 0⟩),
  (624, ⟨.w64, .int 32768⟩),
  (632, ⟨.w8,  .int 0⟩),
  (640, ⟨.w64, .int 0⟩)
]

private noncomputable def paramMem3162 : Mem ℝ := writeParams paramList3162

private theorem rd_paramMem3162 (a : Addr) : paramMem3162.rd a = paramList3162.lookup a :=
  rd_writeParams_lookup paramList3162 a

private noncomputable def L3162 : Launch ℝ := {
  param := paramMem3162
  nctaid := ⟨1, 2, 32768⟩
  ntid := some ⟨256, 1, 1⟩
}

private def sz3162 : Sizes := {
  B := 2, Hk := 32768, G := 1, D := 128, Lk := 128, Nsplit := 1,
  seqlen_q := fun _ => 65536,
  seqlen_k := fun _ => 128
}

private def s3162 : (memSpec (𝕜 := ℝ)).State sz3162 := fun _ _ _ _ _ => 0

private noncomputable def i3162 : (memSpec (𝕜 := ℝ)).In sz3162 := {
  q := fun _ _ _ _ => 0
  k := fun _ _ _ _ => 0
  v := fun _ _ _ _ => 0
  scale_softmax := 1
  window_size_left := -1
  window_size_right := -1
  softcap := 0
  alibi_slopes := none
  dout := fun _ _ _ _ => 0
  softmax_lse := fun _ _ _ => 0
  dsoftmax_sum := fun _ _ _ => 0
  keySplit := fun _ => ⟨0, Nat.zero_lt_one⟩
}

private theorem memIntFits_of_rd_num (m : Mem ℝ)
    (hrd_num : ∀ (b : Addr) (c : Cell ℝ), m.rd b = some c →
      c = ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ ∨ c = ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩) :
    MemIntFits m := by
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : m.rd a with
    | none => simp [hrd] at h1
    | some c => rcases hrd_num a c hrd with rfl | rfl <;> simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? m a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? m (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : m.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            rcases hrd_num _ c hrd with rfl | rfl
            · by_cases hcw : Width.w16 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
            · by_cases hcw : Width.w32 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
        · have h5_unfold : MemRead.loadParts m 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw'
                  let v2 ← MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

private theorem exists_M3162 :
    ∃ M : Mem ℝ,
      MemIntFits M ∧
      (∀ (k : Nat), k < 128 → MemRead.load M (4096 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ))) ∧
      (∀ (k : Nat), k < 2 ^ 32 → MemRead.load M (32768 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) ∧
      (∀ (k : Nat), k < 2 ^ 39 → MemRead.load M (4398046511104 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) := by
  let M : Mem ℝ :=
    writeRange
      (writeRange
        (writeRange Mem.empty 4096 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ 128)
        32768 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ (2 ^ 32))
      4398046511104 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ (2 ^ 39)
  refine ⟨M, memIntFits_of_rd_num M fun b c hc => ?_, fun k hk => load_of_rd_some ?_, fun k hk => load_of_rd_some ?_, fun k hk => load_of_rd_some ?_⟩
  · dsimp only [M] at hc
    rcases rd_writeRange_cases _ 4398046511104 4 _ (2 ^ 39) b with h | h
    · rw [h] at hc; exact Or.inr (Option.some.inj hc.symm)
    · rw [h] at hc
      rcases rd_writeRange_cases _ 32768 4 _ (2 ^ 32) b with h2 | h2
      · rw [h2] at hc; exact Or.inr (Option.some.inj hc.symm)
      · rw [h2] at hc
        rcases rd_writeRange_cases Mem.empty 4096 2 _ 128 b with h3 | h3
        · rw [h3] at hc; exact Or.inl (Option.some.inj hc.symm)
        · rw [h3, Mem.rd_empty] at hc; nomatch hc
  · dsimp only [M]
    have hlt1 : 4096 + k * 2 < 4398046511104 := by omega
    have hlt2 : 4096 + k * 2 < 32768 := by omega
    rw [rd_writeRange_outside _ 4398046511104 4 _ (by decide) (2 ^ 39) _ (Or.inl hlt1),
        rd_writeRange_outside _ 32768 4 _ (by decide) (2 ^ 32) _ (Or.inl hlt2)]
    exact rd_writeRange_hit Mem.empty 4096 2 _ (by decide) 128 k hk
  · dsimp only [M]
    have hlt1 : 32768 + k * 4 < 4398046511104 := by omega
    rw [rd_writeRange_outside _ 4398046511104 4 _ (by decide) (2 ^ 39) _ (Or.inl hlt1)]
    exact rd_writeRange_hit _ 32768 4 _ (by decide) (2 ^ 32) k hk
  · dsimp only [M]
    exact rd_writeRange_hit _ 4398046511104 4 _ (by decide) (2 ^ 39) k hk

private theorem launchFits_L3162 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3162 := by
  have mkp : ∀ {off : Nat} {w : Width} {z : ℤ},
      paramList3162.lookup off = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L3162 off w ∧ 0 ≤ paramInt L3162 off w ∧ paramInt L3162 off w < 2 ^ w.bits := by
    intro off w z hl hz0 hz1
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 off).trans hl)).2
    exact ⟨by simp [ParamFits, L3162, hi],
      by simp [paramInt, L3162, Mem.intAt?, hi, hz0],
      by simp [paramInt, L3162, Mem.intAt?, hi, hz1]⟩
  refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (exact Or.inl (mkp rfl (by decide) (by decide)))

private def dqAccumRowZ (i d : ℤ) : ℤ :=
  (i / 64) * 64 + ((i % 64) / 16) % 2 + 2 * ((d / 8) % 4) + 8 * (d % 2) + 16 * (((i % 64) / 8) % 2) + 32 * ((i % 64) / 32)

private def dqAccumColZ (i d : ℤ) : ℤ :=
  4 * ((i % 64) % 8) + (d / 2) % 4 + 32 * (d / 32)

set_option maxHeartbeats 24000000 in
private theorem pre_3162 (M : Mem ℝ)
    (ml_bf16 : ∀ (k : Nat), k < 128 → MemRead.load M (4096 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)))
    (ml_lse : ∀ (k : Nat), k < 2 ^ 32 → MemRead.load M (32768 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)))
    (ml_dqa : ∀ (k : Nat), k < 2 ^ 39 → MemRead.load M (4398046511104 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3162) params binding L3162).pre s3162 i3162 M := by
  have mki : ∀ (off : Nat) (w : Width) (z : ℤ),
      paramList3162.lookup off = some ⟨w, .int z⟩ → MemRead.intAt? paramMem3162 off w = some z :=
    fun off _ _ hl => (intAt?_of_rd_int ((rd_paramMem3162 off).trans hl)).2
  have i0   := mki 0   .w64 4096          rfl
  have i8   := mki 8   .w64 4096          rfl
  have i16  := mki 16  .w64 4096          rfl
  have i24  := mki 24  .w64 0             rfl
  have i32  := mki 32  .w64 0             rfl
  have i40  := mki 40  .w64 0             rfl
  have i48  := mki 48  .w64 0             rfl
  have i56  := mki 56  .w64 0             rfl
  have i64  := mki 64  .w64 0             rfl
  have i72  := mki 72  .w64 0             rfl
  have i80  := mki 80  .w64 0             rfl
  have i88  := mki 88  .w64 0             rfl
  have i96  := mki 96  .w32 32768         rfl
  have i100 := mki 100 .w32 32768         rfl
  have i104 := mki 104 .w32 1             rfl
  have i160 := mki 160 .w64 32768         rfl
  have i176 := mki 176 .w32 2             rfl
  have i180 := mki 180 .w32 65536         rfl
  have i184 := mki 184 .w32 128          rfl
  have i188 := mki 188 .w32 0             rfl
  have i192 := mki 192 .w32 128           rfl
  have i196 := mki 196 .w32 65536         rfl
  have i204 := mki 204 .w32 128           rfl
  have i212 := mki 212 .w32 131072        rfl
  have i224 := mki 224 .w64 0             rfl
  have i232 := mki 232 .w64 0             rfl
  have i240 := mki 240 .w64 0             rfl
  have i248 := mki 248 .w64 0             rfl
  have i264 := mki 264 .w64 0             rfl
  have i388 := mki 388 .w32 4294967295    rfl
  have i392 := mki 392 .w32 4294967295    rfl
  have i442 := mki 442 .w8  1             rfl
  have i448 := mki 448 .w64 0             rfl
  have i456 := mki 456 .w64 0             rfl
  have i464 := mki 464 .w8  0             rfl
  have i472 := mki 472 .w64 4096          rfl
  have i488 := mki 488 .w64 8192          rfl
  have i496 := mki 496 .w64 12288         rfl
  have i504 := mki 504 .w64 4398046511104 rfl
  have i528 := mki 528 .w64 0             rfl
  have i536 := mki 536 .w64 0             rfl
  have i544 := mki 544 .w64 0             rfl
  have i560 := mki 560 .w64 0             rfl
  have i568 := mki 568 .w64 0             rfl
  have i584 := mki 584 .w64 0             rfl
  have i592 := mki 592 .w64 0             rfl
  have i608 := mki 608 .w64 0             rfl
  have i616 := mki 616 .w64 0             rfl
  have i624 := mki 624 .w64 32768         rfl
  have i632 := mki 632 .w8  0             rfl
  have i640 := mki 640 .w64 0             rfl
  have l216 : MemRead.load paramMem3162 216 .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
    load_of_rd_some ((rd_paramMem3162 216).trans rfl)
  have l220 : MemRead.load paramMem3162 220 .w32 = some (.num .fp32 (((1 : ℝ) / Spec.Transcendental.log (2 : ℝ) : ℝ) : ExtReal ℝ)) :=
    load_of_rd_some ((rd_paramMem3162 220).trans rfl)
  have l384 : MemRead.load paramMem3162 384 .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
    load_of_rd_some ((rd_paramMem3162 384).trans rfl)
  have l396 : MemRead.load paramMem3162 396 .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    load_of_rd_some ((rd_paramMem3162 396).trans rfl)
  have deref_bf16 : ∀ {e : Layout.Expr} {d : ℕ}, d < 128 →
      eval binding params L3162 M e = some (.pointer (4096 + (d : ℤ) * 2) (.float .bf16)) →
      SrcValue.Same (M[eval binding params L3162 M e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e d hd hev
    change SrcValue.Same (deref M (eval binding params L3162 M e)) _
    rw [hev]
    have hnn : ¬ (4096 + (d : ℤ) * 2 < 0) := by omega
    have htn : (4096 + (d : ℤ) * 2).toNat = 4096 + d * 2 := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, hnn, htn, ml_bf16 d hd, SrcValue.Same]
  have deref_fp32_32768 : ∀ {e : Layout.Expr} {k : ℕ}, k < 2 ^ 32 →
      eval binding params L3162 M e = some (.pointer (32768 + (k : ℤ) * 4) (.float .fp32)) →
      SrcValue.Same (M[eval binding params L3162 M e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e k hk hev
    change SrcValue.Same (deref M (eval binding params L3162 M e)) _
    rw [hev]
    have hnn : ¬ (32768 + (k : ℤ) * 4 < 0) := by omega
    have htn : (32768 + (k : ℤ) * 4).toNat = 32768 + k * 4 := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, hnn, htn, ml_lse k hk, SrcValue.Same]
  have deref_fp32_dqa : ∀ {e : Layout.Expr} {k : ℕ}, k < 2 ^ 39 →
      eval binding params L3162 M e = some (.pointer (4398046511104 + (k : ℤ) * 4) (.float .fp32)) →
      SrcValue.Same (M[eval binding params L3162 M e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e k hk hev
    change SrcValue.Same (deref M (eval binding params L3162 M e)) _
    rw [hev]
    have hnn : ¬ (4398046511104 + (k : ℤ) * 4 < 0) := by omega
    have htn : (4398046511104 + (k : ℤ) * 4).toNat = 4398046511104 + k * 4 := by omega
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, hnn, htn, ml_dqa k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec,
    sz3162, s3162, i3162, Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
      fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
      fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
      by norm_num, by norm_num, Or.inl rfl, (fun _ h => by cases h),
      fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
      fun _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
      fun _ _ _ => ⟨by norm_num [Spec.Numerics.sigmaRange], by norm_num [Spec.Numerics.sigmaRange]⟩,
      fun _ => ⟨by decide, by decide⟩, fun _ => ⟨by decide, by decide⟩,
      fun _ _ _ _ _ => by norm_num⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- c0: q
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, r, h, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 d.isLt (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, zero_mul, mul_zero, add_zero, zero_add, i0, i224, i24, i48, i72])
    · -- c1: k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, r, g, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 d.isLt (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, zero_mul, mul_zero, add_zero, zero_add, i8, i232, i32, i56, i80])
    · -- c2: v
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, r, g, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 d.isLt (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, zero_mul, mul_zero, add_zero, zero_add, i16, i232, i40, i64, i88])
    · -- c3: seqlen_q[b]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i224, i180]
    · -- c4: seqlen_k[b]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i232, i184]
    · -- c5: scale_softmax
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, l216]; exact Or.inl rfl
    · -- c6: window_size_left
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i388]
    · -- c7: window_size_right
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i392]
    · -- c8: softcap
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, l396]; exact Or.inl rfl
    · -- c9: alibi_slopes (none)
      have hsrc_none : srcValue (𝕜 := ℝ) (none : Option ℝ) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habs_none : absent (𝕜 := ℝ) (none : Option ℝ) = true := by
        unfold absent; rw [hsrc_none]; rfl
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨b_v, h_v, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα,
        Option.entries, Spec.HasEntries.entriesOf, Option.map, id]
      simp only [cast_eq, habs_none, hsrc_none, ↓reduceIte,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.SrcValue.same_none]
    · -- c10: dout
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, r, h, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      exact deref_bf16 d.isLt (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, zero_mul, mul_zero, add_zero, zero_add, i472, i224, i528, i536, i544])
    · -- c11: softmax_lse
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, h, r, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hk : ((b : ℕ) * 32768 + (h : ℕ)) * 65536 + (r : ℕ) < 2 ^ 32 := by
        have := b.isLt; have := h.isLt; have := r.isLt; omega
      refine deref_fp32_32768 hk ?_
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i160, i464, i96, i180]
      push_cast; ring
    · -- c12: dsoftmax_sum
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨b, h, r, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hk : ((b : ℕ) * 32768 + (h : ℕ)) * 65536 + (r : ℕ) < 2 ^ 32 := by
        have := b.isLt; have := h.isLt; have := r.isLt; omega
      refine deref_fp32_32768 hk ?_
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i624, i464, i96, i196]
      push_cast; ring
    · -- c13: state (dq_accum)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨s_f, b, r, h, d, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hdr_b : 0 ≤ dqAccumRowZ (r : ℤ) (d : ℤ) ∧ dqAccumRowZ (r : ℤ) (d : ℤ) < 65536 := by
        have := r.isLt; have := d.isLt; dsimp only [dqAccumRowZ]; omega
      have hdc_b : 0 ≤ dqAccumColZ (r : ℤ) (d : ℤ) ∧ dqAccumColZ (r : ℤ) (d : ℤ) < 128 := by
        have := r.isLt; have := d.isLt; dsimp only [dqAccumColZ]; omega
      let kZ : ℤ := ((b : ℤ) * 65536 + dqAccumRowZ (r : ℤ) (d : ℤ)) * (32768 * 128) + (h : ℤ) * 128 + dqAccumColZ (r : ℤ) (d : ℤ)
      have hk0 : 0 ≤ kZ := by have := b.isLt; have := h.isLt; dsimp only [kZ]; omega
      have hk_lt : kZ.toNat < 2 ^ 39 := by have := b.isLt; have := h.isLt; dsimp only [kZ]; omega
      refine deref_fp32_dqa hk_lt ?_
      dsimp only [dqAccumRow, dqAccumCol]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
        signedBits, i504, i640, i224, i196, i96, i204,
        show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide]
      rw [Int.toNat_of_nonneg hk0]
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      have hr_m64 : (0 : ℤ) ≤ (r : ℤ) % 64 := Int.emod_nonneg (r : ℤ) (by decide : (64 : ℤ) ≠ 0)
      have hr_m64_16 : (0 : ℤ) ≤ (r : ℤ) % 64 / 16 := Int.ediv_nonneg hr_m64 (by decide)
      have hr_m64_8 : (0 : ℤ) ≤ (r : ℤ) % 64 / 8 := Int.ediv_nonneg hr_m64 (by decide)
      have hd_8 : (0 : ℤ) ≤ (d : ℤ) / 8 := Int.ediv_nonneg hd0 (by decide)
      have hd_2 : (0 : ℤ) ≤ (d : ℤ) / 2 := Int.ediv_nonneg hd0 (by decide)
      simp only [show Int.tdiv 8 2 = 4 by decide, show (16 : ℤ) * 2 = 32 by decide, show (8 : ℤ) * 4 = 32 by decide,
        Int.tdiv_eq_ediv_of_nonneg hr0, Int.tmod_eq_emod_of_nonneg hr0,
        Int.tdiv_eq_ediv_of_nonneg hd0, Int.tmod_eq_emod_of_nonneg hd0,
        Int.tdiv_eq_ediv_of_nonneg hr_m64, Int.tmod_eq_emod_of_nonneg hr_m64,
        Int.tmod_eq_emod_of_nonneg hr_m64_16, Int.tmod_eq_emod_of_nonneg hr_m64_8,
        Int.tmod_eq_emod_of_nonneg hd_8, Int.tmod_eq_emod_of_nonneg hd_2]
      dsimp only [kZ, dqAccumRowZ, dqAccumColZ]
      ring
    · -- c14..c60: batched single lowered_simp
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32, L3162, signedBits, SrcType.decode,
        i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104,
        i160, i176, i180, i184, i188, i192, i196, i204, i212,
        i224, i232, i240, i248, i264, i388, i392, i442, i448, i456, i464,
        i472, i488, i496, i504, i528, i536, i544, i560, i568, i584, i592, i608, i616, i624, i632, i640,
        l216, l220, l384, l396]
      repeat' apply And.intro
      all_goals (
        try exact Or.inl (by push_cast; ring)
        try exact Or.inl rfl
        try norm_num
        try decide
      )

private def cuts3162 : CutVal := fun _ _ _ => 0

private theorem cutVal_3162 (M : Mem ℝ) : summary.CutValSatisfies L3162 M cuts3162 := by
  intro f hf; rw [summary_eq] at hf; cases hf

private def env3162Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 32768),
  (104, .w32, 1),
  (160, .w64, 32768),
  (176, .w32, 2),
  (180, .w32, 65536),
  (184, .w32, 128),
  (188, .w32, 0),
  (192, .w32, 128),
  (196, .w32, 65536),
  (204, .w32, 128),
  (212, .w32, 131072),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (442, .w8,  1),
  (464, .w8,  0)
]

private def env3162ThreadInt : Var → Option ℤ
  | .tid => some 0
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 1
  | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1
  | .param off w => (env3162Params.find? (fun p => p.1 == off && p.2.1 == w)).map (·.2.2)
  | _ => none

private def env3162IterInt : Var → Option ℤ
  | .tid => some 0
  | .iter 0 => some 0
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 1
  | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1
  | .param off w => (env3162Params.find? (fun p => p.1 == off && p.2.1 == w)).map (·.2.2)
  | _ => none

private theorem env3162Thread_agrees :
    ∀ (v : Var) (z : ℤ), env3162ThreadInt v = some z →
      (cutThreadEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0) v = some (.int z) := by
  intro v z hv
  cases v with
  | tid => simp [env3162ThreadInt] at hv; subst hv; rfl
  | sreg r => cases r <;> simp [env3162ThreadInt] at hv <;> subst hv <;> rfl
  | param off w =>
    dsimp only [env3162ThreadInt] at hv
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    simp only [env3162Params, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact load_of_rd_some ((rd_paramMem3162 _).trans rfl)
  | _ => simp [env3162ThreadInt] at hv

private theorem env3162Iter_agrees :
    ∀ (v : Var) (z : ℤ), env3162IterInt v = some z →
      (cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 (some outerLoop) 0) v = some (.int z) := by
  intro v z hv
  cases v with
  | tid => simp [env3162IterInt] at hv; subst hv; rfl
  | iter d =>
    rcases d with _ | d
    · simp [env3162IterInt] at hv; subst hv; rfl
    · simp [env3162IterInt] at hv
  | sreg r => cases r <;> simp [env3162IterInt] at hv <;> subst hv <;> rfl
  | param off w =>
    dsimp only [env3162IterInt] at hv
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    simp only [env3162Params, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact load_of_rd_some ((rd_paramMem3162 _).trans rfl)
  | _ => simp [env3162IterInt] at hv

private theorem evalInt_3162_thread (M : Mem ℝ) {u : SymTerm} {z : ℤ}
    (hev : u.eval env3162ThreadInt = some z) :
    evalInt (cutThreadEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0) M u = some z := by
  have hv := SymTerm.evalVal_of_eval M env3162Thread_agrees
    (fun _ _ _ hc => by simp [env3162ThreadInt] at hc) u hev
  simp [evalInt, hv]

private theorem evalInt_3162_iter (M : Mem ℝ) {u : SymTerm} {z : ℤ}
    (hev : u.eval env3162IterInt = some z) :
    evalInt (cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 (some outerLoop) 0) M u = some z := by
  have hv := SymTerm.evalVal_of_eval M env3162Iter_agrees
    (fun _ _ _ hc => by simp [env3162IterInt] at hc) u hev
  simp [evalInt, hv]

private theorem hostPreSafe_3162 (M : Mem ℝ) : HostPreSafe L3162 M sz3162 := by
  have mkp : ∀ (off : Nat) (w : Width) (z : ℤ),
      paramList3162.lookup off = some ⟨w, .int z⟩ → paramInt L3162 off w = z := by
    intro off w z hl
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 off).trans hl)).2
    simp [paramInt, L3162, Mem.intAt?, hi]
  rw [HostPreSafe,
    mkp 0 .w64 4096 rfl, mkp 8 .w64 4096 rfl, mkp 16 .w64 4096 rfl,
    mkp 24 .w64 0 rfl, mkp 32 .w64 0 rfl, mkp 40 .w64 0 rfl,
    mkp 48 .w64 0 rfl, mkp 56 .w64 0 rfl, mkp 64 .w64 0 rfl,
    mkp 72 .w64 0 rfl, mkp 80 .w64 0 rfl, mkp 88 .w64 0 rfl,
    mkp 180 .w32 65536 rfl, mkp 212 .w32 131072 rfl,
    mkp 224 .w64 0 rfl, mkp 232 .w64 0 rfl,
    mkp 472 .w64 4096 rfl, mkp 488 .w64 8192 rfl, mkp 496 .w64 12288 rfl,
    mkp 528 .w64 0 rfl, mkp 536 .w64 0 rfl, mkp 544 .w64 0 rfl,
    mkp 560 .w64 0 rfl, mkp 568 .w64 0 rfl, mkp 584 .w64 0 rfl,
    mkp 592 .w64 0 rfl, mkp 608 .w64 0 rfl, mkp 616 .w64 0 rfl,
    mkp 632 .w8 0 rfl]
  simp only [sz3162, signedBits, Width.bits, ne_eq, not_true_eq_false, false_implies, dvd_zero, and_self, and_true]
  decide

set_option maxHeartbeats 16000000 in
/-- Disproof of unconditional `summary.ReadEventsLand` over `ℝ` due to upstream Issue #3162:
for `B = 2, H = 32768, seqlen_q = 65536, seqlen_k = 128`, thread `tid = 0` in CTA `⟨0, 1, 0⟩`
at `iter = 0` computes `lse_offset = (b * h + 0) * seqlen_q + 65472 = 2^31 + 65472` in signed 32-bit
arithmetic (`-2^31 + 65472`), `mulWide.s32` by `4` yielding `18446744065119911680 ≠ 8590229248`. -/
theorem not_read_events_land_issue3162 : ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro hRL
  obtain ⟨M3162, hM3162, ml_bf16, ml_lse, ml_dqa⟩ := exists_M3162
  have hpre3162 := pre_3162 M3162 ml_bf16 ml_lse ml_dqa
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3162 := fun _ hd => nomatch hd
  obtain ⟨rlse, hr_mem, hr_eq⟩ : ∃ r ∈ summary.reads, r = _ :=
    ⟨_, List.mem_of_getElem? (i := 10) (by rw [summary_eq]; rfl), rfl⟩
  have hland := hRL L3162 M3162 sz3162 s3162 i3162 cuts3162 launchFits_L3162 hM3162 hS hpre3162 (cutVal_3162 M3162) rlse hr_mem
  rw [hr_eq] at hland
  have hgrid : InGrid L3162 summary.ntid ⟨0, 1, 0⟩ 0 := by
    rw [summary_ntid]; exact ⟨by decide, by decide, by decide, by decide⟩
  let tenv := cutThreadEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0
  let env := cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 (some outerLoop) 0
  have htr_ev : evalInt tenv M3162 t141 = some 1 := evalInt_3162_thread M3162 (by rfl)
  have hgd_ev : evalInt env M3162 (t128) = some 1 := evalInt_3162_iter M3162 (by rfl)
  have hgd : HoldsIn env M3162 (t128) := by rw [holdsIn_iff_evalInt hgd_ev]
  have hi0 : evalInt env M3162 (t213) = some 1 := evalInt_3162_iter M3162 (by rfl)
  have hi1 : evalInt env M3162 (t33) = some 0 := evalInt_3162_iter M3162 (by rfl)
  have hi2 : evalInt env M3162 (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 64)) = some 65472 := evalInt_3162_iter M3162 (by rfl)
  have had_ev : evalInt env M3162 (t212) = some 18446744065119911680 := evalInt_3162_iter M3162 (by rfl)
  have hidx_ev := indicesAt_3_eq (v := 11) hi0 hi1 hi2
  obtain ⟨layout, hlay, _, _⟩ := view_forms (𝕜 := ℝ) sz3162
  obtain ⟨-, hstep⟩ := hland ⟨0, 1, 0⟩ 0 hgrid
  obtain ⟨view, hv11, f_layout, hfl, idx, hidx, start, hstart, hsp, hrun⟩ :=
    hstep 0 ⟨1, htr_ev, by decide⟩ hgd layout hlay
  change (ViewElem.mk 11 [t213, t33, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 64)]).indicesAt env M3162 = some idx at hidx
  change evalInt env M3162 (t212) = some start at hstart
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  have F := launch_pre_facts (hostPreSafe_3162 M3162) launchFits_L3162 hM3162 hpre3162
  obtain ⟨view', hv11', f_layout', hfl', hin_iff, heval_e, _⟩ := eval_lse_in_view (s := s3162) (i := i3162) F hlay
  rw [hv11, Option.some.injEq] at hv11'; subst hv11'
  rw [hfl, Option.some.injEq] at hfl'; subst hfl'
  have hin : view.shape.InShape (bumpLast [1, 0, 65472] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]; rw [hin_iff]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  obtain ⟨e_wit, he_wit⟩ := Spec.Shape.InShape.exists_toInts hin
  obtain ⟨p, _, _, hev_p, _, _, hst_eq, _⟩ := (hrun 0 hsp).2 e_wit he_wit
  have hev_spec := heval_e e_wit 1 0 65472 (by simpa [bumpLast] using he_wit)
  have h224_0 : paramInt L3162 224 .w64 = 0 := by
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 224).trans rfl)).2
    simp [paramInt, L3162, Mem.intAt?, hi]
  have h160_v : paramInt L3162 160 .w64 = 32768 := by
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 160).trans rfl)).2
    simp [paramInt, L3162, Mem.intAt?, hi]
  have h180_v : paramInt L3162 180 .w32 = 65536 := by
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 180).trans rfl)).2
    simp [paramInt, L3162, Mem.intAt?, hi]
  simp only [h224_0, h160_v, h180_v, sz3162, ne_eq, not_true_eq_false, ↓reduceIte] at hev_spec
  change eval binding params L3162 M3162 (view.shape.at view.var e_wit + view.shape.at f_layout e_wit) = _ at hev_spec
  have hp_some := hev_p.symm.trans hev_spec
  injection hp_some with hp_some'
  injection hp_some' with hp_eq _
  rw [hp_eq] at hst_eq
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hst_eq
  revert hst_eq; decide

end Issue3162Counterexample

/-! ## 11. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms writes_land
#print axioms one_writer
#print axioms non_lse_reads_land
#print axioms read_events_land_under_safe
#print axioms dk_elements_written
#print axioms dv_elements_written
#print axioms elements_written
#print axioms all_structural_under_safe
#print axioms not_read_events_land_issue3162

end FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_007c00fefd.Structural
