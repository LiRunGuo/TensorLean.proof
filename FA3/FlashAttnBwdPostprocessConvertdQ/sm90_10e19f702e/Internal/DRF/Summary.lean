import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.«10e19f702e».DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (t1)
private def t3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)
private def t4 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (SymTerm.const 0)) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.var (Var.param 48 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t2) (SymTerm.const 4))) (t3))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t1)))
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t6 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
private def t7 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t4) (t5)) (t6))
private def t8 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.const 1) (SymTerm.const 0)
private def t9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)
private def t10 : SymTerm := SymTerm.app1 (Fn1.pnot) (t9)
private def t11 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (t10)
private def t12 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 25))
private def t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 7)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 268435328))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 12))
private def t16 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 2)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 2048)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 4096)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 6144)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 8192)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 10240)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 12288)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 14336)
private def t24 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 0)
private def t25 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)) (SymTerm.const 5)
private def t26 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 2)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t25) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 31)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t28) (SymTerm.const 27))
private def t30 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.const 5)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t30) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t30) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.const 31)) (SymTerm.const 30))) (SymTerm.const 4194300))
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t31) (SymTerm.const 10)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t28) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 12))
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t28) (SymTerm.const 28))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t33) (SymTerm.const 4294967280))
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.const 31)) (SymTerm.const 29))
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t35) (SymTerm.const 4294967288))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 6)) (SymTerm.const 448)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t33) (SymTerm.const 4)) (SymTerm.const 3)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.const 3))
private def t39 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.const 3)) (SymTerm.const 9))) (t38)) (SymTerm.const 1)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 32768) (t39)
private def t41 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 1)
private def t42 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.const 1)
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 1)
private def t44 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.const 1)) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 2)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t25) (SymTerm.const 8)) (t26)
private def t47 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 31)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t47) (SymTerm.const 27))
private def t49 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t48) (SymTerm.const 5)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t48) (SymTerm.const 31)) (SymTerm.const 30))) (SymTerm.const 4194300))
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t50) (SymTerm.const 10)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t47) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 12))
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t47) (SymTerm.const 28))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t52) (SymTerm.const 4294967280))
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.const 31)) (SymTerm.const 29))
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t54) (SymTerm.const 4294967288))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 6)) (SymTerm.const 448)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t52) (SymTerm.const 4)) (SymTerm.const 3)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t56) (SymTerm.const 3))
private def t58 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 3)) (SymTerm.const 9))) (t57)) (SymTerm.const 1)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 32768) (t58)
private def t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 3)
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 4)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t25) (SymTerm.const 16)) (t26)
private def t63 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.const 31)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t63) (SymTerm.const 27))
private def t65 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t64) (SymTerm.const 5)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t64) (SymTerm.const 31)) (SymTerm.const 30))) (SymTerm.const 4194300))
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t66) (SymTerm.const 10)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t63) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 12))
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t63) (SymTerm.const 28))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t62) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t68) (SymTerm.const 4294967280))
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.const 31)) (SymTerm.const 29))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t70) (SymTerm.const 4294967288))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t71) (SymTerm.const 6)) (SymTerm.const 448)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t72) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.const 4)) (SymTerm.const 3)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t72) (SymTerm.const 3))
private def t74 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t67) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t70) (SymTerm.const 3)) (SymTerm.const 9))) (t73)) (SymTerm.const 1)
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 32768) (t74)
private def t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 5)
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.accessPart)) (SymTerm.const 6)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t25) (SymTerm.const 24)) (t26)
private def t79 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.const 31)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 27))
private def t81 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 5)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 31)) (SymTerm.const 30))) (SymTerm.const 4194300))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t82) (SymTerm.const 10)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 12))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 28))
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t84) (SymTerm.const 4294967280))
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t85) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t85) (SymTerm.const 31)) (SymTerm.const 29))
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t85) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t86) (SymTerm.const 4294967288))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t87) (SymTerm.const 6)) (SymTerm.const 448)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t88) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t84) (SymTerm.const 4)) (SymTerm.const 3)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 3))
private def t90 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t83) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.const 3)) (SymTerm.const 9))) (t89)) (SymTerm.const 1)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 32768) (t90)
private def t92 : SymTerm := SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t75) (t42)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t75) (t44)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t91) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t91) (t44))))
private def t93 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t40) (t42)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t40) (t44)) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t59) (t42)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t59) (t44)) (t92))))
private def t94 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 84 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 84 0))))
private def t95 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 84 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 84 1))))
private def t96 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 91 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 91 0))))
private def t97 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 91 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 91 1))))
private def t98 : SymTerm := SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t95)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t95)) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t96)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t96)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t97)) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t97))))))
private def t99 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t94)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t94)) (t98))
private def t100 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 2)) (SymTerm.const 0)) (SymTerm.const 32) (SymTerm.const 4294967264)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (t100)
private def t102 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 2)) (SymTerm.const 0)) (SymTerm.const 32) (SymTerm.const 4294967264)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (t102)
private def t104 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t71) (SymTerm.const 2)) (SymTerm.const 0)) (SymTerm.const 32) (SymTerm.const 4294967264)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t75) (t104)
private def t106 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t87) (SymTerm.const 2)) (SymTerm.const 0)) (SymTerm.const 32) (SymTerm.const 4294967264)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (t106)
private def t108 : SymTerm := SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t105) (t42)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t105) (t44)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t107) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t107) (t44))))
private def t109 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t101) (t42)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t101) (t44)) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t103) (t42)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t103) (t44)) (t108))))
private def t110 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 98 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 98 0))))
private def t111 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 98 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 98 1))))
private def t112 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 105 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 105 0))))
private def t113 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 105 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 105 1))))
private def t114 : SymTerm := SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t111)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t111)) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t112)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t112)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t113)) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t113))))))
private def t115 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t110)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t110)) (t114))
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 64) (SymTerm.const 4294967232))
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 64) (SymTerm.const 4294967232))
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t75) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t71) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 64) (SymTerm.const 4294967232))
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t87) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 64) (SymTerm.const 4294967232))
private def t120 : SymTerm := SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t118) (t42)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t118) (t44)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t119) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t119) (t44))))
private def t121 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t116) (t42)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t116) (t44)) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t117) (t42)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t117) (t44)) (t120))))
private def t122 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 112 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 112 0))))
private def t123 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 112 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 112 1))))
private def t124 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 119 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 119 0))))
private def t125 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 119 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 119 1))))
private def t126 : SymTerm := SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t123)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t123)) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t124)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t124)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t125)) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t125))))))
private def t127 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t122)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t122)) (t126))
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t116) (t100)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t117) (t102)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t118) (t104)
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t119) (t106)
private def t132 : SymTerm := SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t130) (t42)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t130) (t44)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t131) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t131) (t44))))
private def t133 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t128) (t42)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t128) (t44)) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t129) (t42)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t129) (t44)) (t132))))
private def t134 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 126 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 126 0))))
private def t135 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 126 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 126 1))))
private def t136 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 133 0)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 133 0))))
private def t137 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.hi (PackTy.b64)) (SymTerm.var (Var.memRead 133 1)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.app1 (Fn1.lo (PackTy.b64)) (SymTerm.var (Var.memRead 133 1))))
private def t138 : SymTerm := SymTerm.app3 (Fn3.selp) (t45) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t135)) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t135)) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t136)) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t136)) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t137)) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t137))))))
private def t139 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app1 (Fn1.lo (PackTy.b32)) (t134)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app1 (Fn1.hi (PackTy.b32)) (t134)) (t138))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 28))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t140) (SymTerm.const 4294967280))
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.const 31)) (SymTerm.const 29))
private def t143 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t140) (SymTerm.const 4)
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t143) (SymTerm.const 6)) (SymTerm.const 448)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t142) (SymTerm.const 4294967288))) (SymTerm.const 3)) (SymTerm.const 56)) (t144)
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 3)) (SymTerm.const 12)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 9))) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t144) (SymTerm.const 3)))
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 32768) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 1))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 2048)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 4096)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 6144)
private def t151 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 3)
private def t152 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.var (Var.param 52 (Width.w32)))
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t4) (t5)) (SymTerm.const 64)
private def t154 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t143) (t153))))
private def t155 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t154) (t10)
private def t156 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (t9)
private def t157 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t154) (t9)
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY))))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t151))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ))))))
private def t159 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t3))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t143))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64))
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t159) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t161 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t162 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t162) (t163)
private def t165 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t160) (SymTerm.const 8)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t166)
private def t169 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.const 16)) (t153))))
private def t170 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t169) (t10)
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t159) (SymTerm.const 16)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t162)) (t163)
private def t173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t171) (SymTerm.const 8)
private def t174 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.const 32)) (t153))))
private def t175 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t174) (t10)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t159) (SymTerm.const 32)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t162)) (t163)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t176) (SymTerm.const 8)
private def t179 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.const 48)) (t153))))
private def t180 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t179) (t10)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t159) (SymTerm.const 48)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t162)) (t163)
private def t183 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 8)
private def t184 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t169) (t9)
private def t185 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t174) (t9)
private def t186 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t179) (t9)

def summary : DrfSummary :=
  { ntid := 256
    params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64)]
    sync := {
      ntid := 256
      params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64)]
      groups := [
      { threads := [0]
        items := [
          .op 63 1 (t7) (SyncOpSym.mbarArrive 49152 (SymTerm.const 1) (SymTerm.const 32768)) (SymTerm.const 0),
          .op 64 2 (t7) (SyncOpSym.tmaLoad 49152 (SymTerm.const 32768)) (SymTerm.const 0),
          .op 65 3 (t7) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 70 4 (t7) (SyncOpSym.mbarWaitParity 49152 (SymTerm.const 0)) (SymTerm.const 0),
          .op 236 5 (t7) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
        ] },
      { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
        items := [
          .op 65 0 (t7) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 70 1 (t7) (SyncOpSym.mbarWaitParity 49152 (SymTerm.const 0)) (SymTerm.const 0),
          .op 236 2 (t7) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
        ] }
      ]
      objects := [
      { objId := 245760, need := SymTerm.const 32769, phases := t8, symmetric := false },
      { objId := 322, need := SymTerm.const 1, phases := t8, symmetric := false }
      ]
      cutLines := []
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 64
    group := 0
    write := true
    async := true
    engine := true
    atomic := false
    morallyStrong := false
    guard := t11
    addr := SymTerm.const 0
    bytes := 32768
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 58
    donePath := [2] },
  { id := 1
    site := 84
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t16
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 76 },
  { id := 2
    site := 91
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t17
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 83 },
  { id := 3
    site := 98
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t18
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 90 },
  { id := 4
    site := 105
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t19
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 97 },
  { id := 5
    site := 112
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t20
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 104 },
  { id := 6
    site := 119
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t21
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 111 },
  { id := 7
    site := 126
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t22
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 118 },
  { id := 8
    site := 133
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t23
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 125 },
  { id := 9
    site := 227
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t93
    bytes := 2
    parts := 8
    values := [(Width.w16, t99)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 219 },
  { id := 10
    site := 230
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t109
    bytes := 2
    parts := 8
    values := [(Width.w16, t115)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 222 },
  { id := 11
    site := 233
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t121
    bytes := 2
    parts := 8
    values := [(Width.w16, t127)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 225 },
  { id := 12
    site := 235
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t133
    bytes := 2
    parts := 8
    values := [(Width.w16, t139)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [5]
    syncOrder := 227 },
  { id := 13
    site := 254
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t148
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [6]
    syncOrder := 246 },
  { id := 14
    site := 255
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t149
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [6]
    syncOrder := 247 },
  { id := 15
    site := 256
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t11
    addr := t150
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [6]
    syncOrder := 248 },
  { id := 16
    site := 274
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t155
    addr := t147
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [6]
    syncOrder := 265 },
  { id := 17
    site := 84
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t16
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 76 },
  { id := 18
    site := 91
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t17
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 83 },
  { id := 19
    site := 98
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t18
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 90 },
  { id := 20
    site := 105
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t19
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 97 },
  { id := 21
    site := 112
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t20
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 104 },
  { id := 22
    site := 119
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t21
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 111 },
  { id := 23
    site := 126
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t22
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 118 },
  { id := 24
    site := 133
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t23
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 125 },
  { id := 25
    site := 227
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t93
    bytes := 2
    parts := 8
    values := [(Width.w16, t99)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 219 },
  { id := 26
    site := 230
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t109
    bytes := 2
    parts := 8
    values := [(Width.w16, t115)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 222 },
  { id := 27
    site := 233
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t121
    bytes := 2
    parts := 8
    values := [(Width.w16, t127)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 225 },
  { id := 28
    site := 235
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t133
    bytes := 2
    parts := 8
    values := [(Width.w16, t139)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [2]
    syncOrder := 227 },
  { id := 29
    site := 254
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t148
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [3]
    syncOrder := 246 },
  { id := 30
    site := 255
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t149
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [3]
    syncOrder := 247 },
  { id := 31
    site := 256
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t156
    addr := t150
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [3]
    syncOrder := 248 },
  { id := 32
    site := 274
    group := 1
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t157
    addr := t147
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [3]
    syncOrder := 265 }
  ]
    globalWrites := [
  { site := 280
    guard := t155
    addr := t160
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t164, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 280
    guard := t155
    addr := t167
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t164, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 291
    guard := t170
    addr := t171
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t172, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 291
    guard := t170
    addr := t173
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t172, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 302
    guard := t175
    addr := t176
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t177, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 302
    guard := t175
    addr := t178
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t177, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 313
    guard := t180
    addr := t181
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t182, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 313
    guard := t180
    addr := t183
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t182, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 280
    guard := t157
    addr := t160
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t164, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 280
    guard := t157
    addr := t167
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t164, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 291
    guard := t184
    addr := t171
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t172, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 291
    guard := t184
    addr := t173
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t172, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 302
    guard := t185
    addr := t176
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t177, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 302
    guard := t185
    addr := t178
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t177, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 313
    guard := t186
    addr := t181
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t182, t165, t166] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 313
    guard := t186
    addr := t183
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t161, t182, t165, t168] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.FlashAttnBwdPostprocessConvertdQ.«10e19f702e».DRF
