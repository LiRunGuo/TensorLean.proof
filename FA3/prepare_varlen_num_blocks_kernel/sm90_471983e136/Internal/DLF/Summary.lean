import Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.prepare_varlen_num_blocks_kernel.«471983e136».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (SymTerm.app1 (Fn1.pnot) (t1))
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 0)
private def t4 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.const 0)
private def t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 80 (Width.w32))) (SymTerm.const 1)))
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t8 : SymTerm := SymTerm.app2 (Fn2.cutValue 73 (Width.w32)) (t7) (SymTerm.var (Var.tid))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)
private def t11 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t9) (t10))
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.var (Var.param 64 (Width.w32)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 4)
private def t14 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.var (Var.param 64 (Width.w32)))
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 31)) (t14)
private def t16 : SymTerm := SymTerm.app1 (Fn1.pnot) (t15)
private def t17 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.var (Var.param 0 (Width.w32))) (t8)) (SymTerm.app3 (Fn3.selp) (t14) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t13))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 154 (Width.w8)))) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.var (Var.param 72 (Width.w32)))) (SymTerm.var (Var.param 84 (Width.w32)))
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 4294967295)
private def t19 : SymTerm := SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.var (Var.tid))
private def t20 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.const 1)
private def t21 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 0)) (t14)) (SymTerm.const 0) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t13))))
private def t22 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.var (Var.param 4 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 117 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t13)))))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (t21)) (SymTerm.app3 (Fn3.selp) (t3) (t22) (SymTerm.app3 (Fn3.selp) (t14) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t13)))))
private def t24 : SymTerm := SymTerm.app3 (Fn3.selp) (t5) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 131 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t13)))))
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t23) (t24)) (SymTerm.const 4294967295)
private def t26 : SymTerm := SymTerm.app2 (Fn2.cutValue 172 (Width.w32)) (t7) (SymTerm.const 0)
private def t27 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 15) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t28 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 23) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t29 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 7) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t28) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 23))) (SymTerm.app3 (Fn3.selp) (t28) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 23)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t29) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 7))) (SymTerm.app3 (Fn3.selp) (t29) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 7))))
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t27) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 15))) (SymTerm.app3 (Fn3.selp) (t27) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 15)))) (t30)
private def t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 27) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 11) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t32) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 27))) (SymTerm.app3 (Fn3.selp) (t32) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 27)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t33) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 11))) (SymTerm.app3 (Fn3.selp) (t33) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 11))))
private def t35 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 19) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 3) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 19))) (SymTerm.app3 (Fn3.selp) (t35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 19)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 3))) (SymTerm.app3 (Fn3.selp) (t36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 3))))
private def t38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 29) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 13) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t38) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 29))) (SymTerm.app3 (Fn3.selp) (t38) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 29)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 13))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 13))))
private def t41 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 21) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 5) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t41) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 21))) (SymTerm.app3 (Fn3.selp) (t41) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 21)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 5))) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 5))))
private def t44 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 25) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 9) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t44) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 25))) (SymTerm.app3 (Fn3.selp) (t44) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 25)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 9))) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 9))))
private def t47 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 17) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 1) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 17))) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 17)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 1))) (SymTerm.app3 (Fn3.selp) (t48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 1))))
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t31) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t34) (t37))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (t43)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (t49)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 30) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 14) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 30))) (SymTerm.app3 (Fn3.selp) (t51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 30)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 14))) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 14))))
private def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 22) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 6) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 22))) (SymTerm.app3 (Fn3.selp) (t54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 22)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 6))) (SymTerm.app3 (Fn3.selp) (t55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 6))))
private def t57 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 26) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 10) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 26))) (SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 26)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 10))) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 10))))
private def t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 18) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 2) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 18))) (SymTerm.app3 (Fn3.selp) (t60) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 18)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 2))) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 2))))
private def t63 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 28) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 12) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t63) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 28))) (SymTerm.app3 (Fn3.selp) (t63) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 28)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 12))) (SymTerm.app3 (Fn3.selp) (t64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 12))))
private def t66 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 20) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 4) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t66) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 20))) (SymTerm.app3 (Fn3.selp) (t66) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 20)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t67) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (t67) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 4))))
private def t69 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 24) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 8) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t69) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 24))) (SymTerm.app3 (Fn3.selp) (t69) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 24)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t70) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 8))) (SymTerm.app3 (Fn3.selp) (t70) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 8))))
private def t72 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 16) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 0) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t72) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 16))) (SymTerm.app3 (Fn3.selp) (t72) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t73) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t7) (SymTerm.const 0))) (SymTerm.app3 (Fn3.selp) (t73) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.const 0))))
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t53) (t56)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (t62))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t65) (t68)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t71) (t74)))
private def t76 : SymTerm := SymTerm.app2 (Fn2.cutValue 185 (Width.w32)) (t7) (SymTerm.var (Var.tid))
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.const 0) (t19)) (SymTerm.const 4294967295)
private def t78 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (t26)) (SymTerm.const 1066192077)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 68 (Width.w32))))
private def t79 : SymTerm := SymTerm.app1 (Fn1.cvtData (some (IRnd.rp)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.fbin (FBin.div) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t78) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 76 (Width.w32)))))
private def t80 : SymTerm := SymTerm.app1 (Fn1.cvtData (some (IRnd.rz)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.int true (Width.w32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (t79)
private def t81 : SymTerm := SymTerm.app2 (Fn2.carried 214 3 466) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t82 : SymTerm := SymTerm.app2 (Fn2.carried 214 3 468) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t81) (t82)
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967294)) (SymTerm.const 32)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t85) (SymTerm.const 1)) (SymTerm.const 32)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t84) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.const 1)) (SymTerm.const 32)))) (SymTerm.const 0)
private def t88 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t82)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t82) (SymTerm.const 4294967296)) (t82)
private def t89 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t81)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t81) (SymTerm.const 4294967296)) (t81)
private def t90 : SymTerm := SymTerm.app2 (Fn2.carried 270 3 469) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t91 : SymTerm := SymTerm.app2 (Fn2.carried 270 3 471) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t90) (t91)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967292)) (SymTerm.const 32)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t94) (SymTerm.const 2)) (SymTerm.const 32)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t93) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.const 2)) (SymTerm.const 32)))) (SymTerm.const 0)
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t91)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t91) (SymTerm.const 4294967296)) (t91)
private def t98 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t90)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t90) (SymTerm.const 4294967296)) (t90)
private def t99 : SymTerm := SymTerm.app2 (Fn2.carried 326 3 472) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t100 : SymTerm := SymTerm.app2 (Fn2.carried 326 3 474) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t99) (t100)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967288)) (SymTerm.const 32)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 4)) (SymTerm.const 32)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t102) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t104) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t104) (SymTerm.const 4)) (SymTerm.const 32)))) (SymTerm.const 0)
private def t106 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t100)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t100) (SymTerm.const 4294967296)) (t100)
private def t107 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t99)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t99) (SymTerm.const 4294967296)) (t99)
private def t108 : SymTerm := SymTerm.app2 (Fn2.carried 382 3 475) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t109 : SymTerm := SymTerm.app2 (Fn2.carried 382 3 477) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t108) (t109)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 15)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967280)) (SymTerm.const 32)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 8)) (SymTerm.const 32)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t113) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t113) (SymTerm.const 8)) (SymTerm.const 32)))) (SymTerm.const 0)
private def t115 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t109)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t109) (SymTerm.const 4294967296)) (t109)
private def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t108)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t108) (SymTerm.const 4294967296)) (t108)
private def t117 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 478) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t118 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 480) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t117) (t118)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967264)) (SymTerm.const 32)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t120) (SymTerm.const 16)) (SymTerm.const 32)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t121) (SymTerm.const 16)) (SymTerm.const 32)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t121) (t122))) (SymTerm.const 0)
private def t124 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t121) (t120))) (t123)
private def t125 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t118)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t118) (SymTerm.const 4294967296)) (t118)
private def t126 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t117)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t117) (SymTerm.const 4294967296)) (t117)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.tripsOf 437) (t7) (SymTerm.var (Var.tid))) (SymTerm.const 1)
private def t128 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 480) (SymTerm.var (Var.tid)) (t127)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 437 3 478) (SymTerm.var (Var.tid)) (t127)) (t128)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t129) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t129) (SymTerm.const 31))) (SymTerm.const 1)) (t128)) (SymTerm.const 1)
private def t131 : SymTerm := SymTerm.app3 (Fn3.selp) (t124) (t123) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.memRead 450 0)) (SymTerm.var (Var.memRead 451 0))) (t128) (t130))
private def t132 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t121) (t9)) (t131)) (t122)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.memRead 466 0)) (SymTerm.var (Var.memRead 463 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t131) (t120)) (t121)))
private def t133 : SymTerm := SymTerm.app2 (Fn2.cutValue 474 (Width.w32)) (t7) (SymTerm.var (Var.tid))
private def t134 : SymTerm := SymTerm.app3 (Fn3.selp) (t132) (SymTerm.var (Var.memRead 466 1)) (SymTerm.var (Var.memRead 463 1))
private def t135 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)) (SymTerm.var (Var.tid))
private def t136 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 992) (SymTerm.var (Var.tid))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0)) (t135)))
private def t137 : SymTerm := SymTerm.app2 (Fn2.cutValue 475 (Width.w32)) (t7) (SymTerm.var (Var.tid))
private def t138 : SymTerm := SymTerm.app3 (Fn3.selp) (t132) (SymTerm.var (Var.memRead 466 0)) (SymTerm.var (Var.memRead 463 0))
private def t139 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t133) (SymTerm.var (Var.param 84 (Width.w32))) (t137)
private def t140 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 991)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.var (Var.tid))) (SymTerm.var (Var.param 64 (Width.w32)))))

def summary : DlfSummary :=
  { ntid := 32
    params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (120, Width.w64), (128, Width.w64), (136, Width.w64), (84, Width.w32), (0, Width.w32), (154, Width.w8), (72, Width.w32), (88, Width.w32), (92, Width.w32), (96, Width.w32), (4, Width.w32), (8, Width.w32), (100, Width.w32), (104, Width.w32), (80, Width.w32), (68, Width.w32), (76, Width.w32), (153, Width.w8)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
      items := [
        .op 37 0 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 72 1 (t2) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 117 2 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (t4))) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 131 3 (SymTerm.app1 (Fn1.pnot) (t5)) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 154 4 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 157 5 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 160 6 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 162 7 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 165 8 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
        .op 171 9 (t6) (SyncOpSym.barSync 0 (none)) (SymTerm.const 1),
        .op 193 10 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 1)),
        .op 199 11 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 2)),
        .op 249 12 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 3)),
        .op 255 13 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 4)),
        .op 305 14 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 5)),
        .op 311 15 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 6)),
        .op 361 16 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 7)),
        .op 367 17 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 8)),
        .op 417 18 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 9)),
        .op 423 19 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t6) (SymTerm.const 10))
      ] }
  ]
    objects := []
    cutLines := [
  { site := 73
    width := Width.w32
    call := t8
    runs := t2
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 72 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t13))))]
    rawHolds := [SymTerm.const 1] },
  { site := 87
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t7) (SymTerm.var (Var.tid))
    runs := t16
    rawVals := [SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.const 1)) (t18) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.var (Var.param 88 (Width.w32)))) (SymTerm.var (Var.param 92 (Width.w32))))]
    rawHolds := [SymTerm.const 1] },
  { site := 142
    width := Width.w32
    call := t19
    runs := t16
    rawVals := [SymTerm.app3 (Fn3.selp) (t20) (t25) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t25) (SymTerm.var (Var.param 100 (Width.w32)))) (SymTerm.var (Var.param 104 (Width.w32))))]
    rawHolds := [SymTerm.const 1] },
  { site := 172
    width := Width.w32
    call := t26
    runs := t6
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (t75)) (SymTerm.const 0))]
    rawHolds := [SymTerm.const 1] },
  { site := 185
    width := Width.w32
    call := t76
    runs := t6
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t77) (t80)) (t80)) (SymTerm.var (Var.param 80 (Width.w32)))) (SymTerm.const 1)]
    rawHolds := [SymTerm.const 1] },
  { site := 187
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 187 (Width.w32)) (t7) (SymTerm.var (Var.tid))
    runs := t6
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t77) (t76)) (t76)]
    rawHolds := [SymTerm.const 1] },
  { site := 214
    width := Width.w32
    call := t83
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t84) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t86) (t85))) (t87))
    rawVals := [t83]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t88)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t88) (t89))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t89) (SymTerm.const 32))] },
  { site := 270
    width := Width.w32
    call := t92
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t93) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t95) (t94))) (t96))
    rawVals := [t92]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t97)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t97) (t98))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t98) (SymTerm.const 32))] },
  { site := 326
    width := Width.w32
    call := t101
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t102) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t104) (t103))) (t105))
    rawVals := [t101]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t106)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t106) (t107))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t107) (SymTerm.const 32))] },
  { site := 382
    width := Width.w32
    call := t110
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t113) (t112))) (t114))
    rawVals := [t110]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t115)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t115) (t116))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t116) (SymTerm.const 32))] },
  { site := 437
    width := Width.w32
    call := t119
    runs := SymTerm.app1 (Fn1.pnot) (t124)
    rawVals := [t119]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t125)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t125) (t126))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t126) (SymTerm.const 32))] },
  { site := 472
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 472 (Width.w32)) (t7) (SymTerm.var (Var.tid))
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (t132) (SymTerm.var (Var.memRead 466 3)) (SymTerm.var (Var.memRead 463 3))]
    rawHolds := [SymTerm.const 1] },
  { site := 473
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 473 (Width.w32)) (t7) (SymTerm.var (Var.tid))
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (t132) (SymTerm.var (Var.memRead 466 2)) (SymTerm.var (Var.memRead 463 2))]
    rawHolds := [SymTerm.const 1] },
  { site := 474
    width := Width.w32
    call := t133
    runs := SymTerm.const 1
    rawVals := [t134]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.or)) (t136) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t134)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t134) (SymTerm.const 4294967296)) (t134)) (SymTerm.const 0))] },
  { site := 475
    width := Width.w32
    call := t137
    runs := SymTerm.const 1
    rawVals := [t138]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.or)) (t136) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t138)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t138) (SymTerm.const 4294967296)) (t138)) (SymTerm.const (-2147483648)))] },
  { site := 481
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 481 (Width.w32)) (t7) (SymTerm.var (Var.tid))
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 153 (Width.w8)))) (SymTerm.const 0))
    rawVals := [SymTerm.app3 (Fn3.selp) (t20) (t139) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t139) (SymTerm.var (Var.param 100 (Width.w32)))) (SymTerm.var (Var.param 104 (Width.w32))))]
    rawHolds := [SymTerm.const 1] },
  { site := 487
    width := Width.w32
    call := SymTerm.const 0
    runs := t140
    rawVals := [SymTerm.const 0]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.var (Var.tid)) (SymTerm.const 992)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t135) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 64 (Width.w32)))))] }
  ]
    cutFacts := [] }

end FA_3.prepare_varlen_num_blocks_kernel.«471983e136».DLF
