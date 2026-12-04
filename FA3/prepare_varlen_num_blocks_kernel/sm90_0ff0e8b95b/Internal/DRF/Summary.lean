import Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (SymTerm.app1 (Fn1.pnot) (t1))
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 0)
private def t4 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.const 0)
private def t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 80 (Width.w32))) (SymTerm.const 1)))
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t9 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)
private def t11 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t8) (t10))
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.var (Var.param 64 (Width.w32)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 31)) (t12)
private def t14 : SymTerm := SymTerm.app1 (Fn1.pnot) (t13)
private def t15 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 4)
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 992)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t9)) (SymTerm.const 31))
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t8))
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t19 : SymTerm := SymTerm.app2 (Fn2.cutValue 71 (Width.w32)) (t18) (SymTerm.var (Var.tid))
private def t20 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.var (Var.param 64 (Width.w32)))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 70 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t15))))
private def t22 : SymTerm := SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.var (Var.tid))
private def t23 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.var (Var.param 0 (Width.w32))) (t19)) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t15))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 154 (Width.w8)))) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.var (Var.param 72 (Width.w32)))) (SymTerm.var (Var.param 84 (Width.w32)))
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t23) (SymTerm.const 4294967295)
private def t25 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.const 1)) (t24) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t24) (SymTerm.var (Var.param 88 (Width.w32)))) (SymTerm.var (Var.param 92 (Width.w32))))
private def t26 : SymTerm := SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.var (Var.tid))
private def t27 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 0)) (t12)) (SymTerm.const 0) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t15))))
private def t28 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.var (Var.param 4 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 115 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t15)))))
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (t27)) (SymTerm.app3 (Fn3.selp) (t3) (t28) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t15)))))
private def t30 : SymTerm := SymTerm.app3 (Fn3.selp) (t5) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.readOf 0 129 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app3 (Fn3.selp) (t20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t15)))))
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t29) (t30)) (SymTerm.const 4294967295)
private def t32 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.const 1)) (t31) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t31) (SymTerm.var (Var.param 100 (Width.w32)))) (SymTerm.var (Var.param 104 (Width.w32))))
private def t33 : SymTerm := SymTerm.app2 (Fn2.cutValue 170 (Width.w32)) (t18) (SymTerm.const 0)
private def t34 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 15) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t35 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 23) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 7) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 23))) (SymTerm.app3 (Fn3.selp) (t35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 23)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 7))) (SymTerm.app3 (Fn3.selp) (t36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 7))))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t34) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 15))) (SymTerm.app3 (Fn3.selp) (t34) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 15)))) (t37)
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 27) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t40 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 11) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 27))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 27)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t40) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 11))) (SymTerm.app3 (Fn3.selp) (t40) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 11))))
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 19) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 3) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 19))) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 19)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 3))) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 3))))
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 29) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t46 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 13) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 29))) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 29)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t46) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 13))) (SymTerm.app3 (Fn3.selp) (t46) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 13))))
private def t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 21) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t49 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 5) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 21))) (SymTerm.app3 (Fn3.selp) (t48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 21)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t49) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 5))) (SymTerm.app3 (Fn3.selp) (t49) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 5))))
private def t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 25) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 9) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 25))) (SymTerm.app3 (Fn3.selp) (t51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 25)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 9))) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 9))))
private def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 17) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 1) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 17))) (SymTerm.app3 (Fn3.selp) (t54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 17)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 1))) (SymTerm.app3 (Fn3.selp) (t55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 1))))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t38) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (t44))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (t50)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t53) (t56)))
private def t58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 30) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 14) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 30))) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 30)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 14))) (SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 14))))
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 22) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 6) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 22))) (SymTerm.app3 (Fn3.selp) (t61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 22)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t62) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 6))) (SymTerm.app3 (Fn3.selp) (t62) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 6))))
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 26) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 10) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 26))) (SymTerm.app3 (Fn3.selp) (t64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 26)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t65) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 10))) (SymTerm.app3 (Fn3.selp) (t65) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 10))))
private def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 18) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t68 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 2) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t67) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 18))) (SymTerm.app3 (Fn3.selp) (t67) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 18)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t68) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 2))) (SymTerm.app3 (Fn3.selp) (t68) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 2))))
private def t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 28) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t71 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 12) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t70) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 28))) (SymTerm.app3 (Fn3.selp) (t70) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 28)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t71) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 12))) (SymTerm.app3 (Fn3.selp) (t71) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 12))))
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 20) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t74 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 4) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t73) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 20))) (SymTerm.app3 (Fn3.selp) (t73) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 20)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t74) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (t74) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 4))))
private def t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 24) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 8) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 24))) (SymTerm.app3 (Fn3.selp) (t76) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 24)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 8))) (SymTerm.app3 (Fn3.selp) (t77) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 8))))
private def t79 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 16) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t80 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 0) (t10)) (SymTerm.var (Var.param 64 (Width.w32)))
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t79) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 16))) (SymTerm.app3 (Fn3.selp) (t79) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t80) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t18) (SymTerm.const 0))) (SymTerm.app3 (Fn3.selp) (t80) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t18) (SymTerm.const 0))))
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (t63)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t66) (t69))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t72) (t75)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t78) (t81)))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t57) (t82)) (SymTerm.const 0))
private def t84 : SymTerm := SymTerm.app2 (Fn2.cutValue 183 (Width.w32)) (t18) (SymTerm.var (Var.tid))
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t13) (SymTerm.const 0) (t26)) (SymTerm.const 4294967295)
private def t86 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (t33)) (SymTerm.const 1066192077)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 68 (Width.w32))))
private def t87 : SymTerm := SymTerm.app1 (Fn1.cvtData (some (IRnd.rp)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.fbin (FBin.div) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t86) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 76 (Width.w32)))))
private def t88 : SymTerm := SymTerm.app1 (Fn1.cvtData (some (IRnd.rz)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.int true (Width.w32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (t87)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t85) (t88)) (t88)) (SymTerm.var (Var.param 80 (Width.w32)))) (SymTerm.const 1)
private def t90 : SymTerm := SymTerm.app2 (Fn2.cutValue 185 (Width.w32)) (t18) (SymTerm.var (Var.tid))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t85) (t84)) (t84)

def summary : DrfSummary :=
  { ntid := 32
    params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (128, Width.w64), (120, Width.w64), (136, Width.w64), (84, Width.w32), (0, Width.w32), (154, Width.w8), (72, Width.w32), (88, Width.w32), (92, Width.w32), (96, Width.w32), (4, Width.w32), (8, Width.w32), (100, Width.w32), (104, Width.w32), (80, Width.w32), (68, Width.w32), (76, Width.w32)]
    sync := {
      ntid := 32
      params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (128, Width.w64), (120, Width.w64), (136, Width.w64), (84, Width.w32), (0, Width.w32), (154, Width.w8), (72, Width.w32), (88, Width.w32), (92, Width.w32), (96, Width.w32), (4, Width.w32), (8, Width.w32), (100, Width.w32), (104, Width.w32), (80, Width.w32), (68, Width.w32), (76, Width.w32)]
      groups := [
      { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
        items := [
          .op 35 0 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 70 1 (t2) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 115 2 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (t4))) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 129 3 (SymTerm.app1 (Fn1.pnot) (t5)) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 152 4 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 155 5 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 158 6 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 160 7 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 163 8 (t6) (SyncOpSym.warpCollective 3 4294967295) (SymTerm.const 0),
          .op 169 9 (t6) (SyncOpSym.barSync 0 (none)) (SymTerm.const 1)
        ] }
      ]
      objects := []
      cutLines := [
  { site := 71
    width := Width.w32
    call := t19
    runs := t2
    rawVals := [t21]
    rawHolds := [SymTerm.const 1] },
  { site := 85
    width := Width.w32
    call := t22
    runs := t14
    rawVals := [t25]
    rawHolds := [SymTerm.const 1] },
  { site := 140
    width := Width.w32
    call := t26
    runs := t14
    rawVals := [t32]
    rawHolds := [SymTerm.const 1] },
  { site := 170
    width := Width.w32
    call := t33
    runs := t6
    rawVals := [t83]
    rawHolds := [SymTerm.const 1] },
  { site := 183
    width := Width.w32
    call := t84
    runs := t6
    rawVals := [t89]
    rawHolds := [SymTerm.const 1] },
  { site := 185
    width := Width.w32
    call := t90
    runs := t6
    rawVals := [t91]
    rawHolds := [SymTerm.const 1] }
      ]
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 34
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (t7)
    addr := SymTerm.const 0
    bytes := 4
    parts := 1
    values := [(Width.w32, SymTerm.const 0)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 32 },
  { id := 1
    site := 168
    group := 0
    write := true
    async := false
    engine := false
    atomic := true
    morallyStrong := true
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 0)))
    addr := SymTerm.const 0
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [9]
    syncOrder := 146 },
  { id := 2
    site := 170
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.const 0
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [10]
    syncOrder := 148 }
  ]
    globalWrites := [
  { site := 41
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t7) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.var (Var.param 112 (Width.w64))
    bytes := 4
    span := 1
    elem := { view := 4, indices := [] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 212
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t14) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t15)
    bytes := 4
    span := 1
    elem := { view := 3, indices := [t17] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 216
    guard := t14
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t15)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t17] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 219
    guard := t14
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (t15)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t17] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := [
  { site := 71
    width := Width.w32
    call := t19
    runs := t2
    rawVals := [t21]
    rawHolds := [SymTerm.const 1] },
  { site := 85
    width := Width.w32
    call := t22
    runs := t14
    rawVals := [t25]
    rawHolds := [SymTerm.const 1] },
  { site := 140
    width := Width.w32
    call := t26
    runs := t14
    rawVals := [t32]
    rawHolds := [SymTerm.const 1] },
  { site := 170
    width := Width.w32
    call := t33
    runs := t6
    rawVals := [t83]
    rawHolds := [SymTerm.const 1] },
  { site := 183
    width := Width.w32
    call := t84
    runs := t6
    rawVals := [t89]
    rawHolds := [SymTerm.const 1] },
  { site := 185
    width := Width.w32
    call := t90
    runs := t6
    rawVals := [t91]
    rawHolds := [SymTerm.const 1] }
  ]
    cutFacts := [] }

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».DRF
