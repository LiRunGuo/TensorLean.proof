import Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler
import Reconstruct.FinalValue

/-! Static, decoupled, release-clean (`ProofCore`-only, zero `Check`, zero SMT, zero `Structural`,
zero `Numerics`) functional kernel summary emitted offline from symbolic execution. -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.FinalValue

namespace FA_3.prepare_varlen_num_blocks_kernel.«471983e136».Functional

def ptx : String :=
  include_str "../../kernel.ptx"

def t_0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)
def t_1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 991)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_0) (SymTerm.var (Var.tid))) (SymTerm.var (Var.param 64 (Width.w32)))))
def t_2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 992)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.tid)))
def t_3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 153 (Width.w8)))) (SymTerm.const 0)
def t_4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
def t_5 : SymTerm := SymTerm.app2 (Fn2.cutValue 475 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_6 : SymTerm := SymTerm.app2 (Fn2.cutValue 481 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_3) (t_5) (t_6)) (SymTerm.const 1)
def t_8 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 154 (Width.w8)))) (SymTerm.const 0)
def t_9 : SymTerm := SymTerm.app2 (Fn2.cutValue 474 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_10 : SymTerm := SymTerm.app2 (Fn2.cutValue 473 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_11 : SymTerm := SymTerm.app2 (Fn2.cutValue 472 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_12 : SymTerm := SymTerm.app2 (Fn2.cutValue 73 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.const 0)
def t_14 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.const 0)
def t_15 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t_16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
def t_17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_16) (SymTerm.const 1)
def t_18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_15) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.const 31)) (t_17) (t_16)) (SymTerm.const 31))
def t_19 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_18) (SymTerm.const 5)) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_18) (SymTerm.const 31)) (t_0))
def t_20 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t_19) (SymTerm.var (Var.param 64 (Width.w32)))
def t_21 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t_19) (SymTerm.const 4)
def t_22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
def t_23 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_15) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_22) (t_0))
def t_24 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t_23) (SymTerm.var (Var.param 64 (Width.w32)))
def t_25 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t_23) (SymTerm.const 4)
def t_26 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_23) (SymTerm.var (Var.param 64 (Width.w32)))
def t_27 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t_22) (SymTerm.const 31)) (t_26)
def t_28 : SymTerm := SymTerm.app1 (Fn1.pnot) (t_27)
def t_29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_13) (SymTerm.app3 (Fn3.selp) (t_14) (SymTerm.var (Var.param 0 (Width.w32))) (t_12)) (SymTerm.app3 (Fn3.selp) (t_26) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t_25))))) (SymTerm.app3 (Fn3.selp) (t_8) (SymTerm.const 1) (SymTerm.var (Var.param 72 (Width.w32)))) (SymTerm.var (Var.param 84 (Width.w32)))) (SymTerm.const 4294967295)
def t_30 : SymTerm := SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_31 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.const 1)
def t_32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 0)) (t_26)) (SymTerm.const 0) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t_25)))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.const 0)) (SymTerm.var (Var.param 4 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t_21)))) (SymTerm.app3 (Fn3.selp) (t_24) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t_25)))))) (SymTerm.app3 (Fn3.selp) (t_26) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t_25)))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.const 0)) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t_21)))) (SymTerm.app3 (Fn3.selp) (t_24) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t_25))))))) (SymTerm.const 4294967295)
def t_33 : SymTerm := SymTerm.app2 (Fn2.cutValue 172 (Width.w32)) (t_4) (SymTerm.const 0)
def t_34 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 80 (Width.w32))) (SymTerm.const 1)))
def t_35 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 15) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 23) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 7) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 27) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 11) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_40 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 19) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_41 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 3) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 29) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 13) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_44 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 21) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 5) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_46 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 25) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_47 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 9) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 17) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_49 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 1) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_50 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 30) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 14) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 22) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_53 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 6) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 26) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 10) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_56 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 18) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_57 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 2) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 28) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 12) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 20) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 4) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 24) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_63 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 8) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 16) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 0) (t_0)) (SymTerm.var (Var.param 64 (Width.w32)))
def t_66 : SymTerm := SymTerm.app2 (Fn2.cutValue 185 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
def t_67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_27) (SymTerm.const 0) (t_30)) (SymTerm.const 4294967295)
def t_68 : SymTerm := SymTerm.app1 (Fn1.cvtData (some (IRnd.rz)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.int true (Width.w32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvtData (some (IRnd.rp)) { rnd := none, ftz := true, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.flt (FTy.f32)) (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.fbin (FBin.div) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (t_33)) (SymTerm.const 1066192077)) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 68 (Width.w32))))) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.flt (FTy.f32)) (CTy.int true (Width.w32)) (Width.w32) (Width.w32)) (SymTerm.var (Var.param 76 (Width.w32))))))
def t_69 : SymTerm := SymTerm.app2 (Fn2.carried 214 3 466) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_70 : SymTerm := SymTerm.app2 (Fn2.carried 214 3 468) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_69) (t_70)
def t_72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
def t_73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967294)) (SymTerm.const 32)
def t_74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_73) (SymTerm.const 1)) (SymTerm.const 32)
def t_75 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_70)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_70) (SymTerm.const 4294967296)) (t_70)
def t_76 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_69)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_69) (SymTerm.const 4294967296)) (t_69)
def t_77 : SymTerm := SymTerm.app2 (Fn2.carried 270 3 469) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_78 : SymTerm := SymTerm.app2 (Fn2.carried 270 3 471) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_77) (t_78)
def t_80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
def t_81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967292)) (SymTerm.const 32)
def t_82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_81) (SymTerm.const 2)) (SymTerm.const 32)
def t_83 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_78)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_78) (SymTerm.const 4294967296)) (t_78)
def t_84 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_77)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_77) (SymTerm.const 4294967296)) (t_77)
def t_85 : SymTerm := SymTerm.app2 (Fn2.carried 326 3 472) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_86 : SymTerm := SymTerm.app2 (Fn2.carried 326 3 474) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_85) (t_86)
def t_88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)
def t_89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967288)) (SymTerm.const 32)
def t_90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_89) (SymTerm.const 4)) (SymTerm.const 32)
def t_91 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_86)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_86) (SymTerm.const 4294967296)) (t_86)
def t_92 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_85)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_85) (SymTerm.const 4294967296)) (t_85)
def t_93 : SymTerm := SymTerm.app2 (Fn2.carried 382 3 475) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_94 : SymTerm := SymTerm.app2 (Fn2.carried 382 3 477) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_93) (t_94)
def t_96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 15)
def t_97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967280)) (SymTerm.const 32)
def t_98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_97) (SymTerm.const 8)) (SymTerm.const 32)
def t_99 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_94)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_94) (SymTerm.const 4294967296)) (t_94)
def t_100 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_93)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_93) (SymTerm.const 4294967296)) (t_93)
def t_101 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 478) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_102 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 480) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_101) (t_102)
def t_104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4294967264)) (SymTerm.const 32)
def t_105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_104) (SymTerm.const 16)) (SymTerm.const 32)
def t_106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_105) (SymTerm.const 16)) (SymTerm.const 32)
def t_107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_22) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_105) (t_106))) (SymTerm.const 0)
def t_108 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t_22) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_105) (t_104))) (t_107)
def t_109 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_102)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_102) (SymTerm.const 4294967296)) (t_102)
def t_110 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_101)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_101) (SymTerm.const 4294967296)) (t_101)
def t_111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.tripsOf 437) (t_4) (SymTerm.var (Var.tid))) (SymTerm.const 1)
def t_112 : SymTerm := SymTerm.app2 (Fn2.carried 437 3 480) (SymTerm.var (Var.tid)) (t_111)
def t_113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 437 3 478) (SymTerm.var (Var.tid)) (t_111)) (t_112)
def t_114 : SymTerm := SymTerm.app3 (Fn3.selp) (t_108) (t_107) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.memRead 450 0)) (SymTerm.var (Var.memRead 451 0))) (t_112) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_113) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_113) (SymTerm.const 31))) (SymTerm.const 1)) (t_112)) (SymTerm.const 1)))
def t_115 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_105) (t_22)) (t_114)) (t_106)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.memRead 466 0)) (SymTerm.var (Var.memRead 463 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_114) (t_104)) (t_105)))
def t_116 : SymTerm := SymTerm.app3 (Fn3.selp) (t_115) (SymTerm.var (Var.memRead 466 1)) (SymTerm.var (Var.memRead 463 1))
def t_117 : SymTerm := SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0)
def t_118 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)) (SymTerm.var (Var.tid))
def t_119 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 992) (SymTerm.var (Var.tid))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_117) (t_118)))
def t_120 : SymTerm := SymTerm.app3 (Fn3.selp) (t_115) (SymTerm.var (Var.memRead 466 0)) (SymTerm.var (Var.memRead 463 0))
def t_121 : SymTerm := SymTerm.app1 (Fn1.pnot) (t_3)
def t_122 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_9) (SymTerm.var (Var.param 84 (Width.w32))) (t_5)
def t_123 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_11)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_11) (SymTerm.const 4294967296)) (t_11)
def t_124 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.var (Var.tid)) (SymTerm.const 992)
def t_125 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_123)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_123) (t_117))) (t_124)
def t_126 : SymTerm := SymTerm.app1 (Fn1.specElem "input.kBlockN" (SpecElemTy.nat)) (SymTerm.const 0)
def t_127 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app1 (Fn1.specElem "input.seqlen_k" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t_123) (SymTerm.const 0))) (t_126)) (SymTerm.const 1)) (t_126)
def t_128 : SymTerm := SymTerm.app1 (Fn1.specElem "input.num_splits_static" (SpecElemTy.nat)) (SymTerm.const 0)
def t_129 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 992) (t_117)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t_128) (SymTerm.const 1))
def t_130 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app1 (Fn1.specElem "input.packgqa" (SpecElemTy.bool)) (SymTerm.const 0)) (SymTerm.const 1)
def t_131 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.var (Var.bound 0)) (SymTerm.const 0)
def t_132 : SymTerm := SymTerm.app1 (Fn1.specElem "input.seqlen_q" (SpecElemTy.nat)) (t_131)
def t_133 : SymTerm := SymTerm.app1 (Fn1.specElem "input.qhead_per_khead" (SpecElemTy.nat)) (SymTerm.const 0)
def t_134 : SymTerm := SymTerm.app1 (Fn1.specElem "input.kBlockM" (SpecElemTy.nat)) (SymTerm.const 0)
def t_135 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app3 (Fn3.selp) (t_130) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (t_132) (t_133)) (t_132)) (t_134)) (SymTerm.const 1)) (t_134)
def t_136 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app1 (Fn1.specElem "input.seqlen_k" (SpecElemTy.nat)) (t_131)) (t_126)) (SymTerm.const 1)) (t_126)
def t_137 : SymTerm := SymTerm.app2 (Fn2.real (RBin.div)) (SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.const 11)) (SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.const 10))
def t_138 : SymTerm := SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.app1 (Fn1.specElem "input.num_head" (SpecElemTy.nat)) (SymTerm.const 0))
def t_139 : SymTerm := SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.app1 (Fn1.specElem "input.num_sm" (SpecElemTy.nat)) (SymTerm.const 0))
def t_140 : SymTerm := SymTerm.app1 (Fn1.roundInt (IRnd.rp)) (SymTerm.app2 (Fn2.real (RBin.div)) (SymTerm.app2 (Fn2.real (RBin.mul)) (SymTerm.app2 (Fn2.real (RBin.mul)) (SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 0) (SymTerm.const 0) (t_117) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (t_135) (t_136)))) (t_137)) (t_138)) (t_139))
def t_141 : SymTerm := SymTerm.app3 (Fn3.selp) (t_129) (SymTerm.const 1) (SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.min) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_127) (t_140)) (SymTerm.const 1)) (t_140)) (t_128)) (SymTerm.const 1))
def t_142 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.var (Var.bound 0)) (SymTerm.const 992)
def t_143 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app1 (Fn1.specElem "input.is_causal" (SpecElemTy.bool)) (SymTerm.const 0)) (SymTerm.const 1)
def t_144 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.var (Var.bound 2)) (SymTerm.const 0)
def t_145 : SymTerm := SymTerm.app1 (Fn1.specElem "input.seqlen_q" (SpecElemTy.nat)) (t_144)
def t_146 : SymTerm := SymTerm.app1 (Fn1.roundInt (IRnd.rp)) (SymTerm.app2 (Fn2.real (RBin.div)) (SymTerm.app2 (Fn2.real (RBin.mul)) (SymTerm.app2 (Fn2.real (RBin.mul)) (SymTerm.app1 (Fn1.real (RUn.ofInt)) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 2) (SymTerm.const 0) (t_117) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app3 (Fn3.selp) (t_130) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (t_145) (t_133)) (t_145)) (t_134)) (SymTerm.const 1)) (t_134)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app1 (Fn1.specElem "input.seqlen_k" (SpecElemTy.nat)) (t_144)) (t_126)) (SymTerm.const 1)) (t_126))))) (t_137)) (t_138)) (t_139))
def t_147 : SymTerm := SymTerm.app3 (Fn3.selp) (t_129) (SymTerm.const 1) (SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.min) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_136) (t_146)) (SymTerm.const 1)) (t_146)) (t_128)) (SymTerm.const 1))
def t_148 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_136) (t_147)) (SymTerm.const 1)) (t_147)
def t_149 : SymTerm := SymTerm.app3 (Fn3.selp) (t_143) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t_148) (t_126)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t_135) (t_134))) (t_148)
def t_150 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.var (Var.bound 1)) (SymTerm.const 0)
def t_151 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app1 (Fn1.specElem "input.seqlen_k" (SpecElemTy.nat)) (t_150)) (t_126)) (SymTerm.const 1)) (t_126)
def t_152 : SymTerm := SymTerm.app3 (Fn3.selp) (t_129) (SymTerm.const 1) (SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.min) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_151) (t_146)) (SymTerm.const 1)) (t_146)) (t_128)) (SymTerm.const 1))
def t_153 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_151) (t_152)) (SymTerm.const 1)) (t_152)
def t_154 : SymTerm := SymTerm.app1 (Fn1.specElem "input.seqlen_q" (SpecElemTy.nat)) (t_150)
def t_155 : SymTerm := SymTerm.app3 (Fn3.selp) (t_143) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t_153) (t_126)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app3 (Fn3.selp) (t_130) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (t_154) (t_133)) (t_154)) (t_134)) (SymTerm.const 1)) (t_134)) (t_134))) (t_153)

def w_0 : FunctionalWriteSummary :=
  { site := 43
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0)))
    span := 1
    elem := { view := 4, indices := [] }
    loop := none
    value := SymTerm.const 0 }
def w_1 : FunctionalWriteSummary :=
  { site := 512
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0)))
    span := 1
    elem := { view := 3, indices := [t_2] }
    loop := none
    value := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 4)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 16) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 3)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 8) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 2)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 4) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 1)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 1) (SymTerm.const 2))))) (SymTerm.app3 (Fn3.selp) (t_8) (SymTerm.var (Var.param 72 (Width.w32))) (SymTerm.const 1))) (SymTerm.var (Var.param 68 (Width.w32))) }
def w_2 : FunctionalWriteSummary :=
  { site := 516
    guard := t_1
    span := 1
    elem := { view := 1, indices := [t_2] }
    loop := none
    value := t_9 }
def w_3 : FunctionalWriteSummary :=
  { site := 519
    guard := t_1
    span := 1
    elem := { view := 0, indices := [t_2] }
    loop := none
    value := t_10 }
def w_4 : FunctionalWriteSummary :=
  { site := 522
    guard := t_1
    span := 1
    elem := { view := 2, indices := [t_2] }
    loop := none
    value := t_11 }

set_option maxRecDepth 200000 in
def summary : FunctionalSummary :=
  { ntid := 32
    params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (153, Width.w8), (156, Width.w32), (154, Width.w8), (72, Width.w32), (68, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64), (84, Width.w32), (0, Width.w32), (88, Width.w32), (92, Width.w32), (96, Width.w32), (4, Width.w32), (8, Width.w32), (100, Width.w32), (104, Width.w32), (80, Width.w32), (76, Width.w32)]
    writes := [w_0, w_1, w_2, w_3, w_4]
    cutLines := [
  { site := 73
    width := Width.w32
    call := t_12
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_13) (SymTerm.app1 (Fn1.pnot) (t_14))
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_20) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t_21)))) (SymTerm.app3 (Fn3.selp) (t_24) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t_25))))]
    rawHolds := [SymTerm.const 1] },
  { site := 87
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
    runs := t_28
    rawVals := [SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.const 1)) (t_29) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t_29) (SymTerm.var (Var.param 88 (Width.w32)))) (SymTerm.var (Var.param 92 (Width.w32))))]
    rawHolds := [SymTerm.const 1] },
  { site := 142
    width := Width.w32
    call := t_30
    runs := t_28
    rawVals := [SymTerm.app3 (Fn3.selp) (t_31) (t_32) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t_32) (SymTerm.var (Var.param 100 (Width.w32)))) (SymTerm.var (Var.param 104 (Width.w32))))]
    rawHolds := [SymTerm.const 1] },
  { site := 172
    width := Width.w32
    call := t_33
    runs := t_34
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 15))) (SymTerm.app3 (Fn3.selp) (t_35) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 15)))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 23))) (SymTerm.app3 (Fn3.selp) (t_36) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 23)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_37) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 7))) (SymTerm.app3 (Fn3.selp) (t_37) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 7)))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_38) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 27))) (SymTerm.app3 (Fn3.selp) (t_38) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 27)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 11))) (SymTerm.app3 (Fn3.selp) (t_39) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 11))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_40) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 19))) (SymTerm.app3 (Fn3.selp) (t_40) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 19)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_41) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 3))) (SymTerm.app3 (Fn3.selp) (t_41) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 3))))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 29))) (SymTerm.app3 (Fn3.selp) (t_42) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 29)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_43) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 13))) (SymTerm.app3 (Fn3.selp) (t_43) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 13))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_44) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 21))) (SymTerm.app3 (Fn3.selp) (t_44) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 21)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 5))) (SymTerm.app3 (Fn3.selp) (t_45) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 5)))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_46) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 25))) (SymTerm.app3 (Fn3.selp) (t_46) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 25)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 9))) (SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 9))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 17))) (SymTerm.app3 (Fn3.selp) (t_48) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 17)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_49) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 1))) (SymTerm.app3 (Fn3.selp) (t_49) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 1)))))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_50) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 30))) (SymTerm.app3 (Fn3.selp) (t_50) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 30)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 14))) (SymTerm.app3 (Fn3.selp) (t_51) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 14))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 22))) (SymTerm.app3 (Fn3.selp) (t_52) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 22)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_53) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 6))) (SymTerm.app3 (Fn3.selp) (t_53) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 6)))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 26))) (SymTerm.app3 (Fn3.selp) (t_54) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 26)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 10))) (SymTerm.app3 (Fn3.selp) (t_55) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 10))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_56) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 18))) (SymTerm.app3 (Fn3.selp) (t_56) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 18)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_57) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 2))) (SymTerm.app3 (Fn3.selp) (t_57) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 2))))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 28))) (SymTerm.app3 (Fn3.selp) (t_58) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 28)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_59) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 12))) (SymTerm.app3 (Fn3.selp) (t_59) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 12))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_60) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 20))) (SymTerm.app3 (Fn3.selp) (t_60) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 20)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (t_61) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 4)))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_62) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 24))) (SymTerm.app3 (Fn3.selp) (t_62) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 24)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_63) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 8))) (SymTerm.app3 (Fn3.selp) (t_63) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 8))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 16))) (SymTerm.app3 (Fn3.selp) (t_64) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_65) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 142 (Width.w32)) (t_4) (SymTerm.const 0))) (SymTerm.app3 (Fn3.selp) (t_65) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 87 (Width.w32)) (t_4) (SymTerm.const 0))))))))) (SymTerm.const 0))]
    rawHolds := [SymTerm.const 1] },
  { site := 185
    width := Width.w32
    call := t_66
    runs := t_34
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_67) (t_68)) (t_68)) (SymTerm.var (Var.param 80 (Width.w32)))) (SymTerm.const 1)]
    rawHolds := [SymTerm.const 1] },
  { site := 187
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 187 (Width.w32)) (t_4) (SymTerm.var (Var.tid))
    runs := t_34
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_67) (t_66)) (t_66)]
    rawHolds := [SymTerm.const 1] },
  { site := 214
    width := Width.w32
    call := t_71
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t_72) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_74) (t_73))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_72) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_74) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_74) (SymTerm.const 1)) (SymTerm.const 32)))) (SymTerm.const 0)))
    rawVals := [t_71]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_75)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_75) (t_76))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_76) (SymTerm.const 32))] },
  { site := 270
    width := Width.w32
    call := t_79
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t_80) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_82) (t_81))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_80) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_82) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_82) (SymTerm.const 2)) (SymTerm.const 32)))) (SymTerm.const 0)))
    rawVals := [t_79]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_83)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_83) (t_84))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_84) (SymTerm.const 32))] },
  { site := 326
    width := Width.w32
    call := t_87
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t_88) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_90) (t_89))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_88) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_90) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_90) (SymTerm.const 4)) (SymTerm.const 32)))) (SymTerm.const 0)))
    rawVals := [t_87]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_91)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_91) (t_92))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_92) (SymTerm.const 32))] },
  { site := 382
    width := Width.w32
    call := t_95
    runs := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t_96) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_98) (t_97))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_96) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_98) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_98) (SymTerm.const 8)) (SymTerm.const 32)))) (SymTerm.const 0)))
    rawVals := [t_95]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_99)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_99) (t_100))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_100) (SymTerm.const 32))] },
  { site := 437
    width := Width.w32
    call := t_103
    runs := SymTerm.app1 (Fn1.pnot) (t_108)
    rawVals := [t_103]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_109)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_109) (t_110))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t_110) (SymTerm.const 32))] },
  { site := 472
    width := Width.w32
    call := t_11
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (t_115) (SymTerm.var (Var.memRead 466 3)) (SymTerm.var (Var.memRead 463 3))]
    rawHolds := [SymTerm.const 1] },
  { site := 473
    width := Width.w32
    call := t_10
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (t_115) (SymTerm.var (Var.memRead 466 2)) (SymTerm.var (Var.memRead 463 2))]
    rawHolds := [SymTerm.const 1] },
  { site := 474
    width := Width.w32
    call := t_9
    runs := SymTerm.const 1
    rawVals := [t_116]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.or)) (t_119) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_116)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_116) (SymTerm.const 4294967296)) (t_116)) (SymTerm.const 0))] },
  { site := 475
    width := Width.w32
    call := t_5
    runs := SymTerm.const 1
    rawVals := [t_120]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.or)) (t_119) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_120)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_120) (SymTerm.const 4294967296)) (t_120)) (SymTerm.const (-2147483648)))] },
  { site := 481
    width := Width.w32
    call := t_6
    runs := t_121
    rawVals := [SymTerm.app3 (Fn3.selp) (t_31) (t_122) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t_122) (SymTerm.var (Var.param 100 (Width.w32)))) (SymTerm.var (Var.param 104 (Width.w32))))]
    rawHolds := [SymTerm.const 1] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_5)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_5) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t_119) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_5) (SymTerm.const 4294967296)) (t_5)) (SymTerm.const (-2147483648))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_6)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_6) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_121) (t_125))) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t_6) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t_127) (t_141)) (SymTerm.const 1)) (t_141)) (SymTerm.const 4294967296))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_9)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_9) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t_119) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t_9)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t_9) (SymTerm.const 4294967296)) (t_9)) (SymTerm.const 0)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_10)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_10) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_125)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t_10) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t_141) (SymTerm.const 4294967296))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_11)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_11) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t_118)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_118) (t_117))) (t_124))) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t_11) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app1 (Fn1.specElem "input.Sort" (SpecElemTy.bool)) (SymTerm.const 0)) (SymTerm.const 1)) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 0) (SymTerm.const 0) (t_117) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.nat)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.nat)) (SymTerm.const 992) (t_142)) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 1) (SymTerm.const 0) (t_117) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.nat)) (SymTerm.var (Var.bound 1)) (SymTerm.const 992)) (t_142)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t_149) (t_155)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t_155) (t_149)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.var (Var.bound 1)) (SymTerm.var (Var.bound 0)))))))) (t_118)) (SymTerm.var (Var.bound 0)) (SymTerm.const 0))) (t_118)) (SymTerm.const 4294967296)))
  ]
    readDefs := []
    familyDefs := []
    wgDefs := []
    folds := [] }

end FA_3.prepare_varlen_num_blocks_kernel.«471983e136».Functional
