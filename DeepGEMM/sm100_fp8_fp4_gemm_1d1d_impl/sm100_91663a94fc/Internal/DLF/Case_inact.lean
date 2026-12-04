import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj1ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE0ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF

private def pt0 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)) (SymTerm.const 4)
private def pt1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.ge)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))) (pt0))
private def pt2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulHi)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt0) (SymTerm.app1 (PtxSem.Symbolic.Fn1.iun   (PtxSem.Semantics.IUn.not)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))))) (SymTerm.const 2)) (SymTerm.const 464320789)) (SymTerm.const 2)
private def pt3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.max)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (pt2))) (SymTerm.const 1)
private def pt4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.max)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   true   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.iun   (PtxSem.Semantics.IUn.neg)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt2)) (SymTerm.const 1))))) (SymTerm.const 1)
private def pt5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt3)
private def pt6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt3) (SymTerm.const 3))
private def pt7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt3) (SymTerm.const 3)
private def pt8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt7)
private def pt9 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt8) (SymTerm.const 11) (SymTerm.const 0)
private def pt10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt7)
private def pt11 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt10) (SymTerm.const 11) (SymTerm.const 0)
private def pt12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt6) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt9) (pt11))
private def pt13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt6) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt9) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt10) (SymTerm.const 10) (SymTerm.const 0)))
private def pt14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt6) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt8) (SymTerm.const 10) (SymTerm.const 0)) (pt11))
private def pt15 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt1) (pt12) (SymTerm.const 0)
private def pt16 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt1) (pt13) (SymTerm.const 0)
private def pt17 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt1) (pt14) (SymTerm.const 0)
private def pt18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt4) (SymTerm.const 2)
private def pt19 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt1) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt18) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt4) (SymTerm.const 2))) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 0)
private def pt20 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt1) (pt18) (SymTerm.const 0)
private def pt21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt3) (SymTerm.const 2)
private def pt22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt22) (SymTerm.const 3)
private def pt24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3)
private def pt26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt25) (SymTerm.const 0))
private def pt27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt27) (SymTerm.const 10) (SymTerm.const 0)
private def pt29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt30) (SymTerm.const 3))
private def pt32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt30) (SymTerm.const 3)
private def pt33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt32)
private def pt34 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt33) (SymTerm.const 11) (SymTerm.const 0)
private def pt35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt32)
private def pt36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt28) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt31) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt34) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt35) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt36) (SymTerm.const 2)) (SymTerm.const 0)
private def pt38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt25) (SymTerm.const 1))
private def pt39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt25) (SymTerm.const 2))
private def pt40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt22) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 1)
private def pt41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt35) (SymTerm.const 11) (SymTerm.const 0)
private def pt42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt28) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt31) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt33) (SymTerm.const 10) (SymTerm.const 0)) (pt41))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt42) (SymTerm.const 2)) (SymTerm.const 0)
private def pt44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt27) (SymTerm.const 9) (SymTerm.const 0)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt31) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt34) (pt41))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt44) (SymTerm.const 2)) (SymTerm.const 0)
private def pt46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3))
private def pt47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt25)
private def pt48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt47) (SymTerm.const 11) (SymTerm.const 0)
private def pt49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt25)
private def pt50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.const 11) (SymTerm.const 0)
private def pt51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt48) (pt50))
private def pt52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 288230376151711744) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt48) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.const 10) (SymTerm.const 0)))
private def pt54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt47) (SymTerm.const 10) (SymTerm.const 0)) (pt50))
private def pt55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt55) (SymTerm.const 3)) (SymTerm.const 8)
private def pt57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt56) (SymTerm.const 184920)
private def pt58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt57) (SymTerm.const 184920)
private def pt59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 4)
private def pt60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt59) (SymTerm.const 0))
private def pt61 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt30) (SymTerm.const 2)) (SymTerm.const 0)
private def pt62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt61) (SymTerm.const 1)
private def pt63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt59) (SymTerm.const 2))
private def pt64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt62) (SymTerm.const 2)
private def pt65 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt60) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt62) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt61) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt63) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt62) (pt64)) (SymTerm.const 0))
private def pt66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.iun   (PtxSem.Semantics.IUn.not)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt55) (SymTerm.const 1))) (SymTerm.const 1)
private def pt67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt57) (SymTerm.const 184928)
private def pt68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt59) (SymTerm.const 1))
private def pt69 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 2) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 0)
private def pt70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt69) (SymTerm.const 1)
private def pt71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt59) (SymTerm.const 3))
private def pt72 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt68) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt70) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt69) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt71) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt70) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt70) (SymTerm.const 2))) (SymTerm.const 0))
private def pt73 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (pt51) (SymTerm.const 0)
private def pt74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt73) (SymTerm.const 1)
private def pt75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt74) (SymTerm.const 2)) (SymTerm.const 0)
private def pt76 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (pt53) (SymTerm.const 0)
private def pt77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt76) (SymTerm.const 1)
private def pt78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt77) (SymTerm.const 2)) (SymTerm.const 0)
private def pt79 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (pt54) (SymTerm.const 0)
private def pt80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt79) (SymTerm.const 1)
private def pt81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt80) (SymTerm.const 2)) (SymTerm.const 0)
private def pt82 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 96) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))) (SymTerm.const 0)
private def pt83 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 0)) (SymTerm.const 4294967295) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1))
private def pt84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt83) (SymTerm.const 3)) (SymTerm.const 8)) (SymTerm.const 184936)
private def pt85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt64) (SymTerm.const 0)
private def pt86 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt60) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt62) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt85) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt63) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt62) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt85) (SymTerm.const 0) (SymTerm.const 1))) (SymTerm.const 0))
private def pt87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt83) (SymTerm.const 1)) (SymTerm.const 1)
private def pt88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt89 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (pt88) (SymTerm.const 0)
private def pt90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt89) (SymTerm.const 1)
private def pt91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt90) (SymTerm.const 2)
private def pt92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt91) (SymTerm.const 0)
private def pt93 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt68) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt90) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt92) (SymTerm.const 0) (SymTerm.const 1))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt71) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt90) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt92) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 0))
private def pt94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt56) (SymTerm.const 184904)
private def pt95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt88) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt95)) (SymTerm.const 1) (SymTerm.const 0))
private def pt97 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (pt96) (SymTerm.const 0)
private def pt98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 24) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.const 4294967295) (pt55)) (SymTerm.const 1)
private def pt100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt99) (SymTerm.const 3)) (SymTerm.const 8)) (SymTerm.const 184904)
private def pt101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt100) (SymTerm.const 184904)
private def pt102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt97) (SymTerm.const 1)
private def pt103 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt60) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt102) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt102) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt63) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt102) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt97) (SymTerm.const 2))) (SymTerm.const 0))
private def pt104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt99) (SymTerm.const 1)) (SymTerm.const 1)
private def pt105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt100) (SymTerm.const 184912)
private def pt106 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt68) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt90) (pt91)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt71) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt90) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt89) (SymTerm.const 2))) (SymTerm.const 0))
private def pt107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt100) (SymTerm.const 32)
private def pt109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt108) (SymTerm.const 184944)
private def pt110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt108) (SymTerm.const 184936)
private def pt111 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 1) (SymTerm.const 0)
private def pt112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt111)
private def pt113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 8) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt114 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 2) (SymTerm.const 0)
private def pt115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt114)
private def pt116 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 3) (SymTerm.const 0)
private def pt117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt116)
private def pt118 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 4) (SymTerm.const 0)
private def pt119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt118)
private def pt120 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 5) (SymTerm.const 0)
private def pt121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt120)
private def pt122 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 6) (SymTerm.const 0)
private def pt123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt122)
private def pt124 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 7) (SymTerm.const 0)
private def pt125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (pt124)
private def pt126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 8) (SymTerm.const 0))
private def pt127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 9) (SymTerm.const 0))
private def pt128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 10) (SymTerm.const 0))
private def pt129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 11) (SymTerm.const 0))
private def pt130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 12) (SymTerm.const 0))
private def pt131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 13) (SymTerm.const 0))
private def pt132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 14) (SymTerm.const 0))
private def pt133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt100) (SymTerm.const 16)
private def pt134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt133) (SymTerm.const 184920)
private def pt135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt133) (SymTerm.const 184928)
private def pt136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt107) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt24) (SymTerm.const 15) (SymTerm.const 0))

def tmapVals_inact : List (Nat × ℤ) := ([(320, 512), (448, 1024), (64, 16384), (192, 32768)] : List (Nat × Nat)).map (fun x => (x.1, Int.ofNat x.2))
def dom_inact : AffDom := { xMax := 0, qMax := 1, nQ := 0, nC := 0, sumMax := 0, tQ := 0, tC := 1 }
def base_inact : List (SymTerm × SymVal) := [(pt1, SymVal.aff ⟨0, 0, 0, 0⟩), (pt3, SymVal.anyInt), (pt4, SymVal.anyInt)]
def shTop_inact : List SymTerm := [pt5, pt6, pt7, pt8, pt9, pt10, pt11, pt12, pt13, pt14, pt15, pt16, pt17, pt18, pt19, pt20, pt21]
def shLoop_inact : List SymTerm := [pt22, pt23, pt24, pt25, pt26, pt27, pt28, pt29, pt30, pt31, pt32, pt33, pt34, pt35, pt36, pt37, pt38, pt39, pt40, pt41, pt42, pt43, pt44, pt45, pt46, pt47, pt48, pt49, pt50, pt51, pt52, pt53, pt54, pt55, pt56, pt57, pt58, pt59, pt60, pt61, pt62, pt63, pt64, pt65, pt66, pt67, pt68, pt69, pt70, pt71, pt72, pt73, pt74, pt75, pt76, pt77, pt78, pt79, pt80, pt81, pt82, pt83, pt84, pt85, pt86, pt87, pt88, pt89, pt90, pt91, pt92, pt93, pt94, pt95, pt96, pt97, pt98, pt99, pt100, pt101, pt102, pt103, pt104, pt105, pt106, pt107, pt108, pt109, pt110, pt111, pt112, pt113, pt114, pt115, pt116, pt117, pt118, pt119, pt120, pt121, pt122, pt123, pt124, pt125, pt126, pt127, pt128, pt129, pt130, pt131, pt132, pt133, pt134, pt135, pt136]
def unroll_inact : List GroupUnrollSpec := [{ unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }]
def aff_inact : AffSpec := {
  ntid := 256,
  groups := [
  { threads := [0],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] },
  { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩,
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [32],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] },
  { threads := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] },
  { threads := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] },
  { threads := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩,
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] },
  { threads := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 1 1 ⟨0, 0, 1⟩ ⟨0, 0, 2⟩,
      .waitRound 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩
    ] }
  ],
  objects := [
  { objId := 924400, need := 2, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924440, need := 2, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924480, need := 2, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924280, need := 1, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 4, periodicNeeds := [1537, 1, 1, 1] },
  { objId := 924320, need := 1, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 4, periodicNeeds := [1, 1537, 1, 1] },
  { objId := 924360, need := 1, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 4, periodicNeeds := [1, 1, 1537, 1] },
  { objId := 924160, need := 49185, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924200, need := 49185, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924240, need := 49185, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924600, need := 128, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924640, need := 128, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924720, need := 128, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924520, need := 2, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924680, need := 128, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 924560, need := 2, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1, need := 256, phases := ⟨0, 0, 2⟩, rule := .selfSync, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩], stepM := 1 },
  { objId := 41, need := 128, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 83886094, need := 32, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 167772174, need := 32, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 335544334, need := 32, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 }
  ]
}

theorem chkAll_inact : aff_inact.checkAll = true := by native_decide
theorem chkMatch_inact :
    checkDlfMatchesAffSpec summary aff_inact dom_inact tmapVals_inact base_inact shTop_inact shLoop_inact unroll_inact 64 = true := by native_decide
theorem chkInactNone : checkInactiveNoneMatchesAff summary aff_inact (dgSm100ActTerm 8 4) tmapVals_inact 64 = true := by native_decide

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
